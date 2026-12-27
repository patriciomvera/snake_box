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
private def s39897 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506497) (lf 286725) (lf 286725)) (node (lf 10847144912193109418018) (lf 900815587817930786) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 35738356211743) (lf 1639371844329504812)) (node (node (lf 43433863553039) (lf 3539313) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 1080977167783411746) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 42336097181701) (lf 139654621749430)) (node (node (lf 12282224791) (lf 100062403919926) (lf 12282224791) (lf 12282224791)) (lf 93091568025198314593222676) (lf 132505178595473) (lf 70926889590881)) (node (node (lf 18144022470673) (lf 1116976278524936216) (lf 18144022470673) (lf 18144022470673)) (lf 7084382990303170461848) (lf 1576312652513787934) (lf 3408153))) (node (node (node (lf 1368215) (lf 3391821) (lf 1368215) (lf 1368215)) (node (lf 792726454291169416) (lf 1008905279020367906) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200686117051) (lf 69826572574799)) (node (node (lf 26939175854093) (lf 3441021) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695672337) (lf 136347495743522) (lf 62125695672337) (lf 62125695672337)) (lf 972891882211819716) (lf 69827377979451)) (node (node (lf 7969822190145161560200) (lf 95660598902788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 135802505339063) (lf 6241820693) (lf 141304358904033)) (node (node (lf 53328528744465) (lf 756691601501470750) (lf 53328528744465) (lf 53328528744465)) (lf 138001260109995) (lf 12987084341976450695200) (lf 3326245))) (node (node (node (lf 10268844169) (lf 3424597) (lf 10268844169) (lf 10268844169)) (node (lf 59927477723149) (lf 900822184887795746) (lf 59927477723149) (lf 59927477723149)) (lf 35738356228129) (lf 70926084186161)) (node (node (lf 7674566190327676371080) (lf 927836086473162756) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 12249124504285601103884) (lf 9445872513899808129212)) (node (node (lf 121506840682651) (lf 711647908243685392) (lf 121506840682651) (lf 121506840682651)) (lf 66524279136297) (lf 15101272265) (lf 3162371)) (node (node (lf 106113677893777) (lf 783718697226534946) (lf 106113677893777) (lf 106113677893777)) (lf 35738221977629) (lf 1941701) (lf 3522861))) (node (node (node (lf 42334217707533) (lf 3228003) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 109956800512034) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115557171361) (lf 1675407239156768852)) (node (node (lf 99516339658901) (lf 138546787434500) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 6375989263) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 1143993478645301264) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 68725718556749) (lf 3178765)) (node (node (lf 24741763391493) (lf 810742494416699426) (lf 24741763391493) (lf 24741763391493)) (lf 106115557138605) (lf 8121016393) (lf 3359031)))) (node (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 100067236446375) (lf 1008901980485435426) (lf 100067236446375) (lf 100067236446375)) (lf 69823350956063) (lf 16175177901)) (node (node (lf 10671497359) (lf 3375481) (lf 10671497359) (lf 10671497359)) (node (lf 26941189365777) (lf 123151745450018) (lf 26941189365777) (lf 26941189365777)) (lf 13691846853) (lf 13872528070710259515448)) (node (node (lf 10330320810210796666888) (lf 1135020364117360718) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9002857884217955877012) (lf 132506252353741) (lf 70926889394241)) (node (node (lf 35736342749209) (lf 774704900767760412) (lf 35736342749209) (lf 35736342749209)) (lf 67624059232299) (lf 15101321375) (lf 3522841))) (node (node (node (lf 13745036271621) (lf 3539277) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 1135006070465789986) (lf 1400875) (lf 1400875)) (lf 106115691307167) (lf 69826438291503)) (node (node (lf 10035244958226898321416) (lf 3441023) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62126769446929) (lf 1135039055815114786) (lf 62126769446929) (lf 62126769446929)) (lf 972891882211819656) (lf 16913490106)) (node (node (lf 155035032076315) (lf 109955994894340) (lf 155035032076315) (lf 155035032076315)) (lf 9076626847213796245654) (lf 12544308438262509764628) (lf 141304224751841)) (node (node (lf 88521357631633) (lf 864777994168975390) (lf 88521357631633) (lf 88521357631633)) (lf 9224227824150619963546) (lf 123710025179345) (lf 3408169))) (node (node (node (lf 13490135177) (lf 3244383) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238057828838834188) (lf 900825483422728226) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 96718788228421268288241712) (lf 141303419117745)) (node (node (lf 7674638256168252833928) (lf 100062403674116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 14027432077) (lf 69827243663455)) (node (node (lf 88521223348365) (lf 810727101253828624) (lf 88521223348365) (lf 88521223348365)) (lf 66524816023605) (lf 14564270233) (lf 3391749)) (node (node (lf 123705863905425) (lf 864783491727163426) (lf 123705863905425) (lf 123705863905425)) (lf 68723839311901) (lf 1613989) (lf 3457327))) (node (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 1117002666804314146) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 106115288670369) (lf 16712114357)) (node (node (lf 1237015) (lf 927827291991031836) (lf 1237015) (lf 1237015)) (lf 12215287987) (lf 14966989007) (lf 2105473)) (node (node (lf 52228882882575) (lf 774702701744504856) (lf 52228882882575) (lf 52228882882575)) (lf 136901614297257) (lf 139103322218701) (lf 3375377)) (node (node (lf 10773132750418740527108) (lf 918828887084204066) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139101174472877) (lf 8121098281) (lf 3506487)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408201) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3825606697) (lf 1135002771930857506) (lf 3825606697) (lf 3825606697)) (lf 69823216705567) (lf 16980484301)) (node (node (lf 113811198713999) (lf 3473785) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688745) (lf 138546787287074) (lf 62125695688745) (lf 62125695688745)) (lf 13893181639) (lf 141303956054201)) (node (node (lf 119309428007063) (lf 131948912361556) (lf 119309428007063) (lf 119309428007063)) (lf 31339772698647) (lf 123709085524113) (lf 70926084087873)) (node (node (lf 53330676293663) (lf 900805692213182492) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124558541550665770) (lf 17114587343) (lf 3440925))) (node (node (node (lf 40133852209157) (lf 3490127) (lf 40133852209157) (lf 40133852209157)) (node (lf 11678351531) (lf 927841584031383586) (lf 11678351531) (lf 11678351531)) (lf 105015642808479) (lf 140203907735727)) (node (node (lf 97316511015053) (lf 83569729011716) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 1144052852273938466) (lf 97318524526737) (lf 97318524526737)) (lf 1695949) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 123151745040388) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 1777815) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 86867056017438) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 8302034753247350751392) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 1008911876090232866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228420168508112928) (lf 9445818464107209818288)) (node (node (lf 46731190542357) (lf 112157031759876) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 14832738445) (lf 115457138711704186097745982)) (node (node (lf 121506840682637) (lf 918813493921333264) (lf 121506840682637) (lf 121506840682637)) (lf 35737953443865) (lf 1117015867454455960) (lf 3457285)) (node (node (lf 8265006124671624741008) (lf 92364614205474) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570745373) (lf 843847) (lf 3227955))) (node (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 1008918473160097826) (lf 131403519221903) (lf 131403519221903)) (lf 7121298999747529801888) (lf 69827109511271)) (node (node (lf 152835740385303) (lf 7600923341861002149928) (lf 152835740385303) (lf 152835740385303)) (lf 33538930286629) (lf 16040845519) (lf 70927023841345)) (node (node (lf 7010483411371519295630) (lf 864774695634092056) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136902151184565) (lf 138553499295948) (lf 3490065)) (node (node (lf 12148121765) (lf 94564845453346) (lf 12148121765) (lf 12148121765)) (lf 139100905971869) (lf 1621361843396739112) (lf 3440955)))) (node (node (node (node (lf 1630345) (lf 3539273) (lf 1630345) (lf 1630345)) (node (lf 101716705222821) (lf 900818886352863266) (lf 101716705222821) (lf 101716705222821)) (lf 69823216607263) (lf 1957999)) (node (node (lf 113811198828687) (lf 3219847) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737416605737) (lf 1117015860944044066) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 1121531563521802424)) (node (node (lf 7969714099905612644488) (lf 85764188897284) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855638) (lf 8855446076609772716176) (lf 141304359002305)) (node (node (lf 35736342732817) (lf 85768752349212) (lf 35736342732817) (lf 35736342732817)) (lf 105016045559963) (lf 1144037465621381278) (lf 3359007))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350181) (lf 1080963973643681826) (lf 33538393350181) (lf 33538393350181)) (lf 9371810785588483047582) (lf 139654084812974)) (node (node (lf 114909770817677) (lf 86868263944196) (lf 114909770817677) (lf 114909770817677)) (lf 132503030849705) (lf 5167947789) (lf 139105067245789)) (node (node (lf 85837127663781805736280084) (lf 138546786877444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558569) (lf 2023623) (lf 141303419248833)) (node (node (lf 123708011454623) (lf 1116979577059819550) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 9445746396616225063072) (lf 3391789))) (node (node (node (lf 24740152582149) (lf 3490145) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488437388) (lf 1135012667535654946) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 141300197744825) (lf 68727597867093)) (node (node (lf 29139004465157) (lf 6845792260) (lf 29139004465157) (lf 29139004465157)) (lf 8855301943827497320592) (lf 6375989319) (lf 141304358887647)) (node (node (lf 8117414157133615939732) (lf 79171682582544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 53332555767837) (lf 3522821)) (node (node (lf 352291) (lf 1116985074618007586) (lf 352291) (lf 352291)) (lf 103916399665325) (lf 6912794663) (lf 3391797))) (node (node (node (lf 112161730035853) (lf 3441009) (lf 112161730035853) (lf 112161730035853)) (node (lf 7010555477762724118670) (lf 1135019264605519906) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9445602264933327044768) (lf 17114800375)) (node (node (lf 1253527) (lf 918829987132964910) (lf 1253527) (lf 1253527)) (lf 93091568025198314593337380) (lf 132505178595529) (lf 70927023743073)) (node (node (lf 8191210140627843072142) (lf 83568521134104) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115288604825) (lf 69825498701903) (lf 3227927)) (node (node (lf 56628003282983) (lf 1144008871808172066) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244527) (lf 62129722466349) (lf 3375425))))) (node (node (node (node (node (lf 17314365444) (lf 3522881) (lf 17314365444) (lf 17314365444)) (node (lf 11745435815) (lf 918829986595848226) (lf 11745435815) (lf 11745435815)) (lf 69823350956087) (lf 1639378441399271468)) (node (node (lf 43433863667727) (lf 3178869) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1117005965339246626) (lf 1450033) (lf 1450033)) (lf 46734143692805) (lf 2039929)) (node (node (lf 1499287) (lf 918836584202731578) (lf 1499287) (lf 1499287)) (lf 9002857885867424759972) (lf 123709085556937) (lf 70926889590849)) (node (node (lf 35736342749213) (lf 1134990677302853656) (lf 35736342749213) (lf 35736342749213)) (lf 9150449853405433594008) (lf 1576329145188204574) (lf 3424537))) (node (node (node (lf 1630375) (lf 3440973) (lf 1630375) (lf 1630375)) (node (lf 828755251310133384) (lf 98962892029986) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691372719) (lf 69826572574767)) (node (node (lf 26940249612303) (lf 3539325) (lf 26940249612303) (lf 26940249612303)) (node (lf 35737416572945) (lf 138546787434530) (lf 35737416572945) (lf 35737416572945)) (lf 7969930299079227113608) (lf 207816020156474)) (node (node (lf 1269787) (lf 98959536439300) (lf 1269787) (lf 1269787)) (lf 135802102669479) (lf 7852433477) (lf 141304358904001)) (node (node (lf 53330676293657) (lf 783713199668346910) (lf 53330676293657) (lf 53330676293657)) (lf 138001260109979) (lf 12987084341976450695200) (lf 3309863))) (node (node (node (lf 11342585993) (lf 3473749) (lf 11342585993) (lf 11342585993)) (node (lf 90671650296583557193433100) (lf 102260219002914) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 35738222010401) (lf 13577380161132323242032)) (node (node (lf 7674638247921714299016) (lf 94564845453316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 14027432133) (lf 9335178535360133824700)) (node (node (lf 86322065875085) (lf 756683904920076304) (lf 86322065875085) (lf 86322065875085)) (lf 66524279136281) (lf 16711950553) (lf 3195139)) (node (node (lf 123705863938193) (lf 810740295393411106) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311925) (lf 1941669) (lf 3359023))) (node (node (node (lf 24740957888517) (lf 3260771) (lf 24740957888517) (lf 24740957888517)) (node (lf 91277957880799342247591950) (lf 1008916274136809506) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141300197728441) (lf 1675407239156768820)) (node (node (lf 10470228117) (lf 139646433280004) (lf 10470228117) (lf 10470228117)) (lf 1378133375302656034) (lf 7449731087) (lf 9445881521099733975230)) (node (node (lf 34636696870935) (lf 702645107035439128) (lf 34636696870935) (lf 34636696870935)) (lf 106115288719513) (lf 51132995575837) (lf 3326221)) (node (node (lf 29139809902597) (lf 819749693805658146) (lf 29139809902597) (lf 29139809902597)) (lf 106115557138589) (lf 8121016361) (lf 3408183)))) (node (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 95664357097506) (lf 1384489) (lf 1384489)) (lf 34638576148511) (lf 139104396091597)) (node (node (lf 11745239183) (lf 3408249) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 6845792290) (lf 62125695688749) (lf 62125695688749)) (lf 1630279) (lf 136905775554745)) (node (node (lf 10330428900450345598996) (lf 1144027563506319438) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 9002857885867424645268) (lf 123709085556881) (lf 70926621089889)) (node (node (lf 53328528793625) (lf 783712100156719132) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 140202833862863) (lf 3162395))) (node (node (node (lf 22541129293829) (lf 3359055) (lf 22541129293829) (lf 22541129293829)) (node (lf 32438747504683) (lf 864791188308672546) (lf 32438747504683) (lf 32438747504683)) (lf 140200686117039) (lf 61029808201775)) (node (node (lf 10035244966473436872716) (lf 3506559) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 91882494649641645491191848) (lf 1144046255204073506) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 972891882211803272) (lf 17047707834)) (node (node (lf 102815008792731) (lf 112155286585348) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 1827033) (lf 141304224751809)) (node (node (lf 106113677910173) (lf 900806791724810270) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 141302345490593) (lf 3424553))) (node (node (node (lf 13490266249) (lf 3293535) (lf 13490266249) (lf 13490266249)) (node (lf 90673421238059478307602444) (lf 918839882200645666) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 96718788228421268288241696) (lf 1153054011731837136)) (node (node (lf 1220629) (lf 102261426962436) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 14832738501) (lf 115457138711704186634747998)) (node (node (lf 103914654638229) (lf 819734300642787344) (lf 103914654638229) (lf 103914654638229)) (lf 31339638497305) (lf 16711884953) (lf 3416479)) (node (node (lf 123708011454617) (lf 900812289282998306) (lf 123708011454617) (lf 123708011454617)) (lf 33538661785629) (lf 134156257886372) (lf 3506479))) (node (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 1135017065582231586) (lf 97318524510375) (lf 97318524510375)) (lf 141300197695665) (lf 16980549813)) (node (node (lf 30238650343447) (lf 927828391502659614) (lf 30238650343447) (lf 30238650343447)) (lf 12483723443) (lf 16040730831) (lf 70927023841401)) (node (node (lf 86441664369572614550798358) (lf 783709901133463576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297241) (lf 123709890863261) (lf 3408145)) (node (node (lf 99517413531813) (lf 927836086473162786) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 7583899689) (lf 3522871)))) (node (node (node (node (lf 1171593) (lf 3424585) (lf 1171593) (lf 1171593)) (node (lf 3825541129) (lf 1144009971319816226) (lf 3825541129) (lf 3825541129)) (lf 34638307647519) (lf 16980484269)) (node (node (lf 11745353871) (lf 3506553) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622097) (lf 139646433132578) (lf 35737416622097) (lf 35737416622097)) (lf 13893181639) (lf 1153058410315284696)) (node (node (lf 101715631349897) (lf 136347495743572) (lf 101715631349897) (lf 101715631349897)) (lf 65425170161687) (lf 132505178546321) (lf 141304359002361)) (node (node (lf 18143888220177) (lf 927827290380058652) (lf 18143888220177) (lf 18143888220177)) (lf 94905178124558541550665754) (lf 14966972575) (lf 3473693))) (node (node (node (lf 40134925950981) (lf 3539279) (lf 40134925950981) (lf 40134925950981)) (node (lf 12483657899) (lf 100061195714594) (lf 12483657899) (lf 12483657899)) (lf 140200551833759) (lf 132507191861423)) (node (node (lf 97317584773263) (lf 85768752300036) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849709) (lf 1687756) (lf 114852675792889672658288700)) (node (node (lf 51129237020685) (lf 6845382660) (lf 51129237020685) (lf 51129237020685)) (lf 31339772813353) (lf 1827015) (lf 141303956250849)) (node (node (lf 123705863954585) (lf 1008893184392314910) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 9445746397716005191840) (lf 3244331))) (node (node (node (lf 900812294652559497) (lf 3408225) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707655931444491223180) (lf 105559961894946) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 106115691421873) (lf 1153054011731607728)) (node (node (lf 29138736029701) (lf 1008919572671741956) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607889) (lf 15906480269) (lf 115457138711701987074490430)) (node (node (lf 121506572181645) (lf 927820693310291984) (lf 121506572181645) (lf 121506572181645)) (lf 66524816023593) (lf 1810525) (lf 3482023)) (node (node (lf 8265006124671490523280) (lf 1008898681950502946) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187765) (lf 843815) (lf 3277107))) (node (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105904807) (lf 112157031759906) (lf 105015105904807) (lf 105015105904807)) (lf 9445602264933595545776) (lf 69827109511223)) (node (node (lf 10671562903) (lf 927833889060798504) (lf 10671562903) (lf 10671562903)) (lf 33538930286613) (lf 16040714383) (lf 70927023808625)) (node (node (lf 8191075032088930599054) (lf 900803493189926936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 101716973658265) (lf 123160135041180) (lf 3522833)) (node (node (lf 98967590600869) (lf 1080958476085461026) (lf 98967590600869) (lf 98967590600869)) (lf 139100905906333) (lf 1941613) (lf 3473723)))) (node (node (node (node (lf 1237135) (lf 3162443) (lf 1237135) (lf 1237135)) (node (lf 97318121808009) (lf 918833285130780706) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405495) (lf 69826572574823)) (node (node (lf 927837191354318991) (lf 3244411) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26941055115281) (lf 1135030259721961506) (lf 26941055115281) (lf 26941055115281)) (lf 4899528713) (lf 1153058410315055288)) (node (node (lf 7969822190145161576596) (lf 86863700541444) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104703966975552176150) (lf 2768980) (lf 141304358969585)) (node (node (lf 53328528777233) (lf 1080949679992356892) (lf 53328528777233) (lf 53328528777233)) (lf 105015911276715) (lf 1843297) (lf 3440927))) (node (node (node (lf 40134926082057) (lf 3293523) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350157) (lf 1116992771199516706) (lf 33538393350157) (lf 33538393350157)) (lf 1581121) (lf 131957436039342)) (node (node (lf 97317584773257) (lf 1134993975837704196) (lf 97317584773257) (lf 97317584773257)) (lf 106114751783057) (lf 7315628109) (lf 9445872513900345131228)) (node (node (lf 85837127663781805736280076) (lf 139646432722948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35737953558553) (lf 1630359) (lf 9482770506747171700960)) (node (node (lf 88521223381137) (lf 1134993975837736990) (lf 88521223381137) (lf 88521223381137)) (lf 68723570860077) (lf 843811) (lf 3440941))) (node (node (node (lf 42332338626565) (lf 3514795) (lf 42332338626565) (lf 42332338626565)) (node (lf 34637770711055) (lf 1144019866924613666) (lf 34637770711055) (lf 34637770711055)) (lf 106115691323553) (lf 68727597867061)) (node (node (lf 46731190509573) (lf 123152148201476) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497287824) (lf 7449731143) (lf 141304358887615)) (node (node (lf 8117414157133615939724) (lf 1080943082922590224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107974313) (lf 68725987057741) (lf 3547567)) (node (node (lf 417827) (lf 1134999473395925026) (lf 417827) (lf 417827)) (lf 103916399599773) (lf 8121098343) (lf 3424565))) (node (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1144026463994478626) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9445602263833815416992) (lf 140204444672183)) (node (node (lf 12282175639) (lf 927837187595681838) (lf 12282175639) (lf 12282175639)) (lf 93091568025198314593337364) (lf 114912858284177) (lf 70927023743041)) (node (node (lf 8191210140077751713934) (lf 1008889885857431576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136902151184553) (lf 53332689936415) (lf 3293463)) (node (node (lf 56628540153895) (lf 810743593928343586) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 68726792233005) (lf 3408193))))) (node (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 12282306727) (lf 927837185984806946) (lf 12282306727) (lf 12282306727)) (lf 35738356146207) (lf 16980517101)) (node (node (lf 1216014782356914191) (lf 3309941) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 26941189365801) (lf 1135020364117164066) (lf 26941189365801) (lf 26941189365801)) (lf 46734412128261) (lf 70926621122617)) (node (node (lf 1253401) (lf 927847083200331840) (lf 1253401) (lf 1253401)) (lf 9002857885867424759956) (lf 132505178579145) (lf 70926889525345)) (node (node (lf 53328528793629) (lf 1143997876691812376) (lf 53328528793629) (lf 53328528793629)) (lf 33539064487979) (lf 15101321423) (lf 3473689))) (node (node (node (lf 891803995751956616) (lf 3457357) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 828759099802173576) (lf 1080962874132037666) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691372703) (lf 62129856700463)) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62126769446953) (lf 139646433280034) (lf 62126769446953) (lf 62126769446953)) (lf 936859236700815496) (lf 140204713140411)) (node (node (lf 32437673631771) (lf 100059182284804) (lf 32437673631771) (lf 32437673631771)) (lf 7010591510958326464662) (lf 5704818709) (lf 141304358772929)) (node (node (lf 53330676293649) (lf 810734797835223070) (lf 53330676293649) (lf 53330676293649)) (lf 7010609527555859234970) (lf 1585337444088922144) (lf 3326247))) (node (node (node (lf 13490069641) (lf 3490133) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307651620) (lf 102261426962466) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 70922862534705) (lf 141303419363505)) (node (node (lf 7674638256168252850316) (lf 95664357097476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 14832771277) (lf 9445872510601273245884)) (node (node (lf 121506572230805) (lf 774698303697993744) (lf 121506572230805) (lf 121506572230805)) (lf 35737953542185) (lf 15101272217) (lf 3260675)) (node (node (lf 123708011454621) (lf 819747494782369826) (lf 123708011454621) (lf 123708011454621)) (lf 35738221912093) (lf 2007237) (lf 3408175))) (node (node (node (lf 42333143932933) (lf 3309923) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122169870) (lf 109958008471586) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 106115557105825) (lf 16980582645)) (node (node (lf 12080840853) (lf 927820694921265168) (lf 12080840853) (lf 12080840853)) (lf 1378133375436873762) (lf 12322920488879339913230) (lf 9445881521099197104318)) (node (node (lf 52228882915343) (lf 711652306290196504) (lf 52228882915343) (lf 52228882915343)) (lf 136902151184567) (lf 68725718556701) (lf 3244303)) (node (node (lf 29140078338053) (lf 864785690750451746) (lf 29140078338053) (lf 29140078338053)) (lf 139101174472885) (lf 6912811049) (lf 3424567)))) (node (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 1080959575597105186) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705591) (lf 139104396091565)) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622121) (lf 131948912214050) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 141303956299961)) (node (node (lf 10330428900450345598984) (lf 9372081009808703979598) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1499191) (lf 132505178579089) (lf 70926621089857)) (node (node (lf 35736342749201) (lf 810733698323595292) (lf 35736342749201) (lf 35736342749201)) (lf 67623924949035) (lf 123710025097375) (lf 3244315))) (node (node (node (lf 40133315338245) (lf 3440975) (lf 40133315338245) (lf 40133315338245)) (node (lf 1342104577746755618) (lf 900819985864507426) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 140200686117023) (lf 69826438094895)) (node (node (lf 10035244966473436872712) (lf 3539327) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 97318524526761) (lf 1135043453861691426) (lf 97318524526761) (lf 97318524526761)) (lf 647245) (lf 2072701)) (node (node (lf 12483526811) (lf 113254932430852) (lf 12483526811) (lf 12483526811)) (lf 9076653868811560468630) (lf 1777863) (lf 141304224686305)) (node (node (lf 123705863954589) (lf 918821190502727710) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026805) (lf 141302345441441) (lf 3457321))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059277) (lf 927847081589604386) (lf 103915460059277) (lf 103915460059277)) (lf 96718788228421268288176160) (lf 1153054011731837104)) (node (node (lf 15944596496389) (lf 105559961894916) (lf 15944596496389) (lf 15944596496389)) (lf 106114751733905) (lf 15906480325) (lf 115457138711704186634747966)) (node (node (lf 121506840682645) (lf 864770297587580944) (lf 121506840682645) (lf 121506840682645)) (lf 66524279119913) (lf 136904298930329) (lf 3424517)) (node (node (lf 123708011454609) (lf 918826688060915746) (lf 123708011454609) (lf 123708011454609)) (lf 68723570810925) (lf 909415) (lf 3522863))) (node (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155303) (lf 1144024264971190306) (lf 105015240155303) (lf 105015240155303)) (lf 141300197695649) (lf 138555110105268)) (node (node (lf 152834129723415) (lf 86868264386590) (lf 152834129723415) (lf 152834129723415)) (lf 12483739827) (lf 14027448463) (lf 70927023841393)) (node (node (lf 86441664369572614550798350) (lf 810731499300339736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115288703145) (lf 139103322218653) (lf 3440913)) (node (node (lf 11611218085) (lf 94563637493794) (lf 11611218085) (lf 11611218085)) (lf 103915996946589) (lf 8120770601) (lf 3359035)))) (node (node (node (node (lf 1237129) (lf 3457353) (lf 1237129) (lf 1237129)) (node (lf 89462576903014139050622984) (lf 819754091852234786) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672815) (lf 15906480301)) (node (node (lf 13892837519) (lf 3539321) (lf 13892837519) (lf 13892837519)) (node (lf 62126769446959) (lf 123152148201506) (lf 62126769446959) (lf 62126769446959)) (lf 1646791) (lf 1153058410315284664)) (node (node (lf 119309428072601) (lf 79167119032324) (lf 119309428072601) (lf 119309428072601)) (lf 93694038668630720082395158) (lf 132506252353681) (lf 141304359002353)) (node (node (lf 35736342732825) (lf 85767544389660) (lf 35736342732825) (lf 35736342732825)) (lf 94905178115550791936065562) (lf 17114587295) (lf 3490077))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 22541666230281) (lf 22541666230281)) (node (lf 12483674283) (lf 1008906378532012066) (lf 12483674283) (lf 12483674283)) (lf 140200551768223) (lf 140203773255855)) (node (node (lf 114909770817679) (lf 1116978477548142596) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783081) (lf 1679437) (lf 114852675792889672121417788)) (node (node (lf 85835946946058649289785356) (lf 131948911804420) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 31339772813337) (lf 2023647) (lf 141303956250817)) (node (node (lf 106113677910161) (lf 86868263976990) (lf 106113677910161) (lf 106113677910161)) (lf 33539064504365) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1080969471201902626) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 106115691389105) (lf 1153054011597390000)) (node (node (lf 46730922074117) (lf 113256543404036) (lf 46730922074117) (lf 46730922074117)) (lf 7084346957107568115856) (lf 8707854109071898083468) (lf 141304358985951)) (node (node (lf 121508719730829) (lf 79170474622992) (lf 121508719730829) (lf 121508719730829)) (lf 66524816023577) (lf 53332555767885) (lf 3490053)) (node (node (lf 303139) (lf 92365822165026) (lf 303139) (lf 303139)) (lf 106115557187757) (lf 7449927719) (lf 3309875))) (node (node (node (lf 112160656195725) (lf 3375473) (lf 112160656195725) (lf 112160656195725)) (node (lf 131404458746027) (lf 1080976068271767586) (lf 131404458746027) (lf 131404458746027)) (lf 9445602264933595545760) (lf 66528440279095)) (node (node (lf 10671562903) (lf 918828887621337132) (lf 10671562903) (lf 10671562903)) (lf 64325524299813) (lf 8781650092566125265038) (lf 70927023808609)) (node (node (lf 8191210140627843104918) (lf 918817891967844376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 138553297830044) (lf 3162391)) (node (node (lf 1368103) (lf 1116987273641295906) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 68727060930637) (lf 3506491)))) (node (node (node (node (lf 1368207) (lf 3244363) (lf 1368207) (lf 1368207)) (node (lf 6789194545579406164104) (lf 927840484519739426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 62129856897103)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 1144037459110920226) (lf 35737416605713) (lf 35737416605713)) (lf 4899512329) (lf 1153058410180837560)) (node (node (lf 7969822186296669536392) (lf 92361661366276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93696104730989123407757334) (lf 6241820741) (lf 141304358969569)) (node (node (lf 53330676293661) (lf 1116978477548191772) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 1585337444088922204) (lf 3473695))) (node (node (node (lf 9740205152083120300036) (lf 3342675) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926672416781) (lf 1135007169977434146) (lf 59926672416781) (lf 59926672416781)) (lf 35738356260921) (lf 139654017433774)) (node (node (lf 114910844690577) (lf 1144001175226662916) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607919) (lf 6241755149) (lf 9445872513900345131196)) (node (node (lf 85837127663781805736230924) (lf 684626310479413264) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524816023607) (lf 2023575) (lf 9482770506747171569856)) (node (node (lf 106113677893785) (lf 1144001175226695710) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 23757373474) (lf 3457325))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 61027123585039) (lf 918844280247222306) (lf 61027123585039) (lf 61027123585039)) (lf 141300197744817) (lf 66528305913909)) (node (node (lf 46732801187861) (lf 131948912361476) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827363070096) (lf 5302181903) (lf 140204578824383)) (node (node (lf 8117414155484147122316) (lf 1116971880478425104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101717107974297) (lf 53332555702301) (lf 3383707)) (node (node (lf 1351717) (lf 1144006672784883746) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 7584145481) (lf 3473717))) (node (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 1008919572671741986) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1613893) (lf 16712130743)) (node (node (lf 12282224791) (lf 95664357408814) (lf 12282224791) (lf 12282224791)) (lf 93091568007182266614972436) (lf 132506252353743) (lf 70927023611969)) (node (node (lf 1318945) (lf 83569729093656) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 69825498701855) (lf 3326231)) (node (node (lf 56628540203047) (lf 819750793317302306) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 1639378441600868428) (lf 3440961))))) (node (node (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 95663149137954) (lf 12282355879) (lf 12282355879)) (lf 69823350956079) (lf 16175177933)) (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35737416622125) (lf 1144027563506122786) (lf 35737416622125) (lf 35737416622125)) (lf 13758963909) (lf 8121131065)) (node (node (lf 84626873552489231146975240) (lf 1144026463994544204) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9002839869819446395028) (lf 114912724066449) (lf 70926889525313)) (node (node (lf 18144022437905) (lf 756690501989842972) (lf 18144022437905) (lf 18144022437905)) (lf 67624059232307) (lf 17114603743) (lf 3490073))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 1116991671687872546) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200686117047) (lf 69826438291535)) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 62125695639569) (lf 1117024657037197346) (lf 62125695639569) (lf 62125695639569)) (lf 972888033719779464) (lf 17047716091)) (node (node (lf 155035032059931) (lf 105557411512324) (lf 155035032059931) (lf 155035032059931)) (lf 9076653869361651925158) (lf 7852433429) (lf 141304224751857)) (node (node (lf 88521357631641) (lf 819741997224181790) (lf 88521357631641) (lf 88521357631641)) (lf 9224227824150620029098) (lf 1585337444088905760) (lf 3375401))) (node (node (node (lf 11342651529) (lf 3539285) (lf 11342651529) (lf 11342651529)) (node (lf 90673421184014633310388236) (lf 1080966172666970146) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 96716463925156082222497824) (lf 141303419347121)) (node (node (lf 7674638256168252850312) (lf 98962892029956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 15906513101) (lf 2089087)) (node (node (lf 121506572230797) (lf 783705503086952464) (lf 121506572230797) (lf 121506572230797)) (lf 35737953542169) (lf 16711885001) (lf 3350935)) (node (node (lf 106113677861009) (lf 837761893560287266) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311917) (lf 2007205) (lf 3440943))) (node (node (node (lf 42334217674757) (lf 3342691) (lf 42334217674757) (lf 42334217674757)) (node (lf 91277957943850287122137102) (lf 1080973869248479266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 141300197728417) (lf 139104933028021)) (node (node (lf 12080873621) (lf 9371729701549977747484) (lf 12080873621) (lf 12080873621)) (lf 102816619602099) (lf 14027448519) (lf 9445881518900173848766)) (node (node (lf 34636696838159) (lf 756688302966587416) (lf 34636696838159) (lf 34636696838159)) (lf 101717107875993) (lf 68725718491165) (lf 3326223)) (node (node (lf 10773132750418941878306) (lf 900814488306286626) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557073053) (lf 8121098313) (lf 3473719)))) (node (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 3288670245) (lf 1116988373152940066) (lf 3288670245) (lf 3288670245)) (lf 34638576082975) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 3449251) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189333009) (lf 136347495596066) (lf 26941189333009) (lf 26941189333009)) (lf 179227241070663) (lf 141303956283577)) (node (node (lf 10330428900450345582600) (lf 123152148201556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638441930775) (lf 132506252353737) (lf 70926620958785)) (node (node (lf 53328528793617) (lf 864776894657347612) (lf 53328528793617) (lf 53328528793617)) (lf 94902964506261946789871642) (lf 140202833862815) (lf 3391773))) (node (node (node (lf 22541666164741) (lf 3457359) (lf 22541666164741) (lf 22541666164741)) (node (lf 102816082665643) (lf 918834384642424866) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 140203907735759)) (node (node (lf 10035244966473436856328) (lf 79171682435076) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 106114751783085) (lf 1144050653250650146) (lf 106114751783085) (lf 106114751783085)) (lf 22146564172) (lf 70926889558125)) (node (node (lf 12483543195) (lf 5637423108) (lf 12483543195) (lf 12483543195)) (lf 1515577) (lf 2023641) (lf 141304224686273)) (node (node (lf 88521357598865) (lf 927828389891686430) (lf 88521357598865) (lf 88521357598865)) (lf 35738222026797) (lf 9445746397716005191888) (lf 3506473))) (node (node (node (lf 110512261177481) (lf 3342687) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511141) (lf 105558753935394) (lf 103915728511141) (lf 103915728511141)) (lf 96718788228421268019740704) (lf 1085498367919390896)) (node (node (lf 29139004497941) (lf 109958008471556) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 13758931085) (lf 115457138711704186634616894)) (node (node (lf 103914654638221) (lf 900799095143415824) (lf 103914654638221) (lf 103914654638221)) (lf 66524279119897) (lf 136903761928345) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 927833887449874466) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 68723570810909) (lf 974951) (lf 3178801))) (node (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221927) (lf 112155823800354) (lf 131403519221927) (lf 131403519221927)) (lf 141300197630113) (lf 2023543)) (node (node (lf 152835740336151) (lf 7600878305864728363048) (lf 152835740336151) (lf 152835740336151)) (lf 1482805) (lf 16040714439) (lf 70927023841377)) (node (node (lf 86441664369572614550765582) (lf 819738698689298456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288703129) (lf 139103053652125) (lf 3457297)) (node (node (lf 12148088997) (lf 1008900880973791266) (lf 12148088997) (lf 12148088997)) (lf 139100905971885) (lf 1621361844068073512) (lf 3391803)))) (node (node (node (node (lf 1368201) (lf 3490121) (lf 1368201) (lf 1368201)) (node (lf 101716705222823) (lf 864790088797028386) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672799) (lf 1135039063399170220)) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688721) (lf 1080987063388209186) (lf 62125695688721) (lf 62125695688721)) (lf 1695943) (lf 9445854497302812229816)) (node (node (lf 6789122479188201341064) (lf 83565165608964) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407855654) (lf 8855446076609906933904) (lf 141304359002337)) (node (node (lf 53328528777241) (lf 1008892084880687132) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124557991190806554) (lf 140202699514015) (lf 3522845))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 100062403674146) (lf 1417261) (lf 1417261)) (lf 9371810785588751548590) (lf 139654084813006)) (node (node (lf 114910844559503) (lf 819741997224148996) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 6241755205) (lf 114852675792886373586534460)) (node (node (lf 85837127537679366701088780) (lf 136347495186436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 66524279136309) (lf 1826967) (lf 141303956119745)) (node (node (lf 123705863954577) (lf 1080950779503984670) (lf 123705863954577) (lf 123705863954577)) (lf 33539064504349) (lf 9445746397715736690848) (lf 3375405))) (node (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 1116998268757737506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 106115691389089) (lf 2007157)) (node (node (lf 46732801155093) (lf 1080977167783411716) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320616) (lf 1695823) (lf 141304358953199)) (node (node (lf 8117288054694580748428) (lf 1008885487810920464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279021593) (lf 68725987057749) (lf 3514795)) (node (node (lf 319523) (lf 1080956277062172706) (lf 319523) (lf 319523)) (lf 139101174472891) (lf 7986798663) (lf 3375413))) (node (node (node (lf 112161729937549) (lf 3408241) (lf 112161729937549) (lf 112161729937549)) (node (lf 131403384971407) (lf 1117004865827602466) (lf 131403384971407) (lf 131403384971407)) (lf 9445602264933595480224) (lf 69826975162423)) (node (node (lf 12282175639) (lf 927836088084054060) (lf 12282175639) (lf 12282175639)) (lf 93089501971846011145191444) (lf 123709085573321) (lf 70927023808577)) (node (node (lf 8191210140627843104910) (lf 927825091356803096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 136901614280857) (lf 1826911) (lf 3211543)) (node (node (lf 30239724216359) (lf 1135001672419213346) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 68727060930605) (lf 3350935)))) (node (node (node (node (lf 1630351) (lf 3293515) (lf 1630351) (lf 1630351)) (node (lf 828759099802173604) (lf 98961684070434) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115691405471) (lf 62129856897071)) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446957) (lf 131948912361506) (lf 62126769446957) (lf 62126769446957)) (lf 1477220814650114056) (lf 2056315)) (node (node (lf 7969822190145161576584) (lf 94560953057284) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104730988573316399126) (lf 7852499029) (lf 141304358969537)) (node (node (lf 35736342700049) (lf 1134992876326109212) (lf 35736342700049) (lf 35736342700049)) (lf 138001528610987) (lf 1585320401457348640) (lf 3178789))) (node (node (node (lf 9740205152083657170948) (lf 3391829) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477723173) (lf 1144014369366392866) (lf 59927477723173) (lf 59927477723173)) (lf 70922862583869) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 92365822164996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 7315496973) (lf 9445872513900345000124)) (node (node (lf 88521223397525) (lf 702640708988928016) (lf 88521223397525) (lf 88521223397525)) (lf 31339772715033) (lf 1108007568620961942) (lf 9482770506746634698944)) (node (node (lf 123705863938201) (lf 774711497837576226) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977645) (lf 2007277) (lf 3506477))) (node (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 927851479636181026) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 106115557171377) (lf 68727329169461)) (node (node (lf 46732801122309) (lf 136347495743492) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 7449862223) (lf 140204310388927)) (node (node (lf 8117414157133615890572) (lf 1134986279256342544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614297269) (lf 68725987057693) (lf 3178761)) (node (node (lf 29140078370853) (lf 783720896249823266) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 7584145449) (lf 3506485))) (node (node (node (lf 43432789811215) (lf 3506545) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 113256543404066) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 46734412161093) (lf 17114783927)) (node (node (lf 1302679) (lf 927841585642192950) (lf 1302679) (lf 1302679)) (lf 93091568025196665124454420) (lf 123709085573265) (lf 70926889590897)) (node (node (lf 18144022470681) (lf 1080947480969101336) (lf 18144022470681) (lf 18144022470681)) (lf 136901614182553) (lf 69825364353055) (lf 3375385)) (node (node (lf 10847144912192706764834) (lf 864786790262095906) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 35738356211759) (lf 1639378441600868396) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p39897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x320e2a5869a9643113c5908c0c987702542498c3a99030b440634c7f863a099c3f2c7e5111e1f1a63ec1a718bd31ee101809304fd31e656e80ae98ef216c42c85a498eb18cc2594c73819e04f2638c295089d31be101809704fd31b60798c6b8852024c0bc4c4d974a0c5a61bc1c1186d1f8662687e098d318a43694b7396e6169a633c3c708992f760448bdc98cb18f43274c6385320f1c2284c61803a030a62fc0e1022d317628284f909652d660ce83c116b216925b5c85905262daa5accb5910b9316e578824a8f570ffc0fb828d042a1eac2234c5996e6190a62bc5010a1a12ca62ac0891739314e02e82428fb30be43ec868898a322744294c4f832e157c2d04c4d914e203a625c3e904b1206628284b28eb71d6c40c4c49821e2b560578ad50f0513362668654904b215c3a9c4c10ea62092580c01116022042623c7a50efd31162d38af595ea04f2621c8530b4d31061ff8446987f13f428484b2987b186427a4c3b8b1a13d261cc7d9060130de03680c895cf2b9c2284c35859a031a619c30118632c543c04c2f83060f04228474b9576043a3a4c74b0e920042616c01b002a031a5e1c12d02e5205643e881496bf2d7c087475d8eba2f0a615c75b0f1130a607e8b0e984f03f45954c25836605e23c3c85b0f0d300e2848c02984716e427485b298430a5c03e80ac983f00445808780982f130460b8810983b01c460a43a7845e0e9a60dc20304f52d7e2278ae795ce1e0a3eccb5f0fb13066260876b182f227c4104c1581160ac40614c1383be0efc1804c1180da02fa607c7d9113e1ea23c7c13d0f1e112a3d6c87d0f592ce61b580f7023d229659c88a4981b02ac00280ac9817100419e844e98131ca42b685b8913b227c44e4c079632112a59fcb3f0639301628184f70965300e2b585b898031b4c5ffcac70ff12ff627d850709652fee27f850b09652fe6214827e97ef18243274bf5836a2f225f9c1b7018d2fc61948b0f08360baa5f6c06f16112fae327865516db1c8c31e459996da1662269c07117d5133628384d3099a2fb40614bef8a0e2c2406384cf17db007c2524beb858e2c225f4c08b05762d2c26480c697cf0ad45f2c20304492cf61bf8b3c97c7130c2534be18cf214fa5efc6690d392f7603780c097b708bc039825497b315ac26a4bd780e20b0c0614bd5877e090a5e9c62f09e92f4616882248e9f1d3c3c14bcf8e5e19525e6cafb0b492f2e37485a497930b4c28080c6843b080c10e4bc782062dc25e2c5c909492f0e45286d29783183c26a4bbf86fe04725dec6790d352eee211832a977318cc3294bb78e562ed6332869c97672c842274bb1877e2ea25d7c6e90ca51e663cc88a710a12eb6578845097570f145d4c451174f2bc41214ba591121e9645387e0864f106c17383268e8f1d1c3d247c38f86229c3db4ba38a3a169a5cac2b917292e86390863c973f08bc128483f8e9620fc2944b87890e2e1a5cec0c7099202fa5cdc3f5161d2e661028222972f0adc5cac203044122563ad88949727151408f4b918ada1b125c7c08d059a2e360e684ff018d2e2e1bf811e9713101412f47958b0e16ba3abc7570f292e1e2a084aa970b0b4432a48938f0e216c4494b83839a2e0616680c88ee31dc442d887e96b32d642254b7f8c5e18143254b7d911e1f92048c4ff039a02440634b538ee22d4c2264b7b8eae1dc2403c897100d2de61318b7796de1da25bac4a709ce12aa5b9c85710f721f443d4b718116081c01247c98ea61f225b7c8a70f852db6213832a915b1d6c4564b6b96a6113a5b4c1c716452d9e3878405089d2d960e3811696c715f42d24b61911a21525afc89f11152d761ea823496b708bc13e4b598eb6200a440c75b11012d5e1f0830a96ab1004388844e96a71d5c4004b51959e1e025a7c60b169b15bc3334ae1892a2b825a5c08b057602fa5a4c5a7168f20045a2c85b10b12d0e33286c4911b223c4464b1f8f922c7c2274b41817e13b40644b3f889e2c6658c87e095df0dbc090c1210a62045a3c7caef0f1d2cf60e4811e96771f0c59cc8a710e92cde0e08045017d2ae655c87ac8ccf0fc433386c4966b070c28585b8966706b42c785b296631414597c48709492cb61678224965710941954b2986f2047a593c7250b0e16ca592c1ef0615055e0af815707be04ba591c54b06fa047a590c76f163f21f43ff4b1d914e1e62248c4911637151c2504b19914e1fe258bc7fb162b227c3ec4b138cd21a62588c6990b8e088a587c20506552c362728769114e20aa585c5a515ba02b2584c0c900260312583c7ab08a11ee644f87b8960b02bc581c0110ed62c0644f874895ff0f9439786bc902f216c40b4afd95921b4a57dc75b10b907ae16281eb04b12be638a864a95ef21f43b74af58f1e227c4294af38572193a578c7b915df227c3fd4aed87ca1cbc3624aeb819a043a574c44f0f571eac573c88f0ff92b9602584a495c7010c2524ae18a92128a56fc0ad0b4e2b763b7887d10ad2b6e3ab88590b4d2b660ce835308a12b5e4098ad5911e1db2569c76d15a3223c3d54acf913e1e3a566c3a10d551fb645387ec95971b44564c851158f229c45247bd8ea61ef2562c87d0f252b0e3c1888f10a92b0642a8abf911e204a55ec3ef04b12aee40a8ab990fa1e1255bc27f083a08ca55ac4d709652ace1d7822b0489) (ReplayFast.packedGroup 6 0x35be28682d3161135b602a87489ad7201c6b4c8690bdd359e1bd87370d3535960cf8d6380b20a746244bc180e62f026b0c06f1ab5357e30586549abb152c1bb811a9ab714341688b0899271564621c83f18852bbe0de8aee97c72f8c6494d598ed602a26abc0e702311a5e1bb854b0d2d355602180f903920dcc08f4d5380ce07843a44d5181f22cf26a7caf7015d33c6025885a914f143c399864a91330ffc69f48978026005c13d45118a1e1282251c5410a22011424a84a2911f01b41f68258910f174424f487d809e12aa439ccf10b71219e28984a490cb069415180ae90c71d1440e48618ea220ca42fc74f021d216e2a384a6909b1a14087484b8e4e1a72423c3ed03d52116072815c908703d40b947f78a5e14e425347a18fee1e823b3c7f70ecd1d8e3fb87628efb1fdc3be482f909a20ba257c84d095d20f6426884a8ef721343bd480b909a202a41dc8731079000e4398002901321cc40447b590e61ed241cc88710751de644387788fa3221c3e8474391321d0a41ac897107120ae44b882a8eab225c3aa4741912e1d023c5c8970f151dd644b87748f63225c3d84805900a20d2411c8051045206e402881a8a53216c29444e590b61392260c85b09811d3642d874c905321f4414475190fa1d42418c88f10611d164478744903f229c40f45bd90ce16f2420c8650b7920f643185bc907721842de483990be16f2294c8450a5120d642385289067210c2944831908214a228dc83d0a3520be41d851a905b20e428d482b906a146a272c83109c920a641784e4904f20b427248239066139240fc82b09c9130641384c0903b208c260481b90521302257c81f095d1d6640e84ae8eab206c25740118eb200423a6c75500211d163a6801080071d1400147438e86000a3a0c741000532e61568cb8966b072c59a459986ca16626a6c2ad17c9333633c8ccc8f570ce43d54b6783222d9a5aac19116a92b663878ad898270d146094b3d809a2cf25f7c04517dd2ace1438ab296e301045b84d21839a3482658c0f91961335e1b78cd6986f0b1c61b4c6d836231b261dc4f718752fd60478bf481230aec0484ae180922b82193c359064d2e5e0218b96971f010c5c74d4b86ea2c4a100c1d7040107fe0eb81fe83d307540f441e783aa079a6a4c0f91a89307e60f810e9a8f10a40b84d458a92047a6a0c55518f331e42d3495394fa254a59dcb3b04c114ee298853b094d34ee449810e8dbf12cc69d82cf1a822de41bd873517ce089c64484790c7a171c36f86949a8329f46a08a5e98cb181c2868be918c9350e5bc8d418bc229fa69fc07d193924b653e892c9a7b0b040f682269a77235c53e8a5f1a73177453f4d378cca1a525bcca7d1505297e53e8a5e96872de40564b2b87d615bc5a1409b840a33ec595809a9a6b29fc2ed8a829a67066c0554a7d800216ec46a48d391a6000453e4d3187ce2a06039825891af12cc46b8001150127ae00e8b9c9183230400089ea9a5f0f8412c4d2d985612ca5b8c0f716e12cd62858545023e04641b780e700de2cd423580c89a5711ac22a86e69a5301f40554d2781b204f2615c5491855349639c86549a471cd43294d218e7214542da44cd8a1a1332452c6d3114a190a68cc01f003a346268fc0ad15ba167a64ac541192905de21681769a3b162407f8c6a9a370dec5f24d19978a088268bc2c31821345656b80a88ea31d440084d1380aa02aa3c1c783111e1db40564d118a16162404485b109a20302687c58919c934360f68b949a170b9c1844d0980de03e408c811f06e6039a07dc0fb06ce047a683c07302bd3416065815e9a071ccc6014d0183de039a615c5051925217642e8c2b021d33fe102810306d233fc112852d016633ea67fc67d16230da45884cfd86d2321a67dc205004933e615c8b950b86195267bc785021d1e562b4879499eb0fac2b7815e99e71454062489f8cca172a3f7c89f0fdd2cd62b58b3519e314ac2da4cef8ffe111a676c7ad10ad33ae07a81b119a915362a685ae96bb094c5ae825899cf339c0534ce988620caa673c4b9093d228e40288a299cb15ac0d685b099c716240d685b28b3319f429f8b2b0b31336e2db8ca30b65216642c8cdb0d95338639a865499bf19e466ec6650d252f0e0bc841f1785336e42d88aa99b30df439a869a997715140e587250b0e32ec5934cd7837a038408d4cd58b2a3342669c595036a33462168178999f1ffc2274ccd8b0e150c29f4ccb88061bdc33986cf889e2ffc3674cc9859e087a663c42502f133160f88258998716240bc4cc183e232fe3048cbd8cd2172a65dc4c50b6d32e61958279065a0d6c11782ea996f150c34d4cb58a8e1a6a409c76d111e204c24f4cb38d4a1af23edc88f0fb532c62a484950a7d325e0f68c96995f10a42384cad88060cc42254c19983202ba655c7330ca9312e3098c4a99531c6c318864c994f0dd40218226994b0ce42274ca3898a12ca650c4b3096a327e257881d106f221c41b851a993b30345bb8266993714b4012421d855a087264cc3ff089d325e1628226992b012c2818c93892a12a2648c559033a169a540c4b11501323e2588992946312c45184a1d89622872646c3af071d322e2868b84991319342638652968f2d1c2264ac5809a2f42410c89f104213023b7c76f07921594562813c990f19f434d4c858cfa)) (q (ReplayFast.packedGroup 6 0x201c43485ef04160a8c4328053001a00940fa821491df328453e89770062120c06a86e90c0e08044438811102a1e14087832f0d0a20fc2ac855713262a141f58d9308f619941678a8306ae273a342c32f0dd2195c3428d8d16f123ae1a78a1c841f1d443c9813c810f181c65088d3125a29f4043820f121a297c24182390402254c0168887157e21542d385530aae2a1412d86878bc22a0a23cc66b16490996149807d080a0994056425b8a96096a11ccca1090629f411c8953191e00b42ac8ac08473328424188e511d200b42ac80db00ae169c621885710a6195c57b8751159e02bc0ee813d0506172c1d58239099e0964460420f9942234c4968a7d12ee035410788eb03a62a0c23c8a5f092a121c598850515ca009c4778953149a043c6b2878911822bec5e085530b4d11e653e88eb1506181c4798686841f328453e89770c0e11e410089530052083c52f8495090e14145728ce1139e2cae2f18a828dbb155c32c8c42841f035430384831746221c3c48abf021e215419785a70b4a154c2ac855713262a140d5872f07d626bc23986c10afa322436e8a86810f3284469892d14fa083c4868a5f11fe021c1418a7f12a600b45d18773015e016446082c50e8f17944e7425b8cca1c9c35d86c50d260f7c33c86aa810f083c4868a5f14fa021c6a1420194fa29fa043cca1121a297c241860714fa152c0438953005a221c55f88550b4e154c2ac85571326080454240879942152c4868a5f01f2181c31f8a7d11ca241404385a70aa615642ab88e91212080633287270caa199c34e86c509860dfc1f981f30b95021e0168ca10a961a0c2418857168a2bdc3d688151002127c247880d100e1d1c3b388690bde0a8c43280ad001a015c4748087065e0d1408d80e11439021e227821504b6021c200820091ff24b4650890d14be120c46980f914fa23fc5bc854b06fa1cd408d869d176e032c32b8c430aae2a12486c49500922cc247fc4990dbe23de2f689ce841f181c6508a7d12ee0354107828308f223ac54188f314be12542438b310a0a2b9401389cf11de043c3c2878915ee2bec2d3855309aa01542f180af11c923ce2f0803119420354472890506aa35942f688c1058a23ca23cc2831942035453e82c9059e230423c8a83139e00bc1ab81e1021e1e143c48afb0b4e178c28e88e500b21d4223cc6070e6a363c6508483006223dc42b85a70ab2155c47f8ba312a61dcc23c48f795ee205444388f191ca11e602c80ae841f328453e897701aa181c23c88eb15061a1c52f8495090e2cc42828ae5004e23bc08787850f122bdc57d88950b4e154c28e851f09aa1a2402a85cf0ea22394479820f015d23be1aa835711e11a1e65086870ab2155c2f0803119420354472890511d224241aa85ed1aca23cc460807303da0fcc12c48eb94fa363c3418ca101aa181c31f8483006223ac2d385530ab2155c4778ba313262a1452687890e4e043c3338347143923be65080d50c0e239448288e91212199439386c50cce0fcc50e88f7068e3592475c85710aa20543a78887093e043c482848f06a235aa23ccca114fa25dc06a860708f2133c2648ce1150623bc52f849516622b942508027002a005c32a864f0a5e1cbc391863d11d6043c3c48afb112a169c28f85570d122424338890c91df181c6708a830d0e155c2f08bcf121111e66508a7d12ee0354303847914be12542438b310a0a009c00a80170096135432784a10caa154c2a3852f0e46169c541863d10aa1d3c08788eb865e0d5c1a18bbb11dd11e66508a7d12ee03543038483006211e454186870ab2155c2f088e9121233d43978d9501c91a1e24180d50b4e1a1c62144798c0e1cd4644847911d615642ab899316562a1247fc8e916562422475c5a71886215c42a8657102a1d3c4438109021e23ac075832f1b5e23fa23cc0ff19aa18f42148c6b08f215dc1978dcd90ba16926e5c0f519a9372633c863c9b7714f46dd853a9b7b15246de82269b8f14bc69b4d9f809a0b442a5837f1b3e089c29e85c71b7d371606b810e9b8707bc33586050b95370603085f9183136fe1bf8698909719944254dbd8b9207bc073853b023936ee2e286989b73151c3494db7865e2eda6dac5a710aa1d3c44685cf1b5936ce33e8d4a9b6307b46254daf8cfa1a526d6c10f0a4e1a226d5c47f110d36a6243850715c1369e02081c717d136960218da383de2e62560c5a71582221a6d0c1ed172d2e8e3ad8afb1746221a6c9c3eb1b252b16168804101f236740618115003a2b126cfc2d106fe089c680811c9b3b010c1688c8b0c9e030c00f808b0c7a1b6436b853e98cb0b4c30380431916193c391863d18ca11b45f34d9b892a01145984d998cf21a4a6cbc2d319c136561f2866b1b2715bc3624d9183621b7a6c7ca5f163712542438505163532f60f78cbc9b1b1a546c5c52f0d392b5e56b88869b1315042884d8785a607040624d8581a236045bb4d838dfe1ac2402c8050f2e04f262fc1bb18bd360641f87809aff15bc5e04d0f8a8a343a6abc0f90392010408f80f9039201041bb8d569afb150c6b34d71838235c26bdc02f021d1a1e01888550e9e1a1c0874d11836e34426bcc089035203026bbc0f900822da26bac3ff04bd2fe60498bf88dbf011c36f4b7781a2043a132cb7704c935ce1478c0c95972b2c2d24d7180de) (q (ReplayFast.packedGroup 6 0xd5c087420194fa25dc4a988ff04021a1c46b89090d0e242c46b4a3183da1d1a485c087192a242a343c17d010e29f456a8687139e17946f98a5e8d0f021c303892d1942035453e8c9514be120c518868695ab021c2848607194224b40be8a7d149a07146f38c8f139e015c6f88dc915060d5c56a8b769b931ce42a18cab057a11a43258dc90d3537c653e80870a12293439c8d898c0e0a0c32a4a31994214242a18cab0e660ae43258cfd0c7a28c42c38679067616bc349810f0aa6195c6c04b2b8a12379a47fc95314fa25dc6c4819f040223fc4e78351165637c26c2c54309412cae53e8b2b010e14244968a7d1942150c3998d0310e6336c6478553099614cc29a85110d26297c32b8d8491ff021c53e8c9514be23fc6f0c6070a1237843434df3892a150424385109bdf19f429f4d8994fa25dc6f789cf040229346c48df18bbe235a643c5430e6e0d946434d89994224b40438a7d0c0e142439c8dd510e6323c2a984cb0ad2064c5428df115060d5c32c8d851b12297a6c2c4831b0937c639c854319c2336c15e8ddf0c95362624a8d889bdf29f40438c9514be08045268def0d0d379e1678de69bdf150c39b837b1bdb336c6f5c5350d3537a62b2813c9bcf181c69245d78bae0c726f2c607058a19526f1c58902e52fb60e18bec9bc3150c3998cab19b6192c15c8ddf8b0e18f26eec3f508ed376e16786549bb30dc45ef4b3581f2010459a4ae1890e140c5704b29808e2ca2251c4870945375e39c8509039a21cc2688d6e9bab1ce4284856b038a21ca6e9c067053e17e46e8c82110ee373e2e686429b970de469e4d9d90361f026cac66b0d8536460f8888e96db2db43274d8f83de329a6b5c83111421ada69ac1e11aa61ea410a4087810e12ca66fc54706e22eda622c37f192d20962d385fb10492f76101837f04492e8e08f8b8b823a06f40734b7986f20b3c3a34b2587de095a565c54b19c21cd466c82bd1b92192a562c711055231e2502c48714092a1e2a58b8a943b12542438049140b152425349af8ab2015c63c490b8bba297a482c4870a0e1292043c08711ae29f469a890514be121c24a8201010e235c53e8cf11213177c4e749058402021c47fc5dd11ad23ce2a58495090e012425348ef874208d2469c495090e141c5724747844e005c10f408791a629f4043817d040223bc4bb890d14be1d1c4a9850d008223cc526819d0322264c5ee89ae91e714346b882d30dbe323c0448185135d1d1e486818f034a26bc5268d910e8d23c62ab8659107d23be53e81a10346065c4a98a4d1ae2264a402c6590792201235ac3c70d69211632a864f0e2a18f2342c1bb17d907460dd8d60810f234c4968a7d010e004c00f8b3114be07444228201149a1de44bb868514fa1de44bb860711de23c46ad874691e31434650848303762b1464789cf0ab223ae0198ac08ef332842418a7d01aa00c43bc888691cb1f2442b48458a1a181c53e82d318ca33844e785ed150507464968ca1010e007c0098b3114be120c00e807b14fa08044a9802d110e2afc3b680ad014e0a0c02c88c103a2293415189cf04ef07b411041d19942080453e892d12a6021c03d801f00262cc452f802d0906221c55f876d014e015c4c980591182015405682830c0e0f9c12a825903da07c44e7828f140a024c13b822f1912193c09786e9098a074442242398afa102456541d1810e007c0098b3114be181c469892d11fe06f411c408791a624b453e808703a223944bb8a4d11d61a16374868491d729f41008d9b14be23ac34348ef94fa328403788ef01b6323a475cca103a229f41008a4d11ca25dc02080f91b36297c241850d0c0e152c47588ef018603046ce82cb0376273c4608c8f006607840318ba3002123be6508a7d00aa01bc0388c8f118215641e28c4491d7152c06580df023a0ddc50e48e59942366c52f848303a229f406a80310402221c5268779902a1e14087832f068e0cec1a88a1d146236944e741d18a1a181c53e8d7105a6319467089cf15061b7c4bb81d113251b7e02081c7018d074665080db0ab2181c0178357021e1e2457d85a7026f1ba432a408791a629f404386e903a204dc52686858e1e1c2437e8b79150a2a1c0b2c54b19bd04de4968ca103a2243452f848311a6021c3748a7d0402254c016888710222afc567876d10aa059454187010dea2a145438685036206f44d78c8f0ab2036c02b81368d0b1b7c4e78dcb135e1a1450282bd0ef105962a5837d19b22edc33c8a850dde2a1a09bc137014e05942cf47798c6210ac23b827d07ae0fa4119468580fa0a3c05641d1810e328446984b5125a29f44bb80d511e2297c241803111de1a140e888e502c2221c3ac8a4d102a1de43c2810f02120cec0784685994229f44bb88f114be00c424180d50dd2181c1008887102a1e140878685106615642ab8993150a364c332866b11d62a0a478cca101aa1ba43038a7d092a121c598850515ca12840138655139e151c1418a830e1e0d5c087878515ee23c446082c9149923c62f188f091df328453e897701aa1ba4241803111de23944438a4d102a1c3c38486fd0f0a2de45428a87021e199433c832f0d2923966508a7d12ee00c4241849901aa1ba431f88e5120a1c3c38486fd16f2242448586650cf21a4c34a852d0a620cbc087878515ee1eb440a849f091e) (ReplayFast.packedGroup 6 0x17ac46688dd16120a0c1658b8911861ea43dc824507560f1c1df88e1118e1cb4300866b0c0a1b1271acbfb0962181c56a4e33808a010c02a85bb0002004c6ab88cf11ee38c62f588dc91ff150c5fd88fe8b7315a42dc4e2f8ffa1f6c17b4e2d8b0a13d270ec7bb0f6e2b445b78e1c9c5707640ea83c5048938a60ec81d7080a0984713c6190c4613d42c588b690e308bc12a47638e1a0d54227475589622342300c5690ada234403488b2847b08f425f88d100aa134e5fd85bb000223340e68d6f09a6230c47187310ad221ca11ec4bf17f6015404e85bb000208f403587610ec621c43008755054a0a5445f88c511f7010c71047558eaa2344251cbfb0b76000446184a3119e389c3e38ad1171217ac45f82c317ae07b447d4e2797f6239c71381c900820302713c5bb000222c470c8e1d0f5e1e1c4738bfb094623644678e27118a387c45e85eb1c46010c45f4e2797f630541588027018a05f40e18b771165383e0ec81d71c1d0d761e48450847b12fc4688055047a0d743d687c91c3938961a882149c4702240db80c09c43022c15b80c29c3f07640eb8e1a9c3b2e242588001125a2fec2dd81d903ae239c06080c3039206dc70c88b1117a2e1c45f82b7118a386e202808304bd2e1e2dd81d703aa000410a803b170e233a5c4c1d703aa009c0218e17042a355a473c5bb03b2075c000807b011602244628b89117923462dd800111a10d763ff823d048201541ae8bfb0b76000470b88e71c3603040458089117a101446248e79c2e0cbc4738e1b8392386619785bb000222c41a383510676231c45f8da51191239e5fd88e70182022445e4e178b76000402180411aae0d444584d578b76000445f48e797f6239c374844d031216ec00088b10a8a010407c811e91cf16ec00088730ad615a445a88b3030611343788703116e161c2db854311bd22ce2dd8001116522d62dd800111c10d7625887ff047a09045fd800106ba112422386e902fa21cc2b58e150a8a336c2c485871aae22f445b81830dee22d21aec7ff047a09041ae817d08a21ba40db83f5117a1014204840107f622dc2c385bb000222ec46288cb0dc61b9c31886a511c522ee2dd80010cfe23221aec23d048201541ae88e7117622da473c7210e2e238e2dd800111c217dc46e48bb87ea2fec20488bd0112030400a8cc286bb12c43ff8bfb10e615ac2b4835d08a20fd45fd88bb011203fc66148bb8b76000445d88b70b0e16dc2a188df0e06238245ec5bb000222e245dc6f1081222ea45bc5bb0002238a1aecbfb000238542a28cdb0b12161c29b80410182046408f808b01ce0d7445b8183080a102447348b7916e100c45e4e158b7600044588195116516e62a187290b7135d60ec81d71ae9384e0ec81d50bf2091a708c27f05020abc1194e0f8c4a098a706c1d503b6035c17e4e0b97c612cc704c53f1c0f13a42544e0587ba08d2701c04517c612a427d84b29c03100c6ffc673062d37f60d0810a8133026421481789687020431281d703b22d0a6fdc08103ae07641314df98e16169a6fbc3eb07d201e26fac73706fa11ea6f8c50d05a6181c6704deb8a1a31926f4c361040a309a6f3c5031a7105de2c7817696af07c45ab4de1859e32226efc7ed0fad375e1e682488f6b1ed43e94dc9808630d26b0c14909a935761f886c49a871b1435d83d70d5534e625580190941341e1f38d069a130fcc3624cf3858a34346f28ba10c9d2036406877d01e1323e30a82c103da34c2573c0d3069e043a570c1ef0e8d2b5e0fe8c9c950708141ad82228a2b145416885b5018e1c8400e808b044218f42e1864e94ff08346bd4a5f86f6089a526c0d5033e273e3a5888692ef1ce416486091183143c32a47958a861de6399869c8403150c3ca408794fa29fc53e8201010e23040e484b312ee128c52f892d039a29340be87789327010c0f680c311f7007411048f785a633ca46bcae7021d230610084b3010e128c52f8a7d1182235a474cb6f078e1fe422648c18966021c10084a314be24b453e88c1004e00c40198977139e15146848d5a918329f404382010966142c3038ad51506128c52f88c112ee15140208ad71a1223da460c4b3010e08042518a5f14fa142c3038ad51506375c52688c1032a264c6b088f69183328453e892d010e0804259850b0c0e2b545418dd7149a0d5406a84a314be120c47d810f0f0a1d3c3fe8ad700aa134403780710ea221cc46086e903c211444e783c51bc223a256bca7d010e0804259850b0c0e2b5454184a314be356c47b4ad58a861ccc6558a850c960afc31e48fb994212cc04382010946297c49680d514fa375c52686070906142c1418cab16122a0c02a807106aa23040878299050e1e144e78751008637840ee8b9511f52a162c387210b6d1446299851092a715141be88ff8e6e37ac2db4201840223fc4a94909879237a247fca7d096623fc4e7808715c2242452f490b81c23572484c5e514fd23fe259808715c2297c53e88ff11af34e446b48ff994229f4496808711fe072c52681bf02fa011c2598ae114be120c07c85450c0e14244848a83191e036c02b8565150a15a439685af0c9633e46ef480595ae02ba2b2c565100924261bf8733023a1a7433480e691ff011c259808715c2297c07c8a7d150e350a100c201125a29f44a9802912ed080610084b28d0f)))) (q (q (ReplayFast.packedGroup 6 0x230c6ab88c500d222cc0dd81a91162386445c843f119e124c254854711be205e3878b4916cd10fe46884b903ae075401d82150f5e1ea43d38817168a1ee45b7849f091610fa099c5bb0002315c02a806b0266030c04588c50166233404488b9080a12c4496823d11b615ec064817d00f6181c0ec81d70caa193c37486190b4a23941344133847a00042dd88db096224b402a8d9b1c6601ac62b80b3119a07640eb81d505060b2c16882bf1186355c4628bcb0c32191431e8e5f116238640d1803b042a1ebc3d38787168a2dbc08788e71c3e098c06088bd09c206a4099859e9cbf12c4000892d0b76361c387870911be05944704e5d8a9636625e5c5bb00020afc46282d11aae0b2c4618283096224b46cd8e330c0e315c5e588b11b0e1ba43254d879b0e1f243ff87cb168a16ec0008d910182022445c81911cb315ec2d24d918b7600040be81af037622e44598405078a11326c3c8e71c3e030461ec1af11792f2e0d183510c0e00042dd81d703aa00ec10a87ad0bda1ffc32588df0dd21c9c63188b480d7315c00085bb0166233411e88db03ae07540138043008a004c00a80190082385c6ab8e331162068c035828301760b2c15f8215118623143d787a90f4e1e1c5a287b916de043c21f84b1125a181c61e861909be2f2c3254c3d9c3e22f42dd81d903ae0004130826307ea0fe427081711196167c0958133826622ca21fc1d903ae075425988d1097e12f412285a70b3e10fc2bb8c3d04c101ae11e80010b76236c0d18c5703ae075403584b311a212f441582150f5e2d142d386e90dfa194c47fc62f116d20ae2dd8001051a0a6446288c30ec318cc5fb406b847a00042dd88db0346315c04e84b1096a24b430385ed0caa237c374871b0e4e22dc45a85790b4a215457d874f1006043c63188c300d61d8441580d701a2231c6c888b2816700042dd8055016623fc46e8c5705a6361c06188b3008601146ab8e331cb2234472dcdf11c7939662dd800100d2230c3048ce11c7923fe72a88fe9caf38ac6ab4e558086394e6ab8e4d808a38aa720c635116d38fe0418e0e91ff02cc11e80010b76236c02a8e411c7e030c06082c7057605f40da81c11186231445c88b300d22344258892d0af6020c47f4e4589ca1f2a71fc0010b7602cc02a8e451162071c05f82cd1c7d391671f8e45016608f400085bb11b6015416680bf02fa06d40e088b91166388c4628e4d119239461b08e4f840a0892726c5bb03ae076c00080eb0826392e18a87e90f0e39260858e4781a22362722c5bb00020cbc71b88bf059a089410288c91c870d0c19a88df118e07bc52f4e41816608f400085bb11b6015414180c3017e05f40da81c7038222e445888b3170e23147118e3f9aae38de71a84fb1c5538d625985071c5717ac7194e2382fa16ec0008203044a0cbc1b6845706f60d84463827f11be232406784eb0e1603ac70eca7d1adf042c2bd8c15979a1e225c3c2830b76075c0ed800105160a4446188bf03da36c452f88b511be1c042af85a710aa2df41108227040a0cbc46480eb08260c52059c23d000216ec46d8055011a004c045801d0966231400d80b3182a2e1c46e828b0522230c45f81ed0c2a08942308258970f015411e80010b76236c00d80b5011a12cc00f8013170d31965bb882a982b015411e80010b76236c00d81c1116602d40be80891172023453e857b01162314259801f002601ec47f88dd170f2cc46f88c651c7d2e0e2f68d5691ff16ec0008e0f0f962d142cf86018ab2236200dc5bb00020234259801b002635bc46e88ff0c0222c45c18da9119d2e0e2dd800116462cd62f388de91ff00042dd808d096635bc46e808b118a0a0c14582911612230c45f84c703da2d72300c5bb0002022445c818b011a29f42598d6f11ba022c462857b003e004c03d8e0f0f962d143008b09098e16942cf86e90e0a1c2c47088df11b219942ac8d931165180600085bb11ba02dc1668d570b7600042f58b2f119d08f602a85bb00022fec11e8601182a01ec046808b096629f44628e1d119a07345c18d6f0192355c46e82831c1e1f1c5688b3511622e1c197835711fe237a59acb35096538762dd8001011623145fd8e1d05060a3414388bf1326230a70ec5bb00022fec71188b901162314202808d0966239c70e87c70f922b443ff8e35161205f40e481c3116238644598b87089e38ac45f86e9118637943b188dc9c6b239c3e688810b76000404588c5011a29f4259801f17f602cc71b88dd1c6a0b445988e3f91be355c71cc5ed1c6538de31285b90c8538a62a084871a7116e62dd80010e1a1c1c46f85b911c130562dd800100aa2fec3008e231172075c0ea80c301820a0c0be81cd0392070c46688b11166386471b88c3182a0b0c16588c51aae237420287630ffe1eb43e48215170e00ec25988cf092638a23b1c5bb0002111c3b1844f07560f241d883c111be1ba437d88e11196231c3348e39116d38de02a860117f603040e188b3000216ec0e688cd01860a0c11e8e369c0b38141294c098a86302271cc6a50c261af2717ce2f088d18060218d57008a38cc30081cd0bd602ec0e18bfb0b76000446688dd116638e44618609195638f62f688de9c772ddc46c4e39847a015414c8e3780d238ac70e88d09c6716ec00088ce8c0338cc11e8bfb00aa16ec0ec81d50002) (ReplayFast.packedGroup 6 0x35bc10288c901d6104c74b8e4306293a5e00085bb17f6236c46287e70fd21f245a284e30b4e021c74ac55d0ea935be2dd8001044a0094197836106da139c46488c714fa03ac0678d6e9d2716ec00088b911620084112832f06c20db446488c70826311c46c4e91963e22da472c8e50b4d2fce0448bf2972707245c94e8f8c3238b2623c1d703b603ac06b8315188e042a746c06f1af13a2e07a8a869d1301ec7074e878b0a16da271c1d903ae097c27182609d0b07640ea85fb048d3a0e08a853e98c71c241a881a318c53a062be818b0b4139fe2a08b749cfb150c38e869a9cf7068c2d34e79808a12aa73bc62503b207542fb82470f8222043214e758cd6172a56dce130aba2b6c3df4e738e16305660a810a967707640eb8b3b0c8539c6270859e986330c4087479987fe399a0b5c57d16c61e640b54e6f8dd211ca5b1c6f916c539b63e482689c371bf42038e66960f385c14c83c5160e2e22676c08b057e030a597c28d04d92c7e2c884f48c0321545be831484db101458f8e1e847b0d9c58740b3897a169a035c5bb000202cc466806b11ba09b411e8295054a0a7c46288bf1186080c0218276847b08f400085bb11b6386c45880b3119a068c70c826d00d6237438880550c022cbc46a84b1011a234406184bd171233b42d34b2f83461c442dd80011cda22fc0218e65165e0892736c4ad11a216ec00085eb0bd2233c46f8e69808a30a624384ab8a8e12aa597c4ad11a2135c2dd80010086388406188c5003e2cbc7354601847a00042dd88db1c3622c405988cd03463864136806b11ba1c4402a8bfd1c6617ac45f8043185229f473282251cd6231404580bf0c02113c4008b450b4a169c2bd88bd035223645e5c5591165180600085bb047a236c0d185eb117e010c02a80bf044a1c441fa827f04f2186473488c907ee100446588bd045e06a446188b3179618042d34e69800216ec2f58e69117d39ae53e8e330b7600043128e6707fe2324734c3691669399e0ec81d71cc539962dd81d903ae00041018205118a232431283ff1cc72c7c1304c298e2216ec00084b109d6234425f84bd0b4e215c57d887b1006190c22785e707ea237c63788c5080a188c1ff88bd116e232433d83691851386e136823d000216ec46d806b11ba02cc466805500822acc258808d1682234406181bb17fa22cc7198069118617ac2f388bf11be361e0f68cc586fe1d1a559c0410e2216ec00084b314fa153c06180bf098e05f40dd81af116622e42bd85a510ae2bec3e48803156623145a38c5f054a0a7c45f88c3040607b41128253065e08bc22583fb1195317e2dd800108a2113419783f5080223245b880f7040e14e41954b478b7600041d583c50782230c66288c6956707640eb82951c35153e38885bb03b2075c000807b0116022446288b9052a101412f81910af631dc3e543a983da0962136c23d000216ec46d806b0166233402a83a911620104136843f096602342a7849710eb16ec00080f90a96237c1a9833d117e33ec464454f80aa08f400085bb11b602cc466806b11ba0ea4458826d087e234419780410a9e03e408f80bd037612a44598e3300d2398a2a7c055047a00042dd88db0166233403583a9116209b421f8441892e12ca21fc32f00820a0c00085bb11ba1c442588a7d087e231415b82b11aae230c1a983450672237c46388c916e203dc1038c5f116606741e28441035e22e42bd88d90a72156419585a307ea2d1a220c52d167110fe2588a7d00820a0c00085bb11ba1c44312843f0c86141c2f988bf0586230c6c388e3016e02f45fe84c31c66179c46f86650b9607bc4638331119203ec07b852d19f510fe31282830e2207640eb887f10ea2d145b78e0f04c2138422085a484db16ec00083a911620104141823d11b602cc466806b11ba1c4402a81d5087e05f40ce8191116622f404480f301822ff4719854f096213a427388d102e605e401284bf02560fd413688cb118a2acc731c8c3058636962f58d5695670ebc5598af10891153e00085bb116212cc28388bf0bce2a1c46f443f8b7600041d488b100820a0c11e88db0166233403588dd0e2210fc46a84b111a212fc25e854f1aae369442b85a69b4b16ec000887b0bd6190c467892d8c3204ca2a7c0010b7610fc46a84b111a212f425f83a911620a0c11e88db0166233403588dd0e2207640ea82c3056e230c46285a710ae2bec3de8803048a113c1df83ff118e23241b98da4887f16ec00083a91162010405988cd00d623742a7843f117d153e25688d10a0f16ec00085eb0bd2233c46f8507090e153c25543a9847a00042dd88db0166233403588dd020a068c70c83a9096224b421f8e619aae397e2f588cf008a141c24385e90956151c46f443f847a00042dd88db05061c4416182b7118623143128bcb0b4a138470787cd0f9222043ff843e9797215c57d887b100610fe321824108a10ea600085bb016623340828e19047a236c0d1828300d6237438881d50966234425f84bd0b4e215c57d87ad0f7a21ec4018b890c86113c228861907ea0eac0998e330bd622fc16182b7118608c4462806915660f1c31184051166232c47088b7117a04ac35283a88267023427d8493095214ac27a406b800216ec05988cd047a236c02a8c5700d604cc25988d1011a12f406180c105060b2c16882bf02fa)) (q (ReplayFast.packedGroup 6 0x12ac3fa88dc99672ff42dd80010266124c31784a911ba2ec62a387f58bd2237a0b4c7f3039e05f42dd8001118a07640eb84470ffe1eb43e48b8902c2138c1308169119d1fce0e780010b7602e446180b51aae05f4462806b03b2076c1978e1906a60ce41a281c9035e06ec46f88c9118e236c45c88b303e219a4202892d119604941c787f30fea1f243ab84e302763a5446a492d85ce0f6418141cf800216ec05c88c3016a355c1d581cf065e38641a98339068a06ec46f88c9118e22cc0f8866907620c0c17388ca839f00042dd80b9118632cc4968bb10ffe073c4674cb3875616ec00088c507fe10141fc88c9117a232c0d481af11660f041e488c711c207c433582e701c60c220e7cbfd000216ec05c88c302fa113c0e786e917aa237461ec2cb0ca92ec649687ff1761073e0be844f0b76000438888db0386072445981cf11612f562dd80010c12184c46e870711692ec600085bb0172230c05a8d5702fa23142f685eb11be237462b860905961954374871b089e2e9e20388b682c300042dd80b9118602d46ab81d703aa058410a492d800216ec05c88c3016a355c0eb81d50f5a1f245c48215125a38cc0b0c03b0bd622c446e81c918ae182416588db0caa1ba40b0492d91ce0eac00085bb0172230c05a892d117a06a40d788b307820ec446388cb174e0f2445a4ba783e2184c33585cb090e12cc071849301fe0c2401282e7041124b62dd8001118a07640eb84051c3e09840b4c92d11a905860eb81d5016a355c10a817d0b760004462803b11623a6461e40b982fa16ec00088c501720eac1e283bf078e0ebc45988c711c2232c0e181a9037619ac46d88b91c323a642dd80010dd21c4437e88dd116e181465940b9816a355c0be85bb0002231403581d903ae075412187bb0f7a2b443ff80b908a2111c10a86e9080a0fe420388bd119622dc0db81a9035e236c45887110e121c3c01d88dd11c2237c4678c570c0a19943528e790d76121c2b940b98f7a1ffc3db8b6f0b7600044628e19039206bc6c888db11721ba438486fd0e22387c47088b711ba2354302862f18ae192a05ac17d0b7600044628043016a02e44668161119205a446e8ba717aa2ec470c8e4303920b0c46d88c30e2236425eac205008616ec0008baf118607b41618220976305f405a80010b7602e4466816111922e9c0b488dd118a11442238711080a236c0db88bc975f16ec00083ab077e0f1c1d788c7175e23825d3c16900d616ec0ec81d500021ffc3de8ba70586230c12382430ec6238c1d583af118e2ebe33588cb03de0d6c1738302974f1ffc3de80010b760814021806b044a0d6c463876304ee230a3b1c1d903aa2f520b4c205008601ac2dd81d903aa00041688bd11c8608841ad85c303da231c32a88c30dd22ec20b0c0010b7602e446680b502fa23140eb81db07fe05840e181a90376236c45c88b11c3203ac18a87a50ff22d5446e82d1175d058600085bb0172233402188c500d607640ea88b302c223740b48e191c86072416188db11861c446c883c5174d05a600085bb02c2237445988c5017223341ff80b502fa07640eb81db0ec622c40e481af11b622e45aa87110ffe20043fe826d0f922d145be88d504be0c54258816911a215742d147638b76000446283ff03b2075c0e787ff0f92239c271826111aa186431184971d21073e2dd8001088e1d8c1e288c282c316ec00088c5017223341ff80b5008605f40eb81db05a2390c5d7831502c2236c5f981c9117203ac45841618b76000446280b9119a0ffc02182d11c8605f405a88d9116601ac0b088bd035e22c40688e1d0dd21c240e786549c3b16ec000844f1cce200430c87570c9e24240e7c60511c105862cd81d703b6010c00085bb017223341688e43118a0ffc0be80b5175e05840e78d9f11be1c3c7008e6704da22dc30c88d50b2202346b7c49709e92ebe0ec81d70fce1e943e487f904c2113c30c8bae817302d4021817d0b76000446281cd038e07040da82cd11b622c445988b91ca223240758413017231862dd81d703b60004197836d062a231c3f480cf081f1e1c08540b98b7600044628043059a3944464841301d602e445981d703b6089400e80c3081e237c1a18e4a881f03ac45985bb0002297c0f781ed118e01e406783350962387205cc8b3059a010c2dd8001118a01ac37487e311ba1c1438580b911c2237c1fa840f06f611cc1eb88ca8fc70b340218ddb0b86181c304822100f2318205cc6e90b7607640eb81d503b60004382870b0df2238446f88b70cca297c1bd869503de07b4337867b118e230c46483cb01d61f8a05ac0430b760004462806b03b2075c0ea81db18ae2fec05e80b911ba236c05a86e90e221c1438586f9119a238446f88b7038e07040da8db10cca297c1bd88b1116622e4461869503de19bc33d88c711920f2c07584130fc70c7c12187b90fc502d600085bb17f6236c5fe8c5711ba02d405e804302fa23146b788cd1c863a6445e81a911663a741ff88c9040a03f4112802509ce39aa74ec5bb0002113c73388010c4a2d1446a8e950b4d3a6e2ae88d09d3316ec000840504da113c46a880109622d144688e9791b23a4e2aa85a69c8716ec000832f044a0814464833115c2231a6b7c0010b762fec46d80b5017a010c0be88c503ae076c0e381c1036a22c445988b91d26) (q (ReplayFast.packedGroup 6 0x23742598d918882356e2f38e329a430b340218a5f06f607b4112801d13d601e405f4c818b7600045a688df17aa233c255c04517fa2db4255848709652f5600085bb171302e47184b4d800216ec05c85158bd22372220c08d096201145fe80c701820b1c03c41538cd61b1205cc5bb000202e40a98d570a2a011471984410b76000428a8015002602e42588a7d016a23145c487a716de387c27188bd07ea101c0bc8595116d0cb633d832c8a2b02e42588a7d18ae02d42dd8001118a01ac0ec81d50a2a2e7406082d3059601bc46688c31166073c1e288bd04861edc5b784e307ea0ffc20388c9116e03f42ca81788a2b054c6ab80b9096229f430385bb0002231403581d903aa007c0448b31117238cc28a82d3059623344618e1f039e1f1445987b90bda090c3b188df078e231c4708727169914560a98d57017212c453e8c57016a16ec00088c500d62c24038806f118622cc0e784419cb623320e7c1d903aa387c1e287c50f72090a0a9c0b9096229f43038c57016a16ec00088c500860b446f58d5b1916193c06388cd09a21ba431e86d90112390c28a88b911b6064413640b998ae02d42dd80010966023405c88bf0086320205cc4b3011a315c05a85bb000202e44588041018e0304165807917aa38cc0e78153088130f645c88f783223a62220c0f9187a04620e7c4b30b76000405c88b117aa38cc47b88db011a02d462b80410182031c165807911862f24466806b039e110261ec5bb0002152c71e4bd58082315c35ac4930ccf1524254444191a212cc2dd80010bda237c22086670f7e1ad445a85fb187a130235ac6050cca192c3628bd50d75199e2dd81d903aa000412387631d0a17cc463866711c1073e00085bb11ee236c259808d016a315c05c88b10082030406382cb00f2230c5e488cd11a2231403581d903aa19145748e330d6a090c3b18e8507560ebc46388e111960384393815911be04ac1a988b90322073a35ac8d10dd216ec0ec81d700021efc3db87c1168a2dbc45185ed11be1104393871b0b3a22d445b85fb0d6a101c364826091ef12cc04680b518ae16ec00080b91162010406080c7059601e46c88e3311ee21cc3998e3c91ef054c07c81558a8a046205cc4b3011a234462b80b50b760004462806b03b2075c0ea80b911b636447198e1d1c2a2334169873911ee38fc46180790caa17cc12386530f6e18642788b6f1a4209840aa8ddc9c7f12cc00085bb0172236c4688c571b2238cc70e8e15119a1ce41698e358c12195270ac03b020a315c05a806b0b7600041a88b890f5e1ea43c387b91c36230c1658b0900da22cc70a8e3a9c3716ec0ec81d50002091c12187631d0a17cc1d583c5118e238470d88b29c3b315c25980010b7602e446d8d911c6600ec04688d1016a01ac0ec81d703aa2f2406380c1119a0b2c1a888c300f208543d487b9048e090c3b18e850be60eac46388e11c3719ac3968b909b230114691c49302c3150425440b98966023405a85bb0002231405c88bd02c2237c2f688cf008a2ba45e486190c5e23346c888b695d30114099416198ae01ac2dd81d903aa00040b088b70e3618bc3258d230be6182430288cd118622d41238af118c5058662b8b6d1c6600ec2dd8001118a075c0ea81611a4623340d18351080e1bf457482149a470b4c6914161811a315c05a85bb000223140ec81d70c3213c46c888cd05a6058461687b702f22dbc1fa82609b23068c1a88e1a888323442dd8001196502e646885bb0002110446f80b91967155446c4bd587be18bc355444183160d5c0e780451c71073e259808d016a16ec00088c5179223343878e9881730414259808d18ae16ec0eb81d500022db4719803b0172215c3d687bd042a058470c88cc8173062c2cf85770afa2f5205ac5bb000202d46ab80b9119a07340e381c1036a236c45888b3117211041978357067e0d2c46f88c9118e19a40e788dd18ae05846f887351b2e1a543df88d10c0a19ec5a2855d116a22dc3778e80839f16ec00080b9119a071c45880b51aae11041ab88df039e12cc71a85eb1cd2233a0e7c5bb000202e446681c7116202d46ab844106ae073c46f4c3d88fe23625b6c0450fe7151c266c493095111062dd8001017223340e388b1016a355c0eb81d50fe60854013803b119e2ff426688dd0bd2237c2558547090e110425444cd800216ec05a8d57017223340e388b103ae07543f982150076233c5fe8027039a236c0da88b9038222cc0be88c503b20b4c26684b10266124c65988d10c32219c45b855d0b8210642be865504c21ba43e58b450b4113361698bfd0966181c5b684cc8fe716ec00080b9119a06d445c80b51aae23140ec81d70f5e1e9c5a28b6f0fe6237c2f488dd18ae0b4c61e84b314fa181c04184e304c6106430c88b70e46194261ecc570b76000405c88cd038222cc0e688db02fa12c404688d10aba169c2cf86f50aee2f5645b8bd3892e2f4a3f9c7a716de1ea43dc85bb000202e446681b5117202d46ab88c502c2237471f8087039f17ac0b4c8cf0a8e124c701416180d616ec0ec81d50002315c6cb85f30c12091c46140b982fa16ec00088c50172230c0e787f302d2101445e81b711b605843d687ff08a21ba45ea871111ba315c61e41618b7600044628169080e22dc3f980b51aae2e240b088cf17fa32cc25984871b36) (ReplayFast.packedGroup 6 0x232472181d703b622c408b88df1c021fa40abcb451cf5045e2dd8001016a237400d82830086231405c88cd050e230c0f68221004202c462b86090c9e13c42778655192e1a44346853e8173007c00d82830086315c06180c7016212c40e087e300f211b464b40b5808602c400f801b050616ec00088c5052a0a2c46688c3171a236c05a806d116602e40be8197030a372445888bd09d203cc5e140b9816212c446880010b76010c00f801b0506231414a88cd171a236c14588c3016a01b4459855d03da297c46f8e51119236442dd8001118a075c0ed81c7036a22c445c80eb0686104c30085a6816f2df442a40b5816200042dd801f00360a0c4628295119a2e3446d80bf02fa071c0e081b5116222cc5c388b88163007c00d82830b76000446284b30162233405a88bf008637ac5ce88dd02fa07340e381c1036a0a2c46d88b1116622e44618071170d02d600085bb096602c4466801b050623141428291118623743048c5717d5007e00d85bb000223140468013003e12cc05888cd016a355c14888dd166237c471e8e32816b00042dd808d096602c44668089117229f400e801300f6006c14188c503b2075c7288deb1bba232446e87e70826189473640b180360a0c2dd8001118a0a54143828d11ba230c45f8c5700e2264a00dc5bb00022314035801b0162355c05b88b3016a045c046808911ce29f445c87c9080a073c0c187ff089a230c59783c107620cbc1a98339118e232c46f88c90cd207c449640b5803600042dd80b911ba02d437487110e1a236c46f8bfb0b72150c74384b2822f02c46ab801b087600042dd80b911ba02d408b88cf008a2ff406080c705ae01c42598b6d0fe9045e0588bd51aad02de0588d57000216ec05c88dd1c6e00042dd80b711b602c46ab801b0172237405a811711a212c40378a7d0bd638cc022854f018102de0588d57000216ec05c88dd016a2fec05b88e118121fd205bcbfb016e006c00085bb01722374462806b022e2344258806f14fa39dc25141178162355c00d843b000216ec05c88dd016a12d42598e4d011a0304063806d05ad02de00d80010b7602e446e80b50e221c1c38688db11c2237c5fd8c088163006c00085bb0172237405a80b702d202c438887070e1a236c4708c0911bd02c605888d1000216ec05c88dd00d602d402184b3011a02dc68b88c31c261efc5a2817111b6045c0ab417182d202c446880010b7602e446e806b016a010c259808d016e345c4618e130f8222042fc88c50c86125c7134117800216ec05c88dd0162234403580b5008612cc04680b71a2e230c70987c1110217e40b480c1003623140c881a30c8622f445886190c4603cc09988b71c66165c2f3817311be050c1bf811682d302c446880010b7602e446e806b016a010c259808d016e345c4618e130f7e2d1400d8bfb17fa236c71987110bce237c0ab8191034622f474588b082af16ec0008e9681931a9435f40b7816212cc0468043003600042dd80b911ba02d446288b3016e230c16180c71c862fec27488db0e22067474e88f707ea0ffc45e88c901fa05e205bc8b3016212cc04688d10086006c00085bb0172237405a806b046e01e40608bfb11b61c440ce8ada8163010c00d80b50b760004462806b096229f405b80b1173a0324044807100de22e446181cf116502c62588a7d003602e405a85bb0002231403581d903aa0b0c46181690112239c05888b90f8a073c3dc88b30ec6091c12188c70be6238c1d5866b0ade055c36280e10dd222c470c818904d905a605b84b114fa010c00d80010b7602d4462806b03b20754060806f1166073c1e288bd04861edc5b784e307ea0ffc464820501fa00942998178816f00042dd80b911ba23142588a7d0c4a010c00d80b500d607640ea8bfb0992236c3888169016e0b0c461843f02e222cc0ce8baa887f006c05c843f1c3105c62dd800111ee22f422088b10346399c1ff817109a703f446444418b760004079817109c61f143dc8763118e0dcc63e41718b7600041fa83f902e204ac4654169800216ec05c88dd00362fec46d8711008602d44628b9d1c86022461e401b816a16ec00088cd088205a403784d3117e010c1668b81173a2fec00d88da89a716ec0008b4d11be05a405c88dd1caa2f544678bfd185105a600085bb0172237472a84b3000216ec05c88dd09a6355c3fa85bb00022f540b442c7858e01b45a044d3896602344688441000216ec46680b911ba02d4462806b059a37245c78d1717fa236c4618e331c2617e43e088810bce237c52f837b0b8e134c3218623116e1c7c6c64b898a5e1a52269c5bb00021ba4382847b07d62382220c0010b76233405c88dd016a134c25984411c662e2445f8d2116692e2605a844117aa38ca269c0010b76233464087c50f7202d403581d903aa2e245f782c70162230c00d824709a6236a5c4c0010b7602e446e8c811caa1f143dc88b3016a01ac0ec81d5173a0b1c16688c31aae091c12188e30796231c5c488cf19be1fd25c4c0010b760b345c48d5697df00042dd80b911ba231464087c716fa004c044801d117237746ab8e2b016a2fba6eec5bb03ae076c0008e51044a23241978379082622c40758314990300042dd80b911ba02d44628c81117e010c1668ddd09622e747448a7c9bbb16ec00080b5190222fc69088df0172))))) (q (q (q (ReplayFast.packedGroup 6 0x237405b81cf099204dc5f48dc91ca504de05b8171116604dc2588a7d0b76000408b88c902fa07340da88db117203ac2bd8e471829073e05b81711166006c15d8137096229f42dd8001022e2324045801f11ba073c0be81cd036a236c45c80eb0af6169442a874f021a009c06181b71c4622fa0e7c01b0002007c2dd88dd1caa2fa20b8c01b0576022c000801f0b7623740e0806f166e2fa471980431b4902de09b84b114fa16ec00081171192006c04581d703b623340e788bf00860adc5ce817d04022fec26484c711b605c445981a911721004075857b062a02dc2d2417180360adc00085bb119a007c46e806b168e05c411cc1d903aa0a7c5d442018036022c02182b7173a05f4000801f0b76237403581d903aa38845eb806f118622cc14f8baa839f16ec000801f1cbe237209bc001003e16ec46e86e9047204dc46d81cf119a1bec3868707116e237c10088e0839f00042dd813711b608e40e681ce826f000400f85bb11ba08e409b8e3300361c4438588cd11be0aec2f588bf0086346a11cc6e90036022c000801f0b7623745fd84c5098e236c388870b0df21c1446688df116e238415d842b0cca1aec36286a507d208cc13c81b7040622fa0e7c6e90002007c2dd88dd003616e443988cd09a20aec58441378036022c000801f0b76237402284871cf2237c386870b119a037446d4117822e00042dd801f11ba04dc73041b78002007c2dd8e3711b904de08b801b011600042dd8043056e2e740be813702e3368446141378002007c2dd88dd00360adc0218e51119a081c112836911be1c341ad88c700d60a7c5d78bad0ec5045e00d82070002007c2dd88dd0966045c45f8043056e08941b488df0bce088446785c917fa124c57241178966006c00085bb022e233c0228493178d045e000801f0b7638c206ec01b05762fec0e680c68173197470640b587c208ca00fc01f0086006c15f8c570c7e16ec0ea81db0002022c7108203172e031c11281ef0b8607b40be832f118e195432788c30dd211b43188633119a22dc2598a7d077e12d403788b3016a102422587fd0fb60bdc06e88d8816b0efc0be806b0b7607640ea81db000222f40db81af11b622c42bc80cf05ee1f743ef87db0f7a1d5c5a287fd049204d4627844b0bfa0ff4435878b0251007e6ab801b01160afc62b85bb0002007c46680b511b602e446780450186045c25986330265045e022801b00d616ec0ec81d500023074267806f118639e44598299078a237c1218af115b102e605c817d000216ec05a88db003e233400d808b057e315c03581d903aa045c4588041035e06ec06188b9116605c42588607183a29f4461857b05320f1412187bf168a04dc2d2417189661d8403c4157845e232a08bc0010b7602d446d801f119a006c15f8c5703ae07541a8803b022e12cc46886330bda194c46f86e90e4e20ac45a82150ab6055c3d74117807600042dd801f119a0d4405a88db017205f400d82bf18ae12c43038a7d0bda237c654864f0caa22dc30c86e90e4e15e445a85a510aa2bec3a7880318c6230c0388117035222e4204823908961a841d588711195045e0be80010b7638ec45940b9800216ec05a88db003e233400d808b057e315c0638b09004e00640208e171162068c05c860700de01c432a88b311861ba458340b983ae075425986331056194c27a82150dd215dc63b87ae816b00042dd801b01160afc62b80b50c66194c39988df0172031c00c8e2c8173006c04585bb000216ac27a85ed0926233a05ac0010b76006c15f8c570966181c65588df0bda38a4467401f803e12cc2dd80011be2237c2f68d9b119d007e00d82bf18ae18cc5fb80010b76315c00d82bf0c66194c39a88df0962022c00f81c1018e005c058cab7112d007e00d808b057e315c2dd800100f2030c2f68045119d006e2dd8001118a006c141801f0dd202d446d8bfb017223740588d57050a38d446140b1800216ec05c88dd016a236c5fd801f0dd202c400d8283118a2e3c32a88cd0c120a1c46140b9800216ec05a88db0162006c4628295052223345c788be816b007c00d82830b76000446280b5117e010c05c88dd052a0a2c38588cd1186237c0f68a5e817302e445b801f0dd202c400d828318ae03463178652817300042dd80b5117e007c37c86fd11ba02e446640b5803e1ba4058801b050616ec00088c5051a0a1414888cd118623743048c570ca2338431788df0dea22da00fc0b1003e006c14185bb0002231405a828d050a0a4446688c311ba182462b8ce10dbe237c458811711b617b4467804515d2124c2528bf5186e1954317847d11b222e4459872f116e156406888b502d33a044788852822f16ec000801b118a02d414688cd0522237462b8283050a230c3048d24816b02c400f801b050616ec00088c503ae076c45f8043016a237462b80c7018605f405c88cd050e390c461860903da01b432a864f044222cc3178205116e2324203811711b61ccc39688df116a38041e48c06822f00042dd88bf016a237405c88cd118a02c462b801b05060a1c46186090c9e18bc45b8407003e010c061806d1166325c72180c7022e06bc1b988b9118e15f45ac4117816212c4468801f00360a0c00085bb117e010c05a88dd18ae030c46280b9119a0a1c461806d11661574304864f0c5e22dc0f68221040a) (ReplayFast.packedGroup 6 0x236c0cd80ae8033006c00085bb115e1eec461813311a212c453e86110c7e1db421d811705ba22cc22b8027002a0064023804b043622c4719819f015a138403f88bd0b52172c26186df0e1a1bec38888df116e333446d46df90aa16ec00085a50bce236c46f81ad181116a62dd80010cca2cd222bc5bb00021f1c00d88af0f7604cc46884b114fa16ac46282030ffa115c2e3866b0cca088c46388df065e0efc3868451089205f40c681a5033e0fd445e88db0ec222c222bc7bb003600042dd88af0266234408b88b30ade1f1c2588a7d0b56231430887f103b2076c22b86e90e1a1bec38886bb0d8a237c45b88db0d3e0eac1ef854311962ccc1c883fb1171115e3dd801b000216ec45781171166080c36f856f0c221ff42d484571162067c228844f07562ebc1d786c31192232c3f1c4030d4a22da22bc7bb003600042dd88af022e22cc3c583ab077e231c07084568f17006c00085bb115e1ff4228844902fa06340d283f5117a236c3b0c09301e6330a2d4c01b000216ec45787fd0f76172410c81ef118e0efc3b18451089201540be818d034a067c1fa84d5117a236c458809301e605e42d4811e8dbf16ec00086bf03de231c1a38331069222c446488df0cfa152c6df46bf865e088a1ecc3d905d91a4601380ae8c030f3412245b98cae172a2d5c0811c1d153e17c8c0f0429141e01c8e3282eb04ac0ba435d83320d72273c5fb048d0f460ec81d500ba0f4412144a3834a114222bc3730615110601c80ae887f1504211c4f7099910460c98c72876f07640ea829d078e090a193c1d903aa0a741e3824485af156c2d342c78b1610ac31a86e4848f07640ea8246857721543b681a1016602ba13dc65b05f109ce2bc86ef0b39093607a8098849314245ec424780c2091a100c40704c10616302872f02d71954275864c826f15e437a85a482670184709411783b207541e28c5281bb07640ea805d0796090a048c66f062d01ae55c8214803f03ac200816e8037007c00d85bb0002237404888b1008201ac15b8d5701ba141c25940dd803601ac15b80dd1aad02d6101827680d701ac00085bb016a233404888b10082006c045801f11ba045c2598b9d00e2072455988da822f01ac00d85bb000203746d088be81bb16ec00080911162010400f88dd0bd617a446788df17fa1fca035c0010b7602444588041003e237400d88c301ba01ac0998e330bd6179c45f8bdd11bd01ae00085bb016a233400f88dd053e024445880410036022c03581d903aa12cc5ce817d039206ec0d788db116622e438883c504861ef43ff8c5e81bb00042dd80b5119a007c46e88c3012222c4020801b011601ac06e84b3173a05f40e481bb11b622cc38883c50472390c2838d5681bb12c427580c3018e06ec03c40b58b76000404888b10036022c00f88dd1b4e1b7c2598bfd09d638cc05a80dd0466306c6d240dd883a31bc6d240b58b76000404888b10036022c36f8da7096613ac05a88cb016f10745ad40b58b76000404888b10036369c259808b0dbe01045fe8e3309d6007c46e80b504f600845b48b34816b16ec00080911162071c00d8da70966010416388b301161b7c2748c6d117204942738b711192102c06e88db030a23442ae8b4b03b2076c12680b5116e10ac238847706de1ba446385a7076e214c3f7838e816b16ec00080911162006c6d384b301161b7c2748c6d117204942738b711192102c02080dd11b60614468855d038e007c46e806b16c605ac42980e9159e009409d8273076e11c41b788c68123006c00085bb020a02441978e19119a0aec05b8d57067e0d5c46488df040e02d400a867d177502d600d808b0b760004048832f020a386446682bb016e355c19f88c9040e108c13f801f06ae237c1a588c704f202d431b84b111a213ac45b80c3018e05f40e081b5022e01e445c841102ad02d633d871f064e02d42394117800216ec00d808b020a024470c88cd01ba236c15d832f016e355c19f88c9040e108c13c827f003e237425a84b309d618d427780c3018e22dc01281c1036a03a44598079117205ac1178125119502de00d804317c9024600d808b0002007c2dd88dd03ae076c08b88c9016e12cc4688091119a04dc45f8043056e080c1368291062a1fa41008bfb11b61c44124420183ae16ec00081171192076c00d80b7096602444668137117e0adc136808b0086080c14883150f4a1fe43f48b4511a2007c46e8e21018e05f410088db0e2239ec227855d053e22cc03688c2852303a424b802484db0fd42018e4118dd09262dd8001168a32cc73d4201803600042dd8137117e0adc0458043018e388405b81cf8386368403c41b78a4e236209bc0010b76007c46e8e4d000216ec00f88dd016e12cc0db85eb119e124c5d884a8812302dc46884b30b76000408b88c9003e237404888db026e05f40e081b5116622e42ae80eb039e355c2f581b7119e011424984a90a8e237c38585a710aa1d3c72441cf8b76000408b88c9026e06d445c80eb038222cc0be801b057602dc259808b0086080c112845718c209fc20b8e40826f00042dd801b0576022c00f88dd026e22fc0218203044a37241bd8bfd02e3356c46f413780360aec0458137036e031a09bc001003e16ec72688dc812302dc25985bb0002007c46e801b01222e3c72940b78036022c000801f0b76)) (q (ReplayFast.packedGroup 6 0x1aaa0acc0190f8e16ec0ec81d700020564197821b11920ce419d833d066222fc45888df118e07bc02386651a9a088c462801d00460ffc43a82610d3a188c38988b68437056400c863f000216ec10d88df06a60d241aa88bf118e22c40f78205008e1afa10dc24f065e10ec309801b0b760004332821b118e07c4496827f040a081c16d823504a109fe00085bb065e086c46381f1125a232c185801b115e1ff413f8d5706a222c407b80e1116606641d8867d06561a5c1fa86e9089909fe3a382230b960ab4023804b01c608d4244807304ad086e19785bb00020d141a388bf116207b410d424f865e16ec00083ef118e10d41a283470662093c45f88b11192086e0238b9882b30064309801b000216ec45787fd02b21ba438686fb0e22237c45b88db04360eac1f783dd07e60bac46588b30332111c1fa83fb07f20fdc45e88c51192081c07e832c843719943fe85bb00021b1435e827f0ad215b435284b31166232c24b83b1199a111c08183f71191056621d80190c2618fc00d80010b7622bc3fe876d0436056413f8451089e0c1445983c10762231c46581f1050215a425988d100ea125c02f825904ae02ac057822f00f6009c46282db075f0ffc20288c9117a0e8e07e8cfa8503154c00085bb10aa0a02182c27f0aa600042dd88550ada0a062d388da84ff006c00085bb115e06640d288b30ada236a10dc3ab07e611440cc88b282b30064309863f0ffa006c2dd800102b2114422783f5043622cc1e083b1118e232c0f8866b0d861a9445b84070806102446288c9117a024c11782070502095c31b84b100e9086e1fa80190c2616ec000827f11960fec1d683f907fa0fdc45e88c7118a22dc464866b0dbe086c04980fd0d861b540bd813f02f109fe00c86130c7e006c00085bb115e21543e3827f0d4a1b0436187130e2e171c46f88db11b217a46fc88bf0aaa2344258807314fa09642d582ad118909fe1fa85bb000222dc20384030812231446488bd012608bc10380fd02560a040bd84f10c6d086e00c8613000216ec0f8866b06160c24361821b06b60d7c119c7f51aad086e2dd800111921f8c17641598032184c00d80010b7622bc3fe87f103b2076c0be8199031a06940cf88b3117a236c45880f3043610f40af8159119601cc09184b3012a16340bc83f508920e5c1d6869f1b2a231a10dc5bb0002006c457819f1162069446d818d117a0664459817d03ae07540ed80cb01c2231c46c85890a8a16cc394871711be22dc32e82fd0fae1e942f48e01117e232402380fa803318fc00d80010b7622bc45488790f8e1eec3b688c302662344258861114fa16ac46280190436233408b88b30ade08cc374878b118e19ac1f886c30d3e0c141d788cb0d4a22dc31b86210c8609041d1827f033e1f9c21e427f803600042dd88af0ffa1db422780ab07ea100c03d88c9040e09fa21ec17d031a056409588bc874710f422186d109c202aa182c7bb003600042dd88af022e22cc3fe81d903aa090c2058055065e1fa422683f50fde1fcc45880e1034e057418283a3025d1fce19785bb00020d4457088be8fdf0cbc34f87f10b7607640ed800102be056c070812311620e541a8833b119622fc46483a30406040c19247e9803600042dd88af02fa067c0af87e781c222c23c5c6e9077e1d8620584358b7600041a28347117e22c40238e428817006c00085bb115e1ff4228878b04f3067c45842338f76006c00085bb115e230c09988d10436233408b88b30ade00643e384b114fa16ac46286110fe207640ed86df118e0efc2058d57068a1d8436286bb07be1a7c46586ab04660e4421a83f707f6232445e8207012609e23b0c5bb000219943fa46df8cd63572205c0010b76086c466801911860efc2058e43068e16a602388b088171eec00d80010b7622bc461813311a2086c4668117116615bc00c87c7096229f42d588c50c2218fc3fe840b116e18dc37d844907ea102463d88bc8817080c3dd801b000216ec45788c3022e22cc3fe840b07be232c119843504f2024c45c818d07f6111a21ac01b000216ec45787fd07ea10d4223857f831a22e2205c2030fe216ec0ec81db00021b1436085c70d3e1a9411088cb0466004c1c883f504f1086e00c85bb00021f1c00d88af0f76230c09988d1096229f42d588c50c22086c45f82030b521b7c46f857f08561d84459856f07d6364c360847308ee19ac352832f06c20de40be81ab118e236446588c9116222e42058c468ec3006c00085bb115e1eec0ec81d500ba037412188c707560db423946df8c22006c00085bb115e1eec332837b1b26087c45981ef01ba231a2bfc7bb003600042dd88af118604cc46884b114fa22dc3e385ab118a086c45f8203003218fc31b8bf9117215fc310807f104e122c2d486110bce233c0258487044212942e384c51a8516a62dd80010f8e006c45787bb118604cc46884b114fa16ac462821b117e080c00c863f10aa1cc438c88db116e18dc5fc84579172063c5b1421b803600042dd88af0f76230c099821b11a100662dd80010f8e006c45787bb118604cc46884b114fa16ac4628019119a0ad46ab821b8fea1cac10d42dd803600042dd88af0302064c45e88b10b1e31b210dc611003600042dd88af0f761db40ec81d50cca364c459805d01ba090c46383ab19be1b1471985690072) (q (ReplayFast.packedGroup 6 0x237c39b86930d3a14e429a837b0822355c26284cb0bd6128446740b7803222d40ac88b70dda195c00d80010b7622bc45088790f7623641e980870962234409985f50ac2230c32186b10c32188c35088c51196025c15780b687a716ec00088d9003222d40ac88b70dda006c457863f10f221543e384ad0b56188446888c50c86238c46182af07a6236c2ab85790b450f4e2e285c70b76000418288df0a86379c71985eb117e0dec3a343058b7600042f385e9119e325445f4159800216ec00c88b502b20c141fd88db0836237c37f83d2882329f4259801b000216ec457876d0b5e336c28181b9039638cc45c88b1006e10421e9c5bb0002237c3e3801b115e29f42d588c50966195c00c81d703b619b465d858711620f4c337852f1176336c1a181b90d1222e4444831b81d61e9418d43d38502171c2df80010b76006431f88790dce1b8c30c86a90c860f4c47188c3055e2e7a20dca7d0966006c00085bb115e1db42a18cbb0b0e19e44588cdb1afa06e46ab88b9006a104603f80ac87f721542dd80010e0a0b1a1eac5570b4d0c1642a85bb00021ba439288db058f169c127c55711b1056600085bb003222d442a84b111a20564374872505ae236a0acc4b111a20a0432b80010b76006445a830511b6056412782c6860b17d4450887910aa1c142ad85a30d62190c2bb869f0c321b92163c0010b761eec00d88af0266230c3b6847308ea0b041578d57060a2312140c01b000216ec45787c707ee10ac462424f82b21c9400085bb0f76006c45784b111a204cc4618019116a171c2df87910eda0eac1ea83e107ce1aa446388b300ea0b1c2b3805f08222d74057813d116211940138177819604820acc725000216ec3dd801b115e12c446881331186171c2df801902b20f541f3845f0d5201d41638b5c82b3006c00085bb115e006445a84b111a217d40b887250b161eec09988c30b8e16fc32b88a102b2071461185b70aa613ac27b88d91c6611fc40e805504b2115469586e50d161a7c6c188de82e316ec00085430a8205c20acc4b111a217142e385bf003600042dd88af0eda22cc03a805f04b202bc16080271aae39fc2834019803600042dd80190c26056446683e9049e0fec45b8719083612cc468828111b605dc21f86c50b8e110c23481c500ea312a21fc01b000216ec457876d0ada22cc02f80af004e10fc7198037007222c41bc88be82ef12cc38c83e90c26006c00085bb115e05f422186c50d7a15b435288b3025a060445e809502ed110e2598613003600042dd85c70cca237c22185411ab5110e2c5871907d22c9c2db856d0d7213ac03a86e508aa0962140c41b11a212cc00d80010b7622bc0ac83fb116e233442a82810cca236446f8555088637e2140c41b096600042dd8159119a006c45783fb116e0a04221c17d0342063c45888bd01e6025466a4281800216ec0ac83fb116e006430988cd07d21c6435e86a50d8a154c20d84b3049e0a0416082af08d2355c462823508ae095c6ab8855003616ec0008df911be0df422186791b72014a22bc4b3003600042dd88af0eda015403a80af0156051c01a807b00fa22c445e859110850a0600d80010b7622bc0ac83fb116e006430988cd07d21c6435e86a50d8a106c3e38281118a08d41fb8255089211da140c61307d21c6435e86a50d8a12cc00d842b0c6a025c23b8c6f1c22005c1408c4b0893054403a42819aae166c2dd80010886237c3858280888717242dd80010bd6233c21ec54716e9106e00085bb02b2233400d88af07f622dc38c801907d2184c42a87c7096229f42d588c5055e10ac23b817d0836236c21e86c50aa613446d88df91aae237c33c86930bd6151c467443d90aa16ec00085c70cca312c46c88df00e62f2c6fc441b82fa12c453e83e90c26006c00085bb115e1db42b481b90d8a22e42e3807f1a26312a1fdc24f003200042dd8159119a0fa4309801b115e21543b683fb11be1994395837b06fa1b146ab88b10aa600d420d88db0df206842d3441b8ada15a445988d100be064c05743fb8d8e006400085bb02b2233400d83fb118a106c46d843d0e620abc1f4861303da36c4128822f0d561b04268856d00e9106e00085bb02b2233400c83fb118a0abc379824f07d2006c4578855083617a445f8379088622c423b81a108522d8c45c4443800216ec0ac88cd049e11ac22c88550836006400d88af0eda36c41bc8055116206842d28b63015615dc45e807b01fe05e21fdc24f000216ec0ac88cd0f8e07640eb862304c217a420a88bf06c22322127c019000216ec0ac88cd07d2215412786e90e621cac38c88db11be22dc1fd841b08e20b0421ec5e91aad106e0be85a516c6169c2bc88bd010e06ac2588e9b11650fee00d80010b7622bc0ac88cd049e1cc446d8719116e21543e383f7118a10a422b432d80923522127c019000216ec0ac88cd07d2184c00d88af0f8e0cb41fb88c5055e1074215847b0d561b0435e85c71896054412743f787ea07640eb825f04c201f431188bd085a22da196c019000216ec0ac88cd07d2006c45787c70eda11cc23a82c1055e05f46ab88c50b56021c25888d1060b0c144588035015e308402f88bd035622ca182c17d003600042dd88af0eda06f40d888b31172017c69442eb8836109c35542db808e3942127c4d100e9086e36286c30e32) (ReplayFast.packedGroup 6 0x181c3a388b511a20db40308dd7118d08ce00085bb0032237400d88af0f760a2411985f30c0e091c4684233800216ec00c88dd003622bc3e3864d02d618646fd8a7c816f00042dd801911ba0b3c30481ed04fa1d1c46f832f06da0d8446388c9016e23145ae81811bb605ac26484b28303075c0ed86e90e5e1c8c45a88b70cb610543398c4d0d1102de00d80010b7622bc00c88dd03da2de44588609016a236c0d0827d11be0b3c42a81370dd21cbc2d380b7116904de00085bb0032237442a864d02d618c453e8137116d02d61678c3f1a49006600d80010b7622bc00c82a905420a9c46688c3117e09f400085bb003622bc00c82a111860a9c45f8297118a0a0c46f80b50096356a0b8c07f117102de2ad855f11a2323c4594019803600042dd88af10aa006445a81810966234405b88cd0e0e05c446f83fb046505c600c88b5000216ec05b88cd0e0e0604468801b115e21541198171003222d40c088d10bea21e400085bb016e233438386430c3212cc00d88af07a606340cf88bd116230ec1bf8e5682e3006445a818111a200042dd80b7119a1c1c00d88af10aa05c4119c8db034a0b5a0b8c019116a060446885f510f200042dd80b7119a1c1c32186190966006c45783d302e205f40c6819f117a22c461d80f31c66047c2f58047117d02de00085bb0f76006c457818111a204cc4618019116a17d443c80b702fa09fc37486430466237c39b871f11b622dc0cd81a1031e188c45988b1117a23141f3837d055e32ba13fc0b702fa00042dd8181003222d4259827f0dda1c1437f88b711b6237c140858b02e216dc27582dd8cf21b9a13fc0b7000216ec3dd801b115e060446881331186006445a85f5096621e432186190466237c13e8d570bd6233c2a3827f11620df4024869d0b8a2dd213fc01b000216ec45781a1030e236c61d88bc84fb07b41bd82c10e8d08ce0c088d1016e00042dd87bb003622bc09988c309660fec2f488db117e06840f682c10e8e0de44584181803222d431f801b000216ec45787c70f7607640ea84b114fa16ac462827f02fa0c6c466827d118e060446188e3048a0eac1dd88cb083a08cc15a8d5705ba11d41b887f485bb16ec00087c7003622bc2588a7d0b56231418d88cd04660ad46ab80190c7e09fc13e88c70302230c47188790dd2190c2f4862111be1c7c45b4233800216ec18d88cd0f8e006c45784b114fa16ac4628019116a18fc13f827d118e060446181d503b21eec47182450776232c20e83ab02fa11c41b8836d046506062588615055e06040f883e1150109f600085bb0636233413f817d0f8e006c45784b114fa16ac4628019116a18fc3f8840b11861854157818100e60f9c12a822f11960ee413e88db0342063c45888bd18da10a423b847106fa165439d427d83b2076c2b5815b024604bc1ca84290d4211dc39288b683030abc0be801b000216ec45788b30336064c0c088db116222f416e8093085203cc31b8d4704fa08bc096440b916a1eec0ec81d511c6180218dc27f0b7600043e3801b115e12c453e85ab118a006445a863f0e0e0c6c0cc81a5118622cc46d856b00e610ac46383c3081622fc1568760881716ec000827f0c7e006418d88c3003622bc0d288db033222cc2b580730856231c1a2840a8857006c00085bb115e066445983ed0fd1102e00085bb0032006c45788b50e0e1f1c2588a7d0b5623141e1840a84ff16ec00087c7003622bc2588a7d0b56231400c88b50c7e02dc46687070636230c30a83b304fe07b40f88d57068a231a13fc32f003600042dd88af0ffa1db421588df0836355c1a2833906a2231c46488b10cd2081c07b827f125a0eac465844d07ea0ff4195867b116d10ae19785bb00020d4c1aa88bf085622c21e9c0010b7618fc00c80b7119a0c6c46188b50e0e006c45787c707a6237c1fd84b314fa16ac46283b3065e0d4c1aa88bf116207b4215c04704390ece30a801b000216ec45787fd08a20d741d583b3078622cc46588c700e608bc0f88256883707b410182ad0e8e0884197802708a202bc1d5805504b10fee0b8841a87a700042dd863f003202dc466831b118622d4383801b115e21e43e3876d0a860f4c056807b07f638cc2f588bf03da10ac3a382ad118a110c2d5864311aa17d43aa44438a86006445a80010b7602dc46687070ffa0974311844d116e0f0c38e843f97be231a215c7fd0b760004197837508a2108e1e188c687f7056425988d109ee124c2fa8e8f0c850f4e2a185bb0002009c1e988cf02b2108c25943d3804e150c00d80010b7622bc3e38039006e22fc458837f03da353411188c50042081408f88c9036635d403e88b8863722d400d80010b7622bc3dd88e3064d05662438de6816f006445a80010b7602dc1e988db02e2056437486ed0dfe22dc6cc88de82b3006c00085bb115e006445a815911a217d41e988db02e212cc05b887903ae07540ed86430c320fec458841b11be1cdc349869d0cde0cbc1bd83651aae23242f58035119e085461d87a7063622e220dc5bb0002179c2f488cf117e13dc2498411809612a21fdc0010b7605641e988db02e212cc0e585bb000203e45948d570bd217ac46f88cf09ee254a1e9c019116a05644688855060b1c1416b4159800216ec00c88b510aa23640ac88db0e0a0f520acc0010b7612c40b880b7060a)))) (q (q (ReplayFast.packedGroup 6 0x5f40d088bd116203cc0f9436f800216ec00c88dd003622bc3dd828305920d6627388c283e7025405b8d57003600042dd88af0fe21f1c0ec81d703b615dc04c817902e623141fa841f085a048c1478261119622dc364839682af00042dd801911ba006c457885503e61ba43978739116a236c0ab88cf18ba0d6425988d10926156c25285a7009206844584157800216ec0ab88df016e2e0a1acc5bb0002006446e81f30e72236c39188b70e5e22d442a84b114fa093c13941f38b7600040ab88df016e355c00c88dd03e6317471c41f383e612c41408a7c863716ec0ea81db0002312c12c88b507560f84463834d04f50a0605b8d57061a00042dd801911ba006c45787c70c960e9c32a41f38b76000408880b71aae0c3400c88dd003622bc3e387bb03b2075c0ea84b311a2192c32a86190c660a0c16488c51186098c130807d09ce01841fa88bd11c2090c0f983ab0cd611d446381ab06b107ce46884b3022202dc6ab830d000216ec00c88dd003622bc3e3876d03b2075c32586550b9618643198283059207cc46288c307ca098c130806100fa0fd445e847502fa06c40578233806a22c20abc111016e355c18680010b76006446e801b115e1f1c3dd873502ae192c670861905060b2415e88c3118a37ec04384b111a2139c470866517122eda0abc0010b76006446e8735022202dc6ab830d003622bc3dd876d03b2075461f88db02ae12cc468816b09f20a0c1648e33118600e4273806111c202bc121866502fa063c1d58475117a1af420f842d0d55055e00085bb0032237461f88db0e6a044405b8d57003622bc42a84b10a0a131453e8e330072055c45a82330cd2231c46c855704e622dc33c869b0a9622c40d0834b072908ce00085bb0032237439a81111b19055e00085bb0032237439a80b71aae0c3433286c506de0fa44614111816e355c18680010b76055c088823311be0dc418d84b10776328c261828111c2227c33286c507d207ca1ddc0b71aae0c3418d84b114fa00042dd801911ba044411988df02ae006c45787c70c9633841d3c61905060af46fd88c48503006c00085bb115e02dc6ab830d022208cc46f8371118e0df4458801911ba055c19782810592195461f88db034223641cac1d503b6035c32f8c3105f90a062dd8001118e355c00d88af118607cc2dc8280861b00042dd801911ba181418688b4863712cc18d88d10b760004088823311be0dc400c88dd02ae02dc00d88af0f7605ac14182c9118607cc27388e10912227a18dc5bb0002044411988df06ca232400c88dd02ae1f1c0ec81d70a8e124c27c84a10b8205ac3258283057a186431788c5116e1054130411182ae02dc6ab80010b76006446e801b115e009c01a80391162233c1b18c2b0966124c27c84a5095204442e0816b057a192c10482af89e60092119c157016e355c00085bb0032237415788e10c0a0c6c119436f803600042dd88af016e355c14d801911ba18143dd8aed1b26231c1acc0dd11650c6e00085bb0032237415788e10c0a055c19780b71aae006c45787c70f76075c0ea81db0506115422f846905920af410a88c3118a1ea458a835909620c6c53e86c51bf6195c3358619118e192c06e82fd09923414459435983ae00042dd801911ba006c45787c70eda076425988d100c202a42f6807b00fa233c45e84f90c96186431784f104c222dc0bc841509a50c6e00d80010b7622bc3b684b10ad215bc53e88db1166020402e8d32855f055c05b8d57000216ec00c88dd003622bc42a87bb055e231c1b788b106360a0c16488c307a2139c45988d11baa236446d870103420f5218dc233061b00042dd801911ba006c45787bb0c12181c46188d10536139a157c157065e02dc6ab80010b76006446e801b115e196c14088c30c120b24119c0010b76006446e85ed0caa05ac40c88ce82af055c119428183ae07540ed829b079a153a0abc0010b76006446e873911b61cd446f8723116e1cbc45a846308d61ba419780b71aae006c45788550f760dbc1ac88b1119200d40d0815711860a6c27388d1096229f413fc5790b49055e33980010b76006446e860903e209440ab86890cb223620abc01b000216ec45781d703aa076c44888890f5a1e9410a8317051e10340ab88c4846700042dd801911ba1ce446d872f116a118c22c86e9065e006c457823311920d8c45881a1000216ec42a82c6848f024c45e4233800216ec00c88dd0e5e22d439a88df118e196c39188b70d4e1ba40ea81db061a19cc0c082e90d1223144458b1505f20f341dc88c3074e232a05bc0010b76006446e81d503b60b3c05b88c3048e02d446d82330dd21cbc39a8723116a237c45b827f1ca223243398281065e0db4463865b079a1f62140c5bb0002006446e82cf048e02d446d82330dd21cbc45a8723116e1cd446f827f1ca223243a381ef118e2f9c4628337030109fe00d80010b7622bc42a8047116206842d385a50ab6155c2bc8c9e846700042dd801911ba091c05a88db016e230c167801b115e215411988c5040619346ed816b0c62328c53e88b70af209fc6648b2d0b8e011c45881a10b4a1bbc6a188e084ff00042dd801911ba091c05a88db059e02dc4618233118a006c457837b06f2237c45881a1026d091e00085bb016e230c00c88dd059e006c45787bb03b207542f985c30c0a) (q (ReplayFast.packedGroup 6 0x6941c88555072e22dc2d388df0cf21ba438486930cca238200cc1370966125c0b880010b7602dc466801911ba006c457876d187e1614163835909ea01ec04a857f01590d6609b84b3000216ec05b88cd003223743e3830d8c660d7446242c7858e04dc25980010b7602dc466801911ba006c1d388ae82e300042dd87c70032237405b88cd026e12cc0b88e33003622bc01c88bf004e0c345ca88c505260d741ac88db072222dc01b88b103d6234442a849701f2164446c853f072e19e446f4391800216ec05b88cd003622bc0d2813711a2215437e8e9686bb07640eb86190c5e2e9c1304359800216ec00c88dd187e02dc466801b115e05c47198039117e009c1868b95118a0a4c163813711a21eec325864f0e5a0b141ac88b483d704dc468801b000216ec45781711c6602dc466885511b20e4446f839711b6151445880370766006c00085bb115e02dc4668855026e234446c839111be0e5c46d85451162067c00c88dd06ba22fc16384b30eda02bc0f580610e5a230c1ddc2c502d50ece00085bb0032237442a801b115e02dc466813711a223641c888df072e236c61f82c709660e9e14182930c9e080631988c483d700042dd801911ba0d7445f82c7026e05c4244830d0b960e4433688b511be02dc4668855003622bc46888d9072e236c2a288b106aa067c61f82010ffa1eec3b68451015e139c1d5805503d6230a1cbc1a50e1e3a4a1c8c0010b760d7445f830d026e05c424488d9058e234405b88cd10aa150c44f854b11b622d445885550e1239ea1aec1711c6604dc46885bb00021224163801b115e02dc466876d00720d7446385ed11be150c33485cb11b607c4432806111850d760b88e33003600042dd88af007202dc46682a311b2075c0ea8345042a1ebc3c385ed11be150c2a588db116206946e2430d826e234400085bb016e233400d88af0f7607bc0f688c711860a740308762858f04dc46880010b7602dc466801911ba006c45787bb0c12181446188b5053a139a100c137096600042dd80b7119a006446e86e90dee1c0c45b8b7f11c105c609b88d1000216ec05b88cd003622bc42a817111b60694100854711be1c3c74b4201800216ec09b88d102e2236c25984930032237462e80b7119a215469c84a90b82012446c88b10aaa39ec37486fd11fe192a0b8c1370966124c00085bb0032237462e80b7119a006c45787c703b2075c2a084a90026012c6ab8585054613d430c862f0c6622dc10088c4826f00042dd801911ba04dc46d81711be6233a0b8c0010b76006446e813711b602dc466801b115e075c0ed81710dd21cb43908733116a22dc46f830d05060a7414982a31186231445f81ed1a1a0b1c3a38027008e22c40cf88d90cb20e54463835b119219cc7008ba50d110c362dd80010032237409b88db02e21ccc46f8b830b7600043e3801b115e12c453e801911ba04dc46d8721116e0a04462873311be1cb445a86e9187e02dc46687fd05720b1c1ae88b30ad60c340be818d033e22f4458836f8b1215142d8430d8b7600043e3801b115e12c453e801911ba04dc46d8721116e0a04462872d116a1ba405b88cd0ffa11441d983c711850b1e00085bb016e233472183550b510a063168dfa82e300042dd801911ba04dc46d8c3f096229f4303801b115e1f1c14082c702e222fc0f9c2b903e505c62dd8001026e236c14081710a8638f2163c5bb000204dc46d801911ba30fc3038654850300042dd801911ba04dc46d8c3f1b1105c600085bb0032237409b88db187e181c32a85bb00021f1c00d88af016e23342588a7d026e236c00c88dd050223143dd876d05720acc6ab88c30072045c4598c0302fa06b40b880ac8503138c6fd840507ea101c1ff8619117a22dc2c788bb0dcd07ce32588c50c3237ea09bc01b000216ec45784b114fa02dc46681a510aa04dc45b81578dfa09fa09bc5bb000212c453e81f311c2055c00d88af016e23340d2801911ba181c42a87fd0fe207640ed88d90502237c38785a70aa6156445986df118e0d2416386c10d3e1a9446583ad072211441fc8283026e2312163c0010b7602dc466801b115e1ff41d583f308a20a7446142818b76000446c84b114fa07cc4708157003622bc05b88cd034a006446e860710aa1db433c86650d2a1a4c72e832f0a8e22c471980370502167c27080ad05060a4c65488c4850316ec0ea81db0002154c29085590a3e1b1408788b307561e0436f8b1504e70be446341f3803600042dd88af016e23340d288550e120b1a0abc01b000216ec45780b7119a069400c88dd10aa1ba42d285a70af222dc38a824f116902de00085bb0032237442a8157016e12c42618a7d11b20a0439787390e4622d446d88b70223155c13940b7800216ec05b81f311b502de46884b3022202dc6ab830d000216ec00c88dd003622bc3e387bb03b2075c0ea8c3f0e72192c0b586190c5e18cc14182c9116e2314461826100c20fd420c8243117a0eac0dc847483e7234425981570b8a044405b8d57061a00042dd801911ba006c45787c70f7607640eb81d50b3607cc470872f030a0a0c16482bd11862314030824307561b14244857318ba192c30c862f04c222dc1fa841908ea06ac45e41f391a212cc05b8d57061a00042dd801911ba006c45788550ab60dbc0b586e90e4616742d388b70afa) (ReplayFast.packedGroup 6 0x22bc05780ab004e01ec73f8e33007200dc45f88b1172a23141ae807d117a06cc079858d02f213d41fa80230d7e111a12dc2b917c9059e00085bb11b6006c45788d902ce2344258860714fa0b1c45f83b31c660fec18984c9098a0a0420888b107a62314149825a87a7011c00c87db0b76000415c8203172a08940f781ed06fe231c46183d111bd0a062dd800103d6237c65e88c7068e10d419888b10c9223242a58cfc84b7006c00085bb115e23640d2841111620a043e5841d168a171c12d857909be22dc1e9837f06ce237c464870f0f310f4e02385bb000223641e9874711be19242a58679026d0a0607c801b000216ec457808105010fee00085bb058e22fc1d98e33003622bc2588a7d0c0e23640d285c50b92132c26783fb082222c407c8047172a23141498081083a0a0627182811aea0fd445b88c9117608f220ec0010b7623643e587c9168a1ffc12d8579116e1074374870f1cba237a20ec01b000216ec45781a50b4e11442ab83ab11c21c54362425b8b76000446c801b115e06942cf85a50aae156438788e11166096c46f440d81021032208c01b000216ec45781a500322afc3a7803716ee043c45980d70832231c14e884711850fee2e4847d003600042dd88af00322afc19781eb0e8e237c14182b9118a02041fd88b1006e103624f80ad09b61da45b78dfa87f716ec00085c90e8e0ae446282c511860a0c2e280470a96088c6df869d040a19e43748727119222dc45a840311d235d2189c0010b76059c46882c7117e181c18981eb11be32f446383471162011c2084313800216ec46d816711a2103416388bf076638cc2588a7d0c0e236400d88af034a00643ed8abf0e9e0c4c20c810f1162011c1fd88df188a32f4461840b118d10662908525093e136426e8d1e862700042dd816711a20b1c45f860711b210ec00d88af00321f6c141829d0526195432788c3118a0c4c0f68d0d0c62172c023873d0cae22c43358e0d118d103600085bb058e22fc1d98e330c0e006c4578027006e22c4208840d053a0a4c4618d0d1189104607c85bb00020cbc0f588df150e152c08e8cbd01ce05346b0440d8b76000416388bf076638cc00d88af006e22c407c80270c0e236400c87db07f6237c1bf8c450a96047446180cb081632f4463440b83aa076c1df82f687f712c453e860700321f6c2dd81d503b600041e98373118e197417c83c107a20f0c45988c31afe23821e9c70f003600042dd88af034a00643ed8c9711860f4446381ef172a172c11188c50cd6081404088b51192155c4728d7487a307540ed865d077e0be21d9c48718ba0e9e24a8ae4858f006c00085bb115e006456881d703aa0a8c0b88215007200d4467890d1161059e25a84b3092e006c00085bb115e006456881d703aa059c6ab82a302e208540138039006a233c4588c5d0ccd05c62dd8001065e0d4c19c8351068a237c46488b1118e19f42a58b1282cf05c437484b50966125c2dd800111b2236c2aa801b115e06940b388df0e361c9c45b88b5048612242d3885715f62bdc3de88030626139c16388c3073f0cbc1c8c2c514610c4e00d80010b7622bc141829d118618240f685cb0d1e1d1a163c01b000216ec45784e7089e230c203860908362312121c547073d059e0b886e9096a12cc24b801b000216ec45788db11b206940f5839710ae2bec57b87bd0f92200c1218167119e3174025839f178a14ac5ca88c506ba2d9c27a80951179090e0f580010b76236c341849711b2006c45781a5003222343a78283053a0a4c46188c50c1207b43198b950c9e009c00a804b008e13a445885510a7e19bc6d64171896a12cc24b801b000216ec45788db11b206940b8870f072e215c57d8af70f7a200c0f582c7072222fc1cf8e3302ce0a0c14e816b0c12230a0b3c5bb0002236423f84ad003622bc00c888d157e1d3c2278243116200dc24f8dad021a02b4247831302ce2032121c44f07ea114425a84b300322df42dd81d703b6000407c824306ce0dcc46488c71c02302c1e088b7117a22cc2c88095034e05e21cfcc5d08210e4600d80010b7622bc00c8ad103ae075415182150bda009c4678c5d09510b1e00d80010b7622bc0b881eb096a12cc24b801915a2075c0ea852b0a5e0b1c6ab82a3042a17b401a88cf06b3152445842c783d6006c00085bb115e236c46c839710ae1f243de8683096a12cc163855118ba012c5728bc50b822e540b5864b118a0a0c1ae42c7896a12cc00c8b7d0fb616ec0eb81d503b60004121836706e623244638e010cba0be445b83ab07860efc1d6862f11c2230c46586e10dce181416281ed073e0942121c047003600042dd88af03b2075464b88c3053a045c273806104860efc45988e10756231c070847883d716ec000832f06a60d541a4833d117e22c446388c9008e368a0b8c4b5096612b42dd800111b218fc00d88af00322b4455f81d703aa237c05b85470a9638cc458847f006e127c247880710d217bc1518e24816f00645be85bb03ae076c00080b7116e04dc337867d1192100c18b832f066210fa09bc0190fb616ec0ea81db00021a6c349832f0cae19a433288c7116a0f0c17c40b7892e00645be85bb03ae076c000862f0b2219e429f869b0dce03a4081832f07ea0c544644019803616ec0008855115e02dc466813711a207ac46c801911b6))) (q (ReplayFast.packedGroup 6 0x3ac0b588b3117a12cc65181ab1a0d092600085bb016e233403988df0e6a092413ac5bf1b19092613a85bb0002092446380b7119a01cc46f873500322df43ed81d703b619340b584b30986172c32b88d904f622c42a5869b0cde14d433c867d116e18f44648c6d06660c5c20b88b884f70d2c70642758b76000405b88cd00e6237c39a82738b8e3632124c0010b7602dc466807311be084639a80dd9bb219a45c4407380e631747198b8300e600042dd80b7119a006c45782cf016a08443a388e10b8e170c0f781ed0e5e061446388c30c9a12cc53e8ca30c32364c36286bb11660f5c3558631118a0a246fd87c301b901ce00085bb016e233403988bf059e060445a8211816a00643ed85bb03aa076c000874703de07b446388c30cb60f3417c834f066e22c416d88c880e701cc00d80010b7622bc00c8ad103ae07542f688cf040e22c401a83570429081e0248c2b0d6a12ca100c035015907ce32a86530c0e31d20c0c605179d02d600c87db0b760004197837906da22c446380b911b101ce00085bb016e233400d88af00321f6c0ea81db0506059c32a872f116a06044628073053622fc05a832f06da231c1e6827a816b00643ed85bb03aa076c000874717ce07bc02388c711620f3432d834f05f101ce14181670c9e16ec00080b511b619540c088c50c6612cc05b88cd0e4622dc39788b50dd2006444688c303e6080410382110cb6231c1f081f100e508461088688840f16ec000866f0ce6232408182071775080637480190fb616ec0ea81db00020cbc231807303e2231c32d82f9079e0ee44598bdb119501ce00d80010b7622bc00c87db063609442678073045e172c45988cb0cae066c2af83bd0d42169c62886b283e700042dd88c3003622bc14181670c9e231431984b3016e233431f80190e9e22fc15582031a1a323c0f687cf043e009c02388b3065e22c40cd8c6483030a0c00085bb016e233400d88af051e0a2445f88c303da1d1c197836106da23240c088c682cf0a0c00085bb016e233400d88af0b86182430388c309660a6c14488bf118a1d1c3198c6f08b2194a05ac0010b7602dc466801b115e1ce405a82830caa194c3048607118612cc1448200816b00042dd80b7119a059c19780b51aae0d5c1a088b11192072c07b85ed119e1504024811e816b0b3c05a85c30e8d059e00085bb016e233439c801916fa075c0ed8249096607cc2a08e330bda059a124c0010b7602dc466801b115e006456881d703aa38a45958e331aae00e410a41f3800216ec05b88cd0e7200645be81d703b605840b3c8bf059e02d432985c30c6618bc3a388c5116e0d8446484151bfd058600d80010b7622bc00c8ad103ae075410a80270072133446740b780322b442dd81d703aa00040b38c3f03e6230c30482490caa192c14182c51aae09cc25984ef016e237c0f585ed042a233c0138160816f059c12482730966150c05b4273800216ec0f988c30c12059c61f82490caa0b141638d568493059c61f80010b761ccc46f8275096638a47198b830502059c39688b504ea12cc12488b3079216ec0008721116e076c0eb873311be00645be81eb1c0223240f988c30c121f6c0ea82c503da1d1c2e5835b0cae09ca140c1670e5a22d413a84b3049222cc1e485bb00021c8445b81db03ae1ccc46f801916fa07ac70088c903e6230c3ed81d50b9223641638659117e0be416288c706b61d1a13ac5bb0002059c39988df187e006c457801915a2075c0ea81eb04ea355c15185ed042a233c0138d2284eb16ec00081670e4222dc0ed81d70e66237c00c8b7d03d6380446486e903e6230c3048c3f003622bc1e982c503da23143a3864f0526101c1b386191162067c73342498b7600040b3873311be1c8445b872d116a1ba40f988c30c1230fc00c888d16fa075c0ed84b10ad601cc5e085c911b207ac16386591c0222fc34488c9058a19bc10281030442193c12980130c7a09d465c41f382ce006c00085bb115e00645be87db157e075c0ed829d03e6045c459830d11a212c430382c714fa22fc14080550492236423e85c9090e38cc1c787210e6622dc46f81eb07a2380446388c9040a0d6c1118747004e011c15c88b1118a067c206438f803600042dd88af02ce0a740f9830d11a2045c45986070502015412484871c660b1c45f856b187e076432a864b10e60ae430c817d037e06b446288b1117200dc1324281803600042dd88af053a07cc08b88b302ce0c34468856b0c0e0a02186c29d00c2386a140c763076e231c470872d0dbd07ce14087bd0ffe1edc3f68b6f003600042dd88af053a059c61f830d096629f4163838f117e0fec0f98654861b0a043de87ff0f6e1fb45b7801b000216ec457829d02ce30fc18983fb061a192a1fdc01b000216ec457829d02ce1ba43968733116a237c1e381eb08a10f4e3198af2871f006c00085bb115e059c61f817d033206340cf88b3117a22c418984b306bb15ac1b743138b76000400d88af033e22c40c688bd01e60664459817d03b2076c2c6809502f205cc1fa81230256323446542818f6e1fb400d80010b7622bc14e816703b2076c2e185c10c0a181c45a84b311a20f1c030828102fa06640c6819f116622f445880f30b1a02540bc817307ea048c095838f11950a063de87ff0f6e2dbc3df8b7b02ce30fc00d80010b76) (q (ReplayFast.packedGroup 6 0x42dd803911ba006c45784b111a203744628297092602442a088db0a8e237c385805f117e012c0d288f7117a02541d188c907fe113c4008b45072e236206ec0b5000216ec048854111b600e446e854711be1c2c02f88bf0096006c457820317ce353411188cd118607bc0d28061047202e61df88c6816b00042dd80910a82236c01c88dd0a8e237c385805f117e006c457832f016a233415481a50172231c1ad88c911b2037425888d1072e215c57d87bd100604cc22788c307fe2314156826c81bb16ec00080910a8e237c02f88bf0172231c1ad88c9065e236424a853103de150446d801b115e02d446681a500722374154870b009612cc53e84871cca129401284c70b9619ac45a85570b4e215c57d87c9100616ac5aa8247118902e619780b78b760004048854711be00643ed854911b202e44584091800216ec02f88bf009600e446e8019111a02dc463849511b22f8c25484a70966234427484f708fa236c2aa809111be197438588310196035c4588cb101f20474337832f0d1102462dd800111b2017c45f804b092a2f8c46884b3095213dc46d8555094e172423e80b7118e00645be81d703b6037446680fd086a089c11083690042080c4648e09118a0ffc04840fd800216ec00d88af0072237446c805f117e012c24a8be311a212cc25484f711b61554253847d0b92037446682a901fa230c27680b7118e00643a782ad118a04ec197837f042e22c406b82911bf904ee00085bb0072237402f88bf009612545f184b3095213dc46d88d1094e11f42e488d90aaa03744668711003622bc0d282a90b8a02dc46382230d32081433c88c9116e0cc420186231ccd037600085bb00be22fc01c88dd003622bc13e8a5f11860a0c07e40b7800216ec02f88bf009602dc2598487092a129a05bc13b000216ec02f88bf009600e446e801b115e12c42498b7511a212a423e85c109da13dc46c88db0aaa02dc45b80fd1186037446681a50e22058446f81eb1bf2215c57d8af71006106c22783af118905c61d188c882c319e46a5413b800216ec02f88bf03de012c01c88dd003622bc14182a9044e0db446640b78b76000402f88bf00962dd446c84b111a2124c25484f711b6155423e803911ba006c45780b7118603f609985f900c2367205bc0010b76017c45f804b092612a427b88db0072237437c84b111a207bc24c801b115e00645be81d903ae076c06e88cd034a03f46a68223118a00841028623080e382446482611676399c33787cb097e02dc18f8b7b015e02ac01f807d0ebe1dd407640fd800216ec02f88bf00322df40eb81db065e0dd41ad88df1c02232206ec36d1a7902de00085bb00be22fc025832f044634f410288cd0676232202fc0010b7600e446e801b115e006456881d703aa0a9c2f588cf00be22c401a82150bd20cbc1a5833f11be231c46485470cd219f434c405f800216ec01c88dd0bd6233c02f88cd0bd2237c05b8547009200645be85bb03ae076c00080f9092a382c33786790cfa22dc4648403062d02de00085bb007223742f588cf00be05c4466405f800216ec01c88dd003622bc15380b711be05842a3804900be037407b8b8b167103762dd800100be231c05b88df0072237400d88af054e05842a38bb7116a0124464833300321f6c2dd81d503b6000446c80f90cbe047406582fc80bf16ec00080b711be00e446e801b115e0a9c0b08547176e22d4024801916fa075c0ed8dd90cd21cdc38f869911b622dc337867d119203e46a488f30fee236466b817d0362234423e8557116622e42fa805f082e30641098316816f00042dd80390a2901ce2648074807300042dd80b7119a01cc46f8735007222fc16780cf86f609cc3a34039800216ec05b88cd00e6237c39a801b115e006456881d703aa033c141816101fa31747198039042a0374458854b0d36376433e813a81bb075c0ea80cf05060064568801b000216ec45780b7119a01cc46f816101fa31747198039042a1cd406e4161803600042dd88af00322b440eb81d5065e0df4119821481fb16ec00080b7119a033c15e88c5050601cc46f8735003622bc07e864b0c3205842588a7d0c7a02046fd87cb16f6081c46d8201159622c2100c1a10401081e2dd800100e6237c0f9c6791cf9058600085bb016e233403988df0e6a03f432584b309e2058446d85430b6e16bc5db8167838a15d20b0c0010b7602dc46680cf003622bc468807311be1cd407e864b096613c4279828300322b440eb81d502c2059c4588035042a03761a580dd118d059e00d80010b7622bc05b88cd019e0b244618061050601cc46f820711b238cc2a5847f0aaa00e45db8c190bf622d20b0c0010b7602dc466801b115e05f40cd818f034222cc45e88b101e605e42a5842502c2335c09dc8c90666231a07ec0010b7602dc466807311be1cd413a40cf800216ec05b88cd00e6237c39a801b115e07640eb80cf0caa194c0f981810c12181c0b38619118a22d446184b311a213cc278862f00c2139c45b87bf0f6e1d5c5b7826304c201f41fa8415117a232407e817906ca05ec0be81ab037211cc09188b311b60eac2ae813a819f00042dd80b7119a01cc46f8735003622bc00c8ad10e9e075c0ea8c3f18ba236c719803904920cbc1be836506e2085445888c9118e0a6c0d088c3021e043430480cb019e) (ReplayFast.packedGroup 6 0xcbc1bf827908a1027e00085bb00722374471801b115e024c46682a9116a0c9c3e088810c861edc3f687bf16f6017c45f809111b607cc45b86210c46027c46a88c5118e12c4189820303de234411180610d21027e00085bb00722374471801b115e0aa445a83270f82220432187bd0ffe1edc3f683c70122236c310862311aa231404b8313089a114465683f508120d1c46488bd116203dc2c68c24812700042dd809111b6150c02f88bf0072237400d88af00321f6c0ec81d503b60dec13e81711ace1cdc46c869d118622d447186791bb2195c15088b7118e1bb41e6824505fe1f0429088a30d6d024600085bb00be22fc01c88dd003622bc04988df0122027c15482a1119a09f44614091800216ec02f88bf0126237c048803911ba1c4438288cd02e2238204fc0010b76024c46f80910072237400d88af03b2075404f88c301ba29f405b88570f7a21ec05a88b511c609143218327079a188446688c7116e1c7c6ec40b582b6037453e80b715f6200c42b87bd096600042dd809f1186024c46f8091016a017c45f801b115e18440b888cd022e22cc2b781eb065e0dd405c845083d700042dd805f117e024404988df02e2233433280b710a22b1c01c88dd0d3a1a64389866f116e188436586d30d3e0ff436183df119505c61bd8bb682b7037453e80b710ae21ec57b80010b76027c461805f117e024c46f8091016a0174719803911ba006c45784df09c215e432180ad116e238c01b86790cca36fc45840b7800216ec04988df012202d42d385a5016e15e447088b702771994099c6790e261a4a06ec5bb0002027c46180b50072237400d80dd115d02de2dd8001049d027e2dd80010126237c05a805d0b36017c45f803911ba006c457827d119a02dc45a88d90aae169c42b88530f92227409988c50b56235425888d10a3217d404f86570cd2108c35b4133800216ec02f88bf03da024c46f80b504060ab41108747004e011c197837511620e54463409f800216ec01c88dd10f6190c30c87c915ee017c45f809311be024405a805d1c66006c4578019157e188c45b8133006e127445887531b7e027c33d8d75119104ce6108c79015a22f425c807b0b2e127c24584f4816f00042dd805f117e024c46f81ed016a00643a786130cca172c05b88c504060ab41108747004e011c19783751162231c6e288d8816f16ec000809311be199402f88bf012202d402e8e330072237400d88af091212c453e8b430b561894040803709361f2c45884e51b7e15e433c88b68127017471980010b7600e42f388dc8123166c02e80010b76017c45f803911ba2364298852b0a5a14bc04888b10aa2024c37487110e0a2334470837b1a6d024e00085bb00be22fc02e8e33003622bc01b80b50072237400c8abf0e9e024c466837b04fa230c15080b711a212c453e841901fa2d0c08788bd118a37a415a88c90e8e0cd40f788c6816f0a8423f85551b81024e02e8e33003600042dd88af006e02d401c88dd0552024c4628b4311aa12c409988d100f6155456f4093800216ec01c88dd003622bc154805d1c6600dc05a805f117e006455f874f040602dc45e8093026629f420c810f065e0cec67488c882670aa42cd801b026502de00085bb0072237400d88af055202d402e859b016e03f446a81338962234428c855509ea169c562861910ae12fc43d864281fb01fc2bd8b0a816f02d400085bb003622bc03d8097015a29f43b9857b179902462dd800100ba38cc01c809111b902d602e8e33000216ec02f88bf0072237400d88af02fa06940c781a1119a22f445880f3165202462a58b3480bb006c00085bb115e02442a088db01fa00042dd803911ba006c457805f117e012c05a80910a8e237c05b81eb119a34f446182a10a82236c385805d010e037625888d102661efc5a28e9680bb00042dd803911ba006c457805f117e012c05a80910a8e237c05b81eb119a34f446182a117ce23142a088db0e16135c2d5862502761f2c3e6805d168a220445985a50c8615e42bd88e3116e22f41f5842d0e3206ac23a40b7800216ec048854111b600e446e854711be1c2c00d88af01ba29f405b88c5052e16ac0ad87cb11722d140c78e58816f02d400085bb00be22fc0258203044607bc05b88c682b7037453e80b5000216ec048854111b600e446e854711be1c2c02f88bf0096006c457829702b6230c0f68d3d044623340d28e6482b7037409d8055000216ec01c88dd14fa1894048854111b6151c46f870b003622bc14b85ab0f9a220432185f30f921ffc25988e300ba0904459815b094623320adc56f00321f6c2dd81d503b600040d583eb19ea056c065812b05ee086c33588c6827729f400d80010b7622bc01c88dd052e16ac3e58b7b010202442a088db015603f60d0835881bb02d400085bb0122150446d805f117e012c01c88dd003622bc258849311a20374462829701fa233469e88c3026601843df8b7b040e22f404a813b02e1081e0c78d28827716ec00084b111a20374462803911ba017c45f804b016a03f44668d3d118617e4048854111b6151c46f870b003622bc14b81330f8222043218623116e1edc5b783f700322df42cb813b02fa06840bc80f3116104ee2fc829702661f0444086430f6e2dbc1fb87bf16f601840eb81db15b602ac459825d03560c54074817881fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb345ce45178a3212c428b49338096247a398c41f02f107c60f885ca8b671cc42b685b29237161448d409f892e027a498c545036630fc542492f87fe07f41334323892e02342c28025064614fa496c28f010208022cac5950a7d24ae30483d29253162407f853e924f07245fd88e6924b16445f0492386fa046a490cab519410066332837b0031247e0818cfa923b1644317871b05b9246e39c84fd0b6d09362c981b10499246634985bf0c95245e2a18dee922b1a54486c5bf02d523fe0218cfa91ef012c11148f18dee0d542038b5e91d31c6c3188c8889f713ec25448e78b0a15142db483b8b0a150c0e184ff0b6d059e2db81670b5d0006000883a906b000441a45bd800216f2001c00100051d0e00087428e8300043a04839800220e2420c001108108b6000822c91cb00044fc48e3800227da470c001133d237e000898891bb00044c548db8002281a46cc0011421235600089fa91a300044a348cf80022522466c00112bd232e0008a6a9193000452048c78002280a462c00112a1230e0008a6e917f00044ab48bd8002282245dc00114e122e600089c2916f00044ed48b58002272a459c00113a522c60008986915f00044e048a38002263a450c001129922760008a50912f00044f248918002261243ac001130521ce000896690e30004507484780022572415c0011531209e0008a8e903f000452b4819800229da406c00112f9201e0008a0a8feb00044ac47f380022a523f8c00114c91fbe0008aa28fdb000448c47e9800224823f3c001125d1f9600089168fc7000449547d98002248a3ebc00112391f3e00089368f87000449c47c1800224ca3dec00112610b8e00082e285cb000417247bb8002290a3dbc00114891e6600089c68f230004523478b800226d23bac00112351d8e00089648ec300044d047558002269a39dc00113791cae00089b28e4b00044d6471780022502381c00113451bfe00089a48de700044d446e7800226e2372c00113611b8e00089ba8dab00044db46d1800229e2365c00115351b260008a3c8d83000455646bf80022a4235dc00115511ae60008a3a8d6f00044ec46b580022ac2359c001147d1ac6000893a8d4f000454946a580022aba34bc00115491a460008a5a8d170004509464d800229ea324c00112c118860008aaa8c0300044bf45bb800228e22dcc001154d16ae0008a968b53000449a459d800228ba2cbc00114e9163e0008a288b1b00044b6458b800227822bfc001142915760008a1e8a9f0004513452d8002288a28ac0011435141e0008a248a0700044f644eb800226fa273c00112d11396000894489c700044f144df8002277a269c001123d134600089f4899b00044f844cb800227a225cc00113e5128e0008994893b00044c6449b8002265a245c00112c511e6000899888ef000449f447180022672235c0011335118e000896e88bf00044b544598002260222bc00112f5110e0008974887f00044b84435800224f2216c001141910ae00089fc885300044ff44238002256a20ec0011295106e0008914882f00044f344118002299a206c00112e5102e0008a5c87fb000453043fb800228621fbc00114d10fae0008a6c87c300044c843df800228b21ebc00113550f46000894e8793000449443bd800228021dcc00114910ede0008a62875f000451043a380022a721cac00113dd0e3e0008a3486b700045464359800225e2193c00115110c7e0008a32863700044aa431580022962189c00114950c360008a4e85ff000450b42f98002249a16dc00113910b1e0008a2a8557000452a429180022772140c00113a109ee00089cc84f300044e242758002250a139c00113a909b600089d684d30004529426380022a2a12ec0011541093e0008a728493000451b424780022a7a122c001124909060e1806d018908e614383bf03ca38ba119c00104ce09a4143822c842f189c2bc881e84271964381883f111607ce2e7868883d7016c43241db8e3619e40ecc37f1905075e2bd882283ab1bec2aa857d0322168a0dbc4070c52099a0bac1a10e222b141548e7b097e215c43d8dce82b703840d3811a80bb069402e415387c20b2423d413795a60852058c0130161045e03080ae81bb1b8437384210d5102e613087e5062d02de0dc858f19a102d60d58174813f025c012409381e60254012405d8e1e113a01cc49f09ba02b200cc1710e562e22000c5bb000200e446e805d1c66006459a409187ca054a00dc1cb01f215145944019800216ec04888db007223742a18093119a00640f988b700be1bec00d88b480bf1ca45da401b800216ec04888db00be22fc00c81f3116e00e446e809f118607b43a382ad118a188c00d88af0126233415481d903ae101c13087c90ffe2cec2a1805d1c6617d446884b114fa02d44588037033e2d0a05ac0470446008408f817d037e11341e488b2803300042dd8093119a017c45f80190fb607540ed832f06ea231c05a88b507860be432f88d8816b16ec000805f117e0da4464832f0126233404888db0a8600645be81d703b61ca433281370cde0c5c2018133116d027e00085bb0126233404888db0a86017c45f80190fb607540ed809f0e52199434e832f06ea231c1df82f9036e102a04fc0010b7600e446e801b115e024c46682a900be22fc45a88e3078e0c9c3de87ff013e) (ReplayFast.packedGroup 6 0x2bec3fd82070b4611342038582825312cc08d8ab5193e016c49f858511b60a4c0a284a301b20f0409483590a8a058c2ba86bf0b5e16c42b386e90e6606cc09e88270dca2b3c1a487fb185d058e3968936827300ac1404129828a128c1e080d9127e236c149811b106e1e3464f834700520c843c287930ffe041c09c844702c60fe4094432180b6353a0a2c93f11b60a4c2c2811b028a0d64069834700520c8435f872d0ada16d40d686e5021e01f43c1432180520d1c069893f11b6046c1e183210d4e0dbe39080d086430a4c37888d6828b24fc46d85850236125c07c8545037e239c29f8a850dd21cb4399866f0d4e1afc41384070786196c1a4844b0ffa2234344411b892e10ec0be819f033206340d2835909461b9419380f90a8a164c498809506de05cc49f892902f20514095811b064210da079c0010fce2594079830c86bb06941ae832692c711443ff87fd15ee1f6c180800712bf002c057435d82fa067c0cc818d06b2128c1ae86e488632bdc60640f381e6157211ec02912bd03ce131831b01e60ff42438d390a8e258a079c4b112d232841318967064e069430385cf0b9a0e9c2f286550c9e209c14086e90e4e1c6c31e86bf0d4e0f0c2bc813512d625bc4b686e506b20c7c0798431047925b6656867712d925be337867d063e32b44b6c403180125ae06988fc92d30cbc1a3834506620d64140831f008e393a4b3c6071956258a3eec7510fba0c024b2c2630c0e33844b1c827074f17842f183fd0502121c1d349618bc20ff24afcae711261a224aec05903ca0bf24adc60f1a6125661a285d30429092e0f2824a92771824159864e9243016414e80ae923b18143938654922f0b44327424b877e092a489cbfb0e661e6a487c815110d241e62d8450920b0a1c203844d17fe31a2480c37f044d1a3e1658bf68c4b161448b45d989620fd4201891d120d0bf617e874d0fbd05560e48154800318943478c5706b61f3400087e70d1e2fec1938625011a17641408043092e247c18f855d10460d640698335006212c446184810086098c4438811102a1e14087817d03460c341668a5f168207746b64823808603e41c5468f800212c4312849909121f9c4618481011a17641408043092e247c18f855d10460d6c16880c3018e098c02a817d10521a3c48083590376367a480c0d3066a23b60188c1e8d1f07740f282270a0618242e5868f0ca920a62f0882690471e7431247cd8bce209a3cec5dd04c51896000808d0bb20a040218497123e0ff45fe895712762b8c5e288270a92170413186250bb60d6a312c2d10caa031c113846d070517661318001092e178c2f28900824b1bf40c8844e8003000413184b3024a14662f283fc824b1254022890481ef0dac07b80411672049408e41358dde06442048c01097900062ae813500020a021c5c54b150e2efc092c1bb01cd000625980430aba0d6407c838b061a049414182d1056e0b0c1ad88db0a060efc00086e5035e2a1c41385db04c50006650882d01f212cc00083270a8a2cf464a8233904e060e2f383fc800310140418625032215ec388844d0ffe1f2441482670bb20002092cca109660e2c18688370f66010c0c181f5040627ac10288db04c605f40dd81c9035e0c7c3158da909460c9c372840107fa15ec041848d1052208c3ce87cd02da04941194183994212cc07c838b061a010c2ae8183037607240d780e709460c9c3728519104e152c5df45198e1e0d242bd8043044a0d9c18f840116b1060e65088370f6620b407c804309662e74543807b0112022c41386e511b60d24202851906ce0c7c0c1890f11da1ffc3fe80010f922df433a862b03fa08cc1708316921f1c3c37b870d064e1a9c1ad854517f62a12476c349126a112c1ad83c103a2128a0c1c4b303060644251832717f61a1228cc04304490e2e02182e5859a071c1bc828593d6089209ac7e701a60a14490828100860c341a3851911da1a9c41787d511a6098c1fe8031021e1e043a78acf162a1ff42ee835b18ae181c168864f121e18f46768b95183a015403781dd0a06128c1df8135089632b417b838b05c924461028b10921f1ba437d879b06b524061fe8957104d23f60188dcc91db068c0ca8189064e128c3728bfb1d191e6e3038b848baf068c3888dcc8a33234c13183fd0bc21774413835b0e36181c64544bd87861c2422542858fce034c259828100860b3414284bd0a322e740be81cd059a010c2598ca11bd6175c1ad88db040608941bd85db104d175e72888ed1222240447e890f066a03ac101857b044a0dec7398912897b0a1404588da850b0b3402184b3050a01ec00e80891bd63944112832f06f608840f68ca10dca0c7c413826306b6140c075841303fa19d4315828b18fd0a1665084b3008614641668b9d039a05f419386e50af6020c7288263063e18ac0fe833501d6104c0b7879d0f3620a45be85d683bf0a140ef8214816b107c05a4139826a12f409c49578a8e380a4aac3c30e0e11424a8c04116c9253e1ff8293167d253620186fd167d252e07c80471293080c04f49478af21b4a4a2c541180a12a24a1c2030116010c01249418dd205aa49fc585127b18cc04b8d6e85f72c5c17d493b808a12a249ccaf7102a339a49bc6050ca919fe0d0859e886719fc219832a926b1c34638471598ae1c546af4519836a)) (q (ReplayFast.packedGroup 6 0x3642588097098e1324282850909861f9c2ae800106360ff40168363061a0c9c0d2813f05020eb441382fd06b2034c1a38d65021e140c3c28781058a205458a8263110e003c0f685cb04b2195c1d5830085fb32841d281db0a06098c35383bf0b9a15e437e896d05f90eb62f08262874f034c08743a5808e31121b1c0d9012e14141fe8363027e0a021b1c0d9012e14141fe82631052033e1678735019d0d76167837904490ba61fe813f8bca098a06cc0970fce157400088c3095a328427e84f9027e0c6c2568ca107fa120402d80d9061a0ba4193431983c60a8c58242e984c600b418c81a51296236c149880481b3098c1fe802d00b60c9c17480cb01b2128c0de85e505020d36023837902410ba6131848105d20c662f2828085d312b465082cf16f206140ee81ed0d7e1d14281855b0bf620720b6c4030dfa333a09fc4ad194205b41978359068e0d2c19a834f061a0a0418f8827059e04fa0b6c32707fa120418d802d06b2034c0d0816c84cb243c3c2416d8632043a09fc7350cfa245209ac90d0d3903ce1b180f2822f011c10283670449025e2ae8097050600043f38117026a12c4650830d059e0af4164826306360a040f1802b027e236c281808103f2016409b80a8826b098c25988c306360c34167828103c604fc15e88db026a05b4125c5e3104d08e62c98cd5046314fc0bc84250d0105b60be873502da0df41ac81a1064e150c48d416d8a32151c24885c50d3904d6167828100560a0c09a81f9026d04fe197834d06960ccc413835901e60c7a09ac05b05060b3c140802b015d046e1a5810e822f098c04b828300021f9c08b8281026a12cc24b8ab503c6327c18d8265023625640b687ae826b078c14184b119420c6c01589590f5e2dec1ae8283181a248404085030566236a08bc3ad012e00043f38135074e0b1415c828309662ad424b8c9f0636236c28182650236016c09f81168457012c4a2413f877e1dac57b87b90ffe092c22384510be6101c37486a70c5e192a09ac097058a0eb4141863f00021f9c413813506b2034c09f84b3092e2ad464f831b105e140c132811b00b622140f283bf02da1efc3ef824b060217ec330416d80b62dec057413f81a612d418d88370a0600a40cf886d00b207941df89210ed62bdc3dc8b150ffe092c18084510d5e17f209ac097058a0ae411883ad08760a0c00087e701f2152c02382fd05e60dfc0ed8a87023a0ba40be80cb01ce05240a6813f029606fc0d38439074a1aac0b684b1064e181c26a8ca10b8a1a6436186a711b61b9433786bf0c5a15e409a416d8966125c11c831b105e1a9c46d8503064e1b9413287bb0f461bf408b822b02d908e647c88f5120617641708238875b0d1c1a2834906620d64413828105fb0c7c179c54b008e0bc633e891084bf036402b82fc81e71cd4642409780021f9c04b80f30aba0c6c18684ad19420bc412f8827092607fc0c082630d4e1afc33886eb0cb60bcc39c8327047a0d640248666847b0d3c0d0823c85e7098c24986550b822b942f1828084bf1cd412f849085e3016c2568ca107fa120401682f106b20bcc19381a10642209c39a86530caa18cc13188db0c1220141448502864300b42408ae706331e1440a888704c50bce069873904c6221c408874903ca078c28182810c12376a178c2f1095a328419387390396239a178c105095a32841fe802d09020bcc178817d031e1b9407c8593012a33540bc8425083e146c35383f5063e1eec3be83370ce60b84076826306321f8444342f3904e1cd42a5837d0caa16fc34e42f180b612b46508481005a0bc449e88db04c6201414782890502140c1bc8047192d0bc62bb8ca10b2220b435388090dea169442b8815110e123c24f40f381e6230a12fc5c10ca907fe31787230ca505162a2891a82531ccc2a64127961a3032068cadd1819025e07980010fce15742598497156a327c18d805b023604a41938145012e236c149812701a2099405781ff15ee1ffc12f4265805200b419083590a920ff20ffc8370f660eb41df822d0f760f042518af70ffe1dcc57d80d10526046c41787a3109207fc298816d0b4a1b942c180950256101c0b9844f034e0d1c1ac425f8526046c2b3844d0dca101c04a8bd30d4d034637486fd01a21a9a0ffc6bf106e226c3d983c1075a0efc25187bb0d4608b4281860d03fe1ba437e86510c5e1a9a0ffc769158e046c41787a3092e05b437280ff012a04ac29f8d6f02f619bc30c862f07ea1b34353416d95ee1ffc3b48b6f0526101403e8265089e097c1a283310baa07fa093c293156a327c41b878d00b612cc2bb852b0b22164c19086a70dca02bc37e840700fa1da42b38b1d07820eb4093816c812f2ad464f84b30236016c24b80970c6635bc2bb852b0b22164c35386e50dfa10241fc8321015e1db43b98af715f61ffc2d1844d024a12dc17982f10e890c86013802d06410fe6151829d050224ac2814145993e046c1e187090ab6051446d80970c6635bc2bb85910b26168c35386e515f61024401844d08960a8c1a3828112960d620a2cc9f0ab61c241e1811b106e212402d8293028a159c3728593012a35bc3178d270d4e128c20383f9089a0d643ff80291a9d159e1498207080a2d4a1fcc0f90236164c04a81a702f20fd45a4844c864312a41fe414585261e4c3cb8acf15ee) (q (ReplayFast.packedGroup 6 0x25f614b84288d53228414a88d0885f10bc354497b8bea17e447144f389e6194a4bcc10b16a204f24bac64509e924161e3890492e7077425d4771815e1dc46e7497189f212924b7c1a30eda1dcc3a78afb021e148473d496b8c22181c35d485f90be148428e883690bf169c56088550a4a217a1a9c353087e0d5c16d435386aa0d4c439470b8e1e1c2c155496991661c3c16d496783ca21824b2c5531261256e0df8d028dd7150c2b487290b5e14d465b45098a121ccc3038cb70c96195433c86ea8f0706543c1495983ba1d2240bc0db102d254e03f84011641253e2d2893f89c230320adc29d18cd03d607a815a926f155c6b542f5959e037c2ac80571a4e20fc17a87489267079402c874892630354018848305ed224e57d8893093d24ae02c8c789253151c34c492387ca0c0a068c6f90342020414b80d104fd244627085a4883300dc3a78abf0832043a487cb01110d243602c82891891240e0df857491f30a8402c81e5160923d601482a100b2312246bc2971187020405648a581aa120c01889ce912713642d2488581b6324a43ec3bf0abd21960f78e749093155c56048378346273a33dc67b0e361a52417c3cd0abd20b61e5820e819b065c066461580e20b0c1d4c6150751205e02b8b030f7120260cf80d50fbe1e146bd47e181020a4c606460f8c1e0b142848caa8fbf174c01582a315ee1eb443287cd801a08523dfc5091bc91eee32c81f28f73015c0cc80ae8f67065457547a38a3e0c023cec29d00b200a40cf80d518911e5e384855716921142107c063041d1e3603186668f07018c60f477d853a063422347458a3e07ca2afc0df03ca197461c81f2819b018c2af80cd15ea313a375c2b90c791b960f1895882bb201428e8c78825f057c0ae81ab025d1b76619810e8d5f224c0f946898e4e2d3a333c0d51af61e04567802f078a078409e851d183d198638882a90cb7169427080ac8ca30a1c620462d86f20b3c11344418536110204dc3610135183616289928c17012469640b78e1e02da18cc02b06310e2e0c88816809b01341c5432382060c8a2fec1a5158917660258d188bab1c0436e45b5854237022d9c0291ac90e9e01883a68b2b182c5e74409867a332a092c409024907ae01581ea83af01fc0eb40b1802e02c22c8c33d1c01159e0e589528abb14c46dd455b8a8a3552219c5451aa104060808432837306e468e454d89fa24fa28dc4951265144e0e285b28a17142c5f6449189f2124225dc605113d12de0e58df489470b046d8405180a2372a249c51310f90fe60708aee872717d42ad88208263080c0984321889e2c6418b42fd8a92317402484a9092634b217bcd81021d0ba60218bd082730d0c09c42d7859e061213bc70105ad08ce3028af882731bd4339868882630ab411040b7834a0e5c1ff8b6a812f12d4259400182620d640008097016d034e2ee83fc816f0d6c13185dd0bbe176c1fe8281104e027e24a848719e1000600087e70636230c02d8ab50966025c2ae80d300520ba4186809f0cde0d6c29785350a7a20dc424813902fa06840c98187064e160425186e5016e34742d9809502f21a9c46d86bf07ea188c14b85f50dda229209cc02901a6016c17b82810f3a14f4297849707fa012c25487f709da11f401282630406236c14b8b0503ca140c2ed8138813f1f9c461855d012e000418d84b300b6034c01482e9061a0d6c24b82770dca03fc2c9853f013e08cc17b80af05021db46f4874f063e0cd4087423383420c9c2a185410465027e2c980ff06b60c6c02d80d300520ba41868297013e236c0be809884ef00043f3831b1186025c1ad855d00b6034c014818705ee0a0417e80e902060054010831f066a041c3c28af7015e0a0c15082770a050bf63f3855d00020c6c461809706b6061c17b82810966016c069802905d20c3404f80af0eda1d3c0878ae7065e0cd441382fd063d027e18d835b05ee0a0402d80d300520ba418682970542236c2818203013e012c1fe832102710bde2ef826285d30d1c0cf835b055231220c1c67907f104fe0f283b505ee377c1c94131812e0d6c3ce8130827309f441341318fce00042ae81830262039c09c80f9061a0ff42a4804917460de41be82810bd2209a09cc3c101f20c6c02b8199055204e41fe802d015e2bdc3ff813f09760a040238bbf023a209c197870d08a104e615480f9092a152402484b7023a0cbc22887ff15ee04e425882e9118504e624a84b3015e107c09c4183812e060c1ad879d0a9912ee2a587cc8307025c3f380010aba060c461831b06b612ec2a4879d07f912ee186879d07fa012417444b78e1a1c4437d8827064e333435342e98552016c259849701f212a427684e909ee14fc193866f034a1c4413182e90ee622046e784bb15f6169a174c0f9092e00940fa851b0efa041405780ab00560a044a58cfb11b60c7c03e833101da253a0c1c097096e039c0de80f90306209c2a5837d16520cb41748280830706f41ad8567065a060a2b3c3790bd20a022a6ca1d07f912de25b84a3037a0d3414080f909aa17b441344d58a96248a25bc0f907fa128c2a48049037a046221cc495128910961ff8316883f011c50240b7812a02da1fcc0ff0b290eb63858dcc86c7184c3948b9085fb19f41028bf081b30b244ad400f902a2bdc016800d001e029c26e849e812f) (ReplayFast.packedGroup 6 0x116e241888686af000c01780d5092e0d5c2f685e30fea1fc41348c57011a011427d81a30a2214ac34b893d100e0a34478435786ae000c01780d5096217b42f187f5049e1fc404682d3008a12142aa8bc9030a05f43f7832b8cb20bda052c0a51339097e6a987a8814b000c195802901aa065c24b84b104be0d4c22d82db116609ec0cf854d09fa016c08788af0f0a0a4c4788af70522029403d851088b717b422d85e30fe5116e01480d5092e153427e83250bc61fc413488070872067c00988f10a221a5a192c2a3051e10a212fc003065600a40cb8497096224b4459827b0b0a13f424289bb116a10e42a089770a1e005c00a8013123634e429f84eb0a22071422d846508d217242e2868101c622c4192830b05be22e40f2834f0cba097a4ddc5e104e524b601480d509620d5c2f685e30fe6093c3f8848500b615044bb891b099a05f40f08c1e816318cc27c82bd127a02c429584a890130c2447786bc8eef10a43d988dc8657000c0cb8497065609cc3f987f509de1f4a195c197092e178c13a88b309de178445a4197810e12cc0cb84590d6e09743bb882b1396211c195881f0a0b0d44404432b88b21adc3bb882b1396211c0d0802f01aa097430389cd07ee125424385051662128400b80150a5e24b4087832f067e1ae41958bbb07ea26ec438492d83421e143c48af715f624b443882bd0caa1ba4391827f0d49273635b85e504b9272e12e8d9b0dc11dde12e8df30dc317941fb4197810e065c3bb86e1133926ee315808103f20a3c64e46e18966181c06a8029034226ec13986870f0a1e2457b8afb0bda1fc428289c704d21c3c15189110dc1271e4e3865505060b2405780590999271e374872304fe1a5a4ddc1a10052166c4dd83530bc625a616d8969138126ee0d080290966181c2f089c7065e0d5c1a188b504f2125424385051662040c25080170a5e2eec1958c27084e1d84148863d0dea26ec32749c78c0e00a40d085e101aa043c3c2878915ee2bec29385050bc6271c32a86e90e4609fc14849c785060b24057805909d51fb627080a68eef12cc3f684b30bc2178c4598df311691d0e44e8df3077116b61db8dd507c1065e4ce84b3032e09cc3fa8d9b0fa5065e2598777032e0d4c3a188a50a4e366c2d64743834622846cd85958bc20ee20cbc4b30eee065c2ca85ad0e8612ca2cac0d50966120c45283570baa09d445b8c5705a616520cbc4b30eee065c2f085ad1b3635c41f0499d90e6178c40647778eee1fb613987f31be61f4e2f687f08eef17843a183d11be622fa3a1cd9b0a4d16b62f182748a4f178c45a44938bc20f4216bc5e1076d000e00187e681e30b3c1b68746807b2e5c6458ba1122d000e24985a90f9e1f043f289c70b5a12c424b8003007a06843a187e305f21ddc2aa83550e1e0e5c2f089c110aa0f24013874f111a31745e281f3172a149c3f48dfd016e0a4c1c580f0807b12c416782d703421f8c3e187010cb209dc42a888d139607ca001c7e5139a125c10587410006106c17c875f0fa6010c1688c57011a0d540d1870f018e247c12286750bc20f2401e8ae3178a17045cb87470442245c3f4838303ea186431783ff05de1ac44e8899d021a1fb407581a90ee927463bf874f0f4a2b1c3fe85910d9a112c1c382e2939b0b5c16784b10fc6106c3e185550086315c380865917ea39440ff8775048a1ac409c8b611d0116b625983b30b59272e197834f0e8e07bc3ec49c7938e125c3de822b0b59272630483ba938f12cc3de8df30b5b17841e4436f89fa161424b84b100860b44046836f018e030c48f81c300f21a040f68609077608842d680210a7d14463178b1e89df01144a244938f9e124c3e042318b2608c2249c5e30fad013e62b804f09f6124c27785c1122d143e39c85410a1e23040c085c10a22059a4e2c37b0d35270e2f98cbc9383270428f8db490bb217473d49c186aa36d40f985211a751e5e1e187968d3719e438f869a937f063c3c549bd8cf232d24ddc28301f9040608083d68a4b02b43b6874f157e043c2928886937316ec6d98506936f0dfc28449b585221bec16d41c983922b524d9c41d066e233a4d8c6590cba163a4d6cabb16ed26ae1e3879693370af45dc46e186a225bc10046358cf21c7434985af0cca15d2217c58509fa1ce42a1899b0b6d028e05184e685bb161433c871d0c6a1a4c16e86e10cca10ba2dfc2d31b2e1cd42df49a98cd21e524d3c815130126960ca8b76934716142a18733123a26862d7883b0ae9267e2a187370d3926760cb8b76922b164c04c489f88fe15540d18ac089ff227c47141cd8b0a150c27f81cc8b7f24542df8d8a9337059c42584691239266614183f5075611ca4cbc34706760fec6d983de827704ec46541cd8e6e07342db499585360a3c26884f910e1264e37c870513230a4409d88b6811f023c66943e3865e0d2c1f1854e8f771eec46543e386160f8c1f2857502ce119c2d8498f833e068c45f41358a961cd409a40a38c1205aa050c0a3014209dc2ff8820828b072c0a2498b9316239a0b2c6e90dfa1c241f581651195239e27e873311cd26363848ac0931713f42c281bf0aea04a248cc6790c5e1c6c48c49898a922dd24c3c37d06f21ada4c2c65d07f5260e5b98dce8237035c08d49818cbe035c419497f8c0a05aa27cc63309f224ea329c4f10ca5)))) (q (q (ReplayFast.packedGroup 6 0xc2434f82df07c6133413486970492201c339854087c705240a7830905be06a40be83e309fa16042128851111207cc28f84490fd622b42878e810d9a101c381450f91ca1a2c35983ff0a1d10963d28ac7084a16443668407085516061d1838f117a0e542a0c4030a1f0a1c19044fd8626227434882c708521bcc2aa84151d022b24366449381c615cc03c83ef0d860944239cacd061111260d48149029e0c2416f84251d0216443aa44258d16109435943e38cea19c4359432b8efe2b1c3d283a3071e22f43388403063a31a44e880eb0b0220f43ea40a58912102c3f883b9076e12142aa870f0426232c6e183fb070621f464b841680431a0406a84970962126424180310912154460f81dd0e8e08841c180211b8614fc39e8652807b12c40e080790c120eec2368d3c801f12cc1d9800f08b210342f0880c801f12cc1d9808701aa0294007825d07ee207c2418031007a211c0cf8887102a2afc3c2876d021e2484197839109a100f601e832f06760ba410286b8807b315c168803104ba12cc3038837105600f428581dd03da11c43c184d0801f035425983b30656054c1f187f10fea09a42418355033e16cc08784cd0f0a0b140078c1f00aa015c1d4847907560fcc1f687ef0a5a196436e43e387660f8c1aa859487c7054c06a85e107a20ee40cf810f0f0a1e2457b88951242105c1f183b706a71c3c1a943e38f7e1ba439687ba8657035425982d118ae1e6c374835706561fc4134848300620f8c3f981a31b9a17542bc87ef0e2a1a5a1f1cc5705a212cc303803d0a1607740f684790f0613321abc32f06aa0d0c1748205058d0cae1958c5709661e6c37482d101aa181c2f083b707720d4c0048357108a232c2ab821286af315c3cd86e900862e5c68681ef03010d4e0d189c08657315c259879b0dd2181c48b80430b3600f439081ef03da18f412d832f0bc21d0c0c0c3fb10fa105a052c0d50966021c1678b2b1bd6054c052825d07ee20ac423848308b6068440888a5065e1d1c0ee81ed0e92016426840a582a62cac16780d5014a1fcc3f887f5090606842ea87ef0302130c2648dc3094614b42668ae712661e02052c2cf014a0cac197834f0e8e07bc2f083fa8657054c59580d50c0e178408783b707a21e2457d8895065637846ed84c906a61d146da43538e021bd446583eb094618c420b890d07790cae374872304fe0faa0a9c02900620f42052c0a50342124a052cb2b05ad011602288270502178c13140918c26172a022c045048e09b42f185b8808b000c0488197092e12c440c84590d6e097424280d5005e02944158045103e0d440d18d7b02a61e043a788471aa61ff462b808d09a2144435286fd113e0fdc27c887105d70a34106c407089d011625888191056155422c802f01aa121412e8045108e068402d815302d20fdc4ca8c7918322c1437485f303c205ac16484d082d3116c4028811041a1d220a9c4b11032016c0d0802f01aa09746bd8c490f0a265440a845b07ed011625888191056155422c802f092e315c04682d30a221a940a9804510ce06145fa8bc9018617042e286c10dce05f40e0816b0dde3a04071807908da2bec5ab87890236153a0a9c6e104b9029622c86b701aa065c2588819090a097424b85850a9a13f44388153103e02942f283f7087215040098d390a2213d42e085c90d4a18642038819108e016c0cf828d06a209740fc802f1af6307c3c2874f03c21f243fe84d104c2113c22382290dd20eac12b85b7089216ba0a9c54d10e213f42c284590962206424b8739014a211c1478169065e0d2c2a7815307ee150448d8d39038a17242e280e307c5054e02d802f01aa121412e8887100a20440be8d5302a613420b4c28f04ba07e401780d5090a17941fb89771a6a1342052c25d09de1b82048c091133902860f084e6812302942cd8003032e0284139816904ea00a40d0809106a625a2048c1a101aa12c413d84850baa22dc302805b0052166c397832b065e0d3c1a188b904f2024433583e50ae62bfc175847308ea0a0c0a68b0503ba0c2a195c4b104f6016c0d0802901aa3124141818482d3065c258827b0aaa121413980d5092e315c0468511052219c437a832b004e001401888b510ce13ec5e285c10b8a14c42958025127a13d410488af0c3205a41a982db0346084c20388b706ae143c14182cb0c8a113c27587f910fa2b1c45c86cd07e21a1e34f86bc8a1f101c06380c3029e05440d4806d0d861d84275869f0afa0a1c367435781c622c43c783b107560f043cc8d0b117105a637a84b104f6155424280d505a605a2195c197092e023462b851105221bd41398671096209ec2aa848501aa166c195835305b617840d18213116a043c17b88b7008a13ec3bf87890e9e195c302852b158e2bec3fe893d09ea3a0445786190ec223c420382830d9a112c063869f075606a42b986c28657065c24b808d18ae144414886f5096209ec2aa848501aa0b4c195834304f2040c1ab88b5008a05a60c28bf5116e05a43b04357896209ec2aa848504e6166c24c8551158205f40c582310ec10cae169808d096209ec2aa848504e603542f088b5008a06145e488b702fa0caa050c00301aa12c4017835703421a1c3c287810f122bdc57d85e3106a093c43584850aaa016c6a980af0142029a058c4970962102c62e80b1118d) (q (ReplayFast.packedGroup 6 0x120c02d80110eb636aa224c0cb01b6037c1a68163837a1272051c4b1014603e402382fd02c609a44508313077200b424284490a960dfc5438bbf02fa032c1e9444985fa0ee41c6c2690717178440f4233815e2b04141894082c7028c17e820b096218fc0b1824f0fea20d43f8805b005a21a411986830bdd08ce4a58807052612c4127823304ba1fcc38781a51a81058e051894b05fa011c07c84b102c6152c1bf82f3074a076c5438bbf109605f4065898b0716120c1c688bf118a139432488cd0aaa019c3778824871b120c01683d3096222ec32686d10dde21221c5c4b107a2102c1db83bd082e0f7c1f588cb090a016c2aa83ff02b71bbc2fd815b1036200a0b1c0a305fa011c1198163065e325c1c5838d065e211c1a4833d119e368c20e438d8906252c02380f9092e00b4224805b1b56205455f88570eda0e3414988050152069403d882b19f60cf41c74449805a12c440c88bb118e132c38781a5052601640ae438b865e0fdc1a4833d07f6368c1ef4233808e03e424b85850a8a14fc1198681040a0d9c07d8223023a06fc68042338a8a161461f84b10e4218bc54285af0466240a0b1c0a305fa058c1c584258bc2211a1c5c94b005a0e2c02d8dab102a2afc42b876d071a0a4c05781a507c71784415438d917a0e5c438438b896208362f0881882c7252c023849709620f4420583b707ee0ef42aa8293016e0e2c1ef83d7040a024a051c4b102c6090c106840d086a2034221843f090600b402d80a308ae150c61f854d0b0a1ccc22f85b705260e1e0be8804814712c4221880d034a15544028ac105060a7437480a2841b1a0c105863f041a087e41a8d68841b090c0a980d509620834197821f11420c4c1dc8485070e0f4a10fc32f0486054c1a3833b071a087c1f185430e661e5467e86690afd0f8e24180d5131e0f4c45f841d119e227c33e86690dd21a521e9c05b100a221c141881112b21d1a10fc4b1048612242ce821f0a290e36258824309120f7c1fd821f840a19f40f78669197a087c3238694841b090c0a980d50962083445083130772121444388150f0a043c1c3c17d034222741abc543187e161439985b6841b090c16b854d05ae30fc2a185850e6616dc0be891902a603540878785102a083422d83d0841b0354087874f0ffa1e1440a820d08b60354258848908160fac242805b0de20d5a106c45b077a0fac149820c85af263c0a980d50962043c3c2881505ae0f446d588c485af0354087878915f61e1440a84b109120cac22d82d708161c24242805b06af232c4b98c1e865712c445d8dab076d0b5e258845b1d26102a121c4970485058e2588163086a11644068443087e121402d832b065e0d2419e858d08c607bc102821f11ee088c162840d0912009c27388871b86204416b8874865712c4221805b090a203424b832b08ae08ac2f0840c865712c4221880d0aaa06941cb88570bc22bdc3a9840d0be631741e9845f052602dc055846300f6146a0b1c4b102c6097440c881f108e121402d8029033e0cac19783470676153c35c81ef040a087c47b8283100a0fda195c19f005212c440c805b04ba035408785b318921e142688293102a21c46d584f907ed058e0528163065e0d0c1a78355058e0bfc10281ef11ee165216bc5fb0ac220820b1c0a501aa125c258816311420c4c014848500b60b5c44e822b0b290b5e2588313034215542ea8db518920c54374828312fd058e052849702c60b5c0258c5d12e2170419586e90e1e1bdc325862f07450cae052816305ae012c24b8c5d178a2e544b885c1131e0354195862f0a22193c119809505060d5c3c48803021e113c01488d1080a1c5a1abcafb112a07cc28f865906ad0cae052816305ae012c258849718ba2f145ca89710b82171423e898f01aa135c19580290c9222fc46288d10ce21554203862904260e1c14182c5089e139440087f910fa2d145638e810d9a1c5c2e9838d012a146c20e4387919a029431484070ce2125c02584a90a5614c45e280d5044217643a381f5040a0e0c20e82ef070e042c075871707c61b344548ac716fa1fe42c8844f08960b7c14383ab0612139412c80e3028605240b943e38e2e0bbc26b84b10d3e0e3414384e507de0964361807502a2051c0b9438d8c52101c22783210ffe1f240db8261010a0e343b287d105c50e1e3bf874f13a21e9456387fd0fa21644366844b11360e1c351432b82c60b5c025849718ba2f145ca898f01aa043c3c48afb06560a0c21283e30c9223c44684425874623c445e432b82c6263c06a810f0f1222540f9851f0cba2bec16b804b092e31745e28b9512e2170426b82210c9e07d410286190b4e0caa1f1c4b1072e1934463829311e10d5e2d386ca85af263c1ab870f05ad0d5e0a980d5021e1e2444a84b109120d5c2f081f31b8626120b1c0d5092e30fc2a6822b02a6058c14183570e5a1814325862f0bc20ef41f583d1033e23c20b1cc3f02c60d5e06a85e10962102c46584850ac2084a052c0d5092e135c258824f04d21fd44208485033e0d54014880b021e123c3c28789102a2bec1cb87f30456127c3f8404f81aa003c24b84b100860b4462b808d06de144406380c3123e05f402a803d06ae0084052804f15ca2f1429585c10b8a2e5c3a382211ade2e141c181f50c321ba439e8493111e05440a4814f0d86) (ReplayFast.packedGroup 6 0x317449d40a3814210fc20682a30a8e317463c89190dfa2242050c1a1034a10fa035c03d004218fc005804509621cd409a84fd00d609d446283d1086a233c017848518ba12441a581e3133617044688ce103f20a0c164821504be1392035c0210c7e011409a84fd0e6a12c4217806b076e115c45d88b3075e317401a848500b60d2c0f1899b0e9a22f43d781f9051e0852035c0210c7e011409a84fd0e6a12c4051806b116a09ec439854718ba124402d80290b8a170434e8ce1065e0a0c624406b804218fc02280a3026a12c401580a1088602c428a81f9051e0d2c0f1806b02350286242805b005604d427e873502ca151c62e84910b8a170434e8ce1065e0a0c1648c4901422c120b2c4fd081a0fec0a7c34b0227078c60f40a38e6a05f40d0818f081a1d8c2a38c5d092203fc2c9809502f217142e0869d08aa338201ec021014600f400580210962044c2f2827b05b621cc0cf814e822700b401e84830932008431f800b008a12c42cd811304f60b6c439819f05ae227c222804e8227166c24c84b10226110c189835105ad044e016845b157e1db4408848300b615540f58821087e17cc0d08232807b008400580a3004218fc022813509fa12c42178113117622cc01e83ae826b0dc41084113805a12c4010848308b6204455f876d0bca09ec439805b0aaa068411e400b85fa03e40108497096208642a5800b08160f4445a805b005604d41dc82a302ca0edc61f854d0e66239c4c586250412181402f864b02260aba0b2c4b1081615540d2816518f104d617e84b1081612142a5837d028a1cd46ec8bb70d3a0edc1fd836f0cae037c0f1886080170084051800b0432008425881350bca09ec16d88b3029e05f44734135805a002c24180210962116c4088abf0eda179413d82db00b615540d2823c8017120c10c854b05fa03e401084b106fa051439a8dd9176e04d434e8ba305060b2432b8027001609d446288bf119e13942aa80df03c6019c430400b86fa152c5d180270906002c19583af072a0eee408838781be24ca005c48308b620541b788330196002c1c384d486df12c42aa85570da1086617e80210432149c1fb43618b26331a11ec8210be608ca10cc021035317842f286b6829f120c010804f05460a4c459854d115d028e2f28274809f00b402d8804807b078c22540218042028c10680430a020b4404680c7018600f40be8497123e12c40278957134624746c784b1049209a4406824f0fe61fc43f7852d067615540d4404f8042028c106880d009e0972010c0a3041a010c28082d1011a031c061803d00aa05f424b8511123e12c40108957134624746c7814f081622ec36885150626110c2ab83470353197c498414f85a2363c25884890a0224744d18485029e0ee420683df11960fac1db80d50676100c2b083fb097a197c2948800829f121428082d1123a12c44d1814f113a115c365838f01aa00c42b0833b1262307c32f81dd194e0eba0a7c4850a020b4448e8555029e00c44438ac110221ba441085f31709053e2aa8485087e224443a86fd0b4e2b0442b8855000e1d4c41885f30cbe32f42c64021829e028c10680430a020b4404680c7018600f402a817d092e144448f84b1103e0dbc35286b91056116433b833b00420fdc4338bc50b8a17045cb874704422e14438838303ea1cf4249888f03521344373828701d62532106c501092e0234288804305a2030c48f80c7096206ec1068079074a1a020a7c0a300861404168808d018e030c01e817d092e144448f84b10d060dbc340820d009e10fc2318457112217842068867178a17142e08b970e8e2e1422f83830e7a124c44781510352053c27387630d860a1c2be869f08110836280804305a2023406180c7092e12c407c81bb00f21a3c64b84f11d0507fe0d085d482731c9c3328605097605ac10c8b891095028e25880a3059e06140678139049e1fd43f7825d090a016c2b0865903fe203406a802910c220fc0ee878101e214b40f28ae7099a068430483bb0e721fca0ffc0cf04ba0b3c0c287ef0cb212c4127856100b6121402382fd0c5a1fc40ee81ef005a112443041398146033c1678185092e12c424e820d0b2203c43a384fd06c208f4467841d07a210d442388c5119a197462e822b090a15840ff88bf107e19244458138847b0b3c0c280cf0b221d1c1b080f1092e12c42a0840b088620643688515045619642ce88bb0cea1c0411e4541890a033c1678185092e1644078874709fa0cbc2a0845907ee1b042a780290456158432f882b03420bda2a0c2cf030a033c2c88747065e03c427e805b090a16542b08659107e20c444585410dd205ac2f9881c8b2b0b3c3a3836101e2061424b88751196163c3648c5d0456197433a81ff0d961ad437a823c8b23125c2e481ed03de170c0b586e90b0210341fb88cb082e0fec1e6834f0abd160602589708a8326c40f9420d893a028c0678425019e12c4106805b005a12c424c84890906033c16781851b5620443ad850f01e219b42e585f30c12208429085610896238c0f2858e8a1f07740f7801109fb035406f858c893b028c06782cf030a011c1bc82fd0c5a045c69e81dd03de170c0b586e9089213f4287844b07ee105c1ef88cb093a0fea287c84709ca1074466849d119d13f62588819099616743688515093b0cdc417444b805a))) (q (ReplayFast.packedGroup 6 0x150c399835705b60b2c2d7883b02fa13ac2a988b10aea0f1425d81dd041d02ce010800b092e18fc07b804512ae01a445a88730062120c04685010a220a44258827b0aaa221c40888150f0a02cc560810d0dfa0b6a059c4b104f61554280817d0346031416d40698016125c010863f01ee01144ab850109621794206840b005e121405983b70a9a10bc4d1873305060b2c41d8141082e01a41f040b38016125c010863f01ee01144ab84b10bca102c242840d005e035404685010a220fac244813f028a0ee437e8351021e1e043c48d5315f6105c0598609007a05920a2c5e5027e002c24b80210c7e03dc0228957081a12c42058485005e14046cb81350c1205940338416827f002c24b80210c7e03dc0228957081a035404685010a220fac0be81a303160ee41eb82d31b2e16fc09a80ff0b261cc40b9836102f20614304832f07f6232409183df07ea232c095c41705c21a8409f4129865e0d441a2845713521632086c0210c7e03dc022800b011a14046cb85bf026a03142f9832f09fa0704410810f00ca122a062c2d31b2e03142f98055104103de005802105fa01e407b88b50bc21ada07bc021001601e417e85e5015b178c1fb40a3811a03e424b8041004a1534056820880f3023407c84970082009428084b10a96028c0dd80ed041218cc676868f00f103b62a5836b0cfa2c4c07b40ad808203e42a283231725028e02080c716720afc104406b88061b4a01ec66903e1002e01e800b004212c41398269049e1fd401582a300b601ac40680d5033e0d44624406b8016135c420880b091e20e443687f50962093c02d8485004209cc01e8269054600ac31f82fd0fe201ac12e80a30fe630fc2a6858511ce262c48e812902fa1ab416a8553183208dc2ff40a3890a00ac40981ea80d70bf43e9403d80160084258863f04e6093c3fa802b090a016c01e8045101a10bc09a80d50fe614b40d0814e807b135c420880b091e12c4127805b090a0084139802b0c7e0bf40a287f10fe6155424f8811104217cc01e825d0e6a04d40b5852d0592037c49984cc807b12c4127802b090a135c420880b091e127c55f876d102a215c40787a500b615544088821107221b401e8277088217fa01ec0f9020a21043bd817d031e1e2c076859318d602541b08179100e33ac12483f503ee1a5c33983410639002e0108497096218fc0058045007a01ac051827511420f4421a802f06a2151c62e8491095224642e485c50b82005432480ad117e15342c2873306ae1de446088a70c4a234429f85af02fa0a0c16a8619083a0e040fc84070cde08dc1778233055e06b408680eb0e2d02b606a835109622314242802f03461bf408787810e9e354c3fe84e509f20bac46840a380d600f4010863f0016011424b84b1014622d413d82db10e6151c62e84910952016c014819f123217242e285c1002a0a4405680b1116615342c2873306ae1de446088a70c4a22bc29f85af065e0b5430c82790702101c337823703fa0bbc11982af035a043407587608163067c2aa86fd18f102b614182930c9e18cc45740a380d600f4010863f0016011424b84b10162028c108825f015a102c45d831318ba12444a2854d0b0a1ccc1ab89190b9217142e08015118e16bc3268779118218940fc8629080e0b541c08c9d046601f40d68724815b008431f800b008a00f403580a304be02c4108823d0056125c258848500b604ac61f854d0b0a1ccc1ab89190b5e050424889450b9217142e080150ef21a4c46088a70c4a0cbc33782d50c320e0411b82ef04660fb40d6836302a2053412b830904520b7c0bd81d303f20b8c20382610f961f1c5bd8b7d015a0c5c03e875485c71acc39d8401055e03ac08641d391b21a2c21586f103f6100c190417b88521a4416386f303f2105416b80eb0efe04320a0c0d5096212241dc83bd06a207e410c81dd03c2078c20b8cbf07f504ae02d80210c7e002c022803d00d6028c12f80b1042208f406a802b092e22741db835118ba124425489190b9217142e08013002a0e8c09586e90e4e1b2c0a088bd09f20e540f083c70bf6241a0a0c6e900b61214015849703f2101c3148219089e07840f187ff10020e541d78af70f921d5c0568261121201f4114849b0e560fb42c9897504a104ae31f804512320e8c44e8351096205ac325869d0d26186427886330cde19f445e82d5071e0e040fc8407046e0bbc157810d01d61cac09581d307da0b5c3fc844f0de21b2c36f86bd02a205040a686ab04ae05ec1cd830885af0fb45b787a504c20c5c11482df04ae0524184412b82f205cc21b839d02560e6403a8256855f1e143bf874f0f921e943fe8261062e111c1c2822d0f6a0b8a12fc5470a860eda11ec63f008a125c258843f08ae10342a18c3f0a9a16146c2873306ae246422f85c90b8a17042d7816b0d3a1a4c44881f9080e0b54197866f0cfa118c1c0823307da05342b6830910ea0b7c3788320846715d403a80e307de202412b42198e9a1ebc10a421182fa0d5c44e819f08ad028e010863f008a02c401584b10142028c221840b062603542a38c5d06a22464087864d0e9e1bf43fe844f024a101c39288c70b2624f2051c0210c7e011401580b100b60284057876b0aaa12140518c7901aa1ba4624883f065e0cfc1a886571b5e0b1a058c32505460a6c31983b9112e) (q (ReplayFast.packedGroup 6 0x6640c683e11a1e0f5a07acc3f1a1d0366009800b0966021c0598b1b01b21fd413987f1054606940158483025614b407a880d01aa0d4420c810f0eda1e14097c815007104ae00584b316361fc4241802b034a0a8c30380df03c60d1418c88170f2e016423c87ef099a1c9c332856f1a1103d62a5800b010e19a41bb884b0d3a1fbc374855701fa31e43c5805701ea11e206cc00b096602cc58d801301b20f4445a812b0a0a1032095c54b005606940058087054612cc58d812f07f619a41bb812b0d3a0f8437489ae825f06940058087054612cc58d83450fbe1e5c42b88cb02ae1c9c3328e5d07d504ae2a5866906ee1a7407a86e901fa0f5a06cc0b30026002c04384830076221c40a88570bca09d40d28035116e1c9c3328157052219e472e869510e60cbc4524079834a068c21a40358aae2632009c00b0966004c6cd8079006902b608c811f06ee039a03cc00b0966366c6f880ad001612cc6f88079001612cc6f881a88027002c259801301b209d43fa88bf1be6046e2f283d081b3004c00584b301b209a416d85e50e85036600584b30c0e02cc58d813501b2046c1db88b50fe216b41fd840d187e321c655802b0326015c0f1834b07be0a0c05781fb026d046e05980d9001612cc30384830076046c13988731166375461f8cab11620a0c0c9812380ae201208dc00b026a12cc30385e5101a1fcc29680d51baa30fc655834b08f20a0c0c980571891036600584b3163603643f988b301e717941db40d9987e159a009c00b096602cc58d801304ea0f442f287f48027002c25980b31636004c01ac269006a0ee2009c00b010e12cc58d8607026a1cd408d88b507f600ac06f81e300260364206834b021e1e143c48af715f604a41de82bd19520fac2bc81110cfe232c2ac86651b260f8206cc00b010e04d41fd87f10e6a152c079837d19b21a6c34e8bb707be19bc1f58657119607ec19985790c4e155c37785a310ae215442887ad0fb62b1c10a830113321b4a009c00b09662c6c0be81a1031e066c2068735026a002c25980f90c16152c079837d09aa2c8c45a83fb07ae0f8466c869b0d3a2edc1ef80cb002614d41f585c711960ccc05a884302f20364464812307ea04aa08dc735026a002c2598483007604fc09c811b04e622e4439804501be2294408832f066a0bd44998279116213ac33e80d90b8e1a5208dc13501ca120c00580870966181c2f2852d101a037c0f1834b0236307c3c2878900aa016402b8af715f6133423c8129138e0b241f38255100e1314117812e827304fc2418735026a152c1be81390d361a745db81bd0cae050402285e5102222e417a88b0828311e434b87ef0dde221209fc17d034204e443985e5101904e62418735026a002c04384b301f2152c26a837d0d36032c073869d176e195c2e380d90272204442980450d2e04443f74139907e155c47189330b1d02ce00581970c1602cc056c8b5015a1fc2094c0811ae5043632e8300818b016444b40b3835201e60598272807700b40198274806b179416d400b801612c43f1810d092e00d44ab850100161f0425883c900761ef44d182d100c317943eb403b8016018417c810d092e00d44ab83c908fe12c4244803b041a0b4409c87e51b1e1f0c3ec865f01ae031201dc00b0f82018417c80350a02125c04685110d621bf4086895707921f5c03c87e50076227a030c10d092e00d44ab800b0f820f2423f8501019e07346bb813505a61f5c3de87e50fb224742aa803b1b56269c3e14035801612c43f1810d001612c420d814105f205143de8c3f0a9a16142a1873306ae1fa42d7817d0526154c01a8243139212241e484d3027211fc030898b0f861f942fd8037183100d600587c1021a12c420d81450f7a150c61f89190d6215343f4862902820be420382930e6616142d783570e821e7c24b87d703f204fc09487e5006a17941e48d85128a17242e285c1002a1e543498cab0c4a19bc16a8245070208dc11982ef05ae07a43d38214827f002c09f87c0828b002c3e0814105f204342588555034a05143f2815b0fae090c24483c9027211fc01b898d0f85056e00581450fca050417c81a50aaa0434151803506a2056c1e48c5d0a8e246435886fd016239ec0308afb09a6200c27c844f080e1fa20adc00b029f17943e0414580161f040a082f9034a155408684b105fa12241e4847f0bca1f5c4a583a503b604e43f484d30d621f0c203806102b50506086800b0f8212c4067842f026a1f5c3de87d90aaa05043f2803503420d2c08d87850f121eb440a8afb1b5619fc1e4857718ba124449e85c10fd233840fc81df0592134a0a0c00b0f82043406787d7027f0bf42f283c8821b002c31f800305fa1f041e480f78bc21f3a062c5610e12068c62140a38062227a034c485009d0116016845a8043305c443400b8042002c03480450fe2028c1394045892e18fc17e89570089028e06280690016140401084b10c7e093c3f980a3008a203421789a30e660d5c13482cb107605f409484cd08f2019c33340c58066120c034800b0a02008426b84b1049e21042aa880b091e127c408881510ae031403c880d01aa354c26682cb0c1233840b582690dd239ea062c069016717b412e4069801614040108497096218fc07b804512ae122403488b510e6120c06a8031016622cc2c2842f1346) (ReplayFast.packedGroup 6 0x3e4259860703da325c05982210caa193c422801d00461ba431e86d90dae1b6c29f811502f2109424181a5005a03f401a86e281b3004406c810d821a139414984de821b0a7414388d081b3004c005804709060044259860703da325c05983730caa211433686e90b96133c1d48253046a0f6c06c8559033a048456040d988ee0a4c46e40118026002c02384b30766021c00887f504d21fc401683790c5a34f45f3848303de1334403852d00b2020414480df12663562008c0130016011c07c84b307660044067837f074a2a1c1dc88a1112e096c019817d090600b401dc05910090046009800b008e03e425983b3010e00441e883f707720b3c1bc862d06ba394469e8be703ba07bc0fa801d07be105c1de83fb17460164040862b0512037c32e83370a5600ec10380ab07ae05f4675873107d6232437a83b50abd00ee3b4876b0eda2dbc58a888d04ce0c040f983f5075639ba008c0130016021c086801105060362008c10d0076002c0098047096602cc00881210906221c408812506f20dcc4508897070e0bfa092c483044e07740918425110e204402c88050e9205f40bb410d8906004c023820304b62e541ae837303da228444b82ff005a0eec02240118016004c08b803b008e12cc00880b3021a04860168424821b00cc1bc8483110e2044241822703ba07bc091810d0196036c06f812102c60bfa086cb150e92016411d8847021a233a091c5e109a102ce26484c30c0e07b464b83a904a6172c1b9823507ba19b2008c48300260cbc1138c9703ba07bc059802d008a1d6c09180590512004406f88d48247134427183370b1502ce4d988468077002c0438013007602cc15c80d9859e0b1421488a1112e0204016804500b23452059c00b0026011c25986070caa193c059800b0026096c31e8723071500ee009800b008e12cc30382830caa193c01d80b386f20e2a01dc0130016096c64b863d0e4600ce45084290512225a009c00b0966181c01d850d1b3602cc01988b5002622cc2a1873319562b540e4864b057e05f4439863d0cf2161c65b86930b5e0cbc32b89648027002c259803b1b3600cc45a848304e602cc00980d910e6035401881a3106e00d4197833b116e09e4076c7270cca36ba06cc00b0966366c04388b504e6123428680ed04f2036414182bf115e18ac09281af0ec215ec0418122824b09cc31580410a9603e4056806f1af203043b0807b0af6048e722813881b3002c04380ed04f212cc139850d0c0e1a14327865511621864374871b19220a4442885790cee100c3ae40338166002c259803b0a1a004c30380d9024620341a880330fe632ac56a81c3059605f423c878d099900ce00584b30076366c04381230fe20364406801306a2035401984830166143430381a31af61e143c08789102a2c5457d849f02ae136434b88fd0b3e1c6c384851f0ab219543f7847905961a242668c130a59048e06c80b3001612cc01d8d9b0a1a004c30381230bca0edc2068cab15aa070c1a882cb02fa0f843c6841682470364059800b096600ec6cd850d0026179420680d5005e0d440d18d7b0f0a1e243d68afb01e60a0c15f82cb077a105c0fc81e1042903ce00584b30c0e247432a88cb0dd20f5206cc0b3001612cc01d8d9b0a1a004c3038087008203b40e480d90fe21fcc1248483067203cc0be81af03761e2c23c857b0802156406d859f10aa2bec41888030cae048c22781250dd2397434b412385320a342668c1d100d03ce00584b30076366c06c87f1006602cc07682490c0e14340e487f30082152c07c8013015a242c045806f0d0a14b44038d790596078c3c584cd03220efc3d540d9801612cc303803b0a1a02cc0e48d9b01e6002c059803b01da01042598d9b0a1a004c04385e507be0ce406c817d035e06ec1eb83e10802036c09181370ffe20043e487570b9a04e41de82bf19da247402a8909119504e6041892e826f002c259850d0c0e113c22386e9078a1954165841682470a641468417183a0ef206cc00b010e03b42598d9b07be0ce40fd80410a9603e428680ad12160364045806f0d0a0fec1de8d7901820b2c31583ff07ae01ec20b826703220efc3e48cee82372b1c634408b81160afc06340d985060a641468b09018e01c404584de8077004c00584b30c0e021c06c80b31636046c1398275116a22cc241803b187e32ac141812310e6067c4438805157e01643b684eb181a0acc04088ae8247002c259860701b2046c4598c3f016632ac141854304ea2c6c45a803b090609cc009895b026e048c458411b801612cc0598b1b01b2004c043813900a6046c3fa87f1101a0a8c015848301aa067c1a8810f0f0a04be57b812e8237002c2598b1b0236002c2598b1b0c0e0a8c015813f028203cc61f85430e6632ac32585e5081a0f8406a835100ae1ee43ce876b082e2b3c1598909027618f20a0c199033e122a09fc00b09662c6c30380f3187e150c3998cab0ad6192c2d785870a6614dc31e827104de009209cc00b096602cc58d80d90026152c09c87f50fe21fcc241895b08f2066402b80db063214b433483770f2904e6059800b09662c6c06c80130236152c00584b316360a8c01585e5076e30fc4ad812b07c2015c3dc80db0ed61db45678ad1121204e446583fb06ee1baa09cc02b05461b9209bc199031a22c468787608257))))) (q (q (q (ReplayFast.packedGroup 6 0xcc00e80a906e60cbc0e880ed1146008c44b82ff0796157a054c0f90066045c0218b930e8e22743f9838f072a20ac0f7833d10fa0eba019cd8f0099007600584830022004c25981d1007614343cd86e9006600741b980a90a5a11e412e865d033a2212054c1230bc211c42ac819d01b60f14648806315e900ee28680710c19007601984830016004c00882d1022e12cc0e8850d0f361ba4021860705d20e443a3825b003a27ac0f78845018605f402a803b0a5a11e412e87ef01be159201dc0a90906048c01d80c510e2153c36082870f2d03162ea887d0b1d02a605486b90662153a054c349067a15fa01dc4830a42001c56040338016004c00884b31bd60e32008c00b0966004c1d98011006602a4007803b07a20edc20685090c1e0354014819f065e358c20b403b8026002c054800f0066004425983b30c0e120c01d8435117e03540a98c3f0a12183c2a1873319560cbc1ba84e50c960ae446781e50c7a1e0c2c384770ad616ba01dc013001602a40078033002212cc01d832f018a20343f980d50b66183c26640c58026002c04380a9001e00ec1b48375065e00b42418033002212cc30380b308ae16342318c3f0c1e1ccc65580df09ce192c14182b91266186422f87c5010224ba059c02d0906293201dc00b005a120c00980a9001e00cc00884b30a120e4422b87f3072a067c14e803a815300cc008800b0966004c1d980a907a20edc05989b707ed02ce00584b300260ecc0238c3f0166105c14e812b018a0cbc1b3837307be0fec06f865d03ca0efc4b183010dd21f6c67c87fd0ca20ef2062c00b010e12cc00983b3008e30fc0598417053a15143f880f904b6047c08e83bd037e06cc040862b07c2039c1eb83c503de101411181f5040a099c1ef87c9067a1ffc3be40a98022004c00584b3015222fc06289b7108d031605485e10fe902a60088013001612cc05487f3136e002c05484b30026011c00887f3187e02cc2668059005a120c019825d018a0cbc1b9852d01be19740f28100818b00cc0058087015212cc009804700221fcc61f80b3099a0a742a288410ef600b407c810504b603cc08f80c5100e136c26e84d902fa06fc0d9876915ee11e43c58b1d0ffe0f14202816f0efa327418880ee8167181c67940a98016021c009804701f200cc00884b301520dfc17983a5150e142412d817d117a0e3c08680810c560ffc56b40a98026011c0198011016603d41018b9503ba02a2080c3bf0fb902a6016848301f2221c4088abf0eda048c14e805912421d24054817d019601ec64d811881eb002c043848d005a120c24f800b010e00cc00880b3021a00b42598abf0eda1ee40918059124202a40c680810e0622f407a88dc8167002c00980470966181c0f682c5172a02cc6f2864f0c7a1c841f140f38016021c01684830026011c07c803300220e4412d810d102603163dc80c500b22484054817d0102047c2a288bc818b0e5446f8545037e047a019c0110026002c25980ed01e60404241802d0066003c067889d087e142430780d5110e0dd444b881112660bfa019c011020203b406280328203002c259801307661d0c59583b681e70044009800b0966228459588be81db004c00584b304d22cac3f940c58026002c25980cf06fe142444e403380221784011c013001612cc40f8b2b1055004600584b300260ecc0438011001e008c03c803307a2103406a8029018a105c2d98921065e0d1c19d877307f60f7c57d866902ae19ec1f540c58052035400580870966004c1d981ed058a0e441978375021e0fec3c48afb01e6055c26183eb097623a446583bd05261e5a019c00b0022004c0078683041618fc10f800b0906004401180790026003c25983b3006610d40a988a5006a0cbc19d88cd01da1072019c00b010e004401180790026003c2598607005a011440a8abf10ae1db40ab892100660ae4654889111ca0e7c45240338016021c008802300f200b40228abf0eda2484009800f00660e4408688c309bd00ce1978369114a118c22f83ff03fa020431582931939008e0058013010e004400780cf09660ecc21f82690772228406a80290342120c4528045065e204455f876d00460ae43a381dd03da03143a44023914210a40408c0d050628c40194011801612cc00983b30416021c31f80470022008c3fa88350fe2069401688690906040406c870f0bdd040600584b300260ecc04387f1005a248426681ed172a1f8440340d98eda1dcc55f889280470044009800b008e12cc1d9808700460f440d280d907ee076c2a5837f05e60e941f5884b04b60f7c20b86fd0af219dc465890507790366009800b008e12cc1d980870e1e03641de825b172a0cbc1b981ed0301036638781a5010218ac1498c0d0ed21dcc5b78afb125e055c2d283df07d615ec10283670201008e00880130016011c07c80870046076c2a5837f05e60e94543884b04b605f408680d911a2139420e8649119a1bf42bc867712090366241802d100a00d402c88e280470044009800b008e021c08a802304b62e54197837303da049409080d8824b211c27288cf0e1e21f2090c29d0245045600580870022004c14182c5084a036624181a5005a01144028815157e016442b876d09a21c3c32d402380220364011842509060694016880500b2048a011c0d90016004c0438011008e) (ReplayFast.packedGroup 6 0x31543734101800616e408a810c81d301bc259801d000603a408d84b3024604044698043059a39442ed80030c0210442dd8343114904062ed80870966048c001860108460354014810108221254243804b15ca1fdc29d84c9098e04ac08781250f0a1e043c4870115ee2bec35d84a310ca12e428380591266029c28e8e708257000c197834317ce026c2dd41259b6a043c28f86ae820300a406a8003090622940ff8101065e0d0c1a7896b0d76154c2dd850703de19ac1f2892305ce086a091c5db0243045404740e9800603a408dc5db0555045624a841e81d305f4074811500860b345ce80890bb6000c300818b0da9045607485db0223000c30081a1084503ce166828481d3176c079408f800603b2037c01d0b3612c424b806f1032207c2aa8111022a116406a811b108e023402182cd123e1ae404783f717fa2f1461a8ae301861d1c0e081b50b8a170402a832f08da0db4230857308e21b9c2a786c501d61b041e78978811f035400185b9096220642aa84850062221c56088150df21e14352810901d203ac04786e68237035400185b90aaa1214014805b0b6a13440f6811907ee012c69e8131065e21c414b8c488233016c0148555090a221c0348ac11022190441041158222000c2dc84b1008e252c4388115022f00ec0864115800616e440c8555090a211c02d8297022a06f40d880750dce081c3b58821072617e436084a309a10456105898701f212146a2804f07ed04462cd817d02221164054818b011a010c61a86e717fa1544064411182fa000c2dc820b01f2011c4c38d45021b17741fb406f8bb601ba082c153086a00b420640f781ee10d40c5871681ef063c0d087628193125c07f8095047101be00e806f00060aac30080f70192108c1668043011a035425880030b2e155424284970b36175435d810508222ff461a80c3094a2f140e08df70b8a1704113857308da1b12082c0d500620402064c0030c02035425885970aaa1214014805b0baa1aec0808411020a1ba437a86210222141c1b681ef07ca19ac086830b11ee248c071814d040a032417641118cba0d3c17b410d86da07bc33584751246109c21082ec820b00a42d38db518f22bec19782830a1e1d1a080c8871582204440a883f0f0a213207bc0030c02125c2cd817d0342062c21186d5011a010c61a80ff011e2ff42a8823080df176c03740f5860623bc36140ef805a2b0206dc09519d600da037c94b008e03e424b84b100060aac2cb842d06f212142aa80f301b6023416681c7186a254447f8b4109d2032c2dd806f0baa19d436a86bb082637dc23d86e90e32169c31088510afa046a06dc0f30962000c2cb848506f2252c21680470b36108c07781bd0ae601d423580db0baa1aec25184b90512013c2088dbd1312119423785c50b821b12077c00306f2011c07c80ee81e7000c1bc804701f205f4077cd4501db1784208406f90861cc40a1812c803b000c00e806f048d035e12c84ea80df01bc13940cf805600bc21a40a181422282066c0ff1229031620681a107a102a622c81a1108d022e4df87f480df17a412e401d8006007400185e300c7177c2dc406185da0e8412b403b8082125c2a484fa806f18e46b7402380060a9c147842c803b09b42ed86b68027085c4288156802307bc1b98746801f120c0b4400b86ca19f465a4003801e18fc00980030022002c2598b1b0791004e008800f0016182c1e44011801e002c25987c100221ef4009801d0836244c030401d8016021c007801d05f212cc30380110f7a30fc0098cab05061f0401187e5033e00dc2f287d70a120ae419787e901021492011c00b001e12cc00887bd00261f042f289b70fad007600584b3001e00443de87c116560182009c00f01ee1f02008c00b0966181c043800f0f8218fc00e80030fca004420d850d1be20be40d180130fae1e6c1688917008600ec374871b1b1e186431e84d30d621f6404583bf0af233fc4b682448023003c00e87e50c7e000c3e081a1006e004c3eb80cf05f20044197837510be1f6438480d70f8620dc23e8523097607740f686dd077e134a008c00b010e003c31f801d0006004c3eb80cf05f21f9401b81a10f820e44269829d0046106442f89ab10aa1ba43e18dc70021008e005800f0c7e007400180130fae033c17c87e5006e068425986070f820d1c19d87d9048a19a465e867d08fa1a5401a87270f85007600787c100261f5c07b800b010e003c3e080cf03b6152c1bf82f305f21ac400882450dfa15e431384030cee2bf2009c00f029d0046007800b010e212c3e181110d621c6c5de400f8016021c259860700260ecc008850d1bd61e6c168891700861ba430c803b003a003c489891d0e36363c31e88fb172e022c12d805500de07740be8cff065e008c1dc840d07c2105c1db88cb07d60f142bc80cc8047120c01180a908ad008e241802300c62034054c0d511d9018e452846309ce21d4448858d078e15e44b6402384d2229421f401d801612cc0098011007614343cd86e9008637ac1d980f903a2007420b83b907c2036c1e2806300460edc2ad80e702a9008e2ac819d15ea324200ec00b0026004416880f9006612cc0e8803b0a1a1e6c37480431bd60074054832f06e6039c0118155072a20ac1d7887d0fe5008e009800b002212cc6f582d10a1a1e6c374803b01f2)) (q (ReplayFast.packedGroup 6 0x180403986e9014a002e01780d5090a0024001805b0342003c2088547001637642dd8507067e044a007c1a100b600bc06a8dab001e1d2a039c0030c0203542aa8485092e002403980a58846255c04cc5e5082101ce017805b0342169c42b88550ea21d3c53f406f8506000c2cb84b3001235dc2a5837d08461a6c011829b0c42093425c86d5031e15f403786ef176e1aea037c003001235dc211805b06fa152c07c8555090a125c2d188eb10ae10443a98049065a17cc5ba84a9174606f42e480731a5d002600487c100121f3c00485db0077000c2d4401d892e15240248e0719610026004806304ba007401d806f04e6026405487f2813301bc13984b1010e018c38680990fe2234c24a841f0fea01e440682a901aa0d5401483ad12de24fa037c5e900c500ee004801d04ba018c259849700de00ec09187f2807712cc24b824f00c61c342aa80990fe2012c05287f5011a00ec5fe891f101a2f141248355034639ec5cb8afb100e200c1ff8934814b02643f8804b00c6125c21d809d00b60aa41cb80a510ae203457b894b0a9202ac40380b7049101be004810a80c7000c12340098012000c03785b900c61adc064811b1055032603780630d6e000c2dc80090192040442340c9801212c4043800300de16e400e871100c61adc15481a50bba0fdc24a841f08b2035401480c9021e25bc3c4810d95f60212064c06f0012125403186b7083e1164025801d065e0d1c19d854f1b461ae204dcb4516f60212031c00300c601be004806f0192026a07dc4e7183a117a045c2c3082d01be004801d0136176c0374085834a253a037c0030b560484300835506a61784014841111a6108a004c0030966125c00485b900de20ac042884709de0432042c009010a1164037882b1032000c2dc84b3092e0074154819f00d20fdc115808a810b000c00485b900de20ac028810c80df002440c8485000616e42598497003a1c442aa8dd309a201bc0f6808508b2028c0d18e7b07ee2bec0258803026221c414a808f108e0234161891f044e1ae41978c98811f00a40ba40858012000c2dc84b3010a045c4234085800600242dc84b300de252c438861f003a0a5402380f91032121438885551ba613440f68497013a069403483f70a92262425485c109da009467d81f50d720ffc64e807d0dce169c42b8afb0f92200c130844f089a08a419783ab04ae35140d3807480df000c00485b91032155400e87110d6e01bc22c80d5005e068c1a8885c80df002403788470d6e12cc01d86e080df000c00485b9003a1adc15288190aaa1c4402d81a5005631e2004c09b0012176c04784b28013000c09585db003a12cc04d806f01f617840038009004e125c26b843b000616ac21184110e161554046803b17fa13ec48f84a5178a1804298852b0b7617142e08b9706aa068c0128d6f0cea10b410981f50c3218e41ff86bb0d8e049459f844f01d61ffc40087c9168a099c2d080850b061d9c427412580062e5c21684b3092e023448f801d08760a0c1438747018612e41c1806d07de15cc07182510d8623bc18440fb80de026c00e85db01f504564a583bd0076234207dc4b3092e10ec00185ab08461c2c021808d123e16ec19e85e1082200ec30080d503460492055c0fb123e05f403d80aa80df026c259811500dd04ae2ed8596822b176c047c4970456023a037c09b003a01bc0138029005a176c2598497000616ac2cb86010822252c2a4842d095213b428d85bb016f0cf405b406f813600742ed843b000616ac2cb870b034a12142aa805b18f22b0414e8293082212e4216804b03da04c200ec01d00de097408a8003048e1fcc09580a9992a02a2095c003048e12cc24b8123845602a208ac06f0217097400182470bd209ca037c01d000601bc2dc882b0216045435b811b992a043208ac00300c5042e00185b90966125c085822b0219042e00185b90117177c35b406f803a022c03740ed97f6142c5f988a302fe1bca074c04317cd022e04d808b0193176c64a808e80df0074037809a816b16d420b409b8bb6000c2f1826c8117000c2ed85aa80df176c2598497000616ac11580ec80a3012421c401d803a01bc12e82690116000c1238051096602643f888d3092a121c20f804b0fea2b943fb853b101a132426380d50246133447a832f06862f9c04d82488133000c2f3824680a3000c12384b1092e093c2aa8df910ae21543a785e70fe2012c02887f5011a00ec5fe891f101a30d412480d5068606d408580eb0f15014602584850006091c02d87530bf213340288d3d101a0cbc06a8029021d022e0be8099095a093c0458043059a2e744f58089044a1e2c1bc818b1019022e0be87f50116066c0d080ff08f220345948c8f008e04541a6852b0a5e13341fc87f1019602d46f4852d090600b43db82490cba0cdc170895c8133000c123817d010e02640468043186a2ff4054c5e70fe102660be859b00061fd404581a101fe164c04c80c9101a036c2a4851680df0074001806f096603a42dc881f01520406469810c8153021c259810108b2035405480030b721874423802902360fdc24a848700962b943fb853b0992131c09184d111ea0164150832f015e2f9c3b6887101361d3c04086b9021207f41878c9c824707b4160813116b9046e00185dd0b7102a60be810108b202a40c58043059a) (q (ReplayFast.packedGroup 6 0xb841c98ac70f3222dc36683dd0d0d018600484b3092e152c07c89250162002c00182db0d220b1c1bf894b177e02dc480861b0d3a10a416c873f082a327403e80610de5010600484b3092e152c07c89250162002c00188b507720fac28b894b05e6186c1de863907be07f41ff8c9d00f601f46b7859307ad009e004854b01f2002c2428683130e35dc013804100920cb45db8ba31bb211bc0088275116e016c2fa839310ee1ba46e740418012152c07c8003091222d400c827d008e185c65e8ba2804f00246bb84b3092e152c07c8925001601a40528026801f002425984970a9603e4492800b0aaa1214058817d016e0a4437c806f05b6374c0d2819109d609d43b0808d0082024c0078b3905620822037c17d00121a0c03740c1801212cc24b854b01f22494058800b0506030406480ad01c6040406b8957006622d206bc555090a22846e980d682030aa414b82db129610a2071c5dd0015035e00482751b0e1392064c283001212cc24b854b01f224940058683130e35dc0648027019a01241968ba307f210f40088dd900ea17242e0827508ce0a8406b40cd801222d41e8827d0542105a013c4990912009a064c0090dd21be40118290804f00246bb8683130e152c07c8555090a169c5608857004e001401687531746270c13a40c1816212cc004868302fa0304037c987065a01ba060c00901f205f405b82830966125c2a589250016155424280ad05b6374c154819d09d609d4458808d0082304205bc047150d01be0be80090a9603e40018b291aee09d428b818f00de1d82058c5df001502b637c87110d2102860d183b880f301e405040a58df21922036c009081a255c21a406582fa033407b400f817e01b4056400b8966125c0018597090a002c155800f0b0a02c430080d500ca09b41158411006202940558423011a010c48f85bb0676273c5fd80090a86000c0be8189032a16c406086d508d6051c07f8de28157067c03440a5800602c430084970012035414180db084602340218bfb1b1e031c48f80c317e6141c0be81c30b76015436a834708d603ac2b183c112f1019600184b30012125c05284b30006165c00582ab001e02c4300806506a200bc06a85850012150c2428497013a016c0cf85e5082210e427b801509421894666853f0b9217142e085bb0c4219bc0fd84030156086428381e1097202dc064810701d61b540d6807501c6037c34685af0aea0fbc35e847304ad037e18383d90615032600186010efe1d3c3d287fd063a0c5c22380eb05be0eac36a8309035a038a05bc66f0b6216dc37487290d1a0c842ba82df07da0c0a032c351005e0354242800305060a8c14c828d084612e4216808d17f60904235856300ca1ecc0ca8781183e2b3c0ee8909027a1aec1d583b10c2609441178790816316140048543092e000c07c8625199a14fc2dd8621080602c421180b704da011c4a580c9150e10b40be81b303fa18a469f86d4816f000c05b40b181f20104493868d1725003e001800b0556165c24284b3092e00242d5800f04da037c080860101aa068c058842312ae02340218411123e00c444385bb102a0cec67b40b1834603542aa80090006016c0348029082231240588c79065e188437489bc8203002400184b30b2e002c15585ab001e09b407c854b06fe011c4a5811f0202108c019808d009a02f46a58161006f14d401b41018006002c15584b30b2e16ac007826d00120bcc2dd894b085a0ffc0fe80f90a96011c1bf811f02fa2efc242849701be0274034841110b600742e485c50b8219e43a3869d0c420b6439f8629193a01f436a8061834e15cc03a80e707de0c0c03086c281bf002424b80030506032430081a301b6108c4ab8d8f0822141c0188887068e2aec1d340db8506000c149829d085a12e410181ed04421d1c025832f01661042064c2830012000c07c894b006610b41498422801f125c0048003001e180406a81a306a217946bd84110f0a255c3ef8422801f125c0048003014a003c0048003034a07ac0348af708221ffc00e867d0cf216ec31083390dfa02a6201844e801f125c004800305460292005c0030b2e121425984970012002c0e685430e6e108c02d800f04da08ac1bd801904fa006c6ec869d020a1aec25c850709fa195c2b08966801f003c00185970966002400581cd0846016c64385bb0e6e150c242802b03f6032430080d5015602a2064c003001602de02880988157078c1998218801f000c004800b0e6e150c1418023001e09b2011c37b0d3a171c3a3400f8506000c2cb84b30012002c0e6842300b6321c2dd87370a8612140158023053606e425c86d5001e180406a833f030e03ac08387850ea2078c054cdd90a0d003e39b84b703960fa41f385751845002e0018597090a00242d58555001609b41bd801904fa1aec25c80670bf6206c40e8773001e1d1c14182cd056a108c21682070daa01cc3008111005202ba039c0ff0a9606c4594400f800607bc28380df0cbe20c2005c4b3092e000c2cb85ab0012003c05280030b56155404e805b005601cc300811100161ba463c407380b6000c2d585550012152c1be869b0c4201cc03480af08221dcc1968afb176e06c435d86d50afa1bbc2d1407380120df404e80030b5605f40c7832d0daa145c037c593049a036a007c0030b2e12cc24b800900de) (ReplayFast.packedGroup 6 0x150c00588b702ce15842fa84f7104222d4408888680cf15842fa8c1880cb00242a1817d00ca1ca4611856d0282228c0c9843e80cb21d40cf831480c30ee437d83ea806f00140058051001f17742ef88b4800f010c04684970012000c07c854b129601345438033124a352c05e8036800b001400484b3092e001c4ab80e30815001e00480b1000a09ec25984d7095e21bc45d800b092e2314003844301aa0684014800f06261c4415480610816151c678804b09521724276851b0b3a0cec47a810f09961d3c09887fd1932231a030c2a90e22120c022815d006a2afc02c88790c06373a007c1a10966002400c827d06de1b44265870500b20a8405f4007800a12cc00588c5001202c413d8497000603e42a5837f008e252c1798bbf016e2494463859d02fa193431c861f03fa0a5c20a8c9d00f601f4392859300e6003a002c00b0966125c0048005000e255c013c5dd076d001e0028027113a001c22b80d5016222cc00584b3092e002445f898f00b60aa401480ab015e0edc12f876d009612a43a784ed0a360e3c19d810e804f0014003845701aa02c445984850966125c004827d072a019c01388bf12ae010c16683b714be07740454027800a002405888b304fa0e5403380190d961584005897b000e115c06a848500520a8440e84c110c62afc43f81e5110e373c1d7825f0dd23762003c00901620014459800b0966125c00180f90a96252c17980b7124a22f41c786390c3e07f4003808d009a00cc6a580bd0a6a35ba003c4b3129622f400482f3071e125c07c854b124a0e8c20a8007113a0a540018639016e05f40238bbf06fe22fc64e807b00fa1cac2c9800f834e13d407385170cd200440f78cf10d3a0b642e080930e7d001e00480f9016e05f46bb8073117e1cac14b8d3e800b121400584b3092e00240078027000e255c00280610dd21c1438880ad062a10fc1dc86790cca03540188695110e0cbc3a54061800e002c058800f001212cc24b8957000a01840218489013a009c2aa848501c60ee40368dd301aa105c62185a703da04c432b88570b960ef443d85f3052a373a030c2db10e622d438880a2800b001c058800900c20dec02182cd14be171c00286e90d2a14bc0114005801202c4005800f004e001c03082cd1b1e006413e84b3092e255c00285dd00c900162aa8485000a019c560841680c3002403084b2800f009c007800b001201dc00386e90e0a1c44056843f11420c5433c81190cca36e405a40078012002c058800f00ee02540138555090a12cc24b80a1016a151c678804b0b92171425484ed0a36023c05285f50bf212fc00340a987e62dbc56382610d9a08a434f825702a21b0a003c0090b4e2bec4018007017e2284466841d02660cec0548648817f00a463c40078b4e2bec4018851158e215c3e480090d0610fc21a846310ea139c2fe81330262001c44880bf08be310c30d84030cee0cc40fe8261089a1b34331838911061ec411640bf887e117c64c8462811f15541418221040602fc354808f12f902fe21f82a9086902d62aa83d10772023c20640a18932041456040958aaa09d416d808f10e501de013800f0016155405884b3092e002403b837b003209f404a80a10a8e33c402585c90b8a297c34e828312f61ba4052c5551305028624283d1020a02d204ac0030012002c058800f004e01dc13e80190c2e0dec2aa8485093212240828cbd158213f438283d3119901de2aa800904ea21cc02d8119005222d42a380770b4e0c1437c899080ef0354242800910aa214c3a78393021e36dc45b4027801e002c25984970012009c03c89570bba010202ac0090be617d42fc84fe80830284206402782fa003c00580b10966125c004802712ae0234020801900860b346c780bf00aa038c032c555090a103446583fb0bea1d4c4c0402782fa12cc24b8009000603dc032801d004e03fc2c980950e6233540b981790c72006413e812d08ba114c27a857100ee057c28b80e50a8e3762045c031121d01be33c871f01b9018624b8957001601062ee88b4804f05f424b8009000603dc03280ff0b26025466a863909ea145c00e837b19e217243a3401d84ea0684439400f8016155424280b10966125c00480f90a962494060800f004e02b42ee801d12ae22d41dc80331ba6022a00ec00b0182003c00484b3092e152c07c89250162009c05685dd000601041e888a104ea192406b8049003a0dfc4a582f3177e045405b885b05b219bc20e83ff0b9217142e0869d0e7e024c07081a70296053446787170d860cc42be869f0d9d010600580c1001e002425984970a9603e449280b1004e02b42ee80030082012400e843d095219bc33e85c90b8a1704276802503ea0184037837f12962efc05b89010d3a0b6439f8093029203840d3814b029a1b0c12b869f0452029430d80c903aa15f442c40c98dfe1d5438183310806398a052c6b30d161cec30f8898812715cc07380a507de03d2037c555090a002c00484b3092e152c07c8925016203040078027015a17740208049003a19f421e85c90b8a170425484ed004a07d40308dd300b6000c148820909d6186c037811f023a1a7439f809304d602940a4814b04ad029603a8b2501cd024e049814902960962049c075157a039a037c0090cfa09e4201866f090a0cbc1bb868d089e0c8445c87fb0ff2)))) (q (q (ReplayFast.packedGroup 6 0x232c20b83bd0aae17dc1458c590b4d008601a80430012001404f84b1010e03e42a5837f1aee01944118033077206bc01081ef02c20a0c15b83d710ae088c1f583bd01061f240fa81b6806b010c0048005013e05f403280350081008e021800509620024001837b00320b345f380230d6a18ec295806e80d3152c1bf8bdf1045007600284b1010e004c004800b013e0074034804507a20ee4388806b020a103406a806d065e25bc0878ac30cc101b60228009000a002c04f83d10962021c0358105003a004c03483b90e220aa420680fd07ae03fc04d887f1b9e200406a806d0a3a01cc20b80590b662c1419d823f07be113433e8b9a80e7002402280050016027c0368557119619942ac83e10aa60f44009806907720aa438884b1010e01ac206809b10fe373c2f981ed07e61d1c36282ad0e260ef406883ea80db011400480050016027c035840d020a0f44009806907720aa4388801d0962021c73d80bf10ae016457b841711ae07b41de82ad0e8d01ae00480050016027c02282f307be152c1e8801300d20ee415487110962021c30e809b1156173c03688cb0cca04cc1f5857900d501b600480050016027c02283d1002601a41dc82a90e2212c4043809b10fe373c023837f003a155c2fb85a7082e215c0f6821d15ee0ef40408c0c80d3007400280130012002c04f820b003209f402681050bba0f4406688cb082e1c142ab892a809b0dec07c854b008e01945d1801108de376200ec00b001205f400e806500f100760be8009000a002c04f801d018a01162ee8012803b03e40238b2280270024002800b013e000c2d584110906007402180450556004c3008031006e035441b403780060cbc19d83470b76368c2834013800601141558037003a0024002809f082212c4043848d01f2152c02680b7006605840d782b70c421b5421680830025011601b801d0086000c0048005013e1044241837b003209f417282cd006a1aec25c86010e8e363c0e0855701aa00c40ee8507105a11aa01bc01d00860014004800302fa00d415581a3033a180423580f91216013201ac37b01e500760018009000a027c20884b1010e120c211801d005a011440a8857006e1ba403482ab02ae00d431086bb0cf219940ec86950c020cbc059406980060024002809f0822108c0228abf0eda205442b802d003a12c4043801904fa1aec25c855700b21fb42cf4037808a2afc3b6881510ae00b400284b1010e002400180370b4a09fc2a985570ab21384310896b0d7611ac05387130cca1b1402c83f3097100de24180ee803b00240be80650221002e004801d0956003c0054021801212ac00284b1010e06ec0d783e107ae15642bd85a28017002400e84ab0015007601b806d006e008400284b1010e00242ef88b310e6007406a802900ea0b6c38882a90bba026c45a887f090e01a46e7885710aa17cc57b874f1242043c275834700e501d601080370bbe21cc01488b3003a001425880870c3a00242e7800f092a151c24384a7002a005c2cc8279132600242a380d5000a12c4043806910aa21443a78ac7021e0424197830f0d36251c1484073807a22e2034c009092a151c0028487094e0054258808704fe1694148857717c100de01080030b5609b421181110c02033c01b8505055500de0028009000616ac2f28411092a151c24384a7002e005406a84b1010e16642dd81fb067e35ec3c2878915ee1eb4094842d0ba217340eb86d5030618dc5fc82830f9a3122010c009000a23cc0078009000a23cc005c003013209b2002c4b3092e002c0028021006e08ac2ee840a806f002c01085df04f5008625980050b0a00242a18497000600840468bfb09ea00dc3328729107601a431a86930c7214f44a14037896600142c28497004202345fd84f50012000c01b871d0c7201a415b894311f6073c61640698016002425984970042255c00740378b0a150c4d04021800a002c2598497006e08ac01085dd07a1019607c80b680ab1cdc0114021801612cc24b8005006e08ac2448009090a150c02d80210d5a19940b8805f02660dd41bf84fd020a01940348073015e2c143b981dd110201546e7804f00c101ce15482a1112d01a60f680908043016c00584b3092e001401b822b04161214010802d020a232c00d810100ee1c1c1dc402180b6002c2598497000a00dc115848500e6008403a806900ee1c1c2ee83b880d30014259806500d2232a03bc5610bea374203ac02100b6002c2598497000a00dc1158485001203e405b817d00ce1774465402180e6016c00584b3092e001401b822b090a0aa418a83b90ac217d4010407380b6002c2598497000a00dc11584850012150c13e8737138a25ec011828300e621fc6e780750aa615842b18c23038a238203ac05b090a20844088075110e232a03ac6ed0bba0faa039cb7b098202bc2a9817d184500de005803700db177c13a4037806e121400480050a86002c02d80b110e600a403682db033e0aa403380af116e2bdc33287290ffe017c3498133065e19f414889b5089e100c13c406d806e02c4439802901aa002c02d8485096600142c280090a861cdc03686650a2601d44588563032616d4275861307d21af40398069160a22d40ee84f718962edc23485b680e700242a18283052e0954457822f05ba1aaa036c00500121cdc24284b30b0a) (q (ReplayFast.packedGroup 6 0x1fcc0098485001d004e002800900161fc425587f5001a20343f981a100c6035401582a70a8e125441c824f0eb212c42438be30942005400b8ca3098e1664124833f11ea31246bd84cd00ae1e1401e847915ee03941008d0700fe06ac3c5400f800a002400587f109561fd4006880d034203540158063054e151c02d8067189236dc3f7400d800a002400587f109561fd40158063054e151c07c88f306fa01241278bb7023e121402d87ef02fa019a005c483000a018c004884110160034134800b04e6003c0218013101a0354018801b003a1fcc2a182f10492008408787850efe205458e849f091e137425684d9049e344400f878a80432fec0048543000a05f40c481950f1611e407f8589011235e46f181470b6100760d185d7021e1e1440a849f09b2123a00dc005065e0cec1a382491b4614b2009c00f000a002c139800d106a220c24180090d06000c2a5843300ca208c03481610fe605f40dd82ef0dd21cfc23c86ad0cc62212007c00500c60034134883909061fd401682a9001e203406a819f00263124087805b0f0a04bc3ac4013800a003413487f5001e20340cf8063055200b40048841001609cc405883909060cbc19d8347049214b433e86691a961a542a186e90fe6004c24f848f01b200e2009c815157e215c3b682bb010a1d62007c005001a09a403187f5055200b4420800b04e6202c241800901f2152c1bf804705e62efc0328249019605f400782ef066223e407384cd037e069c0f6821d0fe61e2c403871101fa2d5403e84af091e24e43ff400f80120014139806502fa03e4023854b177e032c1bf826900c61fd415485bd0f42000c29681ef0022038411184790406015c16c8b05046e079a006c483000a018c004800d1aee203406a800b04e60dec00c827d059a1d1c3f784cd1b1e171c2fb852d133e197c1e687f30e0a24da006c483000a018c00487f5005a002c139801904fa01343f784cd101a016415085f701aa00343f985430e6e01544e28dd9056a1a5c29688070dda24cc31188770c8500363828557034202fa005c0050bd6018a002c00900060014005854302b2003c009841100360ee4013800d0866010c035840d1a220bc406a802107ae0f7c0c480eb0802113c2078800801b009c00480050016150c0ac801300360ee400184110962021c1e882a9003a041420680d5033e008401983df12a60f5c00688cb0ad21ca467183e119ee2bdc3dc400d8016004c00480050a860564258808707a2006c1dc800308220aa4013801d081a067c010803307be254c1eb858901aa0414007802307c2339426184c7197a0fec4aa865f0786258c3ff800d1a9d00ce0098009000a002c2a18159003a1034010801b0772067c06a800308220aa4013800f040a040c1b4867d161e0ca402f8d4b0d320fd416f88cb07f6195c22783c305f5009e00480050016150c0ac801300360ee400184110dd20184383867919ba232a010c009000a002c2a181590026006c1dc8997001d007600480050016150c0ac801300360ee40018411055212c4043800f01f20dfc0238bbf00ca017c065817d037e06cc46583e107ae015c484807f08621e4a00dc009000a002c2a181590026003c258801b06f6006413e8c870e6e37640108105081a267c00e88cb082e0f7c1fd80d50cae05f40f28335079a1b72009c5dd0012002c2a1800f0026010c01080051a2210cc24180030c021b5415580d5006200dc0c489ce80430b3402a40138bba004c00780090016150c0018423005a008415580270c0202cc19d83471371009e004800f0016150c00180f906fe011c5df806500be032c0be81bf0d7611ac011c7b900ae1dba010c02d000a12c40098009001e002c2a1800300360dec13e8c870e6e3764300801d097216ec28380d502fa016419a8c488027120c004800f0016150c002828300aa004c5fd84330086363c28580210046009c14a829f01f600c444388150f0a00cc3bb89a5183a237a019c33b068e15fa013c0050012003c141801300860084005850b1b1e10cc2a18055090610fc07682ff11460b1c0188887066a26b2011c009001e0a0c0098043000a002c28584330a8601542418003055618042358031006e09943d94021840a0da411240138bba0024005800f0a860a0c02a80030556108c14e84b901b607b46628600801f0024002800b0a8605640018013001e1042009c5dd002500762a18dec8027000c2f2826c80170014004800b013e004c013801300120014005809f003a011401086e90df21c14388802307710086005801d008a00d400280130012027c010840d01aa00cc1dc8041065e0dd41fd806b0f2e232c036841703ca0efc22888010ffa2d143ed87a30b4d01b630881ed00e218541618b971c0901ae14a829f077a368420b404180120014005809f008a00cc1dc84b1010e004c00e8021081a00d430e804100d6105c03688cb0cca01bc15b83bd00e60fac2bc8157080e214456385cf0da501ce33c87130d2901be00480050016027c022801d00d6105c00980330772010425880870042103401a80430c3a363c11283fb040a080c1a383bf07be0ef422887ff10021f245a28911125d01b62ab85f718b239ea035c1ed05861d1a020c283053e1d1c0f684168067011400480050016027c25880870026007401a80430c3a0dec00c827d17ce) (ReplayFast.packedGroup 5 0x2c6c040862b0af20ff42468126803b12c41218488800f000c4138007002f12cc1d98960800f000c413800103de03c4004870f002e12c424b800706b2068c00e831b18ae0b440218b97011a088406380c31506006c28881f5001a19d41ff801f002216042e285c1170a1cf424983f1111e052418482df06420a1c281401f800620a200ec003000207bc0788009000e0d640d1801700521784008804b172a006c1498a83001a0ffc02e87ff10022bdc3c3895f021d006e00188da8023000c1fe400789ae000c00081ef01e2002417e8011041a0a0c003831a802f000c00081ef065e0d5419e8359008e088c102800c801f000c131800306b6002c0018281001e0c6c2558518801f000c0078ab5002b2c6c28c400f8006003c1ac8001026a3284002800903460a8c1a885e507fa327c62e8547002607ac48c800d15ee05b4353401380060004334867d06be24a2007c2fd00061462006c003063d002e001824b0501001e0d2800707f90026001830c800f327c240804e800b0c9c001c0050f82002400580050076000c3f1809f000d000e002800b0076025c24b8003001a1ef2001c0030012002c002803b0aaa003c17c8711034639ec42b8afb10f6200c0098dcf0bba17e41e484d30a8e012c0f6813105e21fa412283ff0676113a009c00500760aa414a829f08361fa46d084d2801f001401d85550006002400580190f8617d4382800f1b9e21fc43d8b450b4e068420d84ab059a363c1e487d908fe2602007c005001209f4269837b00760a84145841b01d21fa2001c005007600243f280030fc623cc0034003800a002c01d8097092e000c006c22b000f17741e44003800a002c00487e505e6091404b84970a9603e449286b10cee013417c803b0df6252c3f483ff03fa187c003841b055212d43a0875f00ca05f40238bbf06fe082c00187bd0aaa17741e4803f19e211f42e485c50b8216d434e84d30e7e024c0d380a90eea21440ea400b801600143eb400b800a177c01d4005801600140048683106a21a42f880050012002c3f884ab0fea018c00682690552151c24a88390056003c406819f06a2004c3f9843902b2005412784b30c4a333402d82490d2e02bc37d84031765004e1a8819f01aa00ac1548711189235ec4b7805b0f1204343ac400f800a002400587f109561fd4031800d04d20aa42a3849501f2014447980490fe6093c2598e0b0e2206940f589250cfa2bdc34b82490ffe100c652400d800a0024005883510d21a0c2f880050012002c3f884ab0fea151c03182a70056003440680d5001e1cdc0ac8dd9049e12cc296848500b613dc2c281e30b6e05f4582400f800a))) (q (ReplayFast.packedGroup 4 0x6c16c83ef07fe037c049830301c20b7c1ac833b064100562ee8006801f001c0058017000600040f783750e8e0a0c3348d8d0dd2006413e804d002a003c1ac80590bee00a40d08770802f000c1318003104e176c003401580061afa007c0030a05002e0018263000e000c2ef8280800f000c005835b000e00540078262802b000c000866906ea1e52007c00b00060d6c41380170016001c24b822b0bc20042005c00304c6000c1ad82810016003c00a84b2801f000c1ad8007187e002c3998543000219a434985350b6e14f429c869d06be12c42a68209001e02344d180bb0049003e001828100020d6c0058135001212c4003854d00360a3439985430cd21a741af800d07fe07ec1048c3f0d2614d42db817d0b5e14f429c866f06ee0cbc00784470756007424885c90b8232ac45382d50c3208cc0a8814d04ae0c2411482df017100762588003000212240298cc1004a0b54279400f80060a04000835b001604d400484b1000e153400d828d0e66150c334869d06be00341ff81fb06ee0d640178c3f0d2614d42d785b70cde0cbc3ff87f90f5a179410a85cd0022077424885c119560b5416b8232800f000c1ad800f04c60014001800103de03c400480070cd20dd43a3828305720b4418d81a51b1a1c6c3238cbd003a021c25988db0d4e) (q (ReplayFast.packedGroup 2 0x12ac00385dd0021000600182630006002c00b8001000e00142a18d4b0a7208ac06940058006002c00b8007000a12cc04f80d2800b0014001831b0016005c00081ef06ea1d1c14186691b1a1ba4003863f0962125c0078009034a00540088547009633c4009855d125223dc0b085c1001a252433781f50e7e) (ReplayFast.packedGroup 0 0x400187e68003000c13180170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39897 : (runProg 6 (evenMask 217) (s39897,get4 s39897 0) p39897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4038 := (m.outerC [1, 13, 59] (by decide))
  have Z4045 := (m.outerC [1, 14, 26] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4058 := (m.outerC [1, 14, 61] (by decide))
  have Z4059 := (m.outerC [1, 14, 62] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z4994 := (m.outerC [13, 22, 62] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5245 := (m.outerC [14, 38, 50] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5338 := (m.outerC [19, 26, 38] (by decide))
  have Z5363 := (m.outerC [19, 31, 38] (by decide))
  have Z5398 := (m.outerC [19, 38, 50] (by decide))
  have Z5521 := (m.outerC [21, 37, 41] (by decide))
  have Z5534 := (m.outerC [21, 38, 50] (by decide))
  have Z5641 := (m.outerC [22, 37, 41] (by decide))
  have Z5654 := (m.outerC [22, 38, 50] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5850 := (m.outerC [26, 38, 50] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5915 := (m.outerC [28, 37, 41] (by decide))
  have Z5994 := (m.outerC [31, 38, 50] (by decide))
  have Z6106 := (m.outerC [37, 41, 62] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6164 := (m.outerC [38, 50, 62] (by decide))
  have Z6170 := (m.outerC [38, 61, 62] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
  have Z6256 := (m.outerC [1, 7] (by decide))
  have Z6257 := (m.outerC [1, 11] (by decide))
  have Z6258 := (m.outerC [1, 13] (by decide))
  have Z6259 := (m.outerC [1, 14] (by decide))
  have Z6260 := (m.outerC [1, 19] (by decide))
  have Z6261 := (m.outerC [1, 21] (by decide))
  have Z6262 := (m.outerC [1, 22] (by decide))
  have Z6263 := (m.outerC [1, 25] (by decide))
  have Z6264 := (m.outerC [1, 26] (by decide))
  have Z6266 := (m.outerC [1, 31] (by decide))
  have Z6267 := (m.outerC [1, 35] (by decide))
  have Z6268 := (m.outerC [1, 37] (by decide))
  have Z6269 := (m.outerC [1, 38] (by decide))
  have Z6270 := (m.outerC [1, 41] (by decide))
  have Z6272 := (m.outerC [1, 47] (by decide))
  have Z6274 := (m.outerC [1, 50] (by decide))
  have Z6275 := (m.outerC [1, 55] (by decide))
  have Z6276 := (m.outerC [1, 59] (by decide))
  have Z6277 := (m.outerC [1, 61] (by decide))
  have Z6278 := (m.outerC [1, 62] (by decide))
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
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6360 := (m.outerC [13, 50] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6367 := (m.outerC [14, 22] (by decide))
  have Z6368 := (m.outerC [14, 25] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6373 := (m.outerC [14, 37] (by decide))
  have Z6374 := (m.outerC [14, 38] (by decide))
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
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6472 := (m.outerC [28, 50] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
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
  have Z6501 := (m.outerC [37, 41] (by decide))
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
  intro h3 h5 h9 h40 h44 h45 h52 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u33 := Z3893
  have u97 := Z3894
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s39897 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z962 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z962 u3 3),(R Z962 u3 3)⟩,Z1578,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z310,Z3832,Z310,Z310⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1744,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨(R u107 Z557 107),(R (R Z5858 u106 106) u115 115),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1333,Z2066,Z3276⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1460,(R (R Z2404 u43 43) u45 45),Z3433⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3672,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1038 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1602,Z2795⟩,⟨⟨Z356,Z3876,Z356,Z356⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1217,Z1217⟩,(R Z1884 u116 116),Z3109⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1393,(R u41 Z2124 41),Z3298⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1510,(R Z2458 u44 44),Z3496⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3710,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,Z1631,Z2855⟩,⟨⟨Z401,(R Z4085 u66 66),Z401,Z401⟩,Z1238,(R Z1950 u40 40),Z3208⟩,⟨⟨Z701,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z701,Z701⟩,Z1422,(R u107 Z2254 107),Z3317⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1531,(R u114 (R u113 Z2554 113) 114),Z3534⟩⟩,⟨⟨⟨Z263,Z3769,Z263,Z263⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1663,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z497,(R (R Z4223 u66 66) u115 115),Z497,Z497⟩,Z1255,(R u37 Z1992 37),Z3258⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1444,Z2346,Z3372⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1556,(R u52 Z2636 52),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1582,(R u114 Z2773 114)⟩,⟨⟨(R u67 Z331 67),Z3858,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1204,Z1204⟩,(R (R (R Z1779 u66 66) u97 97) u106 106),(R Z3075 u44 44)⟩,⟨⟨(R Z587 u44 44),(R Z6163 u115 115),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1358,Z2070,Z3280⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1475,(R u107 Z2415 107),Z3439⟩⟩,⟨⟨⟨Z152,Z3679,Z152,Z152⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1606,Z2805⟩,⟨⟨(R Z376 u40 40),Z3883,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1221,Z1221⟩,(R Z1888 u116 116),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1410,(R Z2143 u44 44),Z3302⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1516,Z2466,Z3509⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3753,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1120,Z1120⟩,Z1647,Z2886⟩,⟨⟨Z405,(R (R Z4135 u66 66) u115 115),Z405,Z405⟩,Z1242,(R u101 Z1954 101),Z3225⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z708,Z708⟩,Z1426,(R u107 Z2258 107),Z3330⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1535,(R u114 (R u113 Z2558 113) 114),Z3540⟩⟩,⟨⟨⟨Z267,Z3793,Z267,Z267⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1174,Z1174⟩,Z1668,(R u114 Z2987 114)⟩,⟨⟨Z512,(R Z5074 u115 115),Z512,Z512⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u101 Z2005 101),Z3264⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z742,Z742⟩,Z1448,Z2369,Z3392⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1560,(R u52 Z2646 52),Z3578⟩⟩⟩,⟨⟨⟨⟨Z61,Z3653,Z61,Z61⟩,⟨(R u52 Z1007 52),(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u52 Z1007 52),(R u52 Z1007 52)⟩,Z1588,(R u114 Z2777 114)⟩,⟨⟨Z336,Z3862,Z336,Z336⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1208,Z1208⟩,(R u107 Z1815 107),Z3097⟩,⟨⟨Z601,(R (R Z6189 u106 106) u115 115),Z601,Z601⟩,Z1368,Z2074,Z3284⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1488,(R u107 Z2425 107),Z3454⟩⟩,⟨⟨⟨Z156,Z3686,Z156,Z156⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1615,Z2822⟩,⟨⟨Z382,(R (R Z4016 u66 66) u115 115),Z382,Z382⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1230,Z1230⟩,(R u101 Z1908 101),Z3179⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1414,(R u107 (R u105 Z2200 105) 107),Z3306⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1522,Z2483,Z3517⟩⟩,⟨⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1651,Z2890⟩,⟨⟨Z472,(R (R Z4181 u66 66) u115 115),Z472,Z472⟩,Z1246,(R u101 Z1959 101),Z3235⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1430,(R Z2275 u106 106),Z3334⟩,⟨⟨Z828,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z828,Z828⟩,Z1539,(R u52 (R u49 Z2578 49) 52),Z3557⟩⟩,⟨⟨⟨Z289,Z3817,Z289,Z289⟩,⟨Z1184,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1184,Z1184⟩,Z1672,Z3004⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z5363,(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,Z1318,(R u101 Z2017 101),Z3268⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1452,(R (R Z2376 u106 106) u109 109),Z3397⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1564,(R u52 (R Z2652 u50 50) 52),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3660,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1026,Z1026⟩,Z1592,Z2787⟩,⟨⟨Z346,Z3868,Z346,Z346⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,Z1837,(R Z3102 u116 116)⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,Z1383,Z2082,Z3294⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z791,Z791⟩,Z1495,(R Z2432 u109 109),Z3460⟩⟩,⟨⟨⟨Z160,Z3703,Z160,Z160⟩,⟨Z1106,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1106,Z1106⟩,Z1623,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z394,(R (R Z4055 u66 66) u115 115),Z394,Z394⟩,Z1234,(R u37 Z1931 37),Z3190⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z694,Z694⟩,Z1418,(R u107 (R u105 Z2210 105) 107),Z3310⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1526,Z2487,Z3528⟩⟩,⟨⟨⟨Z259,Z3762,Z259,Z259⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1658,Z2958⟩,⟨⟨Z476,(R (R (R Z4198 u66 66) u106 106) u115 115),Z476,Z476⟩,Z1251,(R u37 Z1988 37),Z3245⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z720,Z720⟩,Z1440,Z2342,Z3338⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1550,(R u49 Z2591 49),Z3564⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3828,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1676,(R u107 Z3031 107)⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R Z5641 u106 106),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,Z1329,Z2062,Z3272⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1456,Z2390,Z3425⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z943,Z943⟩,Z1574,Z2750,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3619,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1579,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨Z320,Z3842,Z320,Z320⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1746,Z3052⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R Z5915 u106 106),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,Z1355,Z2067,Z3277⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1462,(R (R Z2408 u43 43) u45 45),Z3434⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3674,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1039 u116 116),(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1603,Z2796⟩,⟨⟨Z361,Z3879,Z361,Z361⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1218,Z1218⟩,Z1885,(R (R (R Z3130 u45 45) u53 53) u57 57)⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1395,(R u41 Z2125 41),Z3299⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1511,(R Z2459 u40 40),Z3505⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3712,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1637,(R Z2864 u40 40)⟩,⟨⟨Z402,(R (R Z4090 u66 66) u115 115),Z402,Z402⟩,Z1239,(R u101 Z1951 101),Z3209⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z702,Z702⟩,Z1423,(R u107 Z2255 107),Z3319⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1532,(R u114 (R u113 Z2555 113) 114),Z3536⟩⟩,⟨⟨⟨Z264,Z3771,Z264,Z264⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1664,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R Z4224 u66 66) u115 115),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,(R (R Z1279 u9 9) u57 57),(R u37 Z1993 37),Z3260⟩,⟨⟨Z736,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z736,Z736⟩,Z1445,Z2347,Z3380⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,Z1557,(R u52 Z2637 52),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z989,Z989⟩,Z1584,Z2774⟩,⟨⟨(R u67 Z332 67),Z3859,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z1205,Z1205⟩,Z1784,Z3082⟩,⟨⟨(R Z588 u44 44),(R Z6164 u115 115),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1359,Z2071,Z3281⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1478,Z2416,Z3441⟩⟩,⟨⟨⟨Z153,Z3680,Z153,Z153⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1607,Z2806⟩,⟨⟨(R Z377 u40 40),Z3885,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1223,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1223,Z1223⟩,(R Z1889 u116 116),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (R Z6268 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1411,(R u107 (R u105 Z2197 105) 107),Z3303⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1519,Z2471,Z3510⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3755,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1648,(R Z2887 u116 116)⟩,⟨⟨Z459,(R (R Z4148 u66 66) u115 115),Z459,Z459⟩,Z1243,(R u101 Z1955 101),Z3232⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z709,Z709⟩,Z1427,(R u107 Z2259 107),Z3331⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1536,(R (R u114 Z2574 114) u116 116),Z3542⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3810,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1175,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1175,Z1175⟩,Z1669,(R u114 Z2990 114)⟩,⟨⟨Z518,(R Z5245 u115 115),Z518,Z518⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u101 Z2006 101),Z3265⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1449,Z2370,Z3393⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1561,(R u52 Z2647 52),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3654,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u52 Z1009 52),(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u52 Z1009 52),(R u52 Z1009 52)⟩,Z1589,(R u114 Z2778 114)⟩,⟨⟨(R u67 Z343 67),Z3863,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R u67 Z1817 67),(R Z3099 u116 116)⟩,⟨⟨Z608,(R (R Z6190 u106 106) u115 115),Z608,Z608⟩,Z1379,Z2075,Z3291⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1489,(R u107 Z2426 107),Z3455⟩⟩,⟨⟨⟨Z157,Z3688,Z157,Z157⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1617,Z2823⟩,⟨⟨Z387,(R (R Z4036 u66 66) u115 115),Z387,Z387⟩,Z1231,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z3181⟩,⟨⟨Z689,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z689,Z689⟩,Z1415,(R u107 (R u105 Z2207 105) 107),Z3307⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1523,Z2484,Z3521⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3759,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1144,Z1144⟩,Z1653,(R Z2891 u116 116)⟩,⟨⟨Z473,(R Z4188 u66 66),Z473,Z473⟩,Z1247,(R u101 Z1960 101),Z3236⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1431,Z2329,Z3335⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z829,Z829⟩,Z1546,(R u52 (R u49 Z2579 49) 52),Z3559⟩⟩,⟨⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1185,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1185,Z1185⟩,Z1673,Z3006⟩,⟨⟨(R u67 Z543 67),(R Z5398 u115 115),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1319,(R u101 Z2019 101),Z3269⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1453,(R (R Z2377 u106 106) u109 109),Z3399⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1565,Z2734,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3661,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1027,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1027,Z1027⟩,Z1599,Z2792⟩,⟨⟨(R Z350 u69 69),Z3869,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1213,Z1213⟩,(R u52 Z1847 52),(R Z3103 u116 116)⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1384,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3295⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1503,Z2435,Z3463⟩⟩,⟨⟨⟨Z161,Z3704,Z161,Z161⟩,⟨Z1109,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1109,Z1109⟩,Z1625,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z396,(R Z4058 u66 66),Z396,Z396⟩,Z1235,(R u37 Z1932 37),Z3205⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1419,(R u107 (R u105 Z2211 105) 107),Z3311⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1528,(R u49 Z2498 49),Z3530⟩⟩,⟨⟨⟨Z260,Z3763,Z260,Z260⟩,⟨Z1165,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1165,Z1165⟩,Z1659,Z2959⟩,⟨⟨Z477,(R (R Z4211 u66 66) u115 115),Z477,Z477⟩,Z1252,(R u37 Z1989 37),Z3246⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1441,Z2343,Z3339⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1553,(R u52 Z2633 52),Z3566⟩⟩,⟨⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1677,Z3032⟩,⟨⟨(R u107 Z548 107),(R Z5654 u115 115),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1330,Z2063,Z3273⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1457,Z2391,Z3428⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,Z1575,Z2754,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1580,(R u114 Z2771 114)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3848,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1749,Z3065⟩,⟨⟨Z565,(R Z5994 u115 115),Z565,Z565⟩,Z1356,Z2068,Z3278⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1471,(R u107 Z2413 107),Z3436⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3675,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R Z1040 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1604,Z2797⟩,⟨⟨Z374,Z3880,Z374,Z374⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1219,Z1219⟩,(R Z1886 u116 116),Z3135⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1407,(R u41 Z2126 41),Z3300⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1513,(R (R Z2460 u40 40) u44 44),Z3506⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3713,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R (R Z6472 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1117,Z1117⟩,Z1643,Z2875⟩,⟨⟨Z403,(R (R Z4106 u66 66) u115 115),Z403,Z403⟩,Z1240,(R u101 Z1952 101),Z3210⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1424,(R u107 Z2256 107),Z3323⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1533,(R u114 (R u113 Z2556 113) 114),Z3538⟩⟩,⟨⟨⟨Z265,Z3773,Z265,Z265⟩,⟨Z1172,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1172,Z1172⟩,Z1665,(R u114 Z2983 114)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R Z4674 u115 115),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(R (R Z1280 u9 9) u57 57),(R Z2002 u40 40),Z3261⟩,⟨⟨Z739,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z739,Z739⟩,Z1446,Z2348,Z3385⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1558,(R u52 Z2638 52),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1000,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1000,Z1000⟩,Z1585,Z2775⟩,⟨⟨(R u67 Z333 67),Z3860,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1206,Z1206⟩,Z1790,Z3085⟩,⟨⟨(R Z590 u44 44),Z6170,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1360,Z2072,Z3282⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1484,Z2417,Z3445⟩⟩,⟨⟨⟨Z154,Z3683,Z154,Z154⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z1608,Z2807⟩,⟨⟨(R Z378 u40 40),Z3886,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1228,Z1228⟩,(R u37 Z1892 37),Z3158⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1412,(R u107 (R u105 Z2198 105) 107),Z3304⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1520,Z2480,Z3512⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨Z1129,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1129,Z1129⟩,Z1649,(R Z2888 u116 116)⟩,⟨⟨Z470,(R (R Z4160 u66 66) u115 115),Z470,Z470⟩,Z1244,(R u101 Z1956 101),Z3233⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1428,Z2268,Z3332⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1537,(R u52 (R u49 Z2576 49) 52),Z3543⟩⟩,⟨⟨⟨Z287,Z3813,Z287,Z287⟩,⟨Z1179,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1179,Z1179⟩,Z1670,(R (R Z2995 u106 106) u121 121)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R Z5253 u106 106) u115 115),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u101 Z2007 101),Z3266⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1450,Z2371,Z3394⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1562,(R u52 Z2648 52),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3656,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1590,(R u114 Z2779 114)⟩,⟨⟨(R u67 Z344 67),Z3864,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1210,Z1210⟩,(R u107 (R u67 Z1819 67) 107),(R Z3100 u116 116)⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1381,Z2076,Z3292⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1491,(R u107 Z2427 107),Z3456⟩⟩,⟨⟨⟨Z158,Z3697,Z158,Z158⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1618,Z2833⟩,⟨⟨Z388,(R Z4038 u66 66),Z388,Z388⟩,Z1232,Z1924,Z3182⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1416,(R u107 (R u105 Z2208 105) 107),Z3308⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z811,Z811⟩,Z1524,Z2485,Z3522⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1656,(R Z2892 u116 116)⟩,⟨⟨Z474,(R (R Z4190 u66 66) u115 115),Z474,Z474⟩,Z1248,Z1976,Z3240⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z717,Z717⟩,Z1432,Z2340,Z3336⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1547,(R u49 Z2588 49),Z3560⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3826,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1189,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1189,Z1189⟩,Z1674,Z3008⟩,⟨⟨(R u107 Z545 107),(R Z5521 u106 106),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1325,Z2028,Z3270⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1454,(R (R Z2380 u106 106) u109 109),Z3422⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1572,Z2748,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3665,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1600,Z2793⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1215,Z1215⟩,(R u52 Z1853 52),(R Z3104 u116 116)⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1385,(R u41 Z2122 41),Z3296⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1506,(R (R Z2456 u40 40) u44 44),Z3464⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3706,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,Z1626,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z399,(R Z4059 u66 66),Z399,Z399⟩,Z1236,(R u37 Z1933 37),Z3206⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1420,(R u107 (R u105 Z2212 105) 107),Z3313⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1529,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3531⟩⟩,⟨⟨⟨Z261,Z3764,Z261,Z261⟩,⟨Z1168,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1168,Z1168⟩,Z1660,Z2962⟩,⟨⟨Z478,(R (R Z4221 u66 66) u115 115),Z478,Z478⟩,Z1253,(R u37 Z1990 37),Z3252⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1442,Z2344,Z3341⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1554,(R u52 Z2634 52),Z3568⟩⟩,⟨⟨⟨Z308,Z3830,Z308,Z308⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1731,(R u107 Z3035 107)⟩,⟨⟨(R u67 Z555 67),(R (R Z5662 u106 106) u115 115),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1331,Z2064,Z3274⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z777,Z777⟩,Z1458,Z2392,Z3430⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1576,(R (R Z2755 u50 50) u53 53),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1581,(R u114 Z2772 114)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3854,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,(R u114 Z1769 114),(R u52 Z3067 52)⟩,⟨⟨Z586,(R Z6106 u106 106),Z586,Z586⟩,Z1357,Z2069,Z3279⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1473,(R u107 Z2414 107),Z3437⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨(R Z1041 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1605,Z2804⟩,⟨⟨(R Z375 u40 40),Z3881,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1220,Z1220⟩,(R Z1887 u116 116),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1408,(R u41 Z2127 41),Z3301⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1514,(R (R Z2461 u40 40) u44 44),Z3508⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3715,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,Z1646,Z2881⟩,⟨⟨Z404,(R (R Z4121 u66 66) u115 115),Z404,Z404⟩,Z1241,(R u101 Z1953 101),Z3211⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z706,Z706⟩,Z1425,(R u107 Z2257 107),Z3328⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1534,(R u114 (R u113 Z2557 113) 114),Z3539⟩⟩,⟨⟨⟨Z266,Z3774,Z266,Z266⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1667,Z2985⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z4994,(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,Z1281,(R u101 Z2004 101),Z3262⟩,⟨⟨Z741,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z741,Z741⟩,Z1447,Z2349,Z3390⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,Z1559,(R u52 Z2645 52),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 Z1002 52),(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z1586,Z2776⟩,⟨⟨Z335,Z3861,Z335,Z335⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1207,Z1207⟩,(R (R (R Z1810 u3 3) u33 33) u43 43),Z3091⟩,⟨⟨(R Z591 u44 44),(R (R Z6179 u106 106) u115 115),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1366,Z2073,Z3283⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1487,Z2418,Z3452⟩⟩,⟨⟨⟨Z155,Z3684,Z155,Z155⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1613,Z2821⟩,⟨⟨(R Z379 u40 40),(R (R Z3995 u66 66) u115 115),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1229,Z1229⟩,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z3169⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1413,(R u107 (R u105 Z2199 105) 107),Z3305⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1521,Z2482,Z3514⟩⟩,⟨⟨⟨Z186,Z3757,Z186,Z186⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1650,(R Z2889 u116 116)⟩,⟨⟨Z471,(R (R Z4171 u66 66) u115 115),Z471,Z471⟩,Z1245,(R u101 Z1957 101),Z3234⟩,⟨⟨Z711,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z711,Z711⟩,Z1429,Z2269,Z3333⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1538,(R u52 (R u49 Z2577 49) 52),Z3545⟩⟩,⟨⟨⟨Z288,Z3816,Z288,Z288⟩,⟨Z1181,(R (R (R (R (R (R (R (R (R (R (R (R Z6501 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1181,Z1181⟩,Z1671,Z2999⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z5338,(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,Z1307,(R u101 Z2015 101),Z3267⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1451,Z2375,Z3395⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1563,(R u52 (R Z2650 u50 50) 52),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3658,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,Z1591,(R Z2784 u117 117)⟩,⟨⟨(R u67 Z345 67),Z3866,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1211,Z1211⟩,(R u107 (R u67 Z1828 67) 107),Z3101⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1382,Z2081,Z3293⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1492,Z2428,Z3458⟩⟩,⟨⟨⟨Z159,Z3701,Z159,Z159⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1095,Z1095⟩,Z1620,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z389,(R Z4045 u66 66),Z389,Z389⟩,Z1233,(R u37 Z1929 37),Z3184⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1417,(R u107 (R u105 Z2209 105) 107),Z3309⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1525,Z2486,Z3527⟩⟩,⟨⟨⟨Z258,Z3761,Z258,Z258⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1657,Z2946⟩,⟨⟨Z475,(R Z4191 u66 66),Z475,Z475⟩,Z1249,Z1977,Z3242⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1433,Z2341,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1549,(R u49 Z2589 49),Z3563⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3827,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1190,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1190,Z1190⟩,Z1675,Z3017⟩,⟨⟨(R u67 Z546 67),(R Z5534 u115 115),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1328,Z2061,Z3271⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1455,Z2382,Z3424⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1573,Z2749,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3668,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1037 u116 116),(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1601,Z2794⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1216,Z1216⟩,(R (R Z1859 u40 40) u44 44),Z3105⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1386,(R u41 Z2123 41),Z3297⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1507,(R (R Z2457 u40 40) u44 44),Z3488⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3708,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1113,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1113,Z1113⟩,Z1629,Z2840⟩,⟨⟨Z400,(R (R Z4073 u66 66) u115 115),Z400,Z400⟩,Z1237,(R u37 Z1934 37),Z3207⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,Z1421,(R u107 Z2221 107),Z3314⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1530,(R u114 (R u113 Z2553 113) 114),Z3533⟩⟩,⟨⟨⟨Z262,Z3765,Z262,Z262⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1662,Z2965⟩,⟨⟨Z479,(R (R Z4222 u66 66) u115 115),Z479,Z479⟩,Z1254,(R u37 Z1991 37),Z3255⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1443,Z2345,Z3351⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1555,(R u52 Z2635 52),Z3569⟩⟩,⟨⟨⟨Z309,Z3831,Z309,Z309⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1199,Z1199⟩,Z1742,(R u107 Z3044 107)⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R Z5850 u115 115),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,Z1332,Z2065,Z3275⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1459,Z2402,Z3432⟩,⟨⟨(R Z960 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z960 u3 3),(R Z960 u3 3)⟩,Z1577,(R (R Z2756 u50 50) u53 53),Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39897 ok39897)
