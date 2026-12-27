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
private def s38148 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359055) (lf 286725) (lf 286725)) (node (lf 101716705222823) (lf 1008911876090232866) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 15906480301)) (node (node (lf 1171471) (lf 85768752300036) (lf 1171471) (lf 1171471)) (lf 62125695672361) (lf 1044949476249747592) (lf 141303956283577)) (node (node (lf 84626873552489231146975240) (lf 79170474622992) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104730988573316399126) (lf 1826967) (lf 141304358969585)) (node (node (lf 35736342732817) (lf 900812289282998306) (lf 35736342732817) (lf 35736342732817)) (lf 105015911211163) (lf 9445746397716005126304) (lf 3178789))) (node (node (node (lf 1237135) (lf 3408225) (lf 1237135) (lf 1237135)) (node (lf 1417261) (lf 1008918473160097826) (lf 1417261) (lf 1417261)) (lf 96716463925156082222497824) (lf 140203773255855)) (node (node (lf 82208726765350394861289480) (lf 1008919572671741956) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607919) (lf 15906513101) (lf 114852675792886373586534460)) (node (node (lf 1286173) (lf 900803493189926936) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 1549291054011318296) (lf 9482770506747171700960)) (node (node (lf 123708011454623) (lf 1008900880973791266) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 7449944167) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 138546787287074) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 141300197695649) (lf 8892402629997261095088)) (node (node (lf 7674638256168252850316) (lf 83565165608964) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497287824) (lf 16040714439) (lf 141304358985951)) (node (node (lf 121506572181645) (lf 864776894657347612) (lf 121506572181645) (lf 121506572181645)) (lf 101717107974297) (lf 123709890863261) (lf 3383707)) (node (node (lf 352291) (lf 1116988373152940066) (lf 352291) (lf 352291)) (lf 139100906021021) (lf 66528037642313) (lf 3424567))) (node (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715651726) (lf 1144052852273938466) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 13691846853) (lf 2023543)) (node (node (lf 12080840853) (lf 136347495186436) (lf 12080840853) (lf 12080840853)) (lf 93091568007182266614972436) (lf 132505178579089) (lf 70927023743073)) (node (node (lf 8191075032088930599054) (lf 864777994168975390) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136902151184537) (lf 140202833862863) (lf 3375385)) (node (node (lf 56628540153895) (lf 900819985864507426) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 1941613) (lf 3260743)))) (node (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 1135012667535654946) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117023) (lf 62129856897103)) (node (node (lf 43433863667727) (lf 1134993975837704196) (lf 43433863667727) (lf 43433863667727)) (lf 35737416572945) (lf 1695949) (lf 1121531563521933496)) (node (node (lf 720660063086346376) (lf 1116971880478425104) (lf 720660063086346376) (lf 720660063086346376)) (lf 135801968418983) (lf 135254830006422) (lf 141304358904001)) (node (node (lf 53328528744465) (lf 1008898681950502946) (lf 53328528744465) (lf 53328528744465)) (lf 138001260109995) (lf 23757373474) (lf 3375401))) (node (node (node (lf 1630359) (lf 3514795) (lf 1630359) (lf 1630359)) (node (lf 90671650296583557193433100) (lf 1135019264605519906) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 96718788228421268019740704) (lf 1974385)) (node (node (lf 10035244966473436872712) (lf 123152148201476) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 132503030833321) (lf 14832738445) (lf 9445872513900345131196)) (node (node (lf 85837127537679366701088780) (lf 1008889885857431576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953542185) (lf 53332555767885) (lf 3227907)) (node (node (lf 106113677893777) (lf 1135001672419213346) (lf 106113677893777) (lf 106113677893777)) (lf 68723839311917) (lf 7449927719) (lf 3408175))) (node (node (node (lf 11342585993) (lf 3285391) (lf 11342585993) (lf 11342585993)) (node (lf 91277957943850287122169894) (lf 1117015860944044066) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9445602264933595545760) (lf 2007157)) (node (node (lf 15944596496389) (lf 94560953057284) (lf 15944596496389) (lf 15944596496389)) (lf 1378133375302656034) (lf 8781650092566125265038) (lf 9445881521099734106334)) (node (node (lf 8117288054694580748428) (lf 85767544389660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184567) (lf 123160135041180) (lf 3326221)) (node (node (lf 24741763391493) (lf 864790088797028386) (lf 24741763391493) (lf 24741763391493)) (lf 106115557073053) (lf 13282196226605860044872) (lf 3473723))) (node (node (node (lf 42334217674757) (lf 3219847) (lf 42334217674757) (lf 42334217674757)) (lf 26941189365801) (lf 179227241070663) (lf 69826975162423)) (node (node (lf 152834129723415) (lf 702640708988928016) (lf 152834129723415) (lf 152834129723415)) (lf 9002857885867424759972) (lf 132506252353681) (lf 70926889590849)) (node (node (lf 8191210140077751713934) (lf 86867056017438) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 33539064487979) (lf 14966972575) (lf 3490073)) (node (node (lf 12282306727) (lf 100062403674146) (lf 12282306727) (lf 12282306727)) (lf 69823350956079) (lf 68726792233005) (lf 3408201)))) (node (node (node (node (lf 2483200005) (lf 3293523) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 109956800512034) (lf 1400875) (lf 1400875)) (lf 140200551768223) (lf 62129856700463)) (node (node (lf 13892722831) (lf 94564845453316) (lf 13892722831) (lf 13892722831)) (lf 97318524526761) (lf 7315497029) (lf 69827377979451)) (node (node (lf 828750302635262088) (lf 711652306290196504) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653869361651826838) (lf 8120868937) (lf 141304224751809)) (node (node (lf 88521357631633) (lf 1134999473395925026) (lf 88521357631633) (lf 88521357631633)) (lf 35738222026805) (lf 1908901) (lf 3506473))) (node (node (node (lf 13745036271621) (lf 3260771) (lf 13745036271621) (lf 13745036271621)) (node (lf 90673421238059478307602444) (lf 1080977167783411746) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 141300197744825) (lf 13577380161132323209264)) (node (node (lf 114909770817679) (lf 139646433280004) (lf 114909770817679) (lf 114909770817679)) (lf 106114751733905) (lf 5302181903) (lf 9445872510601273245884)) (node (node (lf 88521223397525) (lf 1134990677302853656) (lf 88521223397525) (lf 88521223397525)) (lf 66524279119913) (lf 53332555702301) (lf 3424517)) (node (node (lf 123705863905425) (lf 864786790262095906) (lf 123705863905425) (lf 123705863905425)) (lf 68723570810909) (lf 108203214782563847118569510) (lf 3522863))) (node (node (node (lf 13490266249) (lf 3457393) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943849737030778894) (lf 136347495743522) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1613893) (lf 68727329169461)) (node (node (lf 46730922074117) (lf 105557411512324) (lf 46730922074117) (lf 46730922074117)) (lf 12483739827) (lf 132506252353743) (lf 2105473)) (node (node (lf 8117414157133615890572) (lf 1116978477548191772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288703145) (lf 53332689936415) (lf 3440913)) (node (node (lf 10773132750418740527108) (lf 98961684070434) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100905971885) (lf 16175145129) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 1695943) (lf 17114783927)) (node (node (lf 12282175639) (lf 783705503086952464) (lf 12282175639) (lf 12282175639)) (lf 9002857885867424645268) (lf 761941) (lf 70926621089889)) (node (node (lf 18144022437905) (lf 1116979577059819550) (lf 18144022437905) (lf 18144022437905)) (lf 94905178124558541550665770) (lf 70925010329633) (lf 3440925)) (node (node (lf 26940786663461) (lf 1144014369366392866) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 1639378441399271468) (lf 3539273)))) (node (node (node (node (lf 1171593) (lf 3211615) (lf 1171593) (lf 1171593)) (node (lf 102816082665643) (lf 1117002666804314146) (lf 102816082665643) (lf 102816082665643)) (lf 35738356260921) (lf 69826438094895)) (node (node (lf 13892968591) (lf 102261426962436) (lf 13892968591) (lf 13892968591)) (lf 106114751783081) (lf 7315496973) (lf 17047707834)) (node (node (lf 155035032076315) (lf 810731499300339736) (lf 155035032076315) (lf 155035032076315)) (lf 31339772813353) (lf 6510157849) (lf 141303956250849)) (node (node (lf 106113677910169) (lf 864785690750451746) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 2007237) (lf 3260715))) (node (node (node (lf 40133852209157) (lf 3424615) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488486564) (lf 123151745450018) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115557105825) (lf 132507191877809)) (node (node (lf 114910844690577) (lf 918836584202731578) (lf 114910844690577) (lf 114910844690577)) (lf 7084346957107568115856) (lf 14027448519) (lf 115457138711704186634747966)) (node (node (lf 103914654638229) (lf 774704900767760412) (lf 103914654638229) (lf 103914654638229)) (lf 66524816023577) (lf 68725718556701) (lf 3490053)) (node (node (lf 8265006124671624773784) (lf 95663149137954) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115557187741) (lf 62129454243881) (lf 3424565))) (node (node (node (lf 15944059559941) (lf 3309941) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403519221903) (lf 1135039055815114786) (lf 131403519221903) (lf 131403519221903)) (lf 46734412128261) (lf 139104933028021)) (node (node (lf 46732801187861) (lf 5637423108) (lf 46732801187861) (lf 46732801187861)) (lf 64325524299813) (lf 132505178579145) (lf 70927023841345)) (node (node (lf 52228882882575) (lf 774706000279388190) (lf 52228882882575) (lf 52228882882575)) (lf 136901614280873) (lf 1576329145188204574) (lf 3162391)) (node (node (lf 98967590600869) (lf 1116991671687872546) (lf 98967590600869) (lf 98967590600869)) (lf 35738356244535) (lf 136905372803273) (lf 3522881))) (node (node (node (lf 94568470151309) (lf 3506559) (lf 94568470151309) (lf 94568470151309)) (lf 62126769446959) (lf 1044949476249747652) (lf 136905775554745)) (node (node (lf 1302679) (lf 864770297587580944) (lf 1302679) (lf 1302679)) (lf 93696104730989123407855654) (lf 6241820693) (lf 141304359002361)) (node (node (lf 53328528793617) (lf 810740295393411106) (lf 53328528793617) (lf 53328528793617)) (lf 105016045559963) (lf 141302345474257) (lf 3359007)) (node (node (lf 89464347790445215167578120) (lf 900825483422728226) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405487) (lf 139104396091565) (lf 3440973))))) (node (node (node (node (node (lf 17314365444) (lf 3440975) (lf 17314365444) (lf 17314365444)) (node (lf 101716705222821) (lf 105559961894946) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117047) (lf 1135039063399170220)) (node (node (lf 25840603766799) (lf 1116978477548142596) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605713) (lf 1044949476249731208) (lf 1153058410315284712)) (node (node (lf 101715094446217) (lf 1008885487810920464) (lf 101715094446217) (lf 101715094446217)) (lf 135802102669491) (lf 2023623) (lf 141304358969569)) (node (node (lf 53328528777233) (lf 918826688060915746) (lf 53328528777233) (lf 53328528777233)) (lf 138001528610987) (lf 1153045214564843680) (lf 3227941))) (node (node (node (lf 1368207) (lf 3440993) (lf 1368207) (lf 1368207)) (node (lf 59926403964965) (lf 112157031759906) (lf 59926403964965) (lf 59926403964965)) (lf 96718788228421268288241712) (lf 139654084813006)) (node (node (lf 10035172900632860393480) (lf 113256543404036) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 132503030849681) (lf 14027432077) (lf 139105067245789)) (node (node (lf 33537051025421) (lf 918817891967844376) (lf 33537051025421) (lf 33537051025421)) (lf 66524816023607) (lf 1549304248956256280) (lf 9482770506746634698944)) (node (node (lf 88521223381137) (lf 94564845453346) (lf 88521223381137) (lf 88521223381137)) (lf 35738221977629) (lf 7986815079) (lf 3506477))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 139646433132578) (lf 1433647) (lf 1433647)) (lf 141300197630113) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850312) (lf 85764188897284) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827363070096) (lf 16040845519) (lf 141304358953199)) (node (node (lf 121508719730837) (lf 900805692213182492) (lf 121508719730837) (lf 121508719730837)) (lf 136901614297269) (lf 139103322218653) (lf 3178761)) (node (node (lf 417827) (lf 1135002771930857506) (lf 417827) (lf 417827)) (lf 106115557138605) (lf 66528037642281) (lf 3473719))) (node (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (lf 8781505959783715618958) (lf 1630279) (lf 69827109511271)) (node (node (lf 12080873621) (lf 138546786877444) (lf 12080873621) (lf 12080873621)) (lf 93091568025196665124454420) (lf 132506252353737) (lf 70927023743041)) (node (node (lf 8191210140627843104918) (lf 900806791724810270) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 123710025097375) (lf 3408153)) (node (node (lf 56628540203047) (lf 918834384642424866) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 68727060930637) (lf 3293511)))) (node (node (node (node (lf 1409392645) (lf 3195219) (lf 1409392645) (lf 1409392645)) (node (lf 8560118005452542083208) (lf 1144019866924613666) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 62129856897071)) (node (node (lf 1216014783430770703) (lf 1144001175226662916) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 62126769446953) (lf 1687756) (lf 1153058410315186360)) (node (node (lf 828750302635278484) (lf 1134986279256342544) (lf 828750302635278484) (lf 828750302635278484)) (lf 135802505322663) (lf 6510256201) (lf 141304358772929)) (node (node (lf 53330676293657) (lf 92365822165026) (lf 53330676293657) (lf 53330676293657)) (lf 138001260109979) (lf 1941737) (lf 3408169))) (node (node (node (lf 1630375) (lf 3539297) (lf 1630375) (lf 1630375)) (node (lf 90673421238059478307651620) (lf 1144026463994478626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 96718788228420168508112928) (lf 13577380161132323242088)) (node (node (lf 10035244966473436856328) (lf 131948912361476) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 106114751766673) (lf 8707854109071898083468) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280084) (lf 83569729093656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953542169) (lf 68725987057749) (lf 3326211)) (node (node (lf 123705863938193) (lf 1144008871808172066) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311901) (lf 7986798663) (lf 3440943))) (node (node (node (lf 13490069641) (lf 3375473) (lf 13490069641) (lf 13490069641)) (node (lf 91277957880799342247591950) (lf 1135030259721961506) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 9445602264933595480224) (lf 68727597867093)) (node (node (lf 29139004497941) (lf 95660598902788) (lf 29139004497941) (lf 29139004497941)) (lf 102816619602099) (lf 123709085573321) (lf 9445881521099733975230)) (node (node (lf 8117414157133615939732) (lf 1008892084880687132) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 138553297830044) (lf 3244303)) (node (node (lf 29139809902597) (lf 900818886352863266) (lf 29139809902597) (lf 29139809902597)) (lf 139101174472877) (lf 13282196222757367775272) (lf 3506491))) (node (node (node (lf 42334217805837) (lf 3244411) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622125) (lf 13893181639) (lf 17114800375)) (node (node (lf 10671562903) (lf 711647908243685392) (lf 10671562903) (lf 10671562903)) (lf 9002857885867424759956) (lf 8855446076609906933904) (lf 70926889525345)) (node (node (lf 1318945) (lf 1008893184392314910) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 17114587295) (lf 3195163)) (node (node (lf 12282355879) (lf 1080963973643681826) (lf 12282355879) (lf 12282355879)) (lf 69823350956063) (lf 1639378441600868428) (lf 3424585)))) (node (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 1008916274136809506) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751548590) (lf 69826438291535)) (node (node (lf 113811198713999) (lf 95664357097476) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 5167947789) (lf 207816020156474)) (node (node (lf 1269787) (lf 756688302966587416) (lf 1269787) (lf 1269787)) (lf 9076653868811560468630) (lf 5704851481) (lf 141304224686305)) (node (node (lf 106113677910173) (lf 1144006672784883746) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 2007277) (lf 3522857))) (node (node (node (lf 22541129293829) (lf 3309923) (lf 22541129293829) (lf 22541129293829)) (node (lf 103915728511141) (lf 1117005965339246626) (lf 103915728511141) (lf 103915728511141)) (lf 141300197744817) (lf 13577380161132188991536)) (node (node (lf 114910844559503) (lf 9371729701549977747484) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607913) (lf 6375989263) (lf 2089087)) (node (node (lf 121506840682651) (lf 1143997876691812376) (lf 121506840682651) (lf 121506840682651)) (lf 66524279119897) (lf 68725987057693) (lf 3449251)) (node (node (lf 123708011454617) (lf 900815587817930786) (lf 123708011454617) (lf 123708011454617)) (lf 68723570745373) (lf 1908841) (lf 3277107))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524510375) (lf 138546787434530) (lf 97318524510375) (lf 97318524510375)) (lf 46734412161093) (lf 1675407239156768852)) (node (node (lf 46732801155093) (lf 109955994894340) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 123709085573265) (lf 70927023841401)) (node (node (lf 1302559) (lf 1134992876326109212) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 69825498701855) (lf 3457297)) (node (node (lf 11611218085) (lf 1008905279020367906) (lf 11611218085) (lf 11611218085)) (lf 139100905971869) (lf 16712016073) (lf 3440961))) (node (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 1646665) (lf 139654621749430)) (node (node (lf 1253527) (lf 810727101253828624) (lf 1253527) (lf 1253527)) (lf 34638307680279) (lf 696389) (lf 70926621089857)) (node (node (lf 35736342749209) (lf 1144001175226695710) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124558541550665754) (lf 8657838113) (lf 3473693)) (node (node (lf 57728185999369) (lf 900822184887795746) (lf 57728185999369) (lf 57728185999369)) (lf 69823216672799) (lf 16980517101) (lf 3162443)))) (node (node (node (node (lf 1237129) (lf 3244383) (lf 1237129) (lf 1237129)) (node (lf 11678351531) (lf 1135017065582231586) (lf 11678351531) (lf 11678351531)) (lf 35738356228129) (lf 140203907735759)) (node (node (lf 113811198828687) (lf 105559961894916) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 12249124504285601103884) (lf 2072701)) (node (node (lf 102815008792731) (lf 819738698689298456) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 8120967193) (lf 141303956250817)) (node (node (lf 123705863954585) (lf 900814488306286626) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 2007205) (lf 3375405))) (node (node (node (lf 40134925950981) (lf 3457383) (lf 40134925950981) (lf 40134925950981)) (node (lf 8707655931444491223180) (lf 6845792290) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 141300197728417) (lf 141303419347121)) (node (node (lf 6493974569610265067656) (lf 1144026463994544204) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 14966989007) (lf 115457138711704186634616894)) (node (node (lf 121506840682645) (lf 783712100156719132) (lf 121506840682645) (lf 121506840682645)) (lf 66524279021593) (lf 68725718491165) (lf 3514795)) (node (node (lf 8265006124671490523280) (lf 1008901980485435426) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472891) (lf 66527500755017) (lf 3473717))) (node (node (node (lf 24740152582149) (lf 3252619) (lf 24740152582149) (lf 24740152582149)) (node (lf 7010555477762724118670) (lf 1144046255204073506) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1459212463857270853) (lf 16712114357)) (node (node (lf 46732801122309) (lf 123151745040388) (lf 46732801122309) (lf 46732801122309)) (lf 93089501971846011145191444) (lf 114912724066449) (lf 70927023808625)) (node (node (lf 86441664369572614550798350) (lf 783713199668346910) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614280857) (lf 15101321423) (lf 3211543)) (node (node (lf 1368103) (lf 1135006070465789986) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 136905372803241) (lf 3547567))) (node (node (node (lf 112160656195725) (lf 3539327) (lf 112160656195725) (lf 112160656195725)) (lf 62125695688721) (lf 936859236700815496) (lf 141303956300009)) (node (node (lf 12282224791) (lf 900799095143415824) (lf 12282224791) (lf 12282224791)) (lf 93696104730989123407855638) (lf 7852433429) (lf 141304359002353)) (node (node (lf 53330676293663) (lf 819747494782369826) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276715) (lf 1153045214564942032) (lf 3440927)) (node (node (lf 89464347826474012186542088) (lf 918839882200645666) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405471) (lf 132507057627309) (lf 3457357))))) (node (node (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 1080969471201902626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691307167) (lf 1957999)) (node (node (lf 43432789811215) (lf 819741997224148996) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 647245) (lf 9445854497302812360888)) (node (node (lf 101715631349897) (lf 79171682582544) (lf 101715631349897) (lf 101715631349897)) (lf 135802505339063) (lf 1630359) (lf 141304358969537)) (node (node (lf 53330676293661) (lf 927833887449874466) (lf 53330676293661) (lf 53330676293661)) (lf 138001528610971) (lf 1153045214430625952) (lf 3326245))) (node (node (node (lf 1630351) (lf 3473761) (lf 1630351) (lf 1630351)) (node (lf 59926672416781) (lf 1080976068271767586) (lf 59926672416781) (lf 59926672416781)) (lf 96718788228421268288241696) (lf 139654084812974)) (node (node (lf 10035244958226898321416) (lf 1080977167783411716) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 106114751766697) (lf 14832738501) (lf 139105067049149)) (node (node (lf 51129237069837) (lf 927825091356803096) (lf 51129237069837) (lf 51129237069837)) (lf 31339772715033) (lf 1549304248150851608) (lf 3162371)) (node (node (lf 106113677893785) (lf 1080958476085461026) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 7047274535) (lf 3522861))) (node (node (node (lf 9740205152083657170948) (lf 3244397) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585039) (lf 123152148201506) (lf 61027123585039) (lf 61027123585039)) (lf 7121298999747529801888) (lf 9445818464106941382832)) (node (node (lf 7674638256168252833928) (lf 86863700541444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14966972559) (lf 141304358953151)) (node (node (lf 121508719730829) (lf 918820090991099932) (lf 121508719730829) (lf 121508719730829)) (lf 106115288719529) (lf 139103053652125) (lf 3178765)) (node (node (lf 1351717) (lf 1144009971319816226) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 62129453998121) (lf 3359035))) (node (node (node (lf 24740957888517) (lf 3539321) (lf 24740957888517) (lf 24740957888517)) (lf 8781505959233624260750) (lf 56630151028807) (lf 69827109511223)) (node (node (lf 1237015) (lf 139646432722948) (lf 1237015) (lf 1237015)) (lf 93091568025198314593222676) (lf 123709085524113) (lf 70927023611969)) (node (node (lf 8191210140627843104910) (lf 918821190502727710) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7084382990303170461848) (lf 140202833862815) (lf 3424537)) (node (node (lf 10847144912192706764834) (lf 100061195714594) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 69823350956087) (lf 68727060930605) (lf 3342663)))) (node (node (node (node (lf 2483134469) (lf 3227987) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 918844280247222306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866527) (lf 69826572574799)) (node (node (lf 10671497359) (lf 92365822164996) (lf 10671497359) (lf 10671497359)) (lf 62125695639569) (lf 1679437) (lf 1153058410180968632)) (node (node (lf 828746454143238280) (lf 1143993478645301264) (lf 828746454143238280) (lf 828746454143238280)) (lf 7010591510958326464662) (lf 8120967253) (lf 141304224751857)) (node (node (lf 53330676293649) (lf 1080956277062172706) (lf 53330676293649) (lf 53330676293649)) (lf 7010609527555859234970) (lf 2007273) (lf 3424553))) (node (node (node (lf 891803995751956616) (lf 3162467) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 90673421184014633310388236) (lf 1008919572671741986) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 106115691421873) (lf 13577312605488510992432)) (node (node (lf 97316511015053) (lf 136347495743492) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607917) (lf 1695823) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280076) (lf 1080947480969101336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023605) (lf 53332555767837) (lf 3391749)) (node (node (lf 123708011454621) (lf 810743593928343586) (lf 123708011454621) (lf 123708011454621)) (lf 33538661785629) (lf 7986798631) (lf 3457327))) (node (node (node (lf 11342651529) (lf 3408241) (lf 11342651529) (lf 11342651529)) (node (lf 91277957943850287122169870) (lf 1144037459110920226) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9445602264933327044768) (lf 68727597867061)) (node (node (lf 46731190542357) (lf 98959536439300) (lf 46731190542357) (lf 46731190542357)) (lf 12215287987) (lf 132505178595529) (lf 9445881521099197104318)) (node (node (lf 8117414157133615939724) (lf 85768752349212) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297257) (lf 1826911) (lf 3375377)) (node (node (lf 29140078338053) (lf 918833285130780706) (lf 29140078338053) (lf 29140078338053)) (lf 139101174472861) (lf 16712081641) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189365777) (lf 13893181639) (lf 140204444672183)) (node (node (lf 100615985504407) (lf 756683904920076304) (lf 100615985504407) (lf 100615985504407)) (lf 9002839869819446395028) (lf 8855446076609772716176) (lf 70926889525313)) (node (node (lf 18144022470673) (lf 86868263976990) (lf 18144022470673) (lf 18144022470673)) (lf 67623924883483) (lf 1144037465621381278) (lf 3244315)) (node (node (lf 100067236446375) (lf 1116992771199516706) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705567) (lf 1639378441600868396) (lf 3457353)))) (node (node (node (node (lf 4630814725) (lf 3211609) (lf 4630814725) (lf 4630814725)) (node (lf 1342104577746755618) (lf 109958008471586) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 9371810785588483047582) (lf 69826438291503)) (node (node (lf 11745353871) (lf 98962892029956) (lf 11745353871) (lf 11745353871)) (lf 97318524526737) (lf 7315628109) (lf 140204713140411)) (node (node (lf 32437673631771) (lf 774702701744504856) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 8120868889) (lf 141304224686273)) (node (node (lf 123705863954589) (lf 783720896249823266) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026781) (lf 1941701) (lf 3195179))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 40133315338245) (lf 40133315338245)) (node (lf 130304812916909) (lf 1135020364117164066) (lf 130304812916909) (lf 130304812916909)) (lf 106115557171377) (lf 132507192074417)) (node (node (lf 97317584773261) (lf 918828887621337132) (lf 97317584773261) (lf 97317584773261)) (lf 132503030800529) (lf 7449731087) (lf 69827243663455)) (node (node (lf 121506572230805) (lf 711654505313452060) (lf 121506572230805) (lf 121506572230805)) (lf 35737953443865) (lf 68725718556749) (lf 3457285)) (node (node (lf 123708011454609) (lf 918829986595848226) (lf 123708011454609) (lf 123708011454609)) (lf 106115557187765) (lf 66528037642343) (lf 3375413))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403519221931) (lf 139646433280034) (lf 131403519221931) (lf 131403519221931)) (lf 42336097181701) (lf 1675407238955171892)) (node (node (lf 29139004465157) (lf 112155286585348) (lf 29139004465157) (lf 29139004465157)) (lf 33538930286629) (lf 132505178595473) (lf 70927023841393)) (node (node (lf 18144022421519) (lf 1144000075715067932) (lf 18144022421519) (lf 18144022421519)) (lf 136902151184565) (lf 69825364353055) (lf 3490065)) (node (node (lf 12148088997) (lf 98962892029986) (lf 12148088997) (lf 12148088997)) (lf 139100905906333) (lf 16712016041) (lf 3473729))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 12101532526851584983048) (lf 2039929)) (node (node (lf 12282175639) (lf 819734300642787344) (lf 12282175639) (lf 12282175639)) (lf 65424633258007) (lf 958549) (lf 70926620958785)) (node (node (lf 53328528793625) (lf 774711497837576226) (lf 53328528793625) (lf 53328528793625)) (lf 94905178115550791936065562) (lf 12987084341976450695200) (lf 3490077)) (node (node (lf 89462576903014139050622984) (lf 102260219002914) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216607263) (lf 16175177933) (lf 3244363)))) (node (node (node (node (lf 1368201) (lf 3318163) (lf 1368201) (lf 1368201)) (node (lf 12483657899) (lf 1144024264971190306) (lf 12483657899) (lf 12483657899)) (lf 35738222010401) (lf 140203907735727)) (node (node (lf 1187857) (lf 109958008471556) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 14027432133) (lf 70926889558125)) (node (node (lf 12483526811) (lf 837753097467215896) (lf 12483526811) (lf 12483526811)) (lf 66524279136309) (lf 8120770585) (lf 141303956119745)) (node (node (lf 106113677910161) (lf 927836086473162786) (lf 106113677910161) (lf 106113677910161)) (lf 33539064438813) (lf 1613989) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 3506535) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 131948912214050) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 106115288670369) (lf 9445818464107210014928)) (node (node (lf 7674566190327676371080) (lf 1144052852273938516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 16040730831) (lf 115457138711704186097745982)) (node (node (lf 121506840682637) (lf 810733698323595292) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719541) (lf 12839492374438441812044) (lf 3522821)) (node (node (lf 303139) (lf 95664357097506) (lf 303139) (lf 303139)) (lf 103916399665325) (lf 66527500754985) (lf 3506485))) (node (node (node (lf 42332338626565) (lf 3408249) (lf 42332338626565) (lf 42332338626565)) (node (lf 8781505959783715651750) (lf 1135043453861691426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1459212463857246212) (lf 16980549813)) (node (node (lf 99516339658901) (lf 6845382660) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337380) (lf 132506252353741) (lf 70927023808609)) (node (node (lf 86441664369572614550765582) (lf 810734797835223070) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288604825) (lf 17114603743) (lf 3227927)) (node (node (lf 30239724216359) (lf 1144013269854748706) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 136904835670185) (lf 3260741))) (node (node (node (lf 112161729937549) (lf 79171682435076) (lf 112161729937549) (lf 112161729937549)) (lf 35737416605737) (lf 8560226109437932765320) (lf 141303956299961)) (node (node (lf 1499287) (lf 918813493921333264) (lf 1499287) (lf 1499287)) (lf 93696104703966975552176150) (lf 1827015) (lf 141304359002337)) (node (node (lf 18143888220177) (lf 837761893560287266) (lf 18143888220177) (lf 18143888220177)) (lf 105015911276699) (lf 1013431976714698912) (lf 3473695)) (node (node (lf 89464347826477860678582280) (lf 927847081589604386) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117051) (lf 16980484301) (lf 3490125))))) (node (node (node (node (node (lf 1409359877) (lf 3490127) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 1116998268757737506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117039) (lf 69826572574823)) (node (node (lf 43433863553039) (lf 86868263944196) (lf 43433863553039) (lf 43433863553039)) (lf 62125695672337) (lf 22146564172) (lf 1153058410315284664)) (node (node (lf 6789122479188201341064) (lf 1080943082922590224) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135802102669479) (lf 2023575) (lf 141304358904033)) (node (node (lf 35736342700049) (lf 92364614205474) (lf 35736342700049) (lf 35736342700049)) (lf 102816351084699) (lf 843811) (lf 3309863))) (node (node (node (lf 1368215) (lf 3490145) (lf 1368215) (lf 1368215)) (node (lf 59927477723149) (lf 1117004865827602466) (lf 59927477723149) (lf 59927477723149)) (lf 96718788228421268288176160) (lf 139654017433774)) (node (node (lf 10035244966473436872716) (lf 6845792260) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 97318390276241) (lf 13758931085) (lf 9445872513900345131228)) (node (node (lf 85835946946058649289785356) (lf 83568521134104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524279136297) (lf 1810525) (lf 3195139)) (node (node (lf 123705863938201) (lf 1116987273641295906) (lf 123705863938201) (lf 123705863938201)) (lf 35738221912093) (lf 7449927751) (lf 3359023))) (node (node (node (lf 10268844169) (lf 3342701) (lf 10268844169) (lf 10268844169)) (node (lf 91276186993368266130636814) (lf 1080987063388209186) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 9445602264933595545776) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 92361661366276) (lf 1220629) (lf 1220629)) (lf 32439284441139) (lf 16040714383) (lf 141304358887647)) (node (node (lf 6936696433977169445004) (lf 927827290380058652) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719513) (lf 138553499295948) (lf 3293453)) (node (node (lf 29140078370853) (lf 819754091852234786) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 66527500509225) (lf 3440955))) (node (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (lf 1450033) (lf 179225630408775) (lf 66528440279095)) (node (node (lf 30238650343447) (lf 684626310479413264) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995733) (lf 132505178546321) (lf 70926889590897)) (node (node (lf 8191210140627843072142) (lf 927828389891686430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1531963) (lf 17114587343) (lf 3473689)) (node (node (lf 11745435815) (lf 1008906378532012066) (lf 11745435815) (lf 11745435815)) (lf 35738356146207) (lf 62129722466349) (lf 3375433)))) (node (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 927851479636181026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015642808479) (lf 69826572574767)) (node (node (lf 11745239183) (lf 927836086473162756) (lf 11745239183) (lf 11745239183)) (lf 62126769446929) (lf 6241755205) (lf 2056315)) (node (node (lf 828750302635278472) (lf 702645107035439128) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076626847213796245654) (lf 6510256153) (lf 141304224751841)) (node (node (lf 88521357631641) (lf 1116985074618007586) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 1908933) (lf 3457321))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 113256543404066) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 106115691389105) (lf 13577380161132323242032)) (node (node (lf 97317584773263) (lf 138546787434500) (lf 97317584773263) (lf 97317584773263)) (lf 132503030833297) (lf 7449731143) (lf 9335178535360133824700)) (node (node (lf 85837127663781805736230924) (lf 1116976278524936216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 31339638497305) (lf 68725987057741) (lf 3416479)) (node (node (lf 106113677861009) (lf 819750793317302306) (lf 106113677861009) (lf 106113677861009)) (lf 68723570810925) (lf 6912794663) (lf 3506479))) (node (node (node (lf 13490135177) (lf 3441009) (lf 13490135177) (lf 13490135177)) (node (lf 91277957943850287122137102) (lf 131948912361506) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9445602263833815416992) (lf 66528305913909)) (node (node (lf 29138736029701) (lf 100059182284804) (lf 29138736029701) (lf 29138736029701)) (lf 12483723443) (lf 114912858284177) (lf 9445881518900173848766)) (node (node (lf 8117414155484147122316) (lf 1080949679992356892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614297241) (lf 69825498701903) (lf 3408145)) (node (node (lf 10773132750418941878306) (lf 927840484519739426) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103915996946589) (lf 16175145161) (lf 3375425))) (node (node (node (lf 9887797121271134814221) (lf 3441021) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 62125695688749) (lf 1646791) (lf 16712130743)) (node (node (lf 10671562903) (lf 774698303697993744) (lf 10671562903) (lf 10671562903)) (lf 9002857884217955877012) (lf 2768980) (lf 70926889394241)) (node (node (lf 35736342749213) (lf 1080950779503984670) (lf 35736342749213) (lf 35736342749213)) (lf 94902964506261946789871642) (lf 1843297) (lf 3391773)) (node (node (lf 1384489) (lf 1135007169977434146) (lf 1384489) (lf 1384489)) (lf 34638307647519) (lf 1639371844329504812) (lf 3490121)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3244381) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1342104577880973346) (lf 1080973869248479266) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1581121) (lf 61029808201775)) (node (node (lf 13892837519) (lf 100062403674116) (lf 13892837519) (lf 13892837519)) (lf 132503030849709) (lf 6241755149) (lf 16913490106)) (node (node (lf 155035032059931) (lf 783709901133463576) (lf 155035032059931) (lf 155035032059931)) (lf 35737953558581) (lf 8120967241) (lf 141304224555201)) (node (node (lf 88521357598865) (lf 819749693805658146) (lf 88521357598865) (lf 88521357598865)) (lf 68723839311931) (lf 1941669) (lf 3244331))) (node (node (node (lf 22541666164741) (lf 3359079) (lf 22541666164741) (lf 22541666164741)) (node (lf 6936768500368374268044) (lf 1144027563506122786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 106115557171361) (lf 141303419363505)) (node (node (lf 97317584773257) (lf 918829987132964910) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607889) (lf 12322920488879339913230) (lf 115457138711704186634747998)) (node (node (lf 88521223348365) (lf 756690501989842972) (lf 88521223348365) (lf 88521223348365)) (lf 66524816023593) (lf 51132995575837) (lf 3482023)) (node (node (lf 7084274890716363292816) (lf 927837185984806946) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 62129454243913) (lf 3391797))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 1117024657037197346) (lf 131403519221927) (lf 131403519221927)) (lf 46734143692805) (lf 16980582645)) (node (node (lf 46731190509573) (lf 113254932430852) (lf 46731190509573) (lf 46731190509573)) (lf 33538930286613) (lf 123709085556937) (lf 70927023841377)) (node (node (lf 34636696870935) (lf 756691601501470750) (lf 34636696870935) (lf 34636696870935)) (lf 101716973658265) (lf 1576312652513787934) (lf 3522833)) (node (node (lf 12148121765) (lf 1080962874132037666) (lf 12148121765) (lf 12148121765)) (lf 1564735) (lf 15638012073) (lf 3506497))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 128107132035209) (lf 113643749955258445950943288)) (node (node (lf 12282224791) (lf 837748699420704784) (lf 12282224791) (lf 12282224791)) (lf 93694038668630720082395158) (lf 696341) (lf 70926084087873)) (node (node (lf 35736342749201) (lf 783718697226534946) (lf 35736342749201) (lf 35736342749201)) (lf 94905178124557991190806554) (lf 141302345490593) (lf 3522845)) (node (node (lf 89464347826477860678582308) (lf 1008908577555300386) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405495) (lf 16175177901) (lf 3391821)))) (node (node (node (node (lf 1630345) (lf 3375457) (lf 1630345) (lf 1630345)) (node (lf 12483674283) (lf 112155823800354) (lf 12483674283) (lf 12483674283)) (lf 70922862567481) (lf 132507191861423)) (node (node (lf 26940249612301) (lf 112157031759876) (lf 26940249612301) (lf 26940249612301)) (lf 106114751783057) (lf 14832771277) (lf 114852675792889672658419804)) (node (node (lf 12483543195) (lf 864774695634092056) (lf 12483543195) (lf 12483543195)) (lf 35737953558569) (lf 1549304248956256328) (lf 141303419248833)) (node (node (lf 123705863954577) (lf 94563637493794) (lf 123705863954577) (lf 123705863954577)) (lf 68723570860077) (lf 1099008067021340836) (lf 3440941))) (node (node (node (lf 40133852274697) (lf 3539303) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 136347495596066) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 141300197695665) (lf 9445818464107210014896)) (node (node (lf 7674638247921714299016) (lf 79167119032324) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 14027448463) (lf 115457138711701987074490430)) (node (node (lf 103914386137229) (lf 819740897712554012) (lf 103914386137229) (lf 103914386137229)) (lf 101717107974313) (lf 139103322218701) (lf 3547567)) (node (node (lf 319523) (lf 1080959575597105186) (lf 319523) (lf 319523)) (lf 139100906021037) (lf 57731273269289) (lf 3359031))) (node (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781442908838841073806) (lf 1144050653250650146) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 13758963909) (lf 138555110105268)) (node (node (lf 10470228117) (lf 131948911804420) (lf 10470228117) (lf 10470228117)) (lf 93091568025198314593337364) (lf 123709085556881) (lf 70927023808577)) (node (node (lf 7010483411371519295630) (lf 819741997224181790) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136902151184553) (lf 15101321375) (lf 3326231)) (node (node (lf 56628003282983) (lf 864791188308672546) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 1117024664621220008) (lf 3227975))) (node (node (node (lf 112161730035853) (lf 83569729011716) (lf 112161730035853) (lf 112161730035853)) (lf 26941055115281) (lf 1044945627757707400) (lf 136905775456441)) (node (node (lf 1253401) (lf 927820693310291984) (lf 1253401) (lf 1253401)) (lf 93696104730989123407757334) (lf 2023647) (lf 141304359002305)) (node (node (lf 35736342732825) (lf 864783491727163426) (lf 35736342732825) (lf 35736342732825)) (lf 138001528610995) (lf 1153045214564941984) (lf 3490079)) (node (node (lf 89464347826477860678565896) (lf 105558753935394) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372719) (lf 16980484269) (lf 3539277))))))
set_option maxRecDepth 524288 in
private def p38148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c6572842690db21b43fb849a8ea71d4c1d5853914e204ba613c66f0d1530962148abd176d2fbe04b846d17dd308e15a80c298430bfc12787c18f8221843d54c1f83ce02541314c1d8c3e122a41dc2ff0b6220ec3e14c1b819604ba60cc2790851305e0f3809904c530560758c13880a02540b34c11897a122a41dc8531075303e30a86be981b1bc43184c0b8b5207e2604c3a9084d301e3138640980b008c05f410781ba041a601c4d9099a122a600cad503fd2ffe43b86be97fb2a3c1184bfb89aa13842454bf980be08a25fbc3cb04811fc626c848a8e7f1cfc3f847fb80e22f3a39bc49b0e6e1fea5fac1db00592fce1f0842097e3134426e848a97df158c2644bed8136059a5f5c2b101851cbe0b783a308551cb6397872d002d2fa6010801b01852f9e08e81608fdb214c3f64a97802e2a5c3c54be58336059a5f1c3e505fd2f861a0810a8ed320a43b44ba189ba2e825efc583093e15fa5eec585097615fa5edc6e30c1a18c25ecc27b010602a25ebc78f03fd29ae01b80cf14d607fa3c6c6e307d62e7c214475580ea2f3a39dca9b0f151cce42788550e661cec3c6875503fe00340554bd583fa2f4e59f824e94d729ac0804bd189361d3c43687f6979f023c14a80be979b1edc0ff4bcb838e0e841724ad595aa1e323f5c4750fd618c25e4c07101751ede3db886d0f151dbe097876f08492e3e1478b8e978f199c1918676971f16d43048b8f0ced2a7e2de866703c219dc54f81fc8f1f214c3c74bc58fa61ccc3c68bc383fa00240fb4bc1869e2efe078810e960f154c2ba8b070c6120de43986be8e831d0441b85b0977b1c2c2b08582975316c45d4862a95af181c318487395ae21ca5ddc1e1063e0f8c56f4bb98a7e16125dbc0a7000a02a25dac70f0a8616125d9c5450d5d0bee163839105b60bec3df87b497631d540ff873b0f212ebe55c842495bf2b7c17f4bad89ae132c2454bab8b6218c45d4cad7106d2e9e0fe8ba58b621e2443a88369747135c5d0c5410b092e7e35f8b9d94e61f3a5cdc4cf09b6122a5ccc4d309be122a59ec78d167a08c25cbca8903fd2e562028262972717dc3204b91833e030a5c7c86310a218c25c6c0f116a92e2e1fb82ce971301cc5504b878c82191c384862696072c0c2b64b8380ea2e0a5c2c4db1542030c253802508f92e0e1558aa09703023c14f8ae70946030a5bfc29916fb079c1064b7b86c62b6a5bcc49d08fd2dde335850896eb196c3464b7380e602f25b8c54109552dbe03a82a7017d2db61d0822896d7186c2644b69856a08323b2c7330ec92d9e267848096cb1c543234b63856e13540614b6184720dec1684b5f83ce08125aec0fd16092d6e2ce847c96b317ec2554b5786c60432568c54115a12d561ff83108f3b1e741164b538c3e19125a8c711169f195c3464b4d957a10a25a2c3a116892d2e36886448f3b1e745a4c86d10992d1e1d38b4588562d0e547822896831c7c2c147bf90ea1efa59fc7a70f112cf6430879e965f0a745974b3b8a7e15ea3bfc73b0efd2ce63838626966f117c2414b358186128c05d4b3383d2082a598c29b165f079c10448658e7e2192596c5430d612cae04882b1165306d426980c2964f0d8c0874b2587ce091a591c55d0af52a1e2148a870ced1dd639d877496430ad43234b1f836a2c7615880c496371d544148854962b134c0d88b14963321843e04b1789a606d458ac09301852bae3aa8aeb084d2c4e39d8754876b0bc417683b505a12c461258b0f8f4e1d32586c47f0972120a585c5d5041d2c2631888510fa92c1e412885190a62142582c08f03d600b23d6c7370f591e9e43a87a69607100c1884b01835e0d1c083487b8e7e21ea57fc1af157d2bf637a83e708512bee0d7810695f30edc10f4af78432098232cc65905e12bd6378863295e718cc42bc73f10ad2bbe577847a95e30f0c1784aef8b1e1202576c3e30dee10a2575c73b0fad2b4e2a28ad295d311bc23d4ae7811e0a7c05d4ae58fae2b8e414882690bf218442f4abb8f5a2aec2144ae1817612fc0624adf88522ae655c87be951b0d4c088476f951a1dba56ec3a508452b6e0d8810e95b31e9c56bc875109529ae535878e8fd71fac56ac861109d2b4e1e986590d612b460d584df0b092b3e0ca8acd8aca15fa565c4d91593117c23e4ac788020c42562c35d021d09761fc829304320972561c70b0aba15fa560c15102920f0408f4abf86c2043a55ec7531577214c3ea4aa7954e056a3bcc8750ef111ae2358478957321d43e74ab78fa22ad643687b695671754558c65b0d112abe344859b04152ab60f48310955702a4554c4b70e9a21d44004aa78ef221d43a64aa5835a0542551c337006607fa550c0c50032030254fc78f10a6218a54ec28b0c652a6e436879c953302ac00b874f152f21b43964a87950e217a54ac7910fdf20a43f7482b8e7e20aa37dc6fb0c792a4e429875290431dbc436882095230a743204a8f8f3a2a3643687d095170f1c38a86b095131e34543c8610fa52a16028847c9507061419b842a95031c4c2c24a7f815211d43f588610ea129f60fc8a7b8ea229e6430878c94ef21b43b74a7587121a623e2c8750f8929ce43a88728f431cdc3d04a7190a61dca537c8610fd529b61e8824094d7214c3b34a6984c60fe410e4a67895a122a532c2850c65298e13c86110c61) (ReplayFast.packedGroup 6 0x1c742c241078346041a68fc0751541341607981b1008e043c07981b1008e0d6c6824d1d8a822d62688c1a91a21331e0cf8cc69a3702340c880bc9a3303cc0238afe9a2f0f841234b95812a2e5268acb0f0499344e1398bb69a2301cc687c4e1056e2a82686c35f0e3a1a2a5acc07716b1342e0398caa9a130d6c0854cab89c20ad45504a8d834a2a325bccb791955341e252849f19fd341607181088293052c0a483d500f9313e1ad868695d3012407981b110eb0d5c0874869855e190a433c06903921cb2430c0f316f515e635485790d5d216e54980aa90a701442ee484989c61c642ec863c907f0f8467c425f8032007412f483d84fe07e241cc4e30b9e11e2272c4e500962ba241ac18d051202aa419c72b0fe517762ee847e90631c34346482f851e313a416c6e115ad20a619a81fe903b07840fe480b81de05823e6c50308fd000e3e680028f0b1f343c247498f9a1d223afc7cd0ebd201640e88048e8f20743a347e3903a1f8a404c84910151f7642487dc8fc321243f0479990921e62403c85b10111ca642d87288f07216c3c1475d90b61d723efc85b0fbd200643488008e4f21a4393476b90d21daa3cac8690f291f6e43388068e73219c39c472590ce1c923acc8670eb116c63ed85b08ff31f6c3fc473d8fb61cf225bc829096d126e414849a8e6320a439847ff90a61ffa39ac8530e69204643088108e57218439547f590ea1fd22d8c83f0b61204e41e85b0902320e42d84589906a1622407c8330b11202e4188588901320bc2c44807905a1622277c81309dd201640884ee9007203c2774801901613ba25bc807096d1ffe40284b68ffb200c25b47f9901212da3fac801096d126e3fe849a8fe71fe424d473d8ffe126a243c7f5090d1ce63f98486802f1cf400b47318e72005a395c731002d000e39580028e531ca400147278e4e000a392c725000510fe0d9843e96070d245814b7d85222df25c7c6f3171d29ae1978a6a85f70f6417d4d038cd6317a57ec17b15f92bb60bd8aec95071bd45414aa385122a8a5e5c32917952dee0298b7a970b012c5c24b8d868e2e32673c04719cd336e0da8cda846f0a4c11b4c5d81e63172641c3531905340607a8c86982b066460a4bef89962fba58bc29f162d2b2e2e78aca99ff013c5744b3180922cc2595c04916552ace1ac8ab283cb06fc0f241d1837a07420e7c1bd039d057e202815e99fb117c237847e91ff28b447f4ad995b20922282c50508fd33ee38d868c980f17d42708b81180d33e60418c3a91af28b446b4cf7854a074c1074b499692228267aca2d14650816102859104192d262878c42941f28b45074b11962202a23fbc49b0c662d243fb4cf38306029a678c0f3021d28b60008587114522864508001145933be1e48a3180ee0902452c48b114a0004518499d80462cd2447c88f00022672676c3c3048133ae38286c897170c445c5830e99d332cc2454ce781e22c12410c821025110fe26f810f02120d4c071807315a210fc0624ce58da2209a671c43f085e1b3a670c083014d337e06a812e99bb1c7c64e4cdb8e3e13a42c048738d7e21cc3174b5b804a008c5ad4cd9904a15d2668c29319a1335e03080aa846f0edc10c823699ab198c5d3416588120592669c55f01f2304a668c35f0baa2df25adcb5b04112f261538bc88e6b1cd400b4ccf892218ca666c057014d332e2e9847e999312540974cc789be157c046857d095202f2662c55f1929330e2e881d3165d2ece34a8bb2998315744134cbf81ea0d2c0874cbd89ae32aa659c5cf196532ee03b81509973031c0a84cb78e322e8265ac1d501c532ce26c8caa97ab0f9c5ea4aaf869a2aba658c34d184d32be0f4802c995b174414e8b2f0b2e191a591c53f164532ae237848099530f34653c54502a1329627480c09947195c2cf4ca18faa108264fc0ef033232025efc1b3021614045ef4af984762be412043b58cb60ed207dc55f034203ec6394c9d8ba2191a64dc55f0342160a64cc29307860cf41ff844690e31f6c4384c978cc2142263dc19518f532562a081950af932362af81950afd2c0e3378509158e2c0a413c583188a15fa35bc827191a1ada649c71b0c8d32463358c8f8cae1a0a5f3c55f034231ec0b383fb17cd3236414887899171e2c0ff4c89801a07fa643c67118bd32161b0871b0b9a1a2a634c1b30e1615746348ac29907069406e810a990315ac63f4ba3835a2e8a63fc40902cd31f61fd811c98f7135c63cc54118ef157c2be4c758faa10a235dc429173a1aea639c40102cd31c62af816698df075c2fb85cd18db196c2cf4c6b87fe098a634c49f0b05319e10c82ce98cb16a40fe4c6380e615040d5815098c3173c3234c5f8aba14223dcc8610f7131762378508986f074c61b4c5b880a111262cc27b0c1e18c262bc3e5062e109262acbd10155314e38c8c518b9a191a5fbc5ff17ed313e37b818d189b18cc24c80aa98971c0430e863e98930d64024820e988f0c7c2144c45893e122a621c48b091a310624387f5101b216c40684ee987f15ac2088166987b0e3c11f4c3b976e2c3c1274b5f85222d7a61cc3e1085130de2e882a9041d30d602884d708de2bba619c059025130c60b88bb6985f0e542134a31891228c2616c489128d273e24489ce98570e9c0974c2987260dba590c4e116412b9631f84a10c89)) (q (ReplayFast.packedGroup 6 0x36ac59c86409a9b180415281d319dd33d60ea8d60994b078c61d4c6583d20cfc1054bd589d2174415a858101861c1c011808f0412189c2cb864096170d7c5854a3398ca18c24e7c535139d228638f82ad0bee138e2e784e30c8d223e38c868c8f07310c51687831142223c0d88daf091528be02485d103a602fc507c023041127f62d781f8936f16e40ef860b130b07f44b3cad50c61249615b8ca4914b219c6c2488f8f06235c4508a2d1886122c2728a0f111e00e401d892514662612447cc4319ea229446b848b11421e0c2728a0f08ae137c5168d4d13fa35bc6db80f3008e04240878cc7018e0c544b38db5130a17144db888f0392322c02b8aa1017a023c15d49b7891601d43aa80bd010228bc4db860b03be2f526dacdb718861e0c4508a2d091613945078a3390c228ca6d7c4e51b7a283a6b7ccf5114a22843c1848b09be099c1428aa100ea223a6a6cc43091622843c184e5141e28b46ce8dbc99eb122c62188a10f0613945078a2d09be17d45198c2d8e3217346298a870c7a0a8c3134a878aba1c1c2c14a358cc60fac54349cf8bc61b9c3fb49478bc620ca47fc36110871c746e485828f0722846db88d7145a310c24588ff1b3612345078457006a1e0c4c2894702d606cc0cd81a713fa0a246b788a51a9a1ce4616884301ae016405584f509e214443a78ddd19ea29dc4e78a37025e196c51a838f0bfa14fc38786b09adf235c01a8c4308ae122c5168967185a28cc46b80591886035c450848b09ba17d41448a2d0e3217346298daf0ee628dc6b78a349b5f235c5168a930e6a02840e48083111e0a5c4db4d6f8a7e195c2bd84ff0d0528de1d58db4928f310c51688d709161e0c4c288a11b36283c0798d6f114a375c4fe8d4d146e05dc0c08967128e157c4138a330916123462187391086115c6ec870f139e28d406d86511bb928de245848d18861ce442185c5051a00d422b84f509ee37744e78a3301e6122c1ad8dd9021e30b400f80591a0602ac51b87570dc636ba6eec5c5051a00d40e5832903fe1e443c587930fde1cc455a885708ea016c17285a7074a376e2f8862c9bb303746844dd794660d846eac71d1b9f209c6e4c4ff1b7d35be24584dd1b9e27f46b781770302259c66289469adf122c6e880351886115c51a8a3309ba32dc2e68c2d1b92035c02c85390756196c09789cf1ade1dca6e8c4dd150314fc5404dcf891613742fa8c431a8228ca3c1c8d70916310c4508d9b141e00d422b848d145a07bc6e7816b0366069c4fe8dd1114a0a3c2438c2d0f06035c02c84f101561d3c53b872d025e0e9c1d181ce9ba3310c51688a11b9e069c026848b1b36283c07985d11ba228ce2888a329ba72c4c0504dd186c61c64086868d0cb6038a6e7c04d091622846cd80f3145a2c9c5198c430a22283a6dbcdb70915373607381009b97178c4364dc98e321a0c27f85829b8f074c6b04dc58d620f2c03c4db389ba36ca6e1c5d308f120e6237845f107136e633785089b6f310c51689251b6e370c507846f08be11e42e98db89b87144c6214db79886228426b8db69b831c741a4866f1b7f1a2c2c686869b670acc6d94dbd8a2624926ddc4ff0d1536e628a8a329b6f144c5074db58a7204ba6d9c5f519b936c630387ea9b5f215c56b4dad8b560bfa6d5c5f5055232726d4c55f02c1369e5448422971306ac5c44da587ae112a6d1c2b3193936862d3862c9b3f0d545ba4d9d81e6011c21f4d9b88be135c67f4ac5809a2b126ccc4df1b2f06d45c144e588be13926cac71f09ba06d42c284a91a1d364e38f84dd0a8206b42c24d9180d20a142f38d8f90da21346c6c6330b4218ba6c5c73d0f492d6e32e86ae89cf139c2e78047056a2d6c05f80c3034601fc0e9820900561202624c1d5189136262f381c91065361e0e488670f1607d2450c8a1091536160e4878b03f1360e2e9835516a136062e98b509aff0eac0974d7d86c630da6bdc1e706c608126bcc10f1aef04340d280e29aeb0d741598d609ae70f4411f4d71838e17a44194d418b9a324c38d8c850542350431e4d6f83961cd26b6c45f1aa3175c23f4b4984ea18c2450cc43145a22845a4850d14652bce57987929693310c4508a2d169224946658d5097af00345eb4d6b8cae1c446964ccb88de117c0278cca9ad32c6c5ec4d678712087a6b2c46f08be136c2eb8a849ac716441204d61841e00741034d5f83462e22685c1a31a1535762d681fc9ab7074c1044d59808e06bc0614d57810609cc0544d558946191a6a9c7350ee604ba68ac27701060f9c68a80a89aa3142c5074d4f83be07e26a6ca2d145d352e237804f1595324e2e68c929a9303bc640487b8f6221ec6074d418cd6189a282c5d30a0e35042824d438bae350c1074d3380a60ad41b18d33041e141c2cd8d449a8f018c2f38c54905f2a4c428882e9a8b0d8c34448318cae20c26a1c59d03aa038c282810c9a8316643444d3f8cde2aca69ec1d317ed34ee22f84db19fd1cee39d82289a7301242ea8d3783aa2cca69ac1d316612076192881c9a5b0f346964d338b9a0ad41b1820f196a0432603c6c30a112dfe15b85f50ba2012459086410e12189c603844116fd34c6237804b159534be33586829a5b15143584d2b88de117c26c84789a5307546364d27856e06a40604d258dce1a7a691c1c919171cb46454d21836a) (q (ReplayFast.packedGroup 6 0x2cc55084db0e7314643a240b38002161c45581bf037a02cc15882ab11662244057862d03f207dc701804306760cbc44e88ad1b062252057c587000216cc2e28ac9113901b602b858700022e640368739177a0204048808f091628b444980af113606d458f8d0f018a22cc45582671bee1eac53c8e0b10fe381c18a833b108622b2705cd9d091502be2c38001011e224c5cc80af04ce09e4138826b115622345178890815f161c0008b991c1e221c047889307ce0244245889f1c161eac3d68a790faa02bc550816b036206ac43f8d391102381c2148e13111a1b444488dab108e22aa057c89f0f62215c3d58a790b0e00040478893012228b42458025173206fc0de80af1c4a22ac71182b5159622b445987451c4f0cdc2e381f69c4b18445e7862e9c33117c6c24bcf8b0e000437986ed115a38744574bbd8b0e000402b8b990e72383c44381bf037a02fc05e826702d606d40d881ab113621fc4408d391c4a22445e782a7055e224c45988ab07ce211c3ea878f0f5a07d47038043091622742368bbc908f161c0008421108e10a41c783ab072a0e8c45686d10dc622bc44c88950cb638644454e2580ae1ce45cc80bd035622040008587036a226c05f826700da38922c0c7170a86160270cc6950bfe1aa2702ce1908411ce602488b300961d1439c81b51c0a02dc0d581b11732161c000889b115621fc4408e27112217dc6298e298a3a22b2713c06d00ae09f4712c06b1c26382c44447458b0e000444e47398e7201b45cc80570b0e07040de80011c0a226c4558aa104ce0abc59288910f162a6c115838f07520e8445788950e261d1432e85f30d61388e5cc84890bea30b2702c02f00da161c000889b0036007c70281bd0b8a06fc0fd879310ae0a2c2c380011c3618cc45686e31a06222a39cc04b009200bc0368b9900ae161c0df81bd0002006455088b3113a2494133829f1156224c2e281f90f26215c71187830c5a183c39c4e238c2218b2421cb991085117600084750a2611743ee88029c4311d42898e1f88d21f844014e1d8a7e37f270dc28b037e06f437985c30c662b540fb4e198fa61ee416d4e17836a249270ac55b0991382e3cf879b14f21e9c7054e13838206f41d3822a977b07040df83e704922ee6302860f0992158444548478de60ce42144749891222223a2c53f0a86222403588808e732ef4445406d80da126444480570bdf2e642c38001113606d46878b831122380c112c717177101b624c8b9900ae02742c38001044a01b43a28749108e17bc2f88739051609e444688931c23012470647398dda1ce44448a0f9732161c000889109ca227470887ab0f6229e442b8b25179e224c53185b30b8a22341538b6f03a6283a708cb99113e38440d88047017938462c3800110fe13944538513113937de0e081bf1bed220e1d5842a844b12644448057044a220c3c787ad1c15383e046819f01793836047829b017d38260e081bf1c11382e59284890002235c5cc8587038206fc44f80bd017e06c40cf8d3910fe22c4703888d0536224c704c3e70112091a703c587037e06f400081f503ee010c2d98b3711392c960df81bd005e012470281f51165227e2c381c1037e0004040808f011a224c59288b09113161c000889e91071f54112822700ae220c5cc8587000238144448e07017a023c04688b107ce224a444ce05062a2224703c1b11a730c542c3800110fe0ce41958335064222b444a888d1a72225a444cb99111202f404688b09c0b161c0008049008e22cc19a887e9167161c000888c91132e6444486d1084e05cc2c3800110fe011c67848898b0a150429f8885110205bc21386d9116522062c38001110122162c38001115d220e24487d5044a089c5cc8001110a108c21086d102d616142a08e01104e157c2ae8d051162222c0b786df110522163ea8225044e22140b5842b0da2067c1eb88b107ce0fac1f183dd111615742c380011112224c44c86cb0d9e187434a8e029113161c0008671112d2216112822700ae221470288891115381638386fd1c07161c00088af0bca22aa444c3d717320fac458808d017a006c638488589121f545cc85850a8214fc442842b07ae2e64444808d01f231c2444c001111222ce445855d0b0522c62c38001110d222636c83eb1111222e2c38001116122165cc80011c02209c2af855d0a02011c05e8109021e023c0718341110a05bc1f383eb1165221644283e5111538062c3800110fe05fc4404dff973234826fec70f0b09345e0e081bf1a2d37ee0e081bd0bce08b26fcc26304ca0a4c10e4df78c22092a069c1bd0386034c1704df596f2122c6f9c509097612026f8c04b16f21204267848a9bdf0f94332c66505f1026e04d840502cd2c460438611037e07045884ded810e06fc0e0824a936f09d44db4deb879a0f2c03f4de98fde204a6f3c71d06c2113a6f2c4e1056e17d46494b7f89c22dfa6f1c1e103f5378626b8d8482cb15940b24acd8e162b326a7c5b91a9d377e0e28a9895e3075c5784ddd83c21d026ebc7c50f69374e1d7822e8f67374c3c8433d85e20bbc19e82d08f331e643d94b698ba22da25f5c04917d537262e6888e9b7b0f4c35843bb8d621a9c1dd86989b6f30043184db583922ec65d880aa9b5f13642e78d858906007c23c4cbb879232ea6b7c10b00360442661c2a91986) (ReplayFast.packedGroup 6 0x54c458819710fe033474086d10dde06e464e4e818b0e000421484cf0fae18143ba8641146e06e62f988ae82a715bc0df81c3009200042c38e7d11360ad4738889307c205ac73b85d11696054c0dc8d33115a1bd46f784cf1576222c30288a30ace024473fc47109912d2e0e081bf0f861efc3d687cf049210a43028b4a9cfb161c0008e7b836a06bc73ccb1f1151301615880490ba2368c2cb85f50bee082403f8c049cef00042c38e75973239ce71a88a89ce3161c0008315040a07a444b8323062e22b444a8cf58baa33d2737c5310e9139b6721888a972302345c84e6b8c0a3852734c0731a35399e0778b269ccb15842644e63810237da730c611038206f411687a510ae18b272fc55b0b0539760e081bf048e12d41244e5b8b9a191272cc1c1037a17a41164e578b6618ca72ac7030d15259e71f85c512cd394e02584829c9f18440e081bd1c9d39462838dbe9c9f179411687a510ae18ba579c1bf037a00bc02587450b8a2bcc0fc4e4d8fde1172241c5d30905392e0df81bd005e012402588b30e8a17140fc4ad9838206fc56c862e95ff03cc57f4e498f5a0942083c0f1020d391e04782a3017d39161388aba9c87159c2644abb87ce2aec7044e4186962ab271fc28b0efd02c60df81bd051607da036c06d0b0e000445480b1163d38de28a88a6899f07040df812395760922058c4cf00da00042c388a9024622ac058889b00ae011c71c80911c6d38f60e98e3b86c6358271cc047145a388c71bc0bf1c6b2e6c7094e2b8b0e00042158427062a0f5c1f1889719ce03c40f585030621388e37b8587038206fc0008081004a023c0468893110e09e41f382470f62215c5318d490b6637c444e4e0f83a60902267c06d0002161c4548e0f10fe133c18a80471c4603cc08780b915de384a711c05700da00042c388a90162226c0918e0f10fe133c5388471091529c618a804704ce00042c388ab0dee12245168e2311260a6c14a88b311220cdc194831f115a225444b8ce701e207ac0838881030a0e9c5e08197110e154445385030a5a0c442ba83d714e1388e2448a2d008e099c000858711561bdc3088e2314c618bc2d98b370bc2223415388911c56380c05c8b9b093a1d142e088ad0cae167c0ea8895062e32fc44b4e23862a011c133884b0f4e382471188b10172386e075810e899f161c0008e0f10fe011c03688a90162226c02b84cf02d605ec458808d017a2e6c3a2806d0002161c26dcd491151133e2c3800100da22a4058889b024622ac26d88a30912222424c84cf1166386c4568d491c672274718c46f1c5f174c6f84e2d8c6a2272267c0010b0e136c451848911120244707887f008e01b44548057054e22440358881034602f42678e138e8a35262c380011c59136e2c380011c1e21fc023826700da22a4058889b024622ac37b8057090a2224709888d054e0a6c44888931c56136c6a44e2d8a16229a709c4851112099c03680010b0e22a437b81bf037a2cdc0fb87930f1e215c3ea863314c610ac4498227052a224259bc587000216cc2e2889d09b62cda3bfc1bf037a17140fb4635899e04962368aee824700042c3806d1152015c5fd8e130246122c4448091017e02f4157889100d622040d18b1e8247384c5fd80010b0e02c444d806d1152015c24488d70bea18d405f80c50102023c046816b1126221c2a883e71c1e21fc6af88811c5a22cc138889f0f5e1eb4571877f0faa056c09281230aea2a0c3688c51115938b62c3800117f602fc0478893145e327444886d104d638aa31ac06d0002161c454848900ae384c5fd80b11136099c15782a31122224c71686370c6a189c58f84890002235c2c38e2b0dea1bbc4568c91115d38b62c380010546224c157889104ce122446b85f517f62b2443f8e2b0da21bd431e85cd115938ae71187ad0faa161c0008e25017a0234010888702f60f9c2148315021d38962c3800102d6065c0d1888711020f9c1d384269c47227c70480bd032e22c2709c0010b0e01b439ccc0d115102c603680010b0e22a4058873911562fec15b8d59163d1ce603680010b0e22a439c8c0d8096011c3a2851910fd2b9e0448df68e7302c403680010b0e22a402b8c0d15ce02fc05e82ab053e06740d781a91122224c443887f110201ac444848911ae18442a880890e7237dc23184b70f5d2b9e57383150002161c707887f035e33c26a4c8a70a161d12573c0010b0e02c402b8e0f10fe06bc05d82b111662b9c4498c0d00da22a40df81bd1a92122c44484cf09321d142e281f70f26215c31986f1115a03cc55f4d49835e06fc0de80010912235c26d86110e8a17140fb87890f261e9c42b8df70c62022437088b11a92222a707c06d0002161c703cac91151343e1a281e904093036058806d0002161c454805704ce02ec5dec1af163f21fc564c5870002143c453484384ce161c000826f04ea224444681d31616146c45640b180ae01b40008587115202cc0d7887f0162009400c873995de1ce2059c58700020244516808f1126122c01080190102343c4558611108637dc05987b110fe215c5648d3b11392b262c38001157e22b42e08c0c908700042c380910916343c455808f1126099c13782751542224444684a103a62be2059c58700020244516848b1a1e22ac04788930c22009400c80811bee1eac3d88a7910ae)))) (q (q (ReplayFast.packedGroup 6 0x171c0c8839d8b0e07040df81bd00021eac3d48a79153607dc1148315064e0e3c1ce8445112e0fdc44c4b63838206f470483a70f522a6c11446c79696122451685f517f6032c2c38001112601242e882b516fe32ac59086410186226c25486d10c4e1b1c0468e7117aa221c454817b15752d2e5fd80cb0b0e00042458091169622340248c229697122c2c38001169621fc5b188a91c26011c5fd812496d706fc0de8e2696c7122c04880cb17f6161c0008b4b10fe011c05e80c3055e01fc4488b631136222403681bf037a1f245a187450f3e29e45b585850e32389c4564b6b828203cc0844b4b891602444448bfb0196161c000889300da07040df81bd159222a43e4874516962dac44d82b70e3e24945b6889100fe31442f0858b045a19143cd860509861e9c66d8249028a3692628c5870002324c7144b6d891602440008587159222a4065888917f62d2c5b5889b124a1c7c15b8893038206fc0de85f700e2324c3238643115a16cc30284c3067607dc66d87890f4e152c1248deb1b492dae5fd806d0b0e0004592878b15362d0c44885f7055e314c5b4ce3711592d0e2c381c1037a00041168229108e39642f0838f074e22544578b4311012d2e5fd848b0002161c56488a90f921d1402180911112032c03681c1037e06f45b180c3017a226c1578335112201fc0fa878b153608b411488471cb217841c78895115e2d0e32e87131659032e2c38001019639ec44d486988a6229a3e4c04b0249064672e824b07ea181444587090c8505662388b6a82a722742e9846d1be1032e06588b302d6161c000889302a6224443487c902b20f9c458819f032222a44408b430f1e1f542158a830da22da437b88ad11562fec1578c509687161c00087c9019622cc0df81bd164a07dc5a1889d173618d4245845f1a62120c45587cb8b8622b20acc7c910d205ac2c38001112610843ea878f0f5a2c945a18e5d02b222723e4c8690002161c0a98891019622cc0b5889300da07040e183151a720cdc18f83290362065c0d188ad112e225445488871102075c32d83e715fa226408a836f0f921f2c3d687751cba04b473788a295fb0b2c1de82e890d300042c381531122032c459838f10d20c5469c8337063e0ca40d188ad112e225444081d70cb60e5417482cb113121a6000858702a622445b68afd10d21f545a5889c96db0e3c2c3800111260f841f383db112e22c444c8191032e22041d183ab112a22bc0eb865d0596037c1774b4b973600042c38153112205ac2148b6d0da22da445582af18c121a657e87d50002161c0a9889102d6224c0e081bf16861e243d38b4b049210a430286d116d22db44558bfb10d12db60b584290b0e000437b88a9035606c444081b910fd2da62c380010bee17fc45586ed11092d2e2c3800111260f9c458819f09b52d161f4888a968700042c380cb116606fc0de8b4303e92bf60008587019622cc0df81bd0f1e1eb459281f703ea16cc57e87451687010c43f81b109b52bf644f838f0002161c0a9889101962bf44588191032e22041d18395112a22645a183ab11092d0e0eb85ff0cba167c22f848b01be11b407c82ef005a0b2c0f64afd8b0e00044498e0902b318d445141538b0e00040a983a7110206ac0d18e7882a7032c459816b0b0e0004449806d038206fc0de82290f3e1e8453c87d502a610ac21081f50da20f9c1ed83e911622264445819f0322065c454887f0dee1bbc37a8043115622bc456889d17f617cc32b86951ca61a9c22f854882a71e843ea879b0f4e032c45985870002224c69c83370362065c71288ad1152221c36886ef0dca1bdc70488af111622ac45185f30c362fec2e6863c819705ac2c380011126012473b8e7d1136054c44b81591156032c5a18afd1a7239c40d882a71152224437b8e24968707a4024858700020e3c576889103a60a9c1028209067e162c44a8241074601c44404afd82d639dc00085871cfa226c0a988970196056445588930856108437b83e71152067c4584aed8b0e00041c783a107520e4c44a8aed115d032e0ac806d0b0e07040de80010faa1e8406582a7112208b411488471c060e3c1c9889515db197444c81d5067e0b2c17440cb8faa1eb444f87d70eea21443d080010b0e056445581e9009201b410280bf069a0d2c19f88ad10fe225437988471122074c5b78071041222244408e5701960e8c6644847838206f45b6415983d201240368587038206f400085d1056a2da47388209067e165c0e98895193a22443688b4482a700042c38e7d113639dc0b58893037e070c1f08153035606440d188a9110e21fc69c80e705ee1efc3e78afd15da22b445585cd056a2d2a0a9c0010b0e39f444d8049112601b40e081bd1102054c45581591a7239c40d882a71152224437b8e25074e2d0a0acc0010b0e054c4558881112639f444d83e11cee05ac0e081bf0386211c43f81b1032e22a44438aed0dee1f543eb87d315761eb45718b191146091c17b848902b222242988574908f161c000889307c207040df81b90faa1eb444f8e5d0492228c302860f08e239b20dcc5870002108442383a71121054e2c38001112639f444d83e11cee01240b581bf0386174415a8e7116960bdc0a988a9172206c444380e710fd054e2c38001112639f444d83e100920ad4738816b1cee1744453888100da) (ReplayFast.packedGroup 6 0xaea062c0af0002161c0c888ab01961bdc37686f3115222bc4568b99176902b605780010b0e064445580cb018a39dc05686f70dda1bcc45488af176a22b2056c0ad0002161c024848b02a622a431a8e1282a739dc05688890002161c0c888ab00da032c024848b012203145e488911bf61e9442b85e7112618bc2388bb8818b02b42458091009200042c380cb018a22441538e7501850316056848b0122012400085870196088403f8e75017902b602480af0196161c000889300da12245168e77015a2cd4062808d00ea01cc443889116c62202056c489145a02bc0c880cb0b0e0004449806d038206f4153889102a6023444f80ad110e1ea45b18a9b1102211c1168229112a1784701838f0cba151456086b101ba1b4443f8d3902e62aea0a9ce77091228b402480af0002161c065889300da07040de80bd00e622045b183a7116208a43cd87a71cba0f5c1f0889703d203dc01684fd02cd041e057819114e234e2059c0f7112d02be06585870002226c057815300e6041c446804905622c7459a8b99016622a2083c153091228b424680010b0e0644455889309061e443c487ef0f4e37dc2588107005e012c023874510fe171422e41078b0e00044498153091228b40c888ab09061e243d38df701022b9c458878b1536041c45680af00e6226c065806d038206f468d80bb09420aac448822d1ad6380a241c5870002041c4568153113606444558e4b15fe22745cd845f0905041e05780010b0e064445581bf037a170c2f78e4b020d17be0008587032222ac4498153091228b430880af00e61e4c42b862d0c6217bc37888a882a702bc00085871136064445580cb00da122c444809102a6012c0238e4b0e8a21fc3c58a9b1bf62244155807101820ece5cc85191151054e444848b015e00042c3889b032222ac065806d037e06f41d988b30efe22446fd879f14f2054c45685c3020f07dc18a832706760cc444b887f020e22520a9c58700022bfc0a9477f855601c457043b38916024444480af0002161c44d81911156032c449806d05622fac5958bc9173622a444887451bf6179c3d28857073a22b4585835f0baa166c1d9862f0c1e222c382868c8767161c00086d10dd6113c1e688ae873b170457a40af8002161c44d81911156032c03683b30f561ea453c8a9b1c9602bc245888901222db46fd874518a22242057c0010b0e226c1d987a91536032c03681c1037a0e7405782ab015a2244059822d0bde22a21cec0010b0e06444558893091228b430883b30f5629e472587b110ae1ea454d8881019601b40e081bd166a0aac1588891116608b41148e030bc20e3c1d688950cba0e7444e8b9b1b0602f445684a90b861ac43688630873b06f40e087a9153601b4000858705562244114838f056222cc0c888ab112618443d888570f5629e406585c515fe1dfc4568631062a0c9c36886db0892225c201888a815f00042c381911156224c2448a2d0c220ecc3d888570f562c6453c81bf037a00640468023110e308c45980af0e8a171457f81f9115a18c402186f115a502be2c3800111260ecc3d58b190032008c0468887184622cc0128881032222ac065806d17362e145c180af0ba622441ce88ac9847161c0df81c30002343c1028897062a0d741f7887f01ce0bda1d9c0010b0e064445580cb11260ecc44680490562308c2448b351cc628b2611c5870002032c1d9888d09162db459586c789b61d121d9c8810b0e00041d988ad1c662bfc3c988570f162a6c3c887ef0002161c0c888ab0b8a032c449806d0d8e22242448a2d0c2239746fb863107ae020425886d1184622441558b35005e011c22e887e9847161c0e081bd000208a41c783ad08920d5444a4aff8002161c0c888ab0b8a06fc0de81f9005e010c57f887e8d8f00042c384db091a122c0658b990e3a397a1d9c8810002161c06586c70f062db43a28c23008e0eca611c4890002161c0c888ab01962db43a280910b86308c628c2ab1652136a611c8890002161c0c888ab019601b4448807f1bf6179c05e87a51732215c57a88a896db0244244804b1736030c05e82ab00fd1b1e0008587032222ac2e180cb112601b40e081bf037a12143088df7111202043638b350556224473085e11c062db444e8b9b017a12a469d887f067607dc3c587931536215c1148631071e0eb4368889517ab19743584b6d895a2d2e2c380011a921474569c8a91c1621fa363c5870002012c02387450767147443f41918196161c000889300da07040df81bd17f62d2c2448a2d0d8e22cc0c8802f00961d14569889b056e37946888b83115a220444885c7073a07e472e878b07ae2a6c114838f0766112c38a88ae95a7161c0008191003600645a58489145a032c4498b250f121e9c7048e5d11620f5c1f481670ad6222a1fbc66d062506465a58489145a2fec06585870002224c03681c1037a064459a80bd056e0abc039889b112222045b183a7116208a43cd87a71cba0f5c1f083e9112e222c07b856b02cd064636388b31696122451685f50b0e0004449806d038206f40408025011a2b2c443874503220adc157889b112238245b187ab0f52220453c8a9b16d608a442388ad07522254457870d15a5064636388b31696122451685f517f6032c2c38001112601b40e081bf154201d4039889111022d8c44d8de5115a)) (q (ReplayFast.packedGroup 6 0x3fc056808f000203142c388ab0086227402580cb173605ac5b98e00819711740008587018a22ac2468489145a120c4598043113a117c02580ad011e01b42538891019622040398577017a394c0d588ad095f146c4544043851617140218e3f12ce1e442578e4c8aef00042c384e79732381a253c48311660004062858711560a2c22e8489145a088403a8a0f1c0d120e05681eb0002161c241445d815a07ac000858708ba2234241c29b009208141a68b6888bb122c05680010b0e117444e804b08da2d7222ec48b095a222400080c50b0e22ac0df81bd0b8a010c220c1fb0f221fbc43482bb8b0e388212fc0ad053e2e640da80c281b307040de82850f3a2992062c0c50ba2012405682a317f6161c0de81c30002023c70681e71662030c10281d50b2e074c0b58315112a327432088910da2110430e861f1136222c24583a100e6220412f83eb084a1f4c3dc82db01b2229a12fc587000222c40cf81971cf1032e0e081bd04fa2d1a062c8b3015a023c1518bfb0b0e0004062889b019622a412f889d009602fc15d863509150aee02580ad00da161c0e081bd00021d5425380731122394c440827d074e22b41148a8f1505097e000858709b6032e0008587015a023c1518bfb0196187c0578719115a097c061801f1c29097e056808f0b0e00040d8857710fe132428e846d1139032e0008587015a0a8c5fd848b0bea314c45680cb036221fc28e889d02a7173c70c40cb8002161c062889b066e02b404782a317f601b40e081bf037a2cd4550802f009601cc03a8745110222442e383a704fa1cec0fd40c58b0e0004062848b0196365445440cb818a122c2c380011a9234c444e40c58b0e000405682a317f6187c057871f115203142fb86410b9e384a062c0010b0e2fec05682a30c3e02bc38f88a90912023c06281a901860074534825e818b02b404782a317f6161c000807f181a02fa057c6430b161912056c5870002224c0568267018a02bc24480cb0da2054c4548b99057622ac22e88b304e209a444d8891036a17dc49286470c8601c42c8858d0986336c2a58deb070708e422586a90706087a22ec0010b0e0aec455815311522e6406586d1015e02b413388931656327444d85f704d6224215dc0010b0e054c45480af015a224c13c827511362cac4464153819602b413385870002224c15d888d0092054c455827904de1bc444d8891115a074c585415382a6222c00085870576223406586d1015e02b41338bfb0ba2186c32241538002161c15d888d01961b8437288ab02a6226a15dc0cb0da202bc05682670b0e0004449827104d209d444d8891115617dc5fd86431926186c45686dd1115032e06280ad04ce161c0008893019609c413a889b11562fec6ac887f1c0e161c00080ad1126032c138889b04ea22ac5fd826704d222442fb8c93115a03146ac887f0e3e138c0c8c51d0e89032e05780c5015a099c2c38001112606fc0e1888d0092032c4558bfb0ba2030c05f816b02a6226c1358e71112217dc0e98071193a190410488810c3607a4445889707d2064445487190e2622b44428def07562eba0c8c0010b0e223406588ab015e12240c884e71c2506460008587163d054e06280ad04ce01245fd80bf018602bc24481a9180a01fc2208c36820f31f40b340cb815e00042c38049018a02b4133889304f2226c59488a904de22440658071020e2db470941078b0e00045de40cb815e00042c380c5015a099c449827911362ca445480bb035e041a057c0c5015a099c2c380011126122c057889b019622340248b7f166a22ac0da81af1152041e421887e819700042c3848b015e226c0568267112609a413a8891115617dc03a8bfb15f216445c340c5815a161c000889301220064012848b015e226c06288b304ea22ac5658de50e8a2d2c45640c58002161c048848b015e226c0468887145a008c00c8081015a099c44981c1037e343c5bf8c23112e22ac3e183ef0c223922057c0ad04ce161c000889304f209ac13888ab112222345fd8075145d02b62c38001112601b405780ad1166031444080cb020e0244046889f145a221c3d683e716c605bc3ea8427112239141d18395062a0cdc18f8895113222b444b865b03ae2bf2065c0af0002161c0c888ab01961b4437b88a917322f3c72f848a820f02b405784170002161c0c880cb020e22740258b9b017a030c15d8075024a122a083c1530f26215c05688b30002161c0c888ab0b8a041c3184153815a22cc0008587032222ac2e280af019602c45928b6b1a720c7c4568bc1112d041e0008587032222ac449861111461224444860f111602b445985c501961e4c42b86330bc622bc6a488a91732158437e8582818b00042c3845d115238d4000858708ba22a406280ad116602bc0c888ab0196224c0a98889091201cc5168aa10c22041c4b387450096388c05e4153815a02bc20b819101961234245809102a600042c3873908bb031405688b3015e00042c381911156032c449806d037e06f45cc845d115e2ed445685c3066e07dc3c587890f262a6c3d38857113e298c4518489111237ec3188891177201c400f80bc88bb2e6406280af0002161c0c888ab112601b422e8889091201cc5168e4f141d117606280ad116602bc20b80010b0e064445580cb091a178c2458af30122054e05e80c300e2) (q (ReplayFast.packedGroup 6 0xc5463480d310fd227e02180010b0e21f40b6817d116221fc2b28c148bdf17f402180010b0e21f43cf8751038206f432b8d2d1102017c0588229112a0e3c6c186b10e8a14fc02088a9030602aa161c0430002161c4488629082e0b0c44f804d00a217bc43f489f8b0e00043d5804310fa1e7c0628889091228b4531889303ce1f4c44f859b0b1a197432b820b112a22b418a83a10de610ac211816b02ee06340c383d7116222a4565887e913f1e7c02180010b0e21f40628889016a22042a287ab091228b453188930bfa1f1c0e081c3113e1b4437186f70d4e1ac444588a90d1e0e3c1e08899159e0dc41ee8886913f1e7c02180010b0e21f405a888103ce2aec2a285fd0fa62b0444f887f030e10ac214838f15da0e4c357889711322b9e1f286951115227e3cf80430002161c43e80b511022b4c1c783a1112a037444f4ad3808600042c3887d0fa610ac211816b02ee06341eb88b111522b2e04a80eb18e12b0602180010b0e21f43e9820303aa22541d0842b02d605dc0c388b11c3621fa55dc58700022a3c2c881d5112a0cac18b832d10fe225c456866f1a892a3e18a85870002082c2ea88ad06720cb443f889501ba0f4c1784a838bae2c321dec3bd05a101b60d9806c94e300bc0554a69875e08aa532c6490b3d298e0438df6945f0b743db81f4941f01043a241638236058a4b3c181110524962f4845c89f7171c27d4843837e06f42d985cf03ee210c3a2489f86ae0bc2421c0410efd1fee02080aa8f3b1734651477f952a13ea39dc4cb02491ce60be8c1a8e2b07040de8283075208a236ec1c1037a0a0c1d4822a8aef1b9c31944fb8b0e11d42888e1e89cf158420386210d9911760e081bd08b9129e077809a890713745b8445d80c608b2220c3e904910e762f9871501b106463238c110c7d036632384bd0c7d03160318dfa816b07040de83a717f102c60e081bd00be0eb411440ad8cc20be2036c3610e3a394455f4043818a02b40368587038206f400088ab011e010c43f80470322099c14f829b052a226c45988910162122c59b80b511522e640d880bd179e01cc25480d91102380c1d38dfd045222b43cf8a79076502d600080c50b0e22ac021887f008e02b40c8829b116602c42458b37052a224414f889b04ce01b40e081bf037a1bdc06c8e03016a07dc3c58a9b0452211c1c783a7112a220406e80730346329a05ac0b1000203142c3848b015a064414d88b3053e226c021887f008e0c7c19b8a71112e22b405a8bc0816300042c380ad03220a54448829b11660a7c44d8267008621fc06288ab00da122422088891bf61e7c53c80b083230e7400085870322226c021887f008e02b404780c5115611742458b3500ea06c471c88a888bb00042c3804310fe011c22e8e2c816302c418f889708e2339a22ec0010b0e02b4021887f008e2c5426d44418b0e0004021887f008e031445585c51c590ece2e1833701610e7600085870322226c021887f008e031445580ad00da224414283b309122c5444488a90bce37ec37b87a510ae18cc31a87450b8a0e744468d7b11590ece00085870322226c06288ab050a010c43f8047015a023c03681c1037a122c59a816b0362068c0cb88a91102221c37b83a704521e843ea8e2a84bf0fe457b41918b0e0004021887f015a011c0478d5904be39ca021c0ad0002161c07f8043062a34e444d829f032222cc192833b112e22b40f583b3003619bc5aa43b38002161c056808f01fe010c69c889b04be381a0c8c0ad0092032e0f38204808700042c384e70b0e000470380ad0002161c065888d0536023c02480c31c1a010c0d5807f03a62cc42ea85d7032222b215dc4fb114d032e00085870766226c021848b095a2224056808f018a22ac1458577019600bc025801f164a1d143c887930b8a1fbc42b82bb09222bcc31686e30dee18144458e651151032e2bb80010b0e0ecc44d80431112122c0658001018a161c455828b015a023c03680c3052a22446fd879f14f238fc0dcc1251139032e00085870766226c06288ab051605ac2bb80cb1162067c70340cb8002161c1d9889b008622240658897018a22ac056806d037e070c1f180e705ee1f0c3df87a10f9e37ec0dc88910ff622021d9c5870002381c021848b095a22242c38001018a22ac05681bf037a2c5c595802f009622cc3a285c50881010e05680010b0e010c1d984a908ba2e0402587450a3222a46ff8e2888bb010c2c38001094d0ece02185870002129c056829f0002161c5c08aa100960ecc3a240438906161c000889b0086223427380ad011e012414d8b3502d600040628587115601b40e081bd1c1a2dbc039889111020a145a3404389061224516848d0b0e00040658897018a22ac056806d038206fc0de81c30516010c44e804b1736117c3aa8e53112222b42e180b101b21e2c3c485e11c062a6c3df8229108e37bc1c78393074e22544458899110219745d940cb81961174241c0010b0e15dc24185ef8e8a144c4534483815a023c00080c50b0e22ac025845f1ca622b437986f11136097c45440cb8002161c065889b0906129e0da8e06890702b404781eb0002161c065889b053e0ffc1318605090622cc22e80c5115606fc0de8b81005e012c3a285190b8a22a40fd8b990f262e0c42b8891050218c2065c483116611742448a2d091a) (ReplayFast.packedGroup 6 0x225a0a5c41700f217fc31480430002161c43e87d30ea208740a58227085610a4175888107460e5444a889903ae0ddc29f848b111201ec2388061048208fc05380ab04320204017889305820f841f38897116203dc65743778002161c4548ac91a9221fc44e8d070a910bae11385270002161c41185431152229c2ba850d0a9a22b45648d4910fe227462e866f0cd6225c1f2888a844f010c000858710fa06040c688810a8622a210ec38f07aa10ac0c08880829701e42ff86290fa6010c2c38001029610ac21483d7043a22041d18395112a22640eb865d0d5e1a5444583e907ca0fac44988971162025410c81eb04ca08fc311848900f508761eb80790bfe161c000822711320f741c883db07be0f6445888951126222c44b865d1582087404a80f70d5e1b040b4813102cd089e03c85ff0c5200042c382270d2a1ab437c86fd159622b2113c3d70b0e000444583e907ca0fac44988971162025410c81eb01ee046c13281690986188a10ec0790bfe00042c381d70cba2b0417882ef0d5e08741a082cb068621fc34c88ad0dfa12ba10ec5870002225c57382d0829701e42ff80430002161c43e87d30f8e07040e1816b030205dc0c68187110222c4454887f01d6087420c81510296226403b81130916025c2b1816707ae108c1bb83910d1e2d6c44a421d8b0e0004021887d030e21fc0c688a902ee22c40c0888102d606fc0de81c3018e037444a88a70abe15fc38786fd115a222c32782e10f761ed43c787bf076637bc446889701a7013465f40798c52010c000858710fa21dc42787ab0f3e1d4444880c5111212242fe8a2d14c6224c03c80d3113602d44408545043a1b4435388950cba0f4c357868f05d60e4c44c86951116188c306862f044e0e2c20e8187159a106220ec0430002161c43e87d30ea210a405383d707ca020444b81eb04c510660b581770296046c458438b8832107435e84b3014d0bae3cf80430002161c43e80b511021f4c0e081bd04520eec02b831515a6109c1eb8aed15e621fc06e818f029e0bac1c5811e95e70c542c38001066a0ce44468cf511592bb618a868f0f8e161c0e081c3000205440a680dd022621fc1ba83350642226444688970716079c07e830c95a7010c000858710fa05ac0c38151159b037443f46a78da20e842f7c3bb0783161c00083290656223443f804d1ce10eee02180010b0e21f43e9842b15a60dc60c3887e843b1e7c02180010b0e21f444880c51112034c44d80b51102151403c87ab091228b453188930bfa1f1c0e081c3158222541d083bb11660ca456686b10d4e0f0434788990d3208741b885ef07b20f7444b88b103d6025412d4acd8652161c0de81c30002192432b82dd115a1eec3c783b2958319746de43bb8002161c069889b00f222441d083bb1ce20cac026887e87771e7c02180010b0e21f444880c51112034c44d80b51102151403c87ab091228b453188930bfa18a43e983bb1116188c371842307ae0fac60f88b08777079c3cf80430002161c43e8891016a22043e983bb0782226410e85ef04b60254443817707ba10822f7c0430002161c43e87d307ae1044210847d82ee221a1ddc1e70f8e161c0e081c300021ac4356859b0b1a1a3c34a82091132087400c837107ae096a069c0790b0e00043d5804310fa1e7c44880c5111212245168a63112617f4069888d03ce17bc23e88ad0776101c56088810a8a0b0c565c7cb11512b0602180010b0e21f43cf81c1037a017c0588229112a0e3c1a8844688fb17f402180010b0e21f43cf86570baa0d7c696820711020754058889487771e7c02180010b0e21f444880c511121224516888b0f56298c44980d3111a079c03c86290c462e5444385550c1a02143fe84630bde17f442786db0c6216cc2e0889d00a2117c104847d0b36127c1dd45ef8b0e00043d5804310fa1e7c44880c5111212245168a631126034c44681e700f218a442786d10e2e1c4437f88a9115a222c311854f0c1a2e5431888870b661704042889d0ffa014422f846308fd034e02180010b0e21f43cf8891018a22242448a2d109e17bc45685c301a61b4437f86310c1a222a069c0790b0e00043d5804310fa1e7c44880c5111212245168a63112617f40e081bd01a622a429f82c31102017c0588229112a0e3c5ea42c3879a06b4356844b07f2101c34c40d38b0e0004448879f008621f406288890bde22b42e180790f5612245168a631126213c37880d30c62220430683cd1116101c453844b0a2a069443f40798b0e00043d5804310fa1e7c44880c5111212245168a6311260b0c44d8299116601e445485ef157722b43e5c50d114d17be38885ee81a7010c000858710fa1e7c0628889091228b4427875100be02c40c188950156029c02084b5113a18c46c187ca80f3034c2c380010f56010c43e879f112203144448489145a298c44982c311360a6445985fd109e14fc38b85ef115a170c318860d00f2222a069c58700021eac021887d0f3e22440628889091228b453188930586226c14c88b30bfa1b442f788ad0b861bc436d88a9111614fc03cc0d3113a117c26b84ab174601e2069c53f091228b402180010b0e21f43a881bf037a010441e878b156a034c05580a900be021444088b1035a2b32069c4070bfa161c000816b113e220469683cd0c9219742248895114e))))) (q (q (q (ReplayFast.packedGroup 6 0xe2e2c380010f56010c43e8489145a298c449814b00f22214314884f07160f7431686310bc2380c36886d50dce224444588ad0526157433583f7104e1a1c34184a9086e358a1eec0010b0e12240a585b307ba22b438e86830d1a140c27f835f07ee22cc24f84a50b8a11e444e438b808600042c3887d091228b43a886050c1a12d444580a9043a0e2c634855d005e1b3c43f83f70a0600fc24f8aef11390f762d983dc829701e4442814b11161b5432480430002161c43e886f109e1e7c45384390f06122444480c50bc614d4448862f0d3e181430786911126226404c825f8526097a21cc5870002229c03c88850296222c36a804310fa18a442788230f561214531860d1112224c31786311c0622441498439115214ac2a78574887316642c6859b0b0e00041ee88ad1bc21d142e2888d06be35821eec587000217042e1889d111a014465e414b8002161c03c888502960e2c1ee88a9087212ba1fbca2d0916010c000858710fa1d442bd882709ae06840d98745110e21fc01f83f6895f161c00088ad0916229c634851510fd0bf607387bf05f910e6516848b0b1a010c000858710fa1d44634855d0cd621fc4138d0d034222cc443803d07ef021405443dd9046161c00086eb114e14ac2868575115a0f665648d490a9a19ac43f8c5d11390e2e2c380010715052e000858702960e2e382870b07b105961c988a882971224444821d0c9200042c38079110a0e2c454814b02ca0baa1c5c5e310de213c41186eb0a5e15d434f862f0a9a1a3c30286cc85d700042c3879f008621f406288910ea2111c22482a5052622cc1758892843b010c000858710fa1eac1c58407112505960a5870b0002161c3cf804310fa122444480c5112201e4442859b0b261dc43a8838f076e0f0c1e48697112a220403d84e70a76018439c8af9015604bc43f8439005e031c088414b8e1600042c3879f008621f42448889018a22442cd859300f2052c1db83c9086a1a5c03d84e715f1052e02180010b0e21f403c8885091222242f1870b0ac21e7c06288910b36164c324886f029606b45ee85830a4e12f426588a70e8a114c3f98057048210bc67186cd0cf21a3c69288ac8297122444485990b1a166c2c980430002161c43e8751110201ec030824101560a9401788b3161a283a03cc0430002161c03c85ff0296226c1e5821d07ba222c37f83f70916222425788a902ca1b04358859b0d4610f40d6807b17ed1b0602180010b0e21f43a8854311020184055802f0e761d1401f804110fe0d74446416589161bfc1e585ff008600042c3887d02d61a8c35886a90a861a54440811d02da22c404b81648d47122c2ff80430b36158437f83cb1586160c2a186a3097a01ec366842f048112be00085870296226c10e85870002229c28684af11591a9e09e807a895f161c0008361163d0fde00085870296226c021887d07ba222c37f8079079617fc3d58489145a298c4498293080e112c1fb88a9095e1ac425488a7048214342c88d2f115912be2c380010cae2aea20cc50d11590fde0b58489145a0f2c2ff80430002161c43e87510a7e068435888870b3602146668bf687bb087403c80010b0e052c44d83cb0bfe010c43e875107ba22b432b871106be0d8435888b310fe00f470385430a7e2204444806102fa02aa1eec6b300f200042c3814b11360f2c2ff884f00861b6c1ee889305260e4c454871707ee22cc2e186310c1a1e0c244841900f6090411e859b083b086434c86a888331c5c161c54305850fde38b8293079617fc0e98d3d0472086434c86ad0952150c03d43dd8db6087400085870296226c021887d109e1eac0e081bf0c1e316412485c307e222341a28896843b00042c3814b1136087438b871107b322a41e9c8ad0727161c00087ca86ef013c678421d80f200042c3814b11360f2c2ff804310fa1eac1bb838b11260a4c1fc8407089e1a6435686a90b362fdc09e821c87170f5c0e081bf048e0924041860f11621024445437780f200042c3814b11360f2c021887d0f561d442238449054a0a4c0b588b31126298c3c1848911120bae175887f007a02ac5ec80611162064c44042eb82d6010c000858710fa1d440d281991102221c0308ce0844f1434454421d895201ea0a5c0790f56161c0e081bf0002052c18a821d112e0c7c1908323111a21fc45685d5009a195c5be889307c20924346860f0df2222a10ec14b062a01e431480430002161c43e87d3043a22b43798337065a0ce4446889510fe07540f4865d009a2bf45478b5f113222044498181072a0f6c213421d844e0c5420b85ff0086161c0008657043a22540eb8afd046607a40f582c1043e08e2119c0010b0e0c5410e889503ae2bf444c82f1008621f43e9823311660cd443f80f101ba22040c083950cde0c4462783d70da2109a119c5d51ac2082c2cf8291009a014406f821f08c201dc11f421d862a161c00083290656223443f81d30439089e18a858700020f4444a83c106520cac19683170466223443f88ad112e087602685d51665052e03c85ff008600042c3887d0fa6052c36886f30dc61bdc456888b115208741c783d1077e0f5416788991102060421083d707ba0f6c1ec88b11126225c0f580f707ed087632b87d30b0e000435886a9044e14fc2a186950916220444c8471072a340c21080fd07b2) (ReplayFast.packedGroup 6 0x52e0a5831500f222140008587023e226c376804310fa1f4c10e88a9031a10ac1d28ac9112a0d6c43f421d829601e444280951112178c42780010b0e047c44d86ed0c5e1814319848b008621f41228177030e22c443f8bef06c61d142e288b28297213c03c8885012a22242f180010b0e047c44d86ed0c6616cc245821d11522b246a4847110fe2274027847f07261664456814b0d19087603c8885012a22242f1884f0002161c08f889b0dda18bc30286330916010c43e824502d605dc0c388b110fe2fbc0758745021e1714026888c829701e444280010b0e047c44d86ed012a2224314804310fa208c4548723031a14bc1ec8574823f00042c3879f008621f404a8889018a224403c88850bc6213c0a5816b043a1b44317811f115a1c7438288a91116060c0c481790c1e220443f88b111260f241b0829318b508760a5816b0002161c04a8079110a122c11986d50dd61b9c44588a9115a08742b08583097a098633586ce8467052c00085870f3e010c43e8095111203144488079110a178c245884f0c6618bc2d98605023e22b40af88b30b8a2274119887f06c2013c3468599161908ce02180010b0e21f40c4817111522fbc458415f83a60d7c1528d60823f213c03c8885012a22242f186330b66052c00085870f3e010c43e80c51122122c17585c3115222340c481d3054a35841ae887e812b01e44428629008600042c3887d109e1eac3cf81c1037a12245168a63112608cc0b5838b1136047c44a80951122380c115838f073e22641fc815f053222cc130844906aa22b437385c30c6509862c380010f56010c43e8489145a298c449838b1136057c14c88b300f218a4119811f112a02544488e03109e1b44319862f0b86183445687051115057e00085870716226c3d5804310fa12245168a63112601e444286290466047c44a8095112206f40e0879f1c0608ac1cf889907f20e3c0b5884f08961114368835506a218cc45685c3116502562448601052602540eb83c31461047e00085870716226c119816b0f56010c43e8489145a298c4498079110a18a43e3839711221804149809500ee0f2411e821911320e6c08f88a9031205e443f88b1182a1014225844506c215ac390411f8382070c2a0814d0226047c1ba84050d22112c385888a812b0a4c0b580430002161c43e8881030605f40b688a910fe22c444f8095080a03ac311815f04c2086408e4397910a1e7c0e081bd1c0629a21c5c2330b0e00043d5804310fa12245168a63112601e444286290dda0e2c0c0818d11222204454854100ee0edc44a83a5072e223414885ee872f161c00082330c5201e41c58891008621f40c688a9030222042a08077076e22541948396876f010c000858710fa060444083cf15a50e5e000858700f2010c43e88850dda1eac2448a2d14c6224c1d283ba8467161c00087ab008621f42448a2d14c6224c03c88850c52052c44d86ed0716224430083970466074c0eb88b306522252119c315008600042c3887d0fa61d4424f88ad076e22cc194831f066a225444b887f0cb607ac078823315fa0e3c44c842707ae0f7c188866d11150ede2ea83b6893f0c542c38001066e0ce444683f710fd091600085870c5201e40a5889b0716224444286ed008621f43d58245115a0bac2458a2d14c6224c1cb8315066e0ce4446887f03a60fde0268b5e872f180402180010b0e21f43e9842b12ce0e3c1cb83a51102226444a80770432075c11f43b783a6079c1488d6104120c54017842b01560e3c02b824085d701e4442884f091222242f1849f0c65091600085870c5201e40a5889b0716224444286ed008621f442787ab0ea20bac2d983b7015202041fb87450b8a22340e984a51ac20a44449824514c618bc45185e30e91091603c88850002161c0a5889b0dda1f4c122860f084e222c1d28703095f2dd444a44a58fa6161c000831506b210ac1d2889487ef0bf42458889099611b42f18e6b0c5d0ede2c38001005e0edc44e82fd0916132c1eec46d09010ede01780430002161c43e87ab008200fc446887f06c6074c5be820b1126009c0f4810f112e066c68b8083110d0e2e44280430002161c43e879f1c061b72175c079110a00042c3814b11361bb4314804310fa213c3d587510c6218cc70185e3112222242448a2d14c612d444980a9005e0bac17e8745008200fc446887f03a60d8c5af42fd88be3782175c0430002161c43e85d50ba6283c459414b80f2221402180010b0e21f4427879f02960e2c2458889018a178c44883dd11520bf436886d50dce222c456821d0ac234bc2d9862d0c0a1b3c366867f0d2e0edc17542fd808600042c3887d00f222141c588890bc60f74454848b0296213c0df81bd038618cc31785b30c0a0fdc43f849f115a1c74341868d0cc20c541af83491166225c2e2803d113a07d45f7878905fa221a24fc587000217042e1889d111a132c236843980a22bba1fbc0010b0e213c03c8885071622242f1863307ba22a424581b30b0e00040798ac51166170c2e288ad113a132c47f43dd80f222141c588890bc600042c3886f109e208c375852f0c5e15d42a68ac91a920e4c43f889d115a229c62e84f50cd61a7c35a888a8717010c000858710fa01e444288230f5612245168a631126229c1c588a90dd614ac2ba854d0aa22b244588c1510fd)) (q (ReplayFast.packedGroup 6 0x42c380791156352444e845f1b5d02c616e889480bf00042c38079115602c42c7805f0912127451682eb03b1017e000858702be22a4058858f0b32017c000858700f222ac1c98cfb1159057e444848b0162163c02f815f11660874000858700f222ac021887d0f561e7c0e081bf037a2fc438f863d01b2181430d861f04ce0ab444588931122092403183d707ea08a4458838f034211220c8c925112102c6000858700f222ac0c888ad048a161c0008191115a01e445580b117e20592058c0010b0e01e445580b1091228b40ec85cf0e8a00042c38191115a08ce28888a683b3057c459821d0002161c03c88ab008621f43d5863d072e191a058c58700020644456805f02be22cc10e80791156010c43e87ab0f3e07040df81bd09162224119863d0c8e181430f8267055a224c448824b0492020c492806307ae22c4457822903b20e3c32e8449112a064c05842338916017c0af88b3043a00042c380791156010c43e87ab0f3e07040df85b30b22173c3a2823311220ab405786050c3e224c57c827304960924041807b07ae22c40c983c9088907662c38001032222b402f815f1166087403c88ab008621f43cf81d90b6616442e787450466224415683cb17ee113c35386b084672224020848b095a06fc0de827f08ba20f4248877e83b32224245805f02be22cc10e80010b0e01e4455804310fa1eac3a881c1037e18f4323859f0c0a187c13382ad03b2224c44883c704960924031808307ae22c4224816b033202ac117c03d10fd064602f815f11660874000858700f222ac021887d0f561e7c2e6871b032218f4649860504ce0ab41508891112637b43c18489111224945a888ae832300042c3807911561c6c2e6805f02be22cc10e804310fa1e7c3a881c1037a2fc445481910916222406c84cd04ce0ab43a288910082249403188af015608a432b816b02f20e3c22488b10d520fec2048698832300042c3807911562fc411988a880bf057c459821d0002161c03c88ab06ea064402f88ad06aa08bc244839b188a136424e8745071622bc3ce86570d620f2c0ec439b82be22cc10e822f091228b4000858700f222ac0c8805f115a17341ba804310fa1eac31e8c93072f181413382a11bda224a1c5c0010b0e057c459821d0322017c456835500f222ac2e68375062a0e2c156864717e2136a1c5c58700022254459804310fa22440ec8a6507150876000858700f222ac2f9821d110908be245822f1112161c000819100be22b41aa8079115617341ba815f008621f43cf80d904ce0ab444881d9124a22bc230879c845f161c000819100be22b41a4889700f222ac2e683750f5607040df846d099a11e42ca80d90c7a099c15086050c36224c44583f1049106460af88b30002161c03c88ab008621f40178041113a173c659848b08da133424040b3898e00b202fc375062a057c45980010b0e01e445581bf037a064445785f300be0e5c0fd87910fde02cc117853f02c908be000858700f222ac2f9848b111212b406c85cf0e8a21a427d40b3837a057c4598315037e0dd4000858700f222ac0c888af0be6017c1cb81fb0f221fbc3cf81c10166122c44484ad01b2173c2c687450d6213ec1c783cb0922124c11788908167017c000858700f222ac0c888af0be60dd4059889107961ac42cd858d1aaa0902059c1bd02be22cc18a81bf06ea00042c380791156064445785f300be0e5c0fd878b156a070c05986490cba225445384f705c102ce02180010b0e21f40af88b304fe01e445585f30f3e2a2c6968895016302c4440405f8002161c03c88ab032222bc2f98375062a057c459804310fa1eac3cf81bf037a070c133842f086a10f415682a103ea2244449878b156a02cc244805f145a1ac46f686490b1a197430288950c7a02c417084a319722202059c1bf037a07d43c887ef0002161c03c88ab008621f43d5879f0ea207042458889095a11740318491014a210c27d80810106227445884cd0c7a181430d84c30492222c0b383f10165017e02180010b0e21f43a884890a7e151451688a91102021c02f8cf2832300042c38191112a0d4c43f8587000238da10ec0010b0e01e4455804310fa1e7c2fb85f51122222413f892483230dd418a815f116600042c380791156010c43e8751037e06f40e1864d071622442fb82ad072e07ec3c58ab505ba0e3c1cd83b1113222040c88219112609cc10e85910482015c05580a502d6020c22583fb116106462fb8239047a164403b8190872f00042c38079115616cc2e3864701b21fc444e438b837e06f40e1827f075e28ba1bac0010b0e01e445582eb8e3622b4122c71f02c9057e000858700f222ac0af811f1152091438d83d2848b00042c380791156057c08f88a9056617446d180d9091608ce26c8e1282bf00042c3815f112201e445582b30ba2010c43e879f038206f42f085970be617d46b0888511120d440318dd311290876000858700f222ac021887d0f5618fc06c86051bda28b20afc0010b0e01e445585f7029622b40b2811f85662fc466e4079808600042c3887d00f20a3c143828d11362244446811f029717540af411f8002161c021887d00f20a1c448828d111a09ec449828f113622b42c3800103a6025471b887e812b0d741fb40798002161c03c8885012a122c08f889b0dda052c45682eb02c9) (q (ReplayFast.packedGroup 6 0x1e444d804310fa017c53c81bf037a38646d98745116601040fa40b58002161c03c889b0e3e017c58c81bf038602c444682b3023e02bc2cb861f0c363584449888b068a225c1f886648163010c000858710fa017c53c81bf037a07d40178041037101e602f8a790b0e06fc0de800105ee2fc405a88910bee091405886470c7a099c15488b3024a122c2608079115a06445b581f5113a00bc5774079848a02c40928079091504960008587016a22442fb824505ee2fc4058864705520ec445940b1848a0bdc5f880430002161c43e805f14f21c644568125091638643a280b111660a245b540b186de0bdc3898885048a0494245821d11020eac2c380010e0e222c0e181bf0e3222b402f8b19032237bc44b80b5112217dc3dc81bd0552074c6b0859f067e1924058436f85ee1c4c4428245024a122c10e88810756161c00087071116070c0df8719115a017c58c81911bde225c05a88910f7206f42ce88a70762192c44682dd0552225419f8d60848b010c000858710fa17441228289116504962c3800105ee1c644568bf1008621f402f8a79037e06f40c8836f11660a245b581f5113a00bc092436f8b0e000417b87071116070c0df8719115a017c58c81911bde225c36880b5112217dc5f8804310fa0fe415481d311263584320827707d20d2c302887f030e133a10ec58700020bdc38c88ad016a22445f8854116b2117c45385110e8902d617b80430002161c43e8283048a087405a8881073e22242fa836f00ae120c453845f0e8a0fdc38c851111590fde02180010b0e21f417b8283048a08741cf8889016a22042fa836f00ae120c22f8745076222342a08bf10382327431e8585053a18140b581a7032a224c43f8887007e34521b7c0430002161c43e8283048a087405a888105ee0e7c44485410bea0dba1cfc28300c62d0a1b7c8470e2a225445787131581091602180010b0e21f42e8839f116508761b787a10faa1e6c3e287a7008600042c3887d05060bdc5f88245091628b41d883f7111a102410e8c9c848b0dbc3d087d50f361f143d380430002161c43e828305ee2fc41c58409048a18f2204c0430002161c43e828305ee1b443898719110a22b41d4819108550fe630f8a9087ef010c000858710fa0bdc5f8816b030205dc44088b1071631e4245438b8b0e0004021887d030e21fc0bb88b101d60604440816b0382070c2b1809702ce05841eb8113023630a444c436f8f361f1402180010b0e21f414182f70382070c2cb858b0b2a17cc2fa8885091622241d48063071605ac0c08177030e2204458887f01d6158c04b816702c20f5c089811b06de22621c5c7a10faa1e6c3d387a316260bdc5f880430002161c43e80ab014e00bc0408b0d0e8a010401f888d10fe2cbc449838b010622c40cd80eb0ac6059c26483d70056108418a820a81970a7406542f78002161c45482f711120ec444683bb1c250f660de81c307420b6a1ddc5d108be300c1dbc46f15090ec602180010b0e21f402f8a79037e06f4144839f073607d4020803d113a352c43f439f80be29e40df81bd0b66173c50781f885ef161c00088a7008621f402f8a6f090a0bdc2e785d10b9a1d1445988ad08a6010427d42f7891a122c23880430002161c43e805f14f206fc0de82f711660a241cd81f5005e010444e8c0315dd0e6e2c38001062a0cdc18f8329072f22b444b8895072719bc55842f7891a122c2388587000222a41148e1284670aa46e34229980610e20c8c58700020c5419b8339065a0c8c446887f112a225c0268d3680f3017c58c8587037e070c00080791116057c330866f112e0f9417c8315062e12ba0afc05f0f72161c0de81c300021a2c34183150c92196c32b8895110a0e9416e407988e2017c58c8587037e070c000861b0ace19ac284868b0d9e039407e831507ae0bdc44b405f8b0e0004114874509b6057c2458471032200042c3805f113601e4455804310fa1d445f8855b04660e4c2648081012e11f4054439382be122c000858700be226c03c88ab0f56091630f838b112508ce119815f091600042c3805f113601e4455804310fa099c13b82891126223430f85d10c81064600085870f5601e4455805f1136057c24582290e8a010c43e8041111a00bc2e88245165e224c13b838b0322136a1c5c1c1037e181430d8b4504910646000858700f222ac5f8805f1136010c43e82290e8a0104446802f0ba20914597889304ee08cc0af88890f3e18f4320871305520644442437585520362175c61f112509160af88890002161c02f889b008621f43cf81d503a62254448828300c6211a119c15f111200042c3805f113601e4455804310fa1e7c2fb85f3112222141418924845300042c3815f045222a4245846d00f222ac6018aef009e2c7a114c15f091611b4000858700f222ac601805f1136010c43e87ab038206fc577801900a222cc2ad82890992181430d861f11161104449421d853a08a20afc0010b0e01e4455815f11522fc42448a2d0bea010c43e87ab10721d140ec88ad0e32314c133821d0b9a08a631e88930c0a37b210ec0430002161c43e80791156017c44d815f115220e43a281d9115a08745f885f518a6099c38c8489145a1e7c3a8829d052e22cc4488041016a02a4440808517420654458421d82d6060465b888083b3161c000823282bf) (ReplayFast.packedGroup 6 0x22ac701804310fa089c44d828f110a1b743d288570c5e1e6c3e287a31626047c44685d5024a22a40c8888b0c1a183c11588a311262254244838b03ce0754444820b00c629c2115c0010b0e01e44558e03008621f414788850dba1e9442b862f0f421f543cd87c507520494454860d0c1e228c44980990716109c2158c5707ae0fac1958897116221fc078856317c9089e0008587024a22a408f888d0baa01e4455804310fa017c3dc81c1037a070c1af814b03e6343438e88a70d1a22444428e030cd6367c32482871116225436a83af04560b8c3d284f910e21a820f9c5d506be2d420ecc657025b19ac37c8682824b02b470940c582f23382056c0010b0e047c44680510bae11bc5bc8aef0916132c45483d30b0e0004453811f111a01442eb846f16f222242458aef099622a4294847f0b3a1144092889500be2c640df81c3025a226c06283c1041e08241a6802703ce225c6f9889307c202b2062c0010b0e010c43e80791156229c08f888d00a2175c2378b791112122c57784cb115214a423f84510b3a04b444d828f018a2244148889303b20d8c287887e83b300042c380791156047c44680510bae11bc5bc848b15de132c454888908fe11442ce88a70a5204b444d86f7008621f40c6828f0b32049444a820b0d1207a4335889711160c5c1f2860f099d04b60008587023e223403c88ab008621f40a58b0b1122099c06241258002161c08f888d00a2175c0928cfd0915049609680010b0e047c446805108da2bbc26588a7115204944458419037319ac559412d8002161c08f888d03aa01442eb80791156010c43e8267051e083c1a8889a824b161c000811f111a01442eb8b0d114e1224444846d15de132c454852908a201e4455804310fa049444880c5818a179c0318d8a824b00042c3811f111a01442368aef099622a403c88ab0dc2175c244888903aa11cc021887d00be2c640e081bf038604b444d818d03722df41058893004e07a430783e91be6225c1248ad9099e19843d78499024a0c0458980ab014e011404187430eb203a20dcc0010b0e047c446805f163206fc0e1831506b20cfc4568def112d04b61a88cf6824b00042c3811f111a01442eb8315041633dc0f4889b0642225a08fc0010b0e01e4455804310fa017c53c81bf037a0a3408f887f007a07e40fa85b30b860c541978325072d047e000858700be29e4021887d00f222ac092889d023e226c1d988ad025a174c027805f1632161c0df81c3000203cc2378df50cc219ac337888b112e0f9417c412d8002161c02f8a79008621f403c88ab024a227408f889b076622b42e9839a824b0a340df81bd0b8a049208fc0010b0e01e4455804310fa0a3409688ad023e013c0dc81d901e235dc5e041d98b0e00040dc8895025a22b42e980791156010c43e828d023e2d44442804f112e0c6402f87b90b0e06f40e18001114e03cc328810d018e0b820dcc587000204b445685d300f222ac021887d051a047c5a88885009e017c58c81bf0386367c32d86d10e3a1c1434488a911161984337889701e633c466587cd114e320c0b58199111211442958881110e178c03083f30fee31540f982f8825b161c00081bd00f222ac021887d051a017c53c81bf0b8607dc0fc802f062a229c67881b3044d02d6251807a80f300042c380790b9e17343a280b183b222b203cc0010b0e01e444d80b5115a1c6c058888d056603de1af82eb1ac102c6000858700f2226c05a88ad0e36010c43e805f14f206fc0de80f704ce047c0588c030e8a01040fa868b1b3e19bc096411f808600042c3887d00be29e40df81bd062a0d8411781f48163161c0008079113603dc150889304ce02d4456871b008621f408f863d0c0a02c42448a2d0c4e021c6f687af1626091445481b91a8221fa0dcc189037109162c38001016a22b40c8c66b1ca902c6000858700f2226c05a88ad0e36047c31e848b098602c445485830af62d440b2c1ad0a9502c6000858700f2226c07b804310fa222405a88ad0e36047c31e848b0986131c133805f14f206fc0de80b102ca21fc01e81f5065e367c44a4165808600042c3887d00f2226c07b82ad1122018c13380b5115a0874453874508a614a40208b5118aa17a444240b18002161c03c889b008621f40b5818302f2062444088b110fe03ac0b384010162320c096c8970632225208fc0010b0e01e444d80b5115a1c6c17b40f78002161c03c889b016a22b438d804310fa07040df82450c8e02bc0c881650bee17d408f860511262214448848b1112131c261861b00c6249444587a30f361dd43d3824b0492020c1eb83f11162225c07b8167069205a40b581930342111c089888111520e3c298812c848b00042c3824485ef164c34642eb8b361a3205ac0010b0e02d4122cbf118061b1a10ec04f19660f7424541b9807a02a20c8c647015e17d460e41658be62d9205ac0010b0e02d40b2411f84ce00042c380791136010c43e85970bee17d4448848b04fe09b444688931ac2187c60b8431015d02d6000858700f2226c021887d0e3e02d41338647015e17dc2fa8891091609b417540b58002161c03c889b008621f402f8a79016a0c5408f88b306760c9c43f8897036603c40c8889d009e043a0c8c1bf037a171c092c04103f1047e159811f0b2e358205ac125016a122a092c0010b0e)))) (q (q (ReplayFast.packedGroup 6 0x268e0cd8bf1150d26861f081e3049d0c1e23880910ab600b41838508933f2fc45a0499b83be16fc0fe49998ad614224cbca9310a231321fcc5d10bee0fe24cac55f01f214224c9c57906fe0b424c8c1b11732397a4c7c56716ed235e24488d6931b0d84085498b94ce310a4c4c0fd195d261e2b3861b0e0209820c9c169032604724c1c71f09a2160a253c5690332129a2c9c6830b2618f24c0c59301b125fe0248cae92fb175c028820a92f7012c5b349798c1a1b6c318461d8e021874572497781e633c4084835301c525d62ad81ab09a6160a0b2c58302ca15ea404c5d31619000600088088fb700043ed458980021622393c0010e4d1c9600087248007000400148078002201a394c0010e51203e000880e842b000410a42178002085a4b9c001135525c600089a892a700044a94939800224e249dc001127525be00089b892db00044e1496b800226b2478c00111e123ce00088f29217000448549698002286a4b3c00113e5259600089b491fb000447e49638002287a481c0011205258600089ba92bf0004510495d800225e24adc00113212566000898092af00044c44937800224da4aac00112ed2506000894091f3000447c4951800228024a7c001133124ce00089329263000449849138002244a4a6c001138124260008908929700045244949800228fa4a2c001140d250e0008a2692570004495493f800226f2482c001120924f60008a44926b000450a492f8002294a461c0011185232e00088ca91b3000446c48c18002230246ac00111a9233600088cc918f000446348e180022382471c00111c5237600088dc91b7000446d42c980020b22496c00113e92476000891c925300044be4927800227da47bc00111ed2496000896c918b0004462491180022442491c00112ad2486000895e923f00044b9491b800225aa48cc00112b1245e000896491d7000447549158002256a487c00112692436000895c920f00044b04901800225c247dc00112d123d6000896e91df000451448ed8002292a474c00113dd239e0008a5c91cb000452048df80022962469c00113d92346000898e919f000453048c98002277245fc00113e122ce00088e49163000452148af8002297a456c00114a922ae0008a0a915300044e248a7800228aa451c0011219227e0008a5a913b0004496489b800227aa44cc00114ad225e0008a46912b000446f48938002278a448c0011449223600089da9117000448c48898002271a443c00113a1221600089d8910300044ea487f8002273243ec00113ad21de000899e90e300044ba486f80022452434c00111dd211e0008996908700044ca47f1800223223e5c001134d1f1e00089a28f8b00044d247c1800225223dac00112791e9600089548f4300044a5479f8002243a3cdc001127d1dfe000894c8ee300044a24759800223a23a4c00112a11d16000894e8e77000448d47398002245a390c001125d1c5600089288e23000449146ff8002247a37ec00111cd1b7600089be8d9f00044d746cd800226c2363c001120d1b0600088f48d6b000445f46a78002266a351c001142d1a8600089208d3f0004506467980022842336c001139519960008a188c7f000450e462f8002250a2f7c00113c1176600089628b1f000447d45878002234a2c2c0011365159600089f88ac7000450945618002274a27dc001149913e600089a089cf00044f344db800228f2267c001124d13060008a38895f00044f244a58002240224fc0011411124e00089fa890700044ff447d80022722235c00111a11176000897e888300044ef44398002281221ac001132510c60008986883300044c14409800225ea1fbc00111d90f76000898a87b300044c643d38002280a1e0c00114750ece0008a5087630004511439f800227a21cdc001149d0e5e00088ce818306ac03880c0871709ac1d081cd1c090946000824f04a209ac10a437180ba20d21b7c5db0e0219ac1a2c3630d150cfe27b810085d71b8c294855302f615d2171c3e90c2a093a16ec5d908d50aee20386ce849703740c7810a815b0634056424587860ab422740ed81da2b1a117c54d0a1108ae53d81f4844f018c05541c38d921b3c1fe8696838309243e082f8837f06842b28c7e837b037408841638326058a0c8c099005902c60758097005902b637a8428808717a462a40018b0e00040568745008602c2092c53f0bfa047e1e38bd480f306cc02fc0f31589010e0008587024a22a408f888d00f222ac2ea82271136017c0c8888b02be1b8c021888482bf1c3c5a740438002161c09288a9023e22342ea805f0322222c03c88ab045622440e98d610522224c307804310fa089c44d828f038206fc1f482490f5a1f5456c80ad0e8a178c4448489145a057c43f803f030e2c420afc04d0416009c087816b034e109c1d5888080bf00042c382271136047c446805f0f7206f40e1831506b222540af8885074a0b7432888a682bf161c000811f111a0d3444b8315044e226c09288a90baa017c58c81bf03861c3c32b815f0cc20be41f2812d111508ae0008587044e226c09288a9023e22342ea805f0f7206f40e1822b0e1e195c346831506b222541d082dd05760f62115c0010b0e01e4455804310fa089c44d828f023e22344428e0307521b743d087d504560c541b18371085508ae000858700f2) (q (ReplayFast.packedGroup 6 0x35640168949017a099c14f81ed0662015c58080c719151f2622a803b0396033c19787c90f2207fc0fd82670b5e11d43f4872d00ae019c55081a90f811f2622a873100d2019c28c88770f82009426040c191b2000423883ef110e072c244896301222fec06084831396133c067832f006e278c0fd87910f9219e422a873100ae019c69387c08f932fec3e440c1800211c41f789e301810fbe2de85bf07dd278e5fd847103c2077c257896f01fa2c144de8ce700962676260819d099d1ffe372817b0851030600088d9110e0ca45fd81cb03de12244b18471012226d433c803b08aa07ec3c580c10982146428b84cf1292011c07985cd011a00b40f682a30c3e391c0618641034617dc03f40c186522fec0e5848912c602444de896f04e21ec4645886700ce21dc3e082af01811ec606380cf099e011c07989b0887f12244b184710b4216a42d389b50cf200ec22a81fb01e32a5423a400191b2310c44380010396122c07883c1099e34ec33c803b08ca16fc21f848306521ec44a4808d095e07840fd87910f161e243c987ef156a215c3ff8475002620ec26d8bfb0bea17344ce87410c0a185c32082a312dd26762e68bfb0cc219a445887010d06191c32482af179621da41dc60905161bdc31847ff9002205429147b191b2221c0008c4309160f0407884cf087e120c1948d3b0cf216fc232803b01e6011c0e5851709822e640d8810901c601cc5c48541017a099c2be808f03fe15744b787931162185c0ef86630b6110fe69d867901e6011c68c843f12921df628b84c081e3236400080ff01c20f04443848b01e219e43be84db0f62120c6ca87f88f63122c443877d09b617d45fd80f10cf216fc01b832f03de072c3d881ff04ce14642608c53092d1ec63d887f98a3213023d8c78b156a105c24585f517f6221c06780ff10760b9432484970b9a1c646298dc90c7a1a0c15183650ce2189a3becc43091603c433c85bf100a216401b832f039618243be89490a3213043d881ff0f161e4c42b862d0c621b4456887c10ff2120c3768653156a27aa3fccb99036a34845c1853f10ee179447247b197320a0414588771b2e120a3bec0f108f7147433c40f188de012c5cd845f08f500860ef8020811b0d3c07880471782023408644238dae05ec1f58b9f02c5008630b83e704e216c43ec84228003221c0108001086109465938b57011b068c07140018916012444384cf01e6278c241808d04ce0ad414d82a709b625bc43b83a1000223ec0cb8b27129234ec33c8517198e1302000cc430c22200c079804909160f9c00084c103622dec56d8c3512920c5433c89ed0b822c24211400187ce0224308817b0aa21bdc21387d50f5a1ffc12785af00010236621848b13c6120c4068797009202340ed81e7133a07a44b783c102d6068c0d88197095e185c69d87c1098223ec1f186790aa2022423287ff0ff21df43d8815b022a0942046c48b01e6278c2418049110e02340d181b101c613044f289e996ae25224f2cd3b1367145c33c408d988620343cb880301e601242458b35164e0204046808f129223ec4b7832d07ce27941a584af13d227b44d987d50fa600043d68b190cce185c0f18251058e0be24f6c6f50dbe1bcc26088b109b62e6454349eb8746035417249b3865a26cc21284db0746342c3e049e9891605bc0bd87c109822e646af49e5809208124f1c04913170ac40d7835d02bb2674102402181fe038446c80cf02ba262c2188483004222c46b286790072310c1e086131aca19e402489e30656146428e84c112922e6441d8cc711f60fac2aa89e5084a1f5c3e7876914e6040435f80e70cc212bc4f3c1e9137d279636886e313c2136a1f7c6791c5e2522010c049019e0cac6b286790072278c28c851d098225245cc855d198e1c0c33588fb13c215ec01083ef09b612a429f8765017e23943e9826713bd278e0c5817f02e613043e088fb173239a24f0c5f5056a327241dc38f0746318c3e0477b8202039428444978a3a25221f7c10101ce1474257894903d219c44df419d8a3219e20b1c3a50dde10920aec48b08620124158815d02c62cd40da82b1009225bc26081e7040a0d7c28d894882c70574047896e82bb0ac4024848b02ba0204011808d16fe343c102831506be058c10481d3188623ec25789490782136c43b80e707de078c333861704de30820b1cc430b66175c47d84af12920f0433c80e707de078c333861708ca20ea0aecc43091601240ce82b1166a06d40b584c111f615440448d0f078212bc30b81e30636039c1f7815d0efa1dec3ff8b191b59009615580c080430084012850882570fec0b14127824e125c09549df874a1bb421549dd808e2bea4e2c7191389276e0f6802c93b30f8413b8ade93af0a5c6254141828208fa4eac34701e60c3400e8d7893a703cc02689d183ce06424e6c35d054a1112186c3470619272e15b8d58939309cc4e3c04103f927165f8819b0b05270e5d68aee9383079c0478049005926fe2ea8aae937b156c30f80991cfd26ee55b82de9373020430284b51cfe310a4dac04b15dd26ce3798c18936306c408444ed8fea212a0cec19d05622cd2275c4ed091213aa4d7c051131126b6146881c93570fec0b349a983ae167a4d3c7170a8615fa4c1c55b130520862988061104215d24d2c3610366042a0c8c4710321) (ReplayFast.packedGroup 6 0x56a16aca671882122c1db805d08e2026430f8e7f0a9a159c2b488b111f61b941f583f90a6602ac3a88757152620ac3ea8575084e1ffc24782d705aa1caa1fcc289050610c41fc8876824f31041db83a50dde14bc093896f0132187c73f854d0ace15a42ba88b111f620ac1f587d9084e1094144832b0862274c2674127988214bc37783a5076e203440d805d04ee049c2d188fb0ad2025c73f861b19be22c43e083e90a76109c26787d50062216a2d1c277018a0f9c575453b81e60edc2388569012e063c0b383d7084e1f5454980ab0a6700bc01a8aef0cf1049e13b87730eee29dc549882b0fa203142ba842707d21562050c48b076e299c620805d137a156c4b7827701421f0406a83a3024e133c299854b11ca15ec2be853b0da21c640cd812f129223ec53b832d0fa21cba299c3a301aa156c02e87130af6149c09787730be614cc64e83db806610c2093c0a10f820e8c06a89bd12de09dc1db880d0eda310419580310a661d9c3b987d50202049c210815707b60462299c05d10b502862ad8c410a66133c05088e50e26150c2bd40a180620cac06789bd12de156c2b783b7101a206c620805d08e20e9405088b10adb1c1c3d840a184ee1b641f4842b0faa1f5c3e78a930ed229cc050877b010626e433085570d7d14ce4de896f04ee15bc1db8801102a017407f81a71cbe2a1c36887130e3222c4472894907d20e9419684250faa2a4c29084b7806a02aa1dbc471082e05ac0c3818102ee063426787c111f6130407985691346025c63b8161137a26540b381350236042c18284128053000446c88130052120a106c18d02a613020b1c42b0faa1f4c54987b905ca001c00580aa82a705ac0c081770f8231e447d40eb95262eda014c887094a00a40a98678805312240b18c43078212dc260818d0bea00a42d985a30b420edc2df86470c82252421886d10e1a1c0431388e511620e942a784230a32083410288fb099e12bc075840f1c8100a62448c430782119425b84c1031a17d401485171292173432386410da21c3438086050c4e239445883a50a9e146426780f3041a081425781eb069e0c44284840f0ad9081662b866904090836330866f095e315c102c3e5173d058e18a832b06520c5c2678431095e174402681e9041900a62fa801f005600a418a8329040a10c2014c035031a122462185171292173432386d10e1a1c0447288b10a9e00a43ea87d715261fb457189f108ea15d443b84510a4e14cc5ac87c080530e942818029005606340b1842b18ae0f5c14484af06220d3421844b78bea12246218c5312920cb41db88390cf200d4232851d099e281425b84fd140227fc50187130e0e239445883a50c9a198c42e4a0589fe28144ffc16b030215f42a087c0896f03cc284899518be27fc2a688fb116221e40428613096d281662989490a3a133c19680350cc213fc5008a030e2623941d2864d10bb19dc431885d0fda2ad423a801500260b92501cc5312920cb464e85830862069c0e582890f8201645d84a018da21ba42bd853f11c927fe0798509132a317c2a688fb1162198c30983eb0dbe1afa4fdc7350f760b92409c8130bea324c4a44813878227ec38f8489188600042fa8db3015e0edc25284e3086218146c9867901c6119421f871f0912310c63481b317be326c4cf88b1068e23ec2a68663095e02140f084b7102527ee26085f51926252428b851b0cf2352c26743b78b6616ec2de86790862117c1db49f98bf633ba30ec2a10c3927de19481f50b4a07fa118c1cd046127d62fb82970c8127ce0e58329006616e46db49f180b60a0c05549ef85122ec24f0c5f30e1a191a4dac2b50c8108c61d08230930f2e6438c89e091772ff421547c984d60fa42138b9d181d1ec630d80ae8ec717541b1820e8d870abc5c946818cd622ea24cc55b1b710a7e3618672818312241eb83e5130e22ea000c29f00022e6426089cb00022e64260829f018210c418e83ef8a32133a18ec04901e60942000c00109120a7c239846111b2258c22a8091018210c40248471131212bc443831d09b6174415a80bf0186015c0b583ef09321a0426781a31a651a06067831b00721cb43b18519020213040738b9111f512662e881c5039a083c43b85f70b3e1a0464e43ef80920ad4061894907de10fe28e84ce87df06c43be431d853e000446c8091018210c40248471131212bc277875f110e0fbc26789d301e625bc128802d1292076c18e85c10782199c3058155090606bc5f541558de60f8413c8631109e212c4288b190f4e1f5417f824f0852055407443ef8912258c22a8091009211c44c484af019e0c6c01c851d129218a4048804908e2262425783c10b6e14642608b2b0ab6120c73f83ef02d6067c47d80e707c604043b387610fda1efc23a85ab0b5e0bfa1f7c0c30b060a6c3818624853f00042388679173626d2060c0c1078103c614580f103fd030600088d9110e072c244896308e20fbc06084db053e120c19489ef087e1f241458329039600ec22a81ff0f26215c318862d0dee126426087b1191527be1458b991736130433c86f7007611544f6c1ff0f221e4c3f7885713c711d42d38630853f11c42448091053e2e645cd84c10cf214642678d191397145c4a4429f92c60a7c3e4c9b50cf10a7e1f781cb03de00ec22a87c9099e011c0798d19035e))) (q (ReplayFast.packedGroup 6 0x25e44588c69084613022d1c5330f820694088843101e626344a485c7066200ec0e58a670916258c22a84a509b6200c14687e103fe1e443c987ef10ae11d421184690982169c2ad8631134e1b9c472453b93a610c2299c0f30cf21f0402781a50211136623789c2897301346b642e1979a0b820dfc097037d11b62a08ace882b03e44cc42058bfe1c3c59640ad8cde2e2a014c2ad13f1004600884890052136426e88d9110e00042528679015a120c2608c43031a0fe4102843085ef01346be420598860f0428b85191292133c1b782f7009a22c46be86130a9e1b9443b83a104090fe601a81cb06520a2412d8bb103fe003c3c887ef162611d42588bb684b716fc1e040ad815a004401484d90cf213741f784c0841b0acc38d80f6815b221c079820d015a004401484d90cf2137426080f3003235e41b089ca815b03cc0568431046301341ae8d78815b00442448c430052136433c84dd09820f0423285bf015a1e4c28b89490142321425786610cd607842d88613116102b6008802909b2236433c8887000212941e085bf039600d420a81ff03f618e413f827303b6078443b896f095e0ffc12d8c6713a9004601488d9110e00044b18485188612e425f84d1099a267411884a5090a310c33c803508aa01741fc84830982063400884250862274c026896f131209dc2578a99015a07344a48d7d10ed10960e58289153100460c683c1006a031c0088425086216fc4f7442581e6274c026896f131212bc05689e887f319e401a805d098203cc1fc80c701aa1f040d28422822301341ae8110882b16fc20a44238a2e042c1b08948882b07fc0fd826704e6076c0f0896f18d612ba1fcc3c108aa0fe421881cb0b7e1cc439687910fd207ec200c5af08e90fe62428c430ba20acc6ba839d038a074c472872b10ee14bc2f487f2815b063413b83e101562af4056438b87ca1b9463a423192c61214621888700521344266899d0462120c194832d062e0fe2118c8870052258c2428c4309a213344ce80f3041b0c541188431009a35e2060c9810d1902861a380a08053221c014826700022364060820d0912310c24182b305420ab41e084a50862072c019823112de21dc04381df00b608ac052420d8782122c1338963094a017424182b30862072c0198231054225bc0ef820d03ea1e443c58b13071611c40b589830982062406284cf014a23ec0798081076f15a4640838d8a12059c2008672871705ac38d838b06c2133c0c4898309810e2e2e68033039601741c5867908aa1cb406380cf1ade133a1c5c2dd0b321a32106c2b3086200cc133820d03be08aa118c31506620c644a480a1095d083602e8267056610c40f2c033015503061e0802904ce000446c80c108620794245847114ce072c62084a50a660edc4fb821b0f2107960e582670912310c252803313ee1e44589820d04ce2edc4f8808710ee0a5c4b740c1884a00a413386290002236414e82a9018208c424481e51886133c6a584a512de21dc33c80870c2e016c1d0803508ca029428b874d152613043fa87d502a61534500842a84631744154829d04ce122c5338471188212944b788770a660edc02e8231044d0b3602889c284630e843a78a9315361f541188421085617841f486d11162186c31e40c180520aa421282670c52000446c89490182133c06781e5091611c45338c41094a201443b8533076e017442c81cd0742086c3d187bd04620b942f4865284370174109cb1301550796067848d094a203443b8031030e211402d81cd074227c43a78a9315362ad43ea823105ca10ac34e85ea8183173401482a9053a086c212841704ce000446c80f3009a0bdc16b836306de2c9c08682cd02d6031c0718137027604c409c81a7031e10541c686990182122426085f50956310c2cc86890d5e22c44b788fb0cc2239430c854f0845030624584710182129440288b112de21dc26088fb0a6624b43c386e5044e084c0f240c1916e22d445c80c1058e0e2a212c32b06520cb418b84cf07f3252421882f7895e0b5e02682d58cde279a136c66f06922e2a123c5cd184d02862e6871b184d00a6014800111b2028416b8887094a120c2428c4305ee11b423985cf0a66200c3f0846705aa25242368247078222c4331826d0e3e130428d84cf060b013c577426d8782173c23686450c8e181430f85950bee25bc67f8a8510ee133c218826d0666077c2de8ba685ab1c6c16a82dc85ef1214621867905ee133c3fc84970ab61c7c2e6839d02c90bde17b84851886130438f81b31cbd0bde33c85171292173438d836105ee191a16bc02912c50b562ca8646848f186c38480ae82b71c642bd415995522eda050c029000223640508886824f0c1408540a1891611c45338c41094a01741db80a10982049c16a896f04ee056c16b85330156091c54987d504ee0edc2d1842711f60fa404b815911610b5e36886e50dea22c44a4861b1cb5091e472880d10d61e5c1d1839107421f044968693042a21dc2fc82470da21b94321861b1161091e3a68a73076e20143c3847103ca23ec07c80970236142473f81690cc2181430d83d70d7222c20f2ca930faa1d343d3827707ce020c68a8429048e0ca418b85a903c9056e13b8a67188220343b6805d091615342b385690a6622c447d80ab0dca0fa4041874d0b461de41d18391022e) (q (ReplayFast.packedGroup 6 0x25bc43b867904f61844043805b014a1d5c42b83c10b6e339431840ad80022364252896300ba299c2458011110e033c01880ad0906040c33084db09fe141c406881b022205ac0c4817d02e213042ab87c111f606fc66989a7012e059c458896f11ca0f5c307827b0bc61b5443941118062033c02e82170862044422a84970cd60d7c2ea88b116a2052c47288770daa0a1c2e082268223200c3f0850708e2198433c846700a2175c24087cd097e114401683c103b6079c4b7827b0c1602ac54c874d039a1d0443b85b505b1040e2458471020623ec07c85690a11040e00088d9094a258c00884db110e122c02e80cf006202b42418171042e10c408180e501fa006c01384af063604043b38a9301562f64133828712de21dc668894908f6175c6ad4103891611c4284800111b212940b889630022136c443848b00ba033c01880ad090615342ad84c3098a159c26088b10dc2040c3e088210a6204542ba892d104a2a4c0558bd9050e25bc12f88768207258c46c848b0ab6130400884db0ace22c437084c5098615344438001094a05c410b843100ba033c01880ad0906004c07081210206045c496814712de09ec3078bd9010604443a687a714e609341b686bc842f00c402e81cb065e0a345d885b90781051e0f3819100a2067208bc80d0eda1e5c02e8367022e04444b7821704be21dc0e682870bce08b410d87a282232f640418aa68207122c2b388b1098a130c1eb83f307ea0fb4257896f125a07ac12e826304ca0ee4188831300fa10f41c38146815b0cac0c384db08e20a3c055875115261d943ea810101ca0c2c215842907220e8c49687c1015a1dec2b3856911620fac47d40ad87ae039427f80ad11f6039c1f580d5895e19c445840ad812e046c0b440958cd61052045c1cd07320b6c6eb83728027004426d801311b20004252805901e60484071888701aa022c08180350906044404a82310862072c299825b12920d844c68d7902d600745d880ad063212ba118c8d9110e004c09080e30002022c24180f30461025646c8001110e004c09080e301161294241827b050e0a344b788770862074c04a41118916044413d828d0a7504464b18455006a04440b581b3096e2a6426085c1039a072c378887708620b660a58948822303cc088898d086225240e5833104b6322a081c8d90002221c009812101c6022c16c810304ce0a34218804d090619e41ae8d4285b304840b584830cf2090e02789768207040c3a88a7911b2000444380130242038c04580f3090619e40278d79062a0d741b084311292072c01985c303fd040e00988d900b20004443812101c6022c07984830cf202ac02780331af20d74218408b874603cc06a84a500b20604147808b0cf200d4055874f152629dc3ea812f0206310c1fc8431009a2d5c0868949062a1bcc2154103891211c44b1830b091e1702045c28f01e611bc027830b021a0c5421587d51526022c24482d912c5022e237848b015612e41ed4013802223644438001020603cc04584891886120c3e084a509b60a3c009867908de013c25c8b79061610c42d981cb065200cc0ff879310ae171a009c0f300261b4437b830b098213f4109c1a7104d004e01a8c4310022054277875f051e03fc109816b031a05dc26088fb01d2157c1e086090b6e119431889f30fd621542188015001e004c2918b13009a32fc19680a5095e020433382fb1016046c4964213851e310c1e080f1806a18242db84650c621fac42a800f0425022e00888d90002221c08187c112c6129426d848314ce122c0458679009e0b62045c0f308e2120c18588030fc220343a5828f00ba00d422a85c1015602941218177009a022c21881cb0652096c4db846901e10c2e37986f70dc625242608d031161090e406874b090611c407980ab014a05ac0c681770102042426088fb011600b42ad880b0236059c4ca8243026a0c2c5ee86c5082517061e085258eae215c3a88a6f0b6e278a16cc801102a0a3c02e848b08e203cc07f847315de12fc25d84cb0a121304330818d0dee0f042e087510eae2a4c53c885f10ae1f54292828f065a16d433b842b0c620b643058aa30a7714ec4b745c181e611c401681db09de1d7c07f80ab014e00cc21889d3195e25bc2578083062e03a44ec45a3831a15d2211cc970ced040e46c8001110e004421180e3034a031c07985a3020625241b08abf158a0ddc017801d086202b40e584a509b6258c33c84af00ba0a3422a825b09230c646454103834a03cc06384a509b6258c02e810306ee19e401a85c108aa2b1421881cb051a0cc4645410380ba031c18a835d020610c40e5828d0066170c0ff8c8b0f26124422a88570c6619e426c86f10981168e07981a5110e122462184a509b6168c33c846f009e33c425c8b79157e0c5421885b31292072c146803303fe1e4c42b8979116231a426086f10b8f18c42d8c6090781168e2448c43094a136c07981a5110e00d42d1894906c22afc562801d0862072c12d828d015a12bc18c81ff0f121e4c42b85b11b7e198433588b1078218342328ddc8b631b4438286310c1a22c22d1c4a501e614cc56284308a67170401a84891886072c146833103fe1e4c42b8979116231a43be44238a6603cc2d1848918861f0425284db034a00d4088898d086225240e5825b051a0cc40ff879310ae) (ReplayFast.packedGroup 6 0x175434649e98ad2026a4f3c60b1691272e32d856092e3328c4b844d38ab6134c4e549e382ca20c421e82da888f099c1eb838f088d278619583210cda34fc2f749d583b225a24e5c71d036a160a4dfc70504c1268e18a832f134622124dec6e10dd626e649981d912611ece2de82730f6526be58d8630934f0f1c2a549a385e20f141e3854b02ca10ec2be49998a862b024c0c1870316240a406c19b101925de02081df1aae29ec4e440c18b9a1c6c060477d8a221df247fc1b3130522d645a88b6917302a458782e2916f134438c8e5e916b13442ad81a70a96056a2c9c5cd0cd6186c3808592910f1c644c84873831e246a435c3410bdd21761a38bbe90430d841ae88d0902f05b449148138e3a0d846df8507134920362078bec8fff060466b40cd8a6a061c06680611afd1ff63038984899b187c26685cf13e90aee31082ba8ff70cdc33b47f98daa18c23f9c7ad13411fb63ab852510ae333a3eec8f904f223c234bc28f08b9102e20586968f9b178c2f38970898f131c05747c9967a07da3d9c7b303f91ef62f1895a8f7718dc26447b787521f223d8c661174d024e5cc80928f470a2c2b24093812613223cec5e312611e5e0558b1b1b191e1e3c386ff067611723c3c339066e244a3bcc6d50d7d1dde0d38cb68edb20740f0866917491d7e27987ea8bd700cc2f5474b8a7e1c3c6dd857a8df7155404287f488ab175426e87190bea36fc31e8c9d0cd6115237ac085176d1bbe19b864f0d7b072c4f5469d8b5a2612349c08507c630920dec1a303790bce299808705e512ce2598bb684970a0c60440ef81de092a338c1cb0ca70c646f1464d839a016c396420f8ba2083a322c5d30d15190e19289848c730ac40d4844e8c670bb417483c501bd18ae2e986888c330f1c1744611834e152a307c31913090e1e5718b13070e15d22fdc5d31b3d17e62db828b0a7517c614780f08bd707244f88a7b1545176e04287fc89d310dc3584225836a137c11243ad875a13a22e3c6011c1d0bce58d8bb685bf1d9c3dd87d50202108417984f505bd170e2fd82a90bb6137438c86468b4b00cc1448a930f1e170c41a85a51911170e019828915261e3c41a800d03e9170655a884c8b67072c5d8442b80660a2421587d515261e3c2d8c0ab001a2a8a2c0c3d10d61159e02c81810155155e0ed8ba88a8b18c456a881c8a7b07840fb879310ae14ca29dc60908ae119401d87ea88b7072403284f308b514ce30485b50c6114be3c884f30fde11d228fc55f138913be141805b0062061c0e480d1098913a60328d52898b02ac3a784f30e5912d627481b1150d125e14181770841123e3db89f688b700dc0648c8a88ab0a743134425839627da20ac5b700760a2c1fcc1e1063e11d454a8bc287eb1b8c6d843db8bc621b4426862a87330a2c5e185a90c610e463c78bc2870f12cc054437584d62fca107c35d0566083a1b9c27f0ff50dc60278ce886db00cc2124333851e27ca128c6df1469091e1a7824680a7014c128430781fa0c1a196c2871a8d0c6e1938a9e841b1754106431380660dc217dc2751a9d0b760d988fe85b717344f042d98342334a132c4d11379098e23789ae84bf06b44d3425d89be2e22126c4cd05b903b61a380ec8463066c63b422d8be61e72113c5d51a5108760d68580842f06cc6f341bf854a34f20a7c0dd1519051e0f58b8c822f178c297886c8027079c0094111809e0422081c42915720be207ac5cf18060872072c33502fe0402067c5d106e902b607a8be0803f17cc37d401385220822008c48d0915000646c8013099e02b42468001094a00c444380cf01c2004426d880d102e040c088848306560a3c0a7874f0ea21d5c5498a770eca215c3ea810113be039400f80e711f606fc3e080590746085c09786f70a79007e26d828f0912310c4008815095e045c0a386f30dee0c2c4a4851f003e00ac28183f9137e10c20dfc4891886089c0df414f851e122462180ab176e015c02c84b5010a1f0447d80f9044e051c42887d513be10ac472838f07221514496811b029d089e36886f70616130427e8195104d044646c822d1292004c26780ad0912310c00084a50222016c43b800f001a221c070801109b6040c4008815101a211424680310296089c218832f078218242dc81ff0f221e4c3f78b1310ae2edc318862d096217c423a86eb0a3d08b646c8013099e02b400084a50222016c43b80590f82003444380e10022136c0818227045a3534218422d8666122462180310b86147453581ff0cf203943c88b13176e146c040808509822f9c47d411191b2004c0708001094a133c056801109b6040c08882278022136c00084a5051a10c400984cf015a0a1c43b814b129211ec10dc46f08be01446a841118912136c2468031110e044410bc489188602ac3ab8857037f16c40a3c631078216dc2dc85b50cf210c44a4811588de117c42941119886136c01880ab0eae215c40187dd019e04542a681170782044454c845b08ca056428c80850982157c47d411789b616c46214115988616c4368803101561d5c42b87510eca200c3ee80cf02222a6422d85190a3a13044a488271b82068425788fb06363732088c3c1101a21140e681cb10ee10c40a589490dce16d46ed41038912310c018816b0312061c0be81710982120c3e088fb0a82334c65d8c7b0abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a205fc4d508e202445138049056a02fc4c480c30912068c3c3807f05ee19ca3c3c4d500920ad404880bf01861744238848901e6068c03f86c309861422101c5d10e1a17cc11680d9040620c2395c5151255186e07a80cd8a2224d2021c043041a033430d822988e21a1411486648d0b11c428a850d0e2a0b34350461b819a010c10686118a220cae2898720841f034406d888a819b010c079804d06ba083c0ea8d788087174424480cd01ea010c2b2832b06c620c445a850b12a10cae07a8565060714444a2424b926a088e28883b2808703344e980f5009a03cc2e8848904460d8c16b82f706de2c9c418816b116a092c021850b1205010e22b803506060174278850b12c213e4476827700850c0e244850b12bd092e244858f0d3e158c2c286a70bde18fc4b4845900ba14a41f086d70bd2092c39e87d884470334111801f809a03cc2e884710ab6142400f867303d20d2c65f820b021a069c65a401f8ab62fc424487070c362a1c2bd801f0c21088e06680f50446144418142238ac6033e2868664819b174424487870fc2033435086fd12561c4437f8457006a0174285871517e209942ad8719196215ec2c987390b061cec293893304ee0fa430a816b03c602ac62a874d0ea2178427b87a70e56033c124822310dd03363f080cd040f144c49a40cd8fc20334450831506560c8428984890fc211842e885ef0cda07a433781d50cb6089c103863b0d0903363f080cd1143144c2b240cd8fc20adc24484610ba222845f882650e32164c65884f30a26163c2c2863f0bde078c33480cd0db225a4116815f04060b6a066c4890d3e01742c2855b17e21c642c1816b0af6164c0688461019a27643ea80e70e6a17640e28195045a152a066c5850c7e09dc06648a18a1e200e28985628fc311c411447878f0e1c84238850d0e2a1ec61668a2a8f0f145451f8471059a28ea31bc64f0a2219b2268ca7505dd0e7624583bb073a28ac390439d89160eec28a8a3a8607142c4a542b7806200e42c74269944600944a484cf0862136c1348303094a0adc40187e104d211c4256833b006e0f042de855b04ca13444b781df04e6147433c8467073a13642e7ce7f0036142430287b086070adc2388a2508f509a613482b78a361302134c48b107211ea10ec5ff0b3d00960128899028b145444e402594461e1c3908025147d03361f48428804b1c84468803701a228b4244894308b20ecc238855b04ca13444a681df004a251413881451212061c28986650b9e136400d80191b0a142451384c90b2a16742cc8673115e18141f484f1019a0ae431b8583043a06544808083117108764a1890900ba1c840c38271066a0ecc0ef803701be01ec3a4821d0f521f441248421042230f210eca770e5a04bc0e5838f110a0bc418182ee819b0ecc22c8037066a144c332805d030e09c40ef80d109c61b44389842911ce1f543eb87d10f5a1cd43ba88670492072c06687cb042222143a483cf047105165128a3a804b09944a684d10ab61c8401b80d10912250c22c8471004a24240a285130cca173c4c18d85035a16742cc80df1345051613983b303be00dc06884590a2619944508d870f95009638f894d09a20ecc2448091144a06d466d8e17056e199402b821d0b7e152c01281450f96113c0e48269062a322a3c3c50d0f0d292634786a8907b077c13981fc8f0f288c51684710a2a244c49587150b7a156c13284d10e72077c41e87870dfe09c45e1879310ca144435084d90036006451389330dbe290e27a8422907b122449582650e72077c38884590b7a290c37e80330a221a84450898310de06b40e4879f107a291e06b8a4590ce1e2a521c471144a28aa520c28904e61b321cec33b006212240408019012e270c2ec869f0b0a05c402e839c947b0bbc6b386a8945b122c5168721147a28fe287894a947b20e451dc5130cc928e63f7879114de1d44019808703be09cc0fc8a35801a029200bc45700662fc4495848b0bea1c7c6c980df0f3e035c02c8017038a072c0e4888b10de0ab41e1864704721634578833d062a08644e487389467254441c85649463158c6c9862e945f1e8448782d9127528b6245850d0a2a1c5441c8a2b8a221a8222dc27d08b50ace15983511ac126d65988b21167226d2514c5f7019d15b6268855b08e212242e88049056a02442b680c3017e26240d5807f0ce6074c10480270a11288e51188d8944f186c7214a258096270a511c38d11c10e760ef87b2871b145446043838ad20e3210ec71f0be60e7410e8deb0b2216341c1807e94430d7c1dc483b8b7220ea50fcc9f115d0ee633587051b7d0b3e1dc82ce891f0c642b041c7838e123c5e54a1d86c6115250dc4350dc6117250cc1b11859285e2df828914fd15de30985768ccf199c3a04a158b7a184c66a48838dda05fc44145c18bca2f2c2e08a9c8ae316fc23a87e70c120a343fa87eb0ae229fa509c5c5051618c2508c6090ebd283e3a8875714f2215c5034a0d88522a2440e4a0b85422d4a504c66b0e061a0c2bd86570a95281e1458a3293c7156c26889e29393077c4e44a058cae280e1ea820493c71c7c2e689e30b051b2638d85cd1b3d15de33187408817178c2bb42618ab619ac38186210d06098436486570815280630388b093ff196c6e449f98ab61c6416d89f38af625d42a549ef8e3a) (ReplayFast.packedGroup 6 0x9942ad8719116e3724271884909322554284857b062a0ae4302840906ca0fa4330822103c60b4c51e82c9032a0cfc0738922840b099c13b86410c3e255206cc22d0182010c31480b304d2173423884890f92272c4fa80d90d3e257c2498c03049a270c132855b0e3222dc2c9859d0b32165400d89650af6229c6e484e30932077c30a83e905720d9461d8a3d0106065448b40d9808618a40598269018208b44e585cd0f9227d4520803308e2122422c805d01b22fc4132855b0e3222dc2c9857b026609344e1859d0b32165400d8dc90d06138c4248499062a198415c860506ca08841698a3d079e0654102813d027608fc1778211058a0de41c081df08260fa412487af0f562c4c58c80a905f2020c4904413917e247c1f182c901ce0cfa1c0c96d11521b3c36c81e107ca040a1bcc6cd1156110448381df07e20da40738761067d04ce06885cd091211842b28585066a077c50581c50392072c353866d0bee31b206cc05d008618a40598269018208b44e585cd0f9227d452080d1006611c44a88563066a300c1268aef0b2616742cc85950032006c27d80d90da21c34476813312c2133427c81c9075217a445d41338da2017422c803308e2077c1f48615141610a40e481cb0faa1f5c27c856115261eb43ba80a9049228dc04182110f42246c1e785690f7608e206cc62904d2164c27d8951066a173424480d90c7a1a3434186050986187c330866f12c20ae4273836503be0fa411082d305920cfc073891b023606ec1e783690f9e10a436c88ed15821aa409e813302761a6411f816906f60bba1b4c3cf0f4e1efc12482f904220b1411f813705dd046e0b3816108260e0408d837900f608fa164c7670ec21d943d687bf0fa6092417c842106d208543cc82c8948318a413485cd08e2122437f87150d422fc4132855b1b861c6445b85930e7216742cc85950af6036434686831266077c1f482b9062a1984337873b06ca28f41e7813b0a860bbc49882c50db2040a51ec54b00f6037c1e88a3d047d282e398879103e927d60b588b712a2061c38a49cb891217cc3d980430c5209a42e687c9006611c422c805d0a5202ac3a78757152620ac3ea84f70a1e219c37f86a110de300c57784cd0b26006c39c89330dca0fa42ba84290a9a0c7c284866f0e751f26520828904fe187c2b2894f180627d23d9c189031a1bfa116c0c1008618a405982690b9a122438d86c9041e08b41fb88fd0b1e1bf4479803708b2300c126832f0396282c2ca88f11926077c13382ad03ea2914434422d808618a413486c9041e1c6c24489e30b9a08b42b1871512be255c2b08c03007a116402e832f0396282c39889610f22077c13981f4845b010c11684238a1e244a116c0430c5209a41168489084617ce2878710884700cc364820f08b2017428786a11116300c12681cb0b2a2a641338c92845b1c6c2e6816b031205e435089111806093407c8569012e059c2cc85950d1a10bc64940c181660304082c5130df9030606080b300860414114c513122504162448105024f144c3884105806a1224239846108ae010c31482690b9a017427884f70a261e1c37f8bf10ab61c64144858302d60db454c8c550be6222a060c0430c5202cc134848913c61e1a059c04308e2122407980f509ea041434f858f12b2017401980c10aca049c2b18bf104ca08a433285cd016508a6132858503be156c5f884710b7a0cdc41e879310ca108c36886df0f66160a093c2890066122434f805d09ee13c427984610a1a0634332836d18aa2a642e685f30cd9030601980f509121a7c02e84f709e213cc47f85630a1a19942e6836116a203043648969055a19b46b886a6820b13dc27884f3091203d423080430a22142c082812707ee23f447c8909120600ec2df85cd04ca22dc45a88f1034e08b40af82710eb2071418a80671915049e24480f508c2010c01a81270452106422e895700ba099445b88b512aa05ac11682771bbd08a62e68035091203d423085bf0452257c24988b7116a0a240d3822d02be1dc40e2831500b2322a114c5cd006a122407a846100ba08a43e48265116a29046ef822c8f9301744a8828906da315454c85610be717841d7c1c518d908a602e85cd006a122407a846102d6292c45b879109361cc42f081c50396272c2cf4127806a010c238848911a2250c4a5894500ba2fc41328289129a077c09380ab06da1d343a888850f4e29e44cd8315063e234c68088af05c6020c480819b046203bc114854a824f03cc238855b0a122fc40b58177030215f454389010e9219cc04b8167024e0582082c50b0a22010c24488ff1296257c4ab89030b9a0d84050805d0b7e2d4406086c909ce23b413382ad0ac2078427c81cb063217a41d787c881671c6445b88b5093207b42f9815f0c7a041405948f781e611c40b5818502f61d644758569012e059c0b0850907ae046c330866f11ee1b040f0831f05f20b1c479835b01dd292e2df80f308e205ac45b8951051205dc48d85690a1219bc2738a3f83c20c7c4e34a27891214a429588ee8f6718fc0b58a2701021eca515c05b06e5268e1ff81eb1bf125ee2b48c72824f04d409342298ab61c4c2c14207921206344a240bf840e24aa021c043017e135415a85d108e212244bd822913f2260e3c386a11173143c2b147878a26142c38a42298c22)) (q (ReplayFast.packedGroup 6 0x51c3c1871b0b9a122c2fa84650b7e11d43f38a6f14721d44515869119262b9426e86051bba139a0a3c03f0f0605ac295899f08ca16fc27d84e708ea184c0f08de8814700fc2458a2d06e207c4332856312b224d451885bd18d22fc438f81b3133e374402c863f1936153427f89690cc61764369816d014502be0f083f310222ffa051c03f0f0602141b889350c7e184c01980a3055a1d340578a730c4e1afc0a383f30bdd07c601f8a2d0bda11342618223007e1e0c22b84650b7e11d43f487e714de28e455a875114561a441508407059e016406b80a301561cb404281f10396111c2bb84050366066448d4577910a15dc4644407807e122c63483068543069420382a0889b00fc516848b0a5611344ab8d9317e21c7c49b8c9b102d14ae01f848b127a364c5f8871f0efe326c0b68924889b05ac01f878308ae11942df84750fd21f9c51c8ab5080e0a84167816d00b2035c39681c903961a4422384050ac225ac16c890c880b0d4c1e18245088a1c7c4b084051235111e27c891905b2210a167c7a5145e184c37d42a181e600fc24587831b26252c27d89610aee0a840ed81e109ce0d1c1ff830d088a320c1674407807e122c3848c69129625841508407089611341c7831506a6186c2b04029807e122c36c808b005204ae285858e805300fc24586d9011600a4089c50b0ac900a601f848b01161b2428589590cda00cc06d81cb0052187c01f87830d9219b449a871b0b9a02841b08c8507721a345a885ef0cc218fc324896903c20c642a786130a561b5c2ba88251046207c3c787b914e607d417284470d7d00a601f848b011605ac0c48179030600a4350408b8b9a34aa014c71b0d92173401f848b01e60dc40508361131a2afc4ac866d0bb218bc64283b90d1a2d442f780c7003213fc31f859b12d20c64095880b02ce00a44b3811307ae022a36cc03f145a0dc4367c50b019d0ab6019803f0f0624d413382a1055a161435381df0d86072453e40ed926a076c0f081df0bde161407684ff18291b0e0438d128d230a8415688428c37036c0e5864f05c917b601a803b07ed13560ef81c903f1080e69688e681672a4c16f404386aa18ca01fc0b308e200fc71780430b0e135446d888703a3144c46040639a321e1a01fc04309122354059804309121ad42f6846b09aa236c5f882650ab61c6445b88cb0af605ac13b852703a21f8451484610b0e1fc4101845300c622d447188c10bd200fc62a41d18086237405984890d6a135446d8bf10b2622cc13288cb0c2a17b423583e904ee1c642ad857b116e1c943c085cd08e2231c0ef86910c36230401e85130b0e370c4e1859d0b32165400d8dc90d06314c24c866105720e5c1b28221147a0b4c1b481d10f1207d2348c0b30086237424484d511b622dc0b582651196156c2e680f5116a27142c3815f118a16fc18a897689ab010c348804309a917b605980430912278c46d85ed0d23143c46045ed8086122405989e311b6135607a83798a16161a059c043144603d42c3806b8a222382021c043016601ac26a837912691356238862901ea38bc13443798a1601ac0598043127a1334099c513125501ae02180b308e218a41bc82691c5e01ac114895880d702cc23880430c520de41348e2f09aa12242f686a10d3e00dc22c86910ac609944f189f90e32099c157897502661a9c035862e8d2302cc23880430c520de41348e2f0bda187e28786a081171a9c1638691011517b61bc8489024e144c1bc80430c5209a428585ed0c3600ec2df845701661354244871504ca27e438c873904ce0abc4ba81df178621bc523879e8c370c5419a83290e2a27fc44545ed8bda0de42fbc5130dfd17b628580430c520de413480b309a61726289871489c72564261c51111a10de602180b3099a03d41bc84c30ac5133604880f308e2011c0168265059207b2261c0b301ea010c10280ce86f3010c0598379040b02440798471008e00b426a84890b9a08140d1841303da187c72386c300fd104e1a7866f156202321c9c31506520c7c2b0839309cd0de628580b30122011c26a804306f2030c1c0c1b1060d0de604880f308e2011c01682a303da0b24183c51112950b2602380f3060e2b6a102c04701862f0415181ec83bb0f9435f415b8cb626a2059c2050166010c23884890c520f741e983b10fb62414019828908b20174420815b04d224ac33a85cd01a20cd4164893d17e209942ad8719116e164c49f857b115a0fa428989350b9209345778c8b0b3a16642ca801b0392072c341884909321f1c44086610c0a0e7c51e81dd06d21e240fe42c98a16272a0adc0b3100e211448284890762017422c804307ba08141e98289006618a407a89350c360ecc285893d17e209942ad88b7116a0b6c0ad816b0d360ae42938c55044217b2102c0b300861224314820504d224ac4f1822d8a1e24f2102c0f511fe036649a80c18a1624f2059c04308e2122431480b304d2030411680d907ee23e42c786fd006e0cd4601824d15de164c2ce85990b2a006c451850f120609942ad8719116e37242718849093223c4284857b02d6099c15c86050d820d940ef83e90cc208841698a3d0592065419f80e711d5036611680c1008618a405982690b9a11c424480d912b211744898c03049a2bbc01881870b2616742cc8595003610d4102850f12ae) (q (ReplayFast.packedGroup 6 0x1734209845708ca00ec2df823103620fe42734231807e1e0c2458017013e13840b781c701461734209804701e617d461680a10606095c273807303960ca44b081e11a3607d430b891b0f121e9c128416f807e028c2e6809f0826011c2458d3109c2005c3c1850b0bde078418f816f02d6065c0d185d90c5e0f8c06b823104961f543eb878f0f5a1dd45e185a104a216141518e4705b6015c51b896884a302244d0424b807e122c27085f50852108436883a70c8e0abc353423184fa09c435387550b0905be01f87830b9a104c2458d310bde0c7c0f0804701e613840508dd90462095c0398d5f0cda161468d80bd055e185c1f085d901021a9c127817b07421eb465040a3807e122c04f8d3109c600fc04f848b1a62092c01f848b002e027c2708a2d0146071c0238d3102de0a5c33285630b7a0cdc0d884b51ba218fc663825112d10a5e01f809f145a028c1c08296865f13e402b8d22852f00ec01f87830916005c04f84e1145a028c0e3804701e6095c18384b515b6331c18a85111202253445781df0112266c59f82e2838f011c13e8271046206c44b0875509f105be051803f013e28b4023848b1a62005c0b581c7052e158c317816f198e176214bc03f013e122c516804702d6005c0e380a3060e331c288874902de240212bc08f0546030a118c26704fa09c455080c300ea023c42141c7807e027c5168047091634c427080170f0601cc6af8d1b1c8e02f41338081038e19942ec85850b7a0cdc30b81df07ce2f4c5e141c7813e00fc24584e1145a357c1578267008e028c079801700760c1c6e88109018e037428887cb11ce221432881c6814700fc245809f1a621b3a04fc03f0916027c045825712b208a401f848b0bea028c12b895717e2027c629826707ee022c4ac85ed0b9a005c3bb8231126e01642b380d70e9e13c453b812f146e0e8c4ad837312b9095e01f848b013e022c0518017065e015405f803f0916022c12b81050b1d095e01f848b011617342fa8783051200cc12b8259080a2fc438c8c530c7a1094350862f01a201642b384ef0e9e1a9c53b8297146e2754313442580660a2422b84650b7e11d453787510ace101e289879e84b306040c3879e84af00fc245808b0b9a17d42028bf10e32314c2a0863d0af6157427e85010c4e096412b802c880b17242b1432f807e122c04f808b0146005c1978905126a24f422b87770efe060402c80d706da220432d835b1b910cbe04f803f0916022c2e680a3002e17d43c1832f0b1e240c2f684650b7e2fc43bb871918a61d64123863d04ce1b0430281e1063e2e9c0fe86610f161a2c3418ab506b6192435e88f2865f00fc245808b0b9a0a24019832f0ac62fc43bb82a10c5e01642b380d70e9e1d4453b8a79146e0b3c4b4866d06e70d6c3a5432f80660a2401f80f30f06115c23285bf08ea29bc3f787510f22159c1678373142e0214197803f09161ddc439830286e705ac0bb8303065f1e8428f890e860700fc2458cb71bb21582167c0330512109204fc03f145a0dc4125803f145a0dc404f84e2855b14444ac4231830205dc49b8cc51245027e01f8a2d06e2028c00b848b0bea027c2c786650ac60a2401985bd066e2fc415085eb0d4e08c431780590ace035c3a78a77156a28dc37789690cda14fc389865d0b0108c65f8803f06e2122c0d385411ba22a1c11889690c7e09462ec864b04a10a860c081770c5e33142ec409f8146005c2f6809f0b7e00fc3c1846508ae122c144847514de1fbc3a887910ace0ab450b80ab010a003455182a0855b00fc3c182890b7e119422b847514de1d442b3848b02ee1444150c94b0e922404115cbf11989028e01f848b0db2022c05181dd8a1624d2051c03f09161b6404580170a16163c4ac861f0066063401f87830512122c04585cd09e2028c336865b06b61a3434486d10e02198433783870c7e17bc43c854f0c260772051c4f709ea13c4019818d007e1e0c144848b011617342fa81cb038e27dc353879116260e1c36186e50b0a275c31f4029831a062c37e4017807e122c2fa801709c200a4115845d12a228cc01d845705421c646298ad1055e028c4a0894f0f22035c0e480650e610a8601f848b005208ac1818a32845700a401f848b002e34c46f28d95129607c62888562805300fc24580171a6200a408940a3807e0f4c2458d310aca16fc01d826705460abc36684d5129d0286084810f06b6038a014c03f091634c46f286ce802f00fc2458029002e23e448188390b1e02840a38104814300fc24588390b1e027e2888908802f00a401f848b0bea1e0c00b83d308ba254451984650b7e00cc5f8845708ea28e43f48a6f0d9a1d441818c53052e253c0e4805b06e61cb40b580d7196e250200bc03f091617d4051808b0d92028400b856312b224d4518866d0d422fc46e08c53006605f402c81cb065e17bc13380ab03c208aa00bc0a3014217b41148133007e1e0c22b848b0bea11942df847514de28e43a8801714561a4464984dd0b91005e2df8457007e1e0c23284750fde1e4451c873f0fce1fa4364848b02d607c404f8d93002e05f4167409f8e2a1584068832f03961cb404f81fe83e3173401f848b0c3a25842ae899e814300fc245808b028e24f44ab80a10ac5051e5f882dc814300fc05083610772321433084ff0d9203cc6bc802f08ae) (ReplayFast.packedGroup 6 0xabe1208870854712b4245850d128a0abc00b88990b72182425680f309160a8c332846f1a0e013c5bc858d0b160b6c36886eb11ce34b408f86b1048610dc6bc42db851a00cc31884f1070e2152151c033002e226422b8465054615c414bc0851201080e067822b095a122c14b850d128a080c157c9091a760aa62858664840716e4304816b095a122c019817903060a34480874905461994237804f06ee2de418a83470b1a162c46981e1130a1b44375820285470a3401985b908ae119429d85710dc2020450f42a18b7212b424585650a76099c13a8b35011e1b3214bc0170a1a2262067c0cf04fb1434139c50f0e4109ae0b584710912124c34f8711031205d447e89170122012c07c856912f6304c4ed424b806600dc37e42478f6623e211dc0f913d1083635081890b1d033e06781478a1a0eca067c22b0f06142c10687830a16051c0798471091215bc00b80cf009e2bbc25d84bf18ba00b40ed850d1132250c48489450b721164294803300ba0a341968c5501561f2c2f085e30ea2239c53c83cb03f22f0c0e281cb062a22140a7865d05d2152403d86af061208ce1688389047d08ae28688d0828f051c106c0cf03a3011c31a41478a1a05ac0798471121225140bc8901012e327c1c1409f8c4a39fa035c017051a09cc36e403f83aa0d5c6b04017802e027c511806b007e122c0458586813f01ac00b803f06e2161a035c017007e122c2fa850b11b62fc4035809f0d6a28640e8409f802e074401f8783002e027c235848b0bea142c46d8bf100d6314c133871911ba091c1cb80b3143a231a059c4650b7e01040f0831f0a5e271a04fc0170a16236c035814703a101ae0358017807e122c00b83bb013e02cc1ce8987130502fe28786fe816700fc2458017013e012415a83bb0ba203cc68580a301661994286856315d2038c4d840b3807e005c2e8809f056a03cc051848b1a16012428580b306ae038c4d88306816703cc051804915b60c1a051cc4900a5027e01f848b002e0eec2fa80bf041a027c1ce80a30b1e158c3508bf108aa170c62980d10062061c18a8359069a1a9c13389f10cda17bc1d080b28147027c082809f0266005c01f8783013e0e74051834d06b200d422b820d017e174424585f50a261c54445873b17e2170c38c8c5301b621bc31e8267053a193430287390f52036604389a0814700fc00b809f073a02fc24584550b91027e10680bf007e122c00b83bb013e163c2b180a3143a1992051c03f0916005c1dd804d17e2028c35382830542036418a834b06ae17bc33680db0c9e07341d0816305ca1b443dc8cad0fa60dd42c240d9807e1e0c2458017077601345f880a30d4e0a0c49a80f30ba2032c087810d0b0a069c0cd80870c2e18bc07185d9074e07541f3820b03b607a412785ef0f5a0c8c3ea8496813f02fc00b803f0916027c4818511143a242204fc0bf002e00fc245809f127a287401f809f0916005c02680bf127a2fc405187c700b600d422b820d076608cc18a83571102036c32781cd0455028e2e885f51985027e01f8783002e0134079820d017e122c04f836305ae0bdc5938455019605ac4b084e701b2021c30b83e11949027e01a8457002e013410680bf0ba208cc18a8357013e028c59781c509ea13dc28887cb110a016c115c3a113f5028e05f803f0f06119411980170696027c1ab803508ae083406c80a308ea13dc28885a10f9625344698885010e19343d489a0814700fc3c1820d017e08cc00b834b013e036401a848b0fce29bc3a885670146016c4f880a502ee021c48a8961045624ea04fc03f002e01342e8848b0bea074c1548b2f013e36ac32086270e0e0c1a119c035002e0134079820d017e08cc06580d904761d3c53b84f109ee144408787cb129605ac0d3805b18561d2211dc567047627c40b5810e847713e449c81a7021d083605f8017007e09ac11d839d041a17da11dc0bf04d6092c11d426b807e122c00b83bb146636cc2b1424b802e00fc245820d06c611544a8423b817e144400b803f091625146d9894a817f00fc2458017077602fc11842338ba208ca0eec8a10dfd02fe01f848b002e0eec0ee80bf002e00fc026848b077617443c1850b0b1e0634286866506de0d8c16b82f70c7e20c406585ef0d4e1b942a7866912d21edc2c240a38146210c0f1884681b30364434827710850366141826b11e102fe00b803f09160eec05f820d022502fe00b803f09160eec36740a388ca1f2c42188470b76185c333409f894612742e885f503a630dc2e3823b0b3e0d5c10f83bf0cbd005e01f848b0bea027c2708d310146005c4ac80bf12ae286411440bf807e122c04f8d31002e01962858958802f00fc245809f1a62036405f80d9014600fc245809f1a62138400b85f5049609f42b186a118a630b40d580d1006e0cd413382a3055e18bc2c286a700ca077c0e484f3141509f612580d90146173401f848b013e34c427085f508ae00ec13e816b080a1c6462981ab0c7a0a8c15786270cd61574341857b0cb6149c289888b0f3e21bc06d81cb075909f606c80a3007e122c04f84e10bea30b42e4424b81b200fc245809f1a6208c6285861e82df13841578d1e81b3028c01f848b013e34c427085f51432036401f848b0bea027c27080a3143234c40b78563007e1e0c2458017013e13840b781c70146)))) (q (q (ReplayFast.packedGroup 6 0x16e44a184590916156c238805d00660a34055874f0ea21d5c53c88570456132c26c83870032006c39084c901a226b43028a9910ce234c31881cb0f96321c368888519321892115c94300ba2344019801711320a34055874f08b2177c23084f109ee21b454c85e10bc607140e588e70456167a02fc8d1091611c402f81bf921228941c0813f8c22199202fc16b0916017c390817106b9017e019894300ba005c44c816b08b2122c2ad80f3060e24040b687491906097c44288e701b6072c29a89468097033c025805f12a214442b28d9b0471017e02f813f037e30d40a641bf828a04fe03c82e503e1017e2448783027e017c13485b5037e144428a89130d4211bc51284d905fa1bf41258019003616442c6828d17ce090c488808501521d443ab8a7910ae2f0c4bc81e11266321c39d42f3806e25620dfc14500bf12243c1805f1b3a31a46cd836f0a22163c31f89590db60a3417985330b0a215416c8b13035f1bd42ec405f81e612243c18017112e255c02f85b50c1206bc0d289030f4200cc146805901561d5c42b86310c5a1b4437385e111da14442b1846f009e341c5bc811f0b1a13a46bc413f827e09a40df83030a22145435086fd08de2892181c5b502d612243c184f50a22145414989130d4224cc146846f09b20bf433186db12f2006400d85910b1a213c5f3885f048619da149c70b1981090e30485b5062a0cec19383311116244439d8633190e0b2c499891d0cc61b6c4bc855507da20da0dfc145027f05ac2448783002e03cc02f8d9d18d2366c311809b09ea14444ac86a30b1e18fc2dc828d0cc61b6c4bc831b10aa213c2f78b1314f2217c42e82030cee006400e85850662268c1ff866d05960c3204dc5ed12b200cc2c7405f92ae017c4818d3b03e1017e00b889700660a3427a85110ac611bc027837715de090c5bc834709421634273831b0da21b9c69688ec8097033c025805f0472033c025805f12a20e1c04d405f827e017c0df851505250aae19686a68527122c23887b0837f04fc0a2805f8916005c03c89d3112e25842da805f034a066448d81af12be1e8429b8459002e225c481805d04f6273c476807b037e020c27c8bb70bce2f4209fc48b027e09a42da832f028a0c0c0da82ab0996136401782930a2a1bf2149c1b5035a01ec245855b08b2017427884f70a2a0cb448982c310de0a3438b85ff153215ec0e281cb17ee222c149865d14790cbe28a8710860704fc2458471028a0c0c512814c8607122c09f8269028a156c2da82ab0996160c38b851505870e8c48942ab827e05362888382827f005c09f81af03660694481889712be255c2a4807b0f42017401985b508b20a3429b80d7139e0cb462a8a9911da13e42f081c503962fdc2b08443023d04fe2458017029a00942da83890bbe118409f82a58a221a7a09fc5b50702156c22c851112b2163c146805d0066273c4b4871704be2f74317852701ae315454c85e1038a072c2cf865d0cd9009600b8025027d053600b88970b6a0e240f8404b819e012c4a8814d09b2013c11cc5150dfd0536025809b8a221592025c16b0916033c025809b08e6017c342409b82d6122c02f809b1656051628a8714813705ac0a2805f09160aac04d8149824e1a7a04dc48b0ab616d40b584590a22163c350805d02e205f42ec862f01f2026c0a4858512d209ec4e741498e2e0f342a181490b36165c35841498e2e0f340a6835101c20524552807d054a17fc22582c30d5a08e41c2821e829b1c5c1e6844f08920a9403e8aa5029a038432e82e906061aac1be8698855705ac38a8903060e05c448d4145802e225c03c8144809705ac2458471019e0dd401285b507120e740488a2500962e6c4af89570e2a0dcc06180bd08b2034401b826705560cba1cec16b004a16d41c4848b073a156c26583070b061c5c1d683a711fa1c440b88916875b0fdc489817112450e9e28a83a388b21bf4498805d051a273a1cec16b0916240c4ab871506e600cc0b8891b01f215a404b809b1902258427d86db136d0e26245847101e60744027811106ee090c4e180c701ba0c54481895f12ae158422c805d00660a340e58c8a804b005c44b8025070f013c26c43758916033c1ba85110ac60e041c1c5150d4100e601d803912250e06238809101e6011c01682c9162e07b21bac48b06de16d428889590d3e158c2c7828d08b201744e789690ab605ac183825f0bb205b4317437392ae0cec38a43718bc226621b7c017027f144435140cf828e033c09f848b0a1a09cc17282a885e709ec17942e588de12e2137c017113a0624363415d8562057209fc0cf0a1a25141398017113212244a1852908b211c40f780f3009a274c410894d06de024415881d1035e25fc4ee8ae10cca0b9409f85b704dd0dbe00b8899128614a422c890900ba09ec02f81a5033201ec48080c50e9e21b408b85e711ce06fc3e5435d860e2402137cbc90c721f2c368826e856f0adc37e80350d410c2618486fd02ea23aa184c17903122442183c47101f2025c1db430386a2075432e84490c32100c1fe82d085f70ba46b386ae85ef14945ec426f80d2179c13787f685cb0d7403f80e303a633dc1e189cd0b1a162c5b082e88547163c0bc85d884fb025c64f809e819f033c13e422b8cba2212101c28d010e28d417d40cf828e033c10182a30455) (ReplayFast.packedGroup 6 0x1d2202fc017004a22642dc809909121e0c304804b082e1bdc2fc86650a1e1c8469d8909040e0b6a012c0990096017c0128c3501a60532077c86f0eaa1ce2069c4890f0603bc30485b50de630d4079804d09ea1444069858f173226c40d88ae9197e038c2f7825d00e62f1c133829b017a218c2c280810fe5034e30485b50de60a3c3188855109e2c4c42f8bc701a5046615386a681a717bc069816b033606ba077cc3506dd009602f809909121e0c025802509ea144428a8119029a244c23780ef052d046628884f50b6a1bcc244878301e60e1c4ac8337051603bc2c78b99008e26c40d88adb0232002429e85ef0682038c2a080730afa02f42a6855d0102023c31f85850cc60fa40ef887b05c504661c3831b019a17bc3c9834110ca038c33b85410cc615f42ae863e81df0a2c19b86090b6a1bcc5c780330d3903360ff81fd03960784435866c804b009402fc09900be033410d814c819b0b942888242814f143c44e405f8132012c02f850d0289017e244878300be144428689031a76158a02fc05f0de616d41478533109e29e442f84f50a1a255c19b80331aba1fea04cc48b08e20264053894b019a03bc4848a25027d03be04c80cd0e42029c4a58943002e2264245847100960a3c02e81870062144c05586650ea21d5c16684d914f2215c468801b0b720cd440e8a0711a61b8c64388ae819b122c04c80a71296156c23880f30a1203340df8908819b005c04c8899014e252c1c386650b6e250c079848b0ab611c4025828f00ba00d406689d3129a182c07784b70e9a1fb43d386d10dc61bb445788e71a02234c4d08081010624040cd8da902ce2f742068543023903be026855b01e611c4284804b02d606040bb8cbf02121d244808673012e36a40b386c5026a2f72066c099014e252c1c38665006a250c02e8017113216dc22c804b11a208ac0c081770e92240406687910f161e4c3f7885708ea13c427b85a710da1cb450985e10bc6072c36888e713322212066c04b002e226414785b7059e221407783150682271c0f088d2814f026413980990916029c0668908814f005c04c88990916029c4e9894d0c16012c13c804d01e603fc4a184590dee14a46c887cb03a611c4256809d00ba063428586650bae2a0c5778df50b2a12fc330802d195e076c469867307c21acc61d8083120206442d1855909ee206440d876b0eba03a44ec8315062e043c442818f00f61d2408c87ad0e6e09242f182111ae6239a08cc7730f8630cc097830106d604620c8c82510561eb43ec82490852109c1088315071e08fc087818f00f5029e04c82730132029c484848b019b074415440a7802e026444c804b11a216e44a186f709160634189822b0ea21d5c2878a7910ae1c841cc89e701e6013c18f894d032207ac46940998132029c066848b08e20b342ad80170a22163c5cc80911cfe1a142ad847101e6274c4c88c070c49033605380990916012c02f8511053e03342888684819b090c025850d01990a7e1428279019e0a9428d890309f2258414f8562854b1bf4350873910de0a7e2eb8d34819f274c2c281d111e1029e04c848b08e2012c00b809d019e0b3414f802f000a00d415b86a313a61bcc2da828f0b0a182c3188855109e2c4c42f80a70bde13d45e340a7997e26240b58081014d0a7e04c848b08e2033c16682a500960a7c379828f0a221a142da805d08e20b342ad80f3009a274c28485850cc2182c3188855109e2c4c42f80ab02d6043c18a83570c6e19da14fc471059a0dba121c50d0ac5033e04c848b0096017c28880ce83e312fc5fa8baa819f0a3c2868563028a03362da86f308e203cc02689d315de258425d84bf0c16098c31884e7109e0c8c42f8a428133122c23880cd0132033c1fb8a250559033e04c848b019a156c23881f1005e00dc01d89c3052e163c0798b9901220b244c880cf0a1107c628a81f08127156c238858f0b0a18fc310809283e3012c19b809903e21bcc066848b08e2144414b89b704850a5e3508a250df9090e2ad847101e60e1c284858f0b0a0b244c8829f012508e614f85088133026411c8515122508e604c80cd070e0ab204cc51503e2122c06680990e220e1c15240998066012c19b828f0b6a1bcc02e89b70a22026450780aa813302742ad804b02d605dc04c82c30d4209642a184cb0af902662ad847101e60e1c28485850bb202644068c3f0ce507c606680258ade00920dfcb9901220b244c880cf853e39fa066c515091603342868715120607440f840cd8096017c379848b051e14344ab8715066e00cc0798511136e158c4b0804f032207ac27384f50635017e00b850d112d012e02583b30e56012c1d980cf127a0e1c066404b819e012c4a2894b00be06fc468894b186a199403c8610837f017c1218239002e22642dc805f09121e0c304809d00660a340df8721052e1994237845f09ae136417e8019003616342c58be71202021405487510eae29e442b89ad0c62234c3688c87174622bc36a88e70a7e37142554297865606fe02f81b3037d08e602f8239048724242728d9d027d08e60b5805f037e1c840b8817d12021d2463d8a3a837f005c44c828d006612243c185b90c12366c332845708ca14ec23a86d10fce209c2a6855f052e1fd202fc48b08e2017c03c82cd027d017e2458471037e017c00b889911a2)) (q (ReplayFast.packedGroup 6 0x826245806b051a02d40ca8471034a07f62878902837f11c40d2802502d606fc71785630b0a05d411d85d8837f240c05d88f0834b00943508e2f0df9065605a8786817705ac11d8308816b01ac146828b091611c401280b512a223e47178112814302ec03880a0816b0094079806b05020a34133848b1a320d8448188690a16163c027880906ee35e42ce8595034a0f0c03d824080d7122c2388017112201ac21c80b5037e22740ca83d9059a07f20cac017091622440358439016a06fc44e802508e208242458017112201ac21c80b5037e227410d8335006e03442ad802508b211c404e805d030e144c35185d309b2132c00d84790932340c284859d0b32165444d889f0cc207841f281af141621f40e487c50456090c08080e711ea065403d80df04de19f42bd854b07a21aa4268823e84df0bb41de82f08487005c44e87610eca1efc3e982ff05f2108407382c5071e23d4177819501bd08ae330857d0b061b44387867d0206152c16283cf05d1086e2388025002e0a2410441bf8ab60094238801701e6126468185091136227c1f282330d8e086c1ec804d13a606fc59386dd02d6066c0f1861519f223d210dc017004a11c42ad80f30a1208cc363849911360e1c351821b045508ce0798047132219f456d422b8b7e078418f8bc30f222c4c01d80f308b2009400b805d0ffe02ac3a2816b09ee37640d7887c8437005c133828904e21b1c36e8047162902d600b8897014e009400b848b112201ac21c8897016a0f642ea80f306c601344e9810f04361b1c051809100a602e455981b9013f13fc04f421b802e01ac21c848b1122225c05a83d9004a0b5c44d89d30dba0f840f180f3009a0d8c087816b16ae11c410d85d5013a142c35185dd00be16742cc85950cd63584346889f057e1c8c30a8c3b010623d4111c18f0a9201ec07183d105d208cc357421b804a11c400b81bf113a081c104c6c71c5e07f2103c267004a175400b827705061b743e281e703a6082402881fd8a261a8a0dfc267004a175400b80f313a6028c36e82770d8d02d600b80a708e2009400b80b5037e009400b818d0626142c54986a30faa017c337866b1136227c18f86e507ca10a20dfc471004a005c14480b58d8e38bc0a3406b802e122c23880b500d60f6416680790d460506289889c80d701ac00b88910916009405a84d30d8e01746e0889b0e3a116401981e1037e22740688325035e282c43e81c503920d5432d83b50c66367c3e280df05ce0b442c581ad08920dec0a08bdc837f005c01280b51b82226c0f0848b09a61b1c019806b1122017438e845908e203cc40983870366340c06386a317ba16fc0d7887d029a22943e241af83960c64505414d85ba0d840d9871d0cb637640eb8d9f0786152c2c584490af20ba41bf869880d7005c01280b50e3a099c07b806b07b103de2ea80f680d7099c00b88910916009405a84d30d8e01746e0889b0e3a1164019806b04fe0b643e288f5029a2274068832502e2039c08087670e6a144c0e586a30bf621f20a6c71d042e06cc1e583c90a962f7205ac017112211642458471004a225c29480b507b217541af81f30296237c3e280690bd21cf43ab814d1ac2099c15882990d8e1b7406288f50322227413780310155064607c81991589053601280170b3a214c0a3c50b0d4502d62458471002e224444b8025016a051c3638e2f1a321e1c3514147802e225c01980a700ba005c44b8529004a0d841dc889f028e142c05586a30eae174c1bb882b16a2066446f88f50aa61b5c2ba4147804a0d8404e8017112e05ac0bc837711ea051627580d38ad2129c13e40b5802e029c13380171122122c0128d1906c21b1c1dc806b04fe227c25387c511ea05e42a980b50da21b5c46f8b510bfe0f2c2c8844f0482069403d40b5802e009468c86c700ba0d84079852908b211c42ba850b104a1a8c39b85d3009e0ddc2f08b0d090235e40d2859d016a33b2012c02511c2009428885870a1a236c1c3838c8133078419389c680ef005c44a405f88e2013c62e84bb15dd009601283b300be24f403b8935070e1caa03bc0250445017e01281468097005c1cd40258096005c04c80251132034c4a5807712122e6402f86d10dc6051202fc14d004a017c46880771212012404c84890f06005c44c80d3129630d433285b70c12012c31886111096331c07989b115d22b6c1a587a71202038c469825d04a20a6c4a6414d804a017c468807712120124069894b1732005c44c809900960a1413c87cb0eaa253203bc09909121e0c00b80251132017c46880d3129630d433284650b6e115c304804b051e00d41fa87eb08ea22bc36886ed0fd229bc47387510bfa14fc2b387491582221406d864d0f96074c03b83d50d5a090411f86950522087a069c02500be234404c80d31212359415440d3813212243c18017004a226402586f700be23440c685f10436199202fc09909121e0c00b80251132182402585b90516017c4a580d30cca366c26b84d909ca1c840178909066a061c399863117b61b440a2c6ed115e2c8c47340d389e6009402f894b002e2264025828b0b72026424487830c2214ec232803b0da21b8c3768475115e239c53787ef0aba14fc3a887910afe034c0d88908827f0cd43bd40d3813217f4012805f1296005c44c804b05160b3c2b388851332) (q (ReplayFast.packedGroup 6 0x35e46cf8443007e0fdc4ad805d0bc6045c42686d11b1902c601280f3002e11844ac81f30296013430182271af10286012848b08e203cc4c7806b0a521164031816b017e10d437080b508ba36440c6817b10e20fdc4918091008e02c40508bc1052a07b205ac16b004a19d405a40d3804a122c23880f3131e018c035826701a6069428581f1045e38bc0f28958845f14a422c88f91b2204420f8c28f04f611744e986cc83cb17540514111804a0fdc43485d51c79034e1338025091603cc03586751042346428580d30ba6013c1bb8d79029e202401f8d9f00f616742ca83f708760a1c15740d3804a25642c7814b050e1a9a05ac82106ee02d205fc04d164d02d60b5802501e6005c5628d1907ee13ac0bc80d31245018e03580b500c602fc249895f0dee17cc24584ad090e1f7c03585b908e20094079898f114e181c285869f08ce013c02f8aef0cc207c205fc063016a01ac2dc848b08e2009422c80bf12a204440f2871501a200dc19a85130ac638bc481805d01560db43a887570ac229e442b881d0732139c368866f068619120f2c11100c602fc4a880b500d616e42458471004a03cc4c784fb0c0e1b8c3188855162608bc2b18e2f120601740f2422f80d602fc012848b08e203cc4c784fb0c0e16e405a806312a21b8c318884b14e6213c53c88551626044422c803b07ea16bc2d584f1130a07e46c8831506520c7c1c981c5001a13e42b084e70b1a02ac57e866f1206249c2848ce707be153460789608223018c05f8951091611c401281110e2a26047178802822305ac03180bf12a202d403585b9091611c401280f3131e13ec30386e30c62213c53c81110ac638bc1bb890306b60b3c2b0411180d6018c05f8951004a122c23880f3131e13ec37185b9016a181c318884b14e6116401d83f50b5e16ac4c2831f0836139c35f866f045d02fe03180b5091611c4121826b017e027413b40bf8486044412580bf048e1e44589850f06261bf2123c48b08e209dc03586f70b720c4c3ab850f10ae091c1cc80fd063e1cea139c6d104db19ac6df426b816a018c3c3824380d616e42458471004a03cc4c781a50a16090c7178091008e159431f802d0c0e076c3188855109e2b8c53c82eb1786176418a8197021d090e0358111004a122c23880f3131e069428585b904d600bc004803311f2228c121858f0c0e02c402f863103b619bc42786c114f20c7c0fb426b80d60444012848b08e203cc4c781a50a1616e411582471146090c2c78607012e013c02f8631005a19bc42781db0d8229e418f8bc2848f00942458471131e01ac29485b9062620bc3a88757104a29e442b8575140e18c42a6831f0c0e142433788be845723e4455805d0c0e26bc05541a58dc21bdc4554111891611c401281110f6600a42858e2f034a06560c58564805300a4123411182d601ac2dc848b08e20094079898f022238bc0488047005a043c0ed831517861e4c42b850b0aca18fc37b8ad682230094079816b00d616e424584710a1605d4027837702222bbc18a835b018e12fc01681db17861e2c3c487bf045600cc0ca422b804a23dc47c419588b201740c6872d039611f20bac565031a163a031c0b500c6257c0ba85f300d616e401280f31a320d841dc88fd114e00cc37086070c6221544278b1314f202ac006805903f21dc40ed81e1190609b4449417580c6257c20b81ef091605d4388851304d505d60b5895f0916009400b8d1906c223f41bb817909d6034c48b4063891611c401281751c5e3464202802502ea346424584711c5e187c012806302eb05d422c80b500d616e401281951206017401980ab0ea229e4115871501a2144c4d68a990ac6139c0e585d3069219bc5588560845701ac0ca890302ea02d4019805d01561d5c42b875114f216e401280f306c20ee427d86070c6218b436886d50bc2179c6df88ed09f219bc32b83cb09ce1ac40f085491786320c247419582ea02d42458471032a092c139822b04ef143c0d2422b80d616e402e80ab0ea229e4115850f043509ce3c3819582ea02d403585b9091600941b083b90a1606540cc8243006608aa121c529114623ac370823b8c0e2c1a115c52908b2017462a80ab0bc61d5c42b882d037f00941dc863f1b02233a0cac02506c20ee40798529002e2afc1bb802f09d6034c2c7863f0bb21b842a9899719b105d62458471004a06547178d19080a122c0ca8091004a34642388e2f013a05ac035822b034a06fc01b81750bb203e44bd8c810bde18fc19286e1136d08ae0ca80630049086e012831506922f0c104c1e10e7506560b58459016a01ac2dc81ef09160094104824b04360344115890300ba05c448d80f90ad2025c4d5897b13d20b4427381ed064a0654645865b038a010a115c24b02d601ac2dc848b061202ec0c480f9012e25ec64088f111461b040ef860b0dc2190a10dc209049605ac22c80b500d616e40f7848b08e2009400b86fd0e2a01742948309017603e42b4809712f6320439c81ed0c4a24cc0ef860b005a39fc370898500aa11dc3fb831516a21e72104c16b016a01ac2dc848b004a005c1b0837709d6034c104850b05450826079816b004a26340638abf003a00bc22c8903123601740b681951bb21e820cac0250ac209b40e5849109cd02d605a806b051a122c2388025032a06941048e2f1171) (ReplayFast.packedGroup 6 0x11c40798d03093211642ad806b102606cc16e806d06c21c740178bdd0a4e01f410b844904ce034c2a58dd90142027c08d805d18aa02c43de409f8142009407980630366122c38e8bdd0ab611c424c881305ba0d8403e844901a6152c6ec821704ce149c036802f00d60e1c08c8d03013e0fdc4ac805d0fda12da04fc06b013e017436088a311e60784303860e813f116403587f70bc6027a050c02500c6122c2ad847101e6126440982dd06c206cc38e8bdd00fa1124069806b070e046468180a30236028421a86d512b5046e45186d5121504662db85b912b1034e32b825f02be038c2c8858b13261862050c05d00c60094409848b03661c745ee807d042e099c293806d005e031c079845900d602c46c480a08163031c0128063091611c4681849908b201ac04f85e30daa20cc0e588c88147018c0128813091606cc38e8bdd00fa085c133806d005e031c23880f31a06126422c806b01460fdc36088a303c2181c4c28631063221344798867029a21a2051c063004a204c24581b30e3a2f7403e821704ce149c036802f08e203cc24c84590ab601ac02e87f70bc6179c05080e3013e097c4ad40a1804a204c24581b30e3a2f7403e821708e203cc6818017029a320c15e893905b205b448c409f818e122c031855b01c6097c474888d03c206ba03ec143134e038a031c48b08e2009403e895f00c638bc285869e80a701240488471004a005c07989d300a62c9c0f2898f156602e404f406380fa257c2f9807d091601ac47e802500c610642ea8471002e03cc1b1804d13a60b5c5ab80bf131e2594449816b114e189430581e304f60fc461d80810106245c2b48191016101f62458471004a01f405080d300fa028c4a880a10e2a0344031895700d6122c23880251206260402e828f0062144c05585630ea22a4c0288aef0eca1f5425d84bf04c6139c190877b0cd613ec1f286e30851028e03e80a1091611c401280a31206034e7178404814701f4012806312ae052c27c806903e623b429a806b0f9a028438a80d10baa11640188287093620cc42a81cd1b1a15843688d9e81430094031807d12ae1754035848b08e2005c07989d305ae02fc4c7896109ce189430581e30142024402980a3156602e427f8e7e8143122c4e98961004a0b5c273847101e6263c27d83f10142254413c80170c4a02fc0b5804d16ae0d8c2ea890318760204041891b0ad202c60c784c901c613ac32d803f03aa214c34682bf0b2a090c39140a1804a03cc05f816b1a320644481891b04f633e203ec025014201f42458471016101f6050806300d6009406984230baa01f436886eb0dee0694648849e80fb009403580630142034c21185d500fa122c238850b0c3e214c028859d0b32165457784bb097e098c09181190bc6179c28786ff0dfa1cec498886f025a004c49987390c0e0f9433481e31876020c48880f9023600b428481bb07aa054410081610f9e04e418b888b0cb20ba409b813105a208fc1bd816882c30f543d38a7304921ae4108868f047e04f4357415187aa3584120867d027a1ac209cc6ff0e7230e439d41238a1e047637f828f0df9034e03e80a100d614a4031848b08e2009421185d506be07cc0a580d3022e214c028859d0b322c2c34682670f9a1b4408cc52908b2363442a849b00ba143c37e411788b2163c15b82aa81a702843c3407d8142122c238802500fa00a471787870169033e01285e10bc6179c4b840b5832a1a8203ec0a100c6122c238802500fa02c671787870c3d01f60b5848b004a0c2405880b501f215a404b89ab02c2059c2ea81f302960474219842d0a8e01f40a88d9f01c102ee3358705038502d60b58471004a005c18480bb01f215a404b8c810c4a132427585d301620d7c429859d1ac102c61fb818912250286035852908b2018c2458471004a03cc4c780d30162069428580a11c5e25642b281e51b220462050c06b01a60284012848b08e203cc4c78063016206942858017016a163c47c83f7114608bc2e9804f00be0d8c4e982d716ae033c05f85dd057e198436083e10b3a16642ca868d0e46090c06e818f027204ec47988eb0d5e0c5c2a9868f0d7502d603580d301420094245847101e6263c03180b1034a142c00b80b50ba6013c02f880915de1984337859d0b32165425f802d03b605ec08b836313a62d5c05f87630d1a0afc3918243026e03740c7813902761abc11f868f0422094c303812305d6154c35b4123921a248448a831707ca048a129c8bf1152247c305883e84871524071824707a20bea08bc52908b201ac012848b08e203cc4c7806301a6028405881a50a1602d42e9804f00be19bc404859d0b32165457784bf005a076c0bd8d9100ba005c21a81ed10e2181c08b810f021a1a34391824304a6091c09b8139047d091e03d8d7301c5090e111813702720902111c07b14da038a08bc0250cde10241f2866108b20c541ad867d0852040c4ae87d10f9e0b1c08b8a731252256c35c83bf149105ee012848b08e203cc4c7806300d6005c22e88ab08820d8c4e98b57017e1d8c303868d0d9a0afc39183f11876020c1118906816b0094245847101e6263c031806b002e25642b2863f09d6274c16b86070b0a18942f781e307c230ec04080831cfe15a42ec40b1804a03cc03584590cea208468c850b0162174c027837716a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b540a185b70c7d01ee589849b0156149c0b58bdc80d31164031806b004a027c05086fd07ee034401b85b9021623e41458335022e242c32b807b191601a4033886914061d6203dc0250e1e195c0e281c9039621a447985ff13320f4403d80df0d6208fc17882ef147a08641a182d0822f027c05086fd07ee042c47c833500d60a2c2dc803708b214d42f186ed0fee36340068c00821701ac05083f70b72027c37e803701a2116424580630ab600946e0871d0d82042c12f80df0eb2046c03388f303962a5c329410b813e028437e8063004a1c74245855b02ca132c289858e8143027c22c802500c601ac02e80a1122600c4085845d030e0a3c2898151015625644ad8a930ba6195c38787d502be1a0c09683150cde10d450d842907ca1022085c09f0142244c01880d100d6017422c848b00c6156c012871d0216195c12f807b126e14dc0be832d10e217fc1e586a9022e144c54c8959038a174c2658bf716a210f42c14117804a099c13d8241047a25542c8821904c21a62085c063004a1c74245855b02ca132c2898958814301ac02e809f0916018c2ad85b904960a3405086d1024604e434d813701561d443ab8a7910ae04fc0ad810b0a4e12542bd862d099616a42b286a1066a2f0a085c48b0d3604dc368805d08b200942388017065a31542f0811700f606dc07c84991a06035c08585d309962fbc0af84790c4a0d942ce83d10482095411f4117804a195c2ad85430af61ac426583d5022d056e035828d00ba122c03181390d3604dc055875114f21b4422c85130dfe13c41678c5502b60dc4445413f80d60a3402e848b00c604e434d813701561d443b286d10ab60094238858317ba132c293854302b6035c2b286a10cd6034409f415b851a0174055875114f229bc3a78a770b72116428984750f3e1bfc27b85af025e107c5e1413980d60a342dc805d08b2122c031855b08e2009405180ab0ea21d940a880db126204e433580d10ef5054629a85e318a9028e368806b00ba116424580630ab605ac05185830a6a178c37684cb01621592091c09f01421b44035828d049616e402e84590916018c2ad80251b82056c055875114f2048c12f80df0236083c54c81cb11162074444412380c600946e086d100d60a342dc805d08b2122c2ad816502a2132c25e81ad0176037c08d81230a6a050a0adc063004a370404f80a10da201ac146824b0b72017422c848b0ab611c40b58583099612fc02a815104be037c08d820f02b6322c0e587b502fa222a0adc025062a36fc283802d03b6056c0be83250f35056e39d81af1115054624586d1004a018c5ee85270ab6160c25e84cb00d60a342dc80bb02860536498851312d1050e02e84590bc61b54058863e814301ac146824b0b72017422c802500c6122c09880a1026e02ac3a887570fda29e442b86310b52181c5e183150272195c387815f0d0e174c335863e827324c419a849e826f00940b580a30e1e2f742a18259128205f437f40a39262061c24f40a180d611642dc828d00ba04c412580a101561d443ab87ed14f2215c31885a90c0e2f0c18a81be8143018c012871d00d611642dc828d00ba04c4125848b0ab605ac2c18bdd099612f429387f70bc2179c05080a30d4225a40be825f0c5d028e03180250e3a3704035828d0b72122c2ad80a304be037c08d820f026e181c31888550e62144c0e5888a826f24cc0be87a482370d546cf85910769028e28989308143018c012871d0916156c035866b01760ee467589bf0576097c18a842f0d2a1a9403d89b7043e08f4421409f80c601ac2458471004a03cc681809f0146286c05088f90dc6228a050c06b00c60e1c012848b08e203cc681809f0146035c01a805d0da2046424c8459051a028425b84f109ee1d3c3a8832d18aa1cb45378a790bc2178c0e281cb08ea16bc4e3831501b6042c08d847d0dc6232208dc0170cb6266408d826e8217253c371897281b7127c37188ce814301ac1468063070e0094245847101e6340c04f80a301ae00d402e86d1023211640b580a117ba149c05840d78aca1b8c31f40a18916028c368802500c605ac5ee803300d60a3402e809f070e0464230855b08e203cc284849908b217842f180a10246195c2a180e301ad02c643687e9109a368423a40a380d6018c1c3809f02320094245847101e6340c24c80a311f2036c1fb40a380d6018c1c3809f02321164245802500ba02c44ac81f108ba00d43f680a302621ffc2f3895b126e281443840b180ba01ac0318387013e0464012848b08e203cc681849901620a3401980ab04561d443ab87ed14f2215c2f7831f073102c604f806b00c60e1c08c8025091611c40798d03093202c447c80db8b1e1b04451828b00760c7c0f087fc816305ac0358063070e0464230848b0ab611c401280f30a12126422c805d051a00cc05881310246195c3878bdd0a4e150c3fb80e30bc2035e08583150cfe167c0e28c8b01ae036c3da41318a6a178c3fb412391d222340f080db035d02c602e809f00d6018c1c3811908b2028c050c0f302d600946848dd906b6196c24584711a06005c2f085e701421c3c0af85910162046e111824707a2107416040b1929e060449c40a1804a03cc6ec838708c2122c2ad84710a12152c050867b0afd028e27887f6814300942f0815b0f99027e01280630916) (ReplayFast.packedGroup 6 0x16e402b84890f06182438a86ff013a063416d40a3803a0a342dc805709121e0c29d8513013b1c5437b86fe803b0a342dc805709121e0c3048025013a028c068850f0ac6174c237845f08fe11e400d801d09462c0c27381e1064a26b44c287910da21da45898d9f01c215840e580a7067e2edc27a84b105c20bd45d340a780ae00940b5817102fa246c3d08095195213ec36a88ec814716e424487830c12009438a86a10ba611bc22f847f08f2006c00e84a116061cec0f089bd004a18c44c2884f063229e444583af03f1027614685b900ae12243c1845708ca14ec23a8a390a261b4423280250e2a1ce42b886e10dd6020404289331262244433584110ad61b2c07c8c130d2a064a034c067002e029c44b406780d2019c051802500ae332c24487831206163c1fb88f90dee17e2034c02500ae332c033811909121e0c30480a3013601a42b1817512b2159437b82da80d3009402b8ccb023212243c1845708ca11d43f387ef0f220274012805709121e0c146853b0da202941368068814b009418a834f06b607fc4e381cb03c22222051c02500ae332c051812b1205028e01280571996019c08c84890f0618241b083b9013603cc051856312b218fc14686e105b618c40b581790306213c4c685d90c5e29e406e80ed0cda072c0fc40a3804a015c6658067023212243c183610772026c22b846508ea1f9c034809d8a16255a034c05709121e0c2328609004a0a3429d86d11b7e1984337874103c2139c37088be80cf009402b8ccb00c7005c0a3889680af0094245847100c6015c03382cd0d3e01a447e807b024d024e68189c10c4901a602b848b00c611c403382cd0d3e01a4093406b88e203f424c406980d6015c0348493051e122c238806300ce0b3434f803508ae009407989d31a0602fc4b288a702d6066c37182f7122d01a602b848b08e2018c03382cd0d3e01e4093406780ae10640128063091611c4034849300ce23f4717807b0291019e03180570066019c00d80f309b20522033c06b00c6015c03385b9091611c401284991a06224c45381e1063e181c371898480d301ac03180570832019c2dc848b0ab600942698dc10e3a23f4449803303c201a4007800d00b207e43b887910f2606b412f87ef10ae160c47784cb097a1a7c05d8475114e169c3fc406980ae106403180251b82224c0f0848b09a623f4019871d00d6019c2dc855b08e201a438889ad0f222c4c05580a502d605c40408583122e132c07c82d900aa276a034c48b004a134c47e80331b82224c38e855b01e60e1c40981b305ba0d8434f80c717ba115c0d7807d10fe112464180d30a95019e2458025051a0a2c47e84d30925015e24580630ab60094238801700d202445cc84c900ae195c387897500ce175450486830c4a141c4e0406780c601a4012848b00ae1c3c4ba807b08e238bc0498067080e18ba049c0a3091611c40318069013a0094717807b01ca01ac08c8b990ab6015c387858302d6134c06780b1052e25642b280d701a20cd4371866b01261dec0ef83910ecd02c6245847100c601a404e80251c5e01ec07280cf014601ac08c855b1732015c387857b0a4e25d406f84d308b202c42f085e70a26009438786570dfe21bc37189330cd6340c0968dbf01fa16441b283d105de1aa434a82d081cb00e41798296819f01ac24580630ab611c403480911732132430280251c5e0464051863110a21f544278a7910aa1dd43f7876900ae1c3c2bd85270b06067c0b5897500f6134c04e8459019e0a5c4ac85650bb218bc0688335085203940ab8128819f037c012875f0a26033c2d789130f3e13dc0e281cb178604bc4458315071e1962051c02500c6122c034807b09a611c4717806b0146036e3d18958814708a403fc28b0bed015e24580630ab611c4034809117321324012801701b61c0c31280570536270470885d517d22cc40d581d300fd015e0358025091611c40348e2f0232018c5cc80db0da201ec2ad809109921814269809d08b2015c3188855109e1fbc53c814d0146003400280cf052e25644148564819f144c23a89fd1225015e22c80cf00ae028a06dc55b13e5015e1338b9900ae019c55081ab126e0a2c4a040cf92b60a2c24f40a38a6a0f6a03dc55b08e203cc119850880d30094031848b08e201a42ea82cd00f6163c051815f06c60412051c06b091611c40318069059a01ec2c78459004a242c05180cf11f21bb406d80670a261d6437e81a7021703cc05f40cf80f6122c238806300d20b342c780790209028e035848b08e2018c166858f004a099c04f87dd13a6041204fc71d01ed01ee035848b08e2018c03482cd08c200942ea845900ba01ec34d865703e6057c1ac8363041e0adc09b809f01422a640e280cf09e23152050c28f050e253a04fc1d3043901ee02e806b091611c40318069059a07bc22c807b006a0adc4b4807903e2036c376856480f70174035848b08e2018c03482cd08b201ec04f80a1029a054406d80a30dda16dc2b240db8a6a178c6c740a1813e01ec02e806b091611c40318069059a116401280f31a0602fc0b581510156036c2928968813f01ec035848b08e2018c03482cd03de0a3c0f881dc80f70174035848b08e2018c03482cd08b2009403c814b0e3a28843e680f704ce01ec42a8d8d013e149c29a853717ba06b44a9409f829a)) (q (ReplayFast.packedGroup 6 0x1a841928039002e1a8c08c809b103a1e443b4806502d6068419f80e70bb101960128057000a00a400380170d46046401c8dc10bde256424487830136018c350881d0f222c4c2c7871d0c120a4c413863f0abe1db42ec84b11861018e38e83610366373a01cc007004a015c002802912b2005c35180db051a0a042c78d990d4d00a62e982fc800f0094002805709121e0c23280071732018c30485b700ca019c01c802904520c5402b84890f06115c2db846508ea1fbc3c88609004a00145cc8067178607fc0f081cb0a261cec1a1888a8053015c244878300c6115c2db8465004a00140038b990c120194033803908ea1f9c3af86d100520272033c4890f06011c68281b10a822b44039857d0da202f42a68631010213b2032c05700c60014012800704ce097468280290452015c002802504ce0974682807e80c700a4003801707b210e40318141000a2e640128057002e03cc0238d0503622b6c4d88cc717822b4403380dd176a0c5447a889b0da21e3c43e88df07c61f5456e4063800a2e6402b856f002e071c0a04029800a001c5cc805709121e0c2328457004a1c740da8d191a42373c01c84a91542099c01485b708ea1fbc3c8808c8053001c0128d19003b005c0a0400780ae12243c1846508ae11cc04d80070c1216dc23a87e714de1fbc3a88791003a018c3f586d100520154052831500ca0414368800500ae12243c180ab0152003402c808503fe24dc491846d14350296014805709121e0c00386090b6e11cc04d846508ae007403187eb0da211d43f38025013b36fc330866f0cd61d0450d8513041100a602b84890f06001c30485b708e6026c2328457003a018c3f586d108ea1fbc3c88a6f0ea21f9c002809d00520fdc22e8a1b0ace15741098936805300941a7831517860294014409d8da2018c02b84890f06182401280051b7e373c330866f0cd6069c3a08a1b03c21b0422085670f35018e03183f7051623e2031c28d0d2d007602b84890f0611cc04d8457000e11942db84750fde1e4401280050e3a018c6df801d011b144c01283610436244a032c00500ae12243c1816b104e15342af84fd0a021fd41d6808117ea2f0a00ec025000a1c740318dbf06c200740034063800a009438e8dc100ae12243c184730136115c00384650b6e11d43f386090cc213fc28185070e82209c0ed816b036601540168081003a29fc1fb802983c21b0200ec51312260a3437e400780ae12243c184730136119422b8025000a005c1ec86c70b7e11d43f38a6f0fde28e43c886dd000e10e414482cf016621f444d834301fa19bc0f58dbf06221c0c207889f11ea184c2aa85da800f001401280171b82226c0f08007062a0d540fd81cb10f9001e00280250e3a015c2448783002e36fc1dc8661113e184c3a0400580ae009400e81150052158c0328903000a1b4404685c8800b00a4032890300ae12243c18063004a007408a856308ca16dc22b86090baa02744a880b10fd6144c3188005000e1c5442a84f106c6042c3ba808902d6068c27c8c2b0f4102c601285d504f20a144b08d3509f1027600e802900ca240c024802500ae04542b1898b0b91019602b84890f06018c012801d022a00a42b184650b6e115c30485d5006a11d4537884f00ca1fac31686d1013a25441fa84fb0cd60d142e4409d804a07cc0a588ed0bca13e2032c025050e0a3c27c814b12a100a6031802500ae007408a80290a16019436886f7013a1592032c01d0052142c02b8025022a019430f40a3804a175413c82850b0a34d4353408983a60a9c6b0406580ca01240128057022a1754244878301e60d8c68c810b063a07942b28197016207540dc826705361764412820b0c7e161404487ad03b60b8a032c049004a015c08a816b0216019405a409d804a0ac407b408d8baa0d8c5ba831c8053015c012801d022a142c30f802500ae007408a850b0b1e018c0468565051e1bdc01484890f0618242ea8363009a0b5c2f784f109ea02743d780d90b0a079c5be820b0d4e07140ea866d062e0e840b1409d95c62c4c25985a2811b015c012801d022a08c4034c35f0baa03cc026810b1af200fc2218d9e80530074012816b00d2042c014406982d6009402b801d022a01a4285820c80d303cc0268abe80c7009402b801d022a018a032c35f02b90076012801d1c6201a4032895680d301a4012801d1c62015c2448783013a028c2b1895108ae11942fc84150da21bb427388ed0cae10143378c4f0119028e2878069013a009400e8e31014602ec37b81128177015c2448783004a38c408c850b0d42159406d80f3008e20ec42a884f15c629e40588bc1021e17bc18a81e1178502c60128e3100ae12243c181a3032e18bc2ec852d0aa215d2053c3150199028e04e8069004a007471881190ae605ac0128e3100ae12243c180a3051620ec2fc8185109e1a843178a7901e6011c6ec8bc1021e19b42f78315039607840fb40a3804a38c402b84890f061bfc02382a0813b009400e8e311a32101428780251a3238c428586a080d3009400e8e3100c5019e023802501e6005c71886a3007616fc0d18dd9178221f4338889a803b019c00e81fd0df900760348067003a108c4ab401d80ae12243c18609004a16e4146824b003a028c04e850f0ac625442e98335030e1ccc3188bdb0dda13ec0ec88ec813b) (q (ReplayFast.packedGroup 6 0x1fbc42b848708ea2f6c2318d0311590076002804b000e0f4c285893d051600ec2e28457004a0c5418f839f0cde01ac6df87830da21c0c4568bdb0c1a21543f58b1308c612c44ca8bb702ee2492003c005004a001c68c8132800f0014012800707ba01a40994007800a241402585c5000e04cc012871d1b8200d4002804b101e1f8c22b836105ba204c0d9806309762f7424484ad0a4e01f41d884690892017423a80d30fd2372c49740098a9601f40698448800f0304002c025002e015c2448783000a00a400385d5003a1a8c30480390aca023403288610092028c3508cc705aa01d42ec85ef02e6039c1f184290faa1f5c3e987ad0ed21ee4128833f0b0a13d4004829b1892097433689eb0c5d0196046802500ae0014014801d0072159400b86a3000e175424487830b1e0a3c03282b70d4203440c38075011e17bc34985d900e625a42fe86570a7e1c3c0af86b1191a0d641c7862f0cda0b7c549856680e7001400e802500ae00a424487830b1e00e42b280170d460a3c04680650d42061c03a808f0bde1a4c2ec855f01a20adc00380730c5e325424e84a1044e19b44ef8651074a058c3ea800d10b5023e00e802500ae001401480650d4201d401c8565030e034400b86a3051e023400385d503d203f41a6866f155a0c3c0af8ab30d120f5c16289690cda192421483a5137502360128057000a00a400e80390aca005c35180070baa1b4406b86ed0cd6323c4b44075804a015c0028029003a00e42b289e1000d01960128057000a00a400e80390aca005c351828f09121e0c00385d501e60d8c0268b570216057c063816b034e066c4b4862f0bb2016451b808501d61dca01cc02500ae0014014801d000e1754244807906be052c38e809f1b3e01d415b86a11b9e1a9c133866d0b1e03440b5805b039a131200ec007000a015c244878308ca00e40328049198e00742db809b0a261824012804905aa21845cc85d50e76244404e808f0dda1b8c046408f87c618240248631109621443d387d504a210a439c816b011e0a6c061409d804a012416a88610e76175418a831702be0224445893110de075455986ed0bca082c330855681370094002800700ca01d443085f6803b00940028007003a019203ac2b1013d019601c805709121e0c2328457004a001c2ea80050052019430485b700ea01fc15b8a1107ea1bb4289808d9372009203fc5d501e60d8c0268b570216069c071865b03aa2acc346820b0cc21b440ed8baa80eb015c244878300ca16dc01c8465000e0094002802900ea0adc5088513004a1bfc0f98a2112621b54499407580ae12243c180650b6e00e42328457000e00140128079021623e40b5819b006a29fc042890680cb00e400b86c7006a019421c8141004a001c2ea8005002e03cc1b1804d16ae042c0af80c702d6069c46f874500e7159c02c875280cb001c002801700f2050201cc025000e001402b803917322184024806500e609e4142851301dd01ce012800704ce00e40028861013e17da032c025000e00e4002801d90c2007201cc039000e099c0f78065051e0a14088810480cb00e40128005000e099c04f85d511f202840e98d6106c6144c08e4039804a00140038267013e175400b84390d8e0a0c3e2820703a638ec44e4007804a015c0028029002e001c3518959023200e4032856500e601fc35080d1006e0cd404686d10e1e1c0c4b4863f00ea05ac0d5819f0c5e1764441853907560fac3ea8bd70edd01d604d800500e62e64003802500ae00a403a857d0a8218ba04dc02500ae00140148007011a1c0c31f86d100ca15944ac807f0d420cd401c80170d46046424487830c1215342af85d902e60fac3c684290b5a2f12046c00500e62e6401280570052001c0328565002e1a8c04680d70dda157459d8968811b001c0128057000a00a40398ad10c5e01d40cf85d900ca159403f86a102fe256419a80370072005c3518119011a36fc04d866d068617bc1f18a0c8137072c5cb872e811b001c0128057000a00a40398075033e1764032856500fe1a840bf803912b2198433785ef01ce2eea03ac05700e600940028029000e01942b2895900fe1a8419a80170d46046422d86a700ea2e6401c8e1d154225a414a88830b0a1f540ef839080ff00140398b99004a015c014800700ca159401c80170d4604644ac80f3008e34140d88109198e2f0456d8ad101ba2ed42ec85ef062a1b44336896903c20f8c1d28da7178501ce0128057000a00a400380650aca00e400b86a3023212243c1860912b2026c2c780730d42061c19a84ef0e661a9c31886010da21bb44b486570a7e280c358862f07a201642d9866c80e7001c00b802500ae001401486a309121e0c2c7809b00ca159401c81190c12256403981a70c5e159c3a8875714f2215c0538bdb0c6209cc31f407381e6001c00b802500ae001401486a309121e0c2c7809b00ca159401c81190c12256403986d10c620ccc42a866d162637642b3862e80e7001c00b802500ae001401486a309121e0c03285650c1225646e7882706b6157433680d70665019601c802500ae00140148007002e1a8c08c84890f0618244ac8dc10e3a17bc03186a100ca00dc40e8b99044a06d43c48c9b12d20a4c4138a730bb218fc2a683f30cd21de2032c02500ae001401480071b8217bc4ac848900c6) (ReplayFast.packedGroup 6 0x146c2674045800625ba020c0030cf100f600180f5136500be001800103aa0c5419c8323099e013410581e90035005e00183c10006136c2188017005e1294718803d098219e41f780031c6219e42df84650002196c2e680f306b6104c023810f0d1a1a2425781970da21c0433088fb1162154430980ae807b000c218802f094a38c46218205133900be001802f099e00f453384c10116067201ec003005e133c00086c91886001c008818b05120cd428c86791882300c01c83130b26006c549838b116100e600180010cb619bc1a1862a805f00cc00180010d92196c2e680f506b61a24330866f0cd600bc33c8483095e22c412d84650512078418f8613174d00be00180070022006c0f0831f0cf20a242df8bc30f222c4c012c3131881006e00184ae802f000c26d8269002e2522009c0030025005e00180f500271df433c40118006120a003c00309810016304862d109e212c40887a70962093a001c00511ba001c0128003000a004446a811500710046002800700060044238801311b60b3401c40138a1e001e001800500ee00944608729000e23542438ccb0c12161c2db84650026142c03f88da80270014012806908d603cc03b8267051e079435a4007800a009400188c100d211ac085836301e6175403b801108e2014c4c786b511660a3c3718007059a057c0d3858711c6230c22985b700c204c2003c0050006009446082d7072e004423880f3131e22cc334806908d601dc37189d311960f840f1860b00a61ad4147848d0e4a1d0c085816b009a2d5c1b185d503de005c46d85290a16161c022885308a216742cc8595065a1a343f887230486063c0b088c5103e0baa001c01b000a009402088db000600f446a40038036144c0098005004a010446d801100d60e5c0f0855b08e2121400187e5000e006c19a8077051616e42c3846709b2132c01780190b9d0106287801b8036001403b800700260a2c2dc80251182235446b8ccb0c12161c232850b11b6012c50880410d6a2e64033404b800a235c0128ccb0b0e142c46d8077000e004c14586d10dda1b8c47188b30cae14fc335855d0d0e15fc1a781b1072e02cc35a401b800a01dc0038013051616e401284850f0623040798471131e22cc30386e30c6221544278ae314f2006c17588db00d60e1c03d83970b0e28fc35a401b800a01dc2428783004a11c446080f3131e22cc303800700260a2c2dc86e30c62213c58c87270eb6231407485690a121984337839703c20c7c5f140078026001c00d8005004a235428788db007b00a401c401b800a01dc2dc8025090a1e0c235847100061f9428788db1b82156c26983970d6a0a3401e85130b0e119c26c84cb0032006c2648d030c0a1db445940398a26161a00ec3550771004e00288c6800f001c009801d000a009446088d50912018a009c025000a01dc2dc848d090a1e0c2ad846b118203cc68c847100d61c7416e8813036601b41b08d030d6a0e5c2bf802f11660a340f0807d0c0e112406988e30a961b54641898506322332003c005000e004c460401d800a11aa009c025000a236c46a8ccb06f1001e00280770b720094242878308d6230446d847101e634641b08529131e1ad4459828d0c0e1b84318885515c6001c2ba850b0aa6161c462819906ed001e00280251a321ad41b088db002e05ac0bc8377028a2312002c007000a012c01286750fb624d442085d308de38c4482801d07a60a3c01c83dd0b960b3408a885300a20b5449e83b108a216742cc8595073e1bdc0c6805d0a5204c43fb892f0bce04b43e388ad00260f9449f8c5910aa214457187d505d610a42878925062a24ac07c8e67021a063c1214039800a009400389351c622414025801d07a60a3c23785d3006600e44958187066a143c49e84d905fa006c1d8848b0932340c02e839f115a02ac37183e5169900e60028025000e24d47188905009600741e9828f08de174c07983871996013c49e83b1091637d437b818d0626263c3378a93115a0e7c3ea83e5188d00760028025000e24d4718890508de1f6c420804b0cea00741ee85cb059a04540f9814b10a624f41d8848b125e289c3e387cd08a2017437582870fed00760028025000e24d471889050ba6012c1468033003a24ac06880390e3a0bf46cf83b10916220422c805d0996156c0e5858302d62a6201cc005003a08b4495401d800a009400389351c622414019804b051a174c0798ccb06c2013c1d88b51021e116402e892f02d60542003c0050266001c002801d07ba009443080c0800f00140998005000e241401a801d07ba115c01280f3009a2d5c085803905a6038c0d380c08073009400283dd021605ac079804d16ae031c1b183d30096241414785d50b121e1400b888103aa00fc06e820b0efe079c02c82bf153208840e7401d800a04cc002801d120a012c00383d3051600ec2e2880f0e8e115c01280f3008e142c49e8b991a0a06c403d89b115b62ed40908dd90022031c18a892f11021bb40e5865119161704037401d800a04cc002804b101e001c1e9850b127a0a2c01d85c50fc6115c01280f3003a00340e58881007202ac3a8875714de215c23a846308d2340c5ed88ac807303cc002802502d606046ec877e803b13dc079801d000a012c00383d30a1624f4145803b0b8a201c22b802503fe322c3c8879300ba)))) (q (q (ReplayFast.packedGroup 6 0x642ad84cb1cfe181419d800c806f05ac0b88307003d00360198017051a16e4318898510aa213c0f08b1314f2006c0ff80fb001a007c0b880aa801f000c4a48033002e0a3423885b9070e010400786f30db6004401b875114f2026400d8d011161003e00b83870082000c4a48033051a156c2dc8025006e004419b803f096e003c00689ec807f000c4a4833708e203cc2848033002e0a342dc800102d605dc0c0801f0f82025c0b380dd015a006c33981e1082226143058044806f03cc0018001190606cc18387c1003e01640b680aa804b00cc14685b90ea21d5c2928a7910ae005460586308027000c1e08007002e000c21885b9002625240128783091600fc2678037008e0044145883b03160cd428c87330cf238c42524047800600fc26780170c12000432d8355008e067401b80170b72000c00085d30072367c25786d10a89011e00b800304ce0a341408275009e129201fc0170c1216e4001800101e6332c1ad86790076119401f8011051620ec37b87eb10aa213c428800f002a2c4c53c87d503f220d40ed81e1094a12bc023866f178206f4187831102d61f0416583d7185e24b201fc00300020d6c07980171a320ee464184a511621f0414686e1030603c2012c003002625240038489004a133c01f801100a6129471885190081014e00b80370b72000c28c804112c600e4189801b0ea229e44d6403f8006133c01f84a51c62010400183ee809f011443b800300020f0c0eb8af105d2037c0d48071088a08dc1ff82d0807f000c0008355006e005c2dc828d0a3201042e980390772367c00d86d103c20c94027402588e2122400180131292005c2dc8007000203cc1ad898f004a12940238d19021e06f4008816b032e1f0414586f7003e005c0018963116214c411d40258006004c4a4847101e6263c24480170b72001c1468033007e004437b8025008200e400d81e1063e013e5008984804b005c37b8033051a12b424485b9000600b4012403f802e001c07980030002320c3e0854903060164055875710ae00fc5008630807f000c00086d10dd61b846cf88bd0b16047a016c01700061fb44b14013800e000c009804b0006122c01689e5094900b600b87830de216e4001828d006614cc42a8b130a2e19e40168011066e0634399402d81e6000c000835306ee320c0b587c100b202aa009c0070006004c010c04b03a2145c02040138912005c00386f10b72000c00082d3094a0a3428d84cf0042004419b80130b4a017c431880512c619843fd8859062619543ab88570815008600b800700061294019828d08e21bc42dc8629000203cc1a98021097e13ac02f804f06ee320c016816b0f82076c02c80ab0ea21d5c53c8857178618c4193860701a900862388517060a010200fc00311f5005e001802109b6005c01f801f078100fe2e880030002196c1ac888e803f000c000802103aa136c2e8801717e2007c252856d091617d44da401f8042000c26d8949003e133c01f848b077611ea01fc021002e11c4166803d8a3a010200fc0210006136c00085d103aa0acc0088017009a03cc1ab801f007e3194065820b021e1e0c13384af12de076c0b583e1010e185c61d402180060f0400184db002e2fc400084310042173432d87190d1a1a0c1ad83430cd6133c01b803d0f06122c25788b10bea022c3098c530cf2099c2df84650ed900f600184db002e2fc401087190002196c2e6868309fe160c28385030d1a0d0c244826503da00f404889f9016e00b201ec0030862000426d80210d920044244801704ca011413887190cb61734346834300360f840f081ed17e21a0c27f858302d615ec28385030cc20d6c18a803d08420e3c029824d0b3a165462988490572181451e813d027608fc1778211058a0702029c48900060004230805518de00b415c84c6807b000c25284310002136c01086c90022122400b8265008a09c438c865b0b9a1a341a1801b07c207841ad84cf006e2fc434184ff0af6160c33083150faa1f3c3c7883d133607d42d08041038a09342ca8c5305720da451e4021800610c426d801717e209a44a480f50b7a00f43c1848b0cf211940298011066e015c25284b50362011c458816f1502331c12b86630dbe21dc47288fb12de0ea4010405780a6004419b85bd0006136c00b8bf10002054c2f5887700ae166432e88e50dd210ac1d58d1d0f81015e0018053002216f426d801717e2054c2f58877066e17d4000805708561b4437488e50a7e160202bc0030002014c00885bd09b6005c5f881530bd621dc0eb8289066e03d433c846500760e3c02b88b1142a0784257834115fa0bc449680dd072a1f0202bc0170006136c5f887070aba2a1c2bd81a70a7e1f041d588e480a7000c26d80f50cf2119401d801717e200046348d951b261c7c0d98353116212943e08c9b0b06091430988fb0a9a21dc042816d04fe2aaa01ec003086225242de826901e6005c26d80f517e20004244847104ca156c47f84cd002201040228509094a0cdc01d827113921e444b18b1300ba1ffc05587c102d6037454380ad0ce5005e00184db002e0f040038003000217440ea82b3002200f432d83591ac2099c14e82b5094a063434687010c76089c0298783091625bc458808b010e185c2a7867908ca0562029c4890fc2118201ec003129200f400189490097) (q (ReplayFast.packedGroup 5 0x274c022860b04f618c442a8b13001600440c68517176e0104400808100be175c4be875b04c6198401781db02aa006a005c0170012274c022827b0de216d4305863110aa2c4c001804d0002053c3e08059018a064400f400980060f04009856f002e000c21880090f06122c40088150016129426f84e50cf2007400880150da21b8c37688b11646239200ac28b08ca00ec30485b914261fac427801514f207fc19b83350a450076001848b001612942728679000206d46ce84cf0a3a25241aa8dd48017000c2458783002e16e4000828d0066002c368801d00221bcc37186ed129222c4472865b0cd615742fe853f1b7e209c4cc86b1062a05ac3e083d100b236d443b401d8da2005c0018001024a239437386d512920074458400b802e00cc14680031002205430485b90ade18c442a884f162629e4101896f001600440128949005219e401bc0f1030e148a012c28d0b7218c44278a7910aa1fbc0198337007e2a8c4c281870a420054200400b8006000416c88fb010a02a40b8816d099e1f040798c828013005c00184310b72004c238855b00122e640488a251cfe0104302803b001601ac269807b00360044267828b066a20743c887930ed2215c01286d112ea160c3e0816b033e03246e6801e804b18c400b400b800611c451280410122156c5cc8e7f1292002c21f400f80062392006c00310ed002e2ad847101e6264416482388013004c2ad84710912005c00184310b7212941468033001a01ac00d800f0012133c4d68325004a1e443b48b13006e004437180ab00160174340877a80131b440358471002e000c079800906160042004c00300020d6c2ad848905ba269464181b3001215fa007c06b003600cc00b828d08e216e4001800f099e26b419287910f1e1da43ea8025006e004421483e307ca007c04a88b0806f000c000865b06aa1c7408d868d018e037c2c88101035a0f1402180e708920b441fd801e804b01ac2ad8003000205ac0b8817d030e007c3e0801101f2025c6d4871d023604d42bf400f802e0a342568003070e0104012800f003312dc02e8c40801f000c000835b01e6156c0b58dd9021e1f0400c818102da004400f81071b5100360018431094a004c2ad8489002e00044a4800f099e0cec00686d10de6004402784cb006e059432e825f078e1f0406f80590066005c14685b9000600040558bb10ea2071453c82ef067a26b4165801a809f000c4a48013086212940078047807a133a006c0031292003c26780170ab616e428e804109b2132c00c8e7f0c0a00340088187007f00cc146863110aa213c5898a790b6100360018949001e133c28e804109b2) (ReplayFast.packedGroup 4 0x1141748b190f4e182c1f089a103c60b1416882f9060209240418367064203a410a87950eb5003600184a50012002c2ea800103aa0d646b082670cb61a343688017000e00343c1848b022a19e4078816b0312042c267400d800e000c25280090016175400081d506b23584133865b0d1a1b4400b8629091211c40068011031a003c020805110a600e4282862b12fa06e42ca801b13a219840ed8723008a0afc1e883e104de090c17480dd058a133c1908102801f12240068011031a12b400b800900161754001800103aa0d646b082670cb61a3436885b7006a00b400c400d802e002400585d5000600040ea83591ac2099c32d868d0da207cc0a58069001e0034267805b0bca00c40c487968017000c1e0800312920024000800b0026001c57484cf0092136401e40138012000c009848b1aca26ca009c0030041002e00189490012005c00084a50016004c3c1848b186a19e400a80110de614742f884cf02d601340798874802b000c0048c350cf201e421f40138006129400189490016004c0048471059a011a009c00908e20b340208035002e16d40018001009a03cc03c835713a6043c008804502d6066c379828f0c16007c6b486308017000c4a480070096000c004800b09160b944d9400b80060004004835701fe005c37885b503aa))) (q (ReplayFast.packedGroup 3 0x23942db83e10bca0012007c003000200240ea800b0baa0d6400680490416076c7188d6104ce196c34686d1002e003c3c186090cf216dc2328bab0cc22aca007c003000200240ea800b0baa0d640068049041600ac0118d6101122cc4718865b0d1a005c314848908c2010411386030df218941f7810b1a8a02e427f84c8801b000c1e08003094a002400585d5000207541ac8d6104ce196c34686d10cea005c006856f13de1c3c55980110cc2140c33782cd001e12243c188010cf2205401b400f8012002c2ea8003000207541ac8d6104ce196c34686d1002e18a400d8461044e17843018d8d04420a4411a884f1096) (q (ReplayFast.packedGroup 1 0x124105802b004e008c0ed8d61056200446328089166238c4133865b0d1a005c314800f000e2e6438780931566198427f8e7f0f0619e44b78877095e) (ReplayFast.packedGroup 0 0x100062362000c0030782000c000800903aa002c2ea8359001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38148 : (runProg 6 (evenMask 217) (s38148,get4 s38148 0) p38148).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4994 := (m.outerC [13, 22, 62] (by decide))
  have Z5521 := (m.outerC [21, 37, 41] (by decide))
  have Z5641 := (m.outerC [22, 37, 41] (by decide))
  have Z5915 := (m.outerC [28, 37, 41] (by decide))
  have Z6106 := (m.outerC [37, 41, 62] (by decide))
  have Z6198 := (m.outerC [41, 61, 62] (by decide))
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
  have Z6310 := (m.outerC [7, 28] (by decide))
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
  have Z6331 := (m.outerC [11, 28] (by decide))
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
  have Z6356 := (m.outerC [13, 41] (by decide))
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
  have Z6374 := (m.outerC [14, 38] (by decide))
  have Z6375 := (m.outerC [14, 41] (by decide))
  have Z6377 := (m.outerC [14, 47] (by decide))
  have Z6379 := (m.outerC [14, 50] (by decide))
  have Z6380 := (m.outerC [14, 55] (by decide))
  have Z6381 := (m.outerC [14, 59] (by decide))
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
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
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
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s38148 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,Z1604,(R u114 Z2779 114)⟩,⟨⟨Z300,(R (R Z4036 u66 66) u115 115),Z300,Z300⟩,Z1214,(R Z1888 u108 108),Z3091⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z586,Z586⟩,Z1386,(R u107 (R u105 Z2209 105) 107),Z3295⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1506,Z2485,Z3488⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3759,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1646,Z2833⟩,⟨⟨Z374,(R Z4188 u66 66),Z374,Z374⟩,Z1236,(R u101 Z1953 101),Z3184⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1419,(R u44 (R Z2245 u43 43) 44),Z3311⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1530,(R u49 Z2576 49),Z3531⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1670,Z2889⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1252,(R u101 Z2015 101),Z3240⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1442,Z2370,Z3341⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1555,Z2645,Z3575⟩⟩,⟨⟨⟨Z262,Z3861,Z262,Z262⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,(R (R (R Z1779 u66 66) u97 97) u106 106),Z2999⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,Z1331,Z2072,Z3272⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1458,Z2416,Z3432⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,Z1577,Z2734,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1608,Z2793⟩,⟨⟨Z320,(R Z4058 u66 66),Z320,Z320⟩,Z1218,(R u101 Z1908 101),(R Z3102 u108 108)⟩,⟨⟨(R Z613 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1401,(R (R u107 Z2221 107) u108 108),Z3299⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1510,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3508⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3763,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1650,Z2840⟩,⟨⟨(R Z378 u40 40),(R (R Z4211 u66 66) u115 115),(R Z378 u40 40),(R Z378 u40 40)⟩,Z1240,(R u101 Z1959 101),Z3206⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1424,Z2340,Z3321⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1534,(R u49 Z2588 49),Z3538⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3823,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1674,Z2946⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z470,Z470⟩,(R (R Z1279 u9 9) u57 57),Z2028,Z3258⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1446,(R (R Z2377 u106 106) u109 109),Z3380⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1559,(R Z2649 u50 50),Z3594⟩⟩,⟨⟨⟨Z266,Z3868,Z266,Z266⟩,Z1202,(R (R (R Z1810 u3 3) u33 33) u43 43),Z3017⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,Z1355,Z2076,Z3277⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1471,(R u107 Z2426 107),Z3437⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1581,Z2754,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1618,Z2797⟩,⟨⟨(R u67 Z333 67),(R (R Z4090 u66 66) u115 115),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1228,(R u37 Z1930 37),Z3109⟩,⟨⟨(R Z617 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1411,(R u44 Z2237 44),Z3303⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1520,(R u114 (R u113 Z2552 113) 114),Z3514⟩⟩,⟨⟨⟨Z152,Z3771,Z152,Z152⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1658,(R Z2865 u40 40)⟩,⟨⟨Z388,(R (R Z4224 u66 66) u115 115),Z388,Z388⟩,Z1244,(R u37 Z1990 37),Z3210⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,Z1428,Z2344,Z3332⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1538,Z2600,Z3543⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3829,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1174,Z1174⟩,Z1731,Z2965⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2064,Z3264⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1450,Z2391,Z3394⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1563,(R u114 Z2667 114),Z3615⟩⟩,⟨⟨⟨Z287,Z3879,Z287,Z287⟩,Z1206,(R u107 (R u67 Z1828 67) 107),(R u107 Z3044 107)⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1359,(R u44 (R u41 Z2118 41) 44),Z3281⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1488,Z2445,Z3454⟩,⟨⟨Z990,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z990,Z990⟩,Z1590,(R (R Z2759 u50 50) u53 53),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3752,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1626,Z2807⟩,⟨⟨(R u67 Z345 67),(R (R Z4148 u66 66) u115 115),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1232,(R u37 Z1934 37),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1415,(R u44 Z2241 44),Z3307⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1524,(R u114 (R u113 Z2556 113) 114),Z3522⟩⟩,⟨⟨⟨Z156,Z3787,Z156,Z156⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1665,Z2876⟩,⟨⟨Z399,(R Z5915 u106 106),Z399,Z399⟩,Z1248,(R u101 Z2004 101),Z3233⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z709,Z709⟩,Z1432,Z2348,Z3336⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1548,Z2635,Z3566⟩⟩,⟨⟨⟨Z258,Z3848,Z258,Z258⟩,⟨Z1184,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1184,Z1184⟩,Z1749,Z2985⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1325,Z2068,Z3268⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z742,Z742⟩,Z1454,(R (R Z2408 u43 43) u45 45),Z3422⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1573,Z2671,Z3619⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3885,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1210,(R Z1884 u108 108),Z3082⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,Z1382,(R u41 Z2124 41),Z3291⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1495,Z2475,Z3460⟩,⟨⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1600,Z2775,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3683,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1026,Z1026⟩,Z1605,(R Z2784 u117 117)⟩,⟨⟨Z308,(R Z4038 u66 66),Z308,Z308⟩,Z1215,(R Z1889 u108 108),(R Z3099 u108 108)⟩,⟨⟨Z605,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z605,Z605⟩,Z1390,(R u107 (R u105 Z2210 105) 107),Z3296⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1507,(R Z2486 u108 108),Z3491⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3760,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1102,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1102,Z1102⟩,Z1647,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨(R Z375 u40 40),(R (R Z4190 u66 66) u115 115),(R Z375 u40 40),(R Z375 u40 40)⟩,Z1237,(R u101 Z1954 101),Z3190⟩,⟨⟨Z679,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z679,Z679⟩,Z1420,(R u44 (R Z2246 u43 43) 44),Z3314⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z814,Z814⟩,Z1531,(R u49 Z2577 49),Z3533⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1671,Z2890⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,Z1253,(R u101 Z2017 101),Z3242⟩,⟨⟨Z716,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z716,Z716⟩,Z1443,Z2371,Z3351⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1556,Z2646,Z3577⟩⟩,⟨⟨⟨Z263,Z3862,Z263,Z263⟩,Z1199,Z1784,Z3004⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,Z1332,Z2073,Z3273⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1459,Z2417,Z3433⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1578,Z2748,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3699,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1613,Z2794⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z4059 u66 66),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1219,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),(R Z3103 u108 108)⟩,⟨⟨(R Z614 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1404,(R u44 Z2234 44),Z3300⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z796,Z796⟩,Z1511,(R u114 (R u113 Z2549 113) 114),Z3509⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3764,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1651,(R Z2861 u40 40)⟩,⟨⟨(R Z379 u40 40),(R (R Z4221 u66 66) u115 115),(R Z379 u40 40),(R Z379 u40 40)⟩,Z1241,Z1976,Z3207⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z694,Z694⟩,Z1425,Z2341,Z3327⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1535,(R u49 Z2589 49),Z3539⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3826,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1675,Z2958⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1281,Z2061,Z3260⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1447,(R (R Z2380 u106 106) u109 109),Z3385⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,Z1560,(R Z2652 u50 50),Z3595⟩⟩,⟨⟨⟨Z267,Z3869,Z267,Z267⟩,Z1203,(R u107 Z1815 107),(R u107 Z3031 107)⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1356,Z2081,Z3278⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1472,(R u107 Z2427 107),Z3443⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1582,(R (R Z2755 u50 50) u53 53),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1620,Z2804⟩,⟨⟨Z336,(R (R Z4106 u66 66) u115 115),Z336,Z336⟩,Z1229,(R u37 Z1931 37),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1412,(R u44 Z2238 44),Z3304⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1521,(R u114 (R u113 Z2553 113) 114),Z3515⟩⟩,⟨⟨⟨Z153,Z3773,Z153,Z153⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1660,(R Z2866 u40 40)⟩,⟨⟨Z389,Z4994,Z389,Z389⟩,Z1245,(R u37 Z1992 37),Z3211⟩,⟨⟨Z701,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z701,Z701⟩,Z1429,Z2345,Z3333⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1539,Z2628,Z3559⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,⟨Z1175,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1175,Z1175⟩,Z1742,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,Z1307,Z2065,Z3265⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1451,Z2392,Z3395⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1564,(R u114 Z2668 114),Z3616⟩⟩,⟨⟨⟨Z288,Z3880,Z288,Z288⟩,Z1207,Z1837,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,Z1372,(R u44 (R u41 Z2119 41) 44),Z3282⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1489,(R u44 Z2454 44),Z3455⟩,⟨⟨Z1009,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1009,Z1009⟩,Z1591,(R u114 Z2771 114),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3753,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1631,Z2821⟩,⟨⟨Z346,(R (R Z4160 u66 66) u115 115),Z346,Z346⟩,Z1233,(R Z1950 u40 40),Z3158⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1416,(R u44 Z2242 44),Z3308⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1526,(R u114 (R u113 Z2557 113) 114),Z3527⟩⟩,⟨⟨⟨Z157,Z3789,Z157,Z157⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z1144,Z1144⟩,Z1667,Z2881⟩,⟨⟨Z400,(R Z6106 u106 106),Z400,Z400⟩,Z1249,(R u101 Z2005 101),Z3234⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1433,Z2349,Z3337⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z829,Z829⟩,Z1549,Z2636,Z3568⟩⟩,⟨⟨⟨Z259,Z3854,Z259,Z259⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,(R (R Z1752 u33 33) u50 50),(R u114 Z2987 114)⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,Z1328,Z2069,Z3269⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1455,(R u107 Z2413 107),Z3424⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1574,Z2672,Z3620⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3886,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1211,(R Z1885 u108 108),Z3083⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1383,(R u41 Z2127 41),Z3292⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1503,(R Z2482 u108 108),Z3463⟩,⟨⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1601,Z2776,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1606,Z2787⟩,⟨⟨Z309,(R Z4045 u66 66),Z309,Z309⟩,Z1216,(R u37 Z1892 37),Z3100⟩,⟨⟨Z608,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z608,Z608⟩,Z1393,(R u107 (R u105 Z2211 105) 107),Z3297⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1508,(R Z2487 u108 108),Z3496⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3761,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,Z1648,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨(R Z376 u40 40),(R Z4191 u66 66),(R Z376 u40 40),(R Z376 u40 40)⟩,Z1238,(R u101 Z1955 101),Z3194⟩,⟨⟨Z680,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z680,Z680⟩,Z1421,(R u44 (R Z2247 u43 43) 44),Z3317⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1532,(R u49 Z2579 49),Z3534⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3813,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1168,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1168,Z1168⟩,Z1672,Z2891⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,Z1254,(R u101 Z2018 101),Z3244⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z717,Z717⟩,Z1444,Z2375,Z3372⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1557,Z2647,Z3589⟩⟩,⟨⟨⟨Z264,Z3864,Z264,Z264⟩,Z1200,Z1790,Z3006⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1333,Z2074,Z3274⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1460,Z2418,Z3434⟩,⟨⟨(R Z960 u3 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z960 u3 3),(R Z960 u3 3)⟩,Z1579,Z2749,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1614,Z2795⟩,⟨⟨(R u67 Z331 67),(R (R Z4073 u66 66) u115 115),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1220,Z1924,(R Z3104 u108 108)⟩,⟨⟨(R Z615 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1407,(R u44 Z2235 44),Z3301⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1513,(R u114 (R u113 Z2550 113) 114),Z3510⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3765,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,Z1653,(R Z2863 u40 40)⟩,⟨⟨Z382,(R (R Z4222 u66 66) u115 115),Z382,Z382⟩,Z1242,Z1977,Z3208⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1426,Z2342,Z3330⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1536,(R u49 Z2590 49),Z3540⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3827,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1172,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1172,Z1172⟩,Z1676,Z2959⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2062,Z3261⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z721,Z721⟩,Z1448,Z2382,Z3392⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1561,(R u114 Z2665 114),Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3875,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1204,(R u67 Z1817 67),Z3032⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,Z1357,Z2082,Z3279⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z779,Z779⟩,Z1486,(R Z2432 u109 109),Z3445⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1588,(R (R Z2756 u50 50) u53 53),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z1623,Z2805⟩,⟨⟨(R u67 Z343 67),(R (R Z4121 u66 66) u115 115),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1230,(R u37 Z1932 37),Z3135⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1413,(R u44 Z2239 44),Z3305⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1522,(R u114 (R u113 Z2554 113) 114),Z3519⟩⟩,⟨⟨⟨Z154,Z3774,Z154,Z154⟩,⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1136,Z1136⟩,Z1662,Z2873⟩,⟨⟨Z393,(R Z5521 u106 106),Z393,Z393⟩,Z1246,(R u37 Z1993 37),Z3225⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1430,Z2346,Z3334⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1546,Z2633,Z3563⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3831,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1178,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1178,Z1178⟩,Z1744,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R (R Z6268 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z476,Z476⟩,Z1318,Z2066,Z3266⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z729,Z729⟩,Z1452,Z2402,Z3397⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1565,(R u114 Z2669 114),Z3617⟩⟩,⟨⟨⟨Z289,Z3881,Z289,Z289⟩,Z1208,(R Z1860 u40 40),Z3052⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1376,(R u44 (R u41 Z2120 41) 44),Z3283⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1491,(R Z2459 u40 40),Z3456⟩,⟨⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1592,(R u114 Z2772 114),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3756,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1637,Z2822⟩,⟨⟨Z353,(R (R Z4171 u66 66) u115 115),Z353,Z353⟩,Z1234,(R u101 Z1951 101),Z3169⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1417,(R u44 Z2243 44),Z3309⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1527,(R u114 (R u113 Z2558 113) 114),Z3528⟩⟩,⟨⟨⟨Z158,Z3791,Z158,Z158⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1668,Z2887⟩,⟨⟨Z401,(R Z6198 u106 106),Z401,Z401⟩,Z1250,(R u101 Z2006 101),Z3235⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1440,(R Z2350 u45 45),Z3338⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1550,Z2637,Z3569⟩⟩,⟨⟨⟨Z260,Z3859,Z260,Z260⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,(R (R Z1756 u33 33) u50 50),(R u114 Z2990 114)⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z497,Z497⟩,Z1329,Z2070,Z3270⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1456,(R u107 Z2414 107),Z3425⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1575,Z2674,Z3637⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z3995 u66 66) u115 115),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1212,Z1886,Z3085⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,Z1384,(R u107 (R u105 Z2207 105) 107),Z3293⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1504,(R Z2483 u108 108),Z3464⟩,⟨⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1602,(R u114 Z2777 114),Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1607,Z2792⟩,⟨⟨Z310,(R (R Z4055 u66 66) u115 115),Z310,Z310⟩,Z1217,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R Z3101 u108 108)⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1395,(R u107 (R u105 Z2212 105) 107),Z3298⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1509,(R u49 Z2498 49),Z3505⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3762,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,Z1649,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨(R Z377 u40 40),(R (R (R Z4198 u66 66) u106 106) u115 115),(R Z377 u40 40),(R Z377 u40 40)⟩,Z1239,(R u101 Z1957 101),Z3205⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1422,Z2329,Z3319⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1533,(R u49 Z2587 49),Z3536⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3817,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1673,Z2892⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1255,(R u101 Z2019 101),Z3245⟩,⟨⟨Z718,(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z718,Z718⟩,Z1445,(R (R Z2376 u106 106) u109 109),Z3378⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1558,Z2648,Z3593⟩⟩,⟨⟨⟨Z265,Z3866,Z265,Z265⟩,Z1201,(R (R (R Z1806 u3 3) u33 33) u43 43),Z3008⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,Z1339,Z2075,Z3275⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1466,(R u107 Z2425 107),Z3436⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1580,Z2750,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1615,Z2796⟩,⟨⟨(R u67 Z332 67),(R Z4085 u66 66),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1221,(R u37 Z1929 37),Z3105⟩,⟨⟨(R Z616 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1410,(R u44 Z2236 44),Z3302⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1519,(R u114 (R u113 Z2551 113) 114),Z3512⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1120,Z1120⟩,Z1656,(R Z2864 u40 40)⟩,⟨⟨Z387,(R (R Z4223 u66 66) u115 115),Z387,Z387⟩,Z1243,(R u37 Z1989 37),Z3209⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1427,Z2343,Z3331⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1537,(R u49 Z2591 49),Z3542⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3828,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1173,Z1173⟩,Z1677,Z2962⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z473,Z473⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2063,Z3262⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1449,Z2390,Z3393⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,Z1562,(R u114 Z2666 114),Z3614⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3876,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1205,(R u107 (R u67 Z1819 67) 107),(R u107 Z3035 107)⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1358,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3280⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1487,Z2435,Z3452⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1589,(R (R Z2757 u50 50) u53 53),Z3658⟩⟩⟩,⟨⟨⟨⟨Z61,Z3745,Z61,Z61⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,Z1625,Z2806⟩,⟨⟨(R u67 Z344 67),(R (R Z4135 u66 66) u115 115),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1231,(R u37 Z1933 37),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1414,(R u44 Z2240 44),Z3306⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1523,(R u114 (R u113 Z2555 113) 114),Z3521⟩⟩,⟨⟨⟨Z155,Z3784,Z155,Z155⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1663,Z2875⟩,⟨⟨Z396,(R Z5641 u106 106),Z396,Z396⟩,Z1247,(R Z2002 u40 40),Z3232⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z708,Z708⟩,Z1431,Z2347,Z3335⟩,⟨⟨Z824,(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z824,Z824⟩,Z1547,Z2634,Z3564⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,⟨Z1181,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1181,Z1181⟩,Z1746,(R u114 Z2983 114)⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,Z1319,Z2067,Z3267⟩,⟨⟨Z736,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z736,Z736⟩,Z1453,(R (R Z2404 u43 43) u45 45),Z3399⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1572,(R u114 Z2670 114),Z3618⟩⟩,⟨⟨⟨Z293,Z3883,Z293,Z293⟩,Z1209,Z1882,Z3074⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1381,(R u44 (R u41 Z2121 41) 44),Z3284⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1492,Z2471,Z3458⟩,⟨⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1599,(R u114 Z2773 114),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3758,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6501 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1638,Z2823⟩,⟨⟨Z367,(R (R Z4181 u66 66) u115 115),Z367,Z367⟩,Z1235,(R u101 Z1952 101),Z3179⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1418,(R u44 (R Z2244 u43 43) 44),Z3310⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1528,(R u114 Z2574 114),Z3530⟩⟩,⟨⟨⟨Z159,Z3792,Z159,Z159⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1669,Z2888⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1251,(R u101 Z2007 101),Z3236⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,Z1441,Z2369,Z3339⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1554,Z2638,Z3572⟩⟩,⟨⟨⟨Z261,Z3860,Z261,Z261⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,(R u114 Z1769 114),(R (R Z2995 u106 106) u121 121)⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,Z1330,Z2071,Z3271⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1457,(R u107 Z2415 107),Z3430⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z943,Z943⟩,Z1576,(R Z2679 u115 115),Z3645⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4016 u66 66) u115 115),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1213,(R Z1887 u108 108),Z3087⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1385,(R u107 (R u105 Z2208 105) 107),Z3294⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1505,(R Z2484 u108 108),Z3465⟩,⟨⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1603,(R u114 Z2778 114),Z3679⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38148 ok38148)
