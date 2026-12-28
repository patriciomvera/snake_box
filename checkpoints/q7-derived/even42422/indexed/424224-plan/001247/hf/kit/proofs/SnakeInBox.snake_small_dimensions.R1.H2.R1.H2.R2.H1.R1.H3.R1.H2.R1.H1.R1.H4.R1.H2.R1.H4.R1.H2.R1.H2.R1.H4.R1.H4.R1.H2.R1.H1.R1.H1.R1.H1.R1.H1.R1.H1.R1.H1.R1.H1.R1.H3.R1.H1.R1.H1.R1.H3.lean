import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35716 : Store4 := (node (node (node (node (node (node (lf 17925) (lf 213369) (lf 17925) (lf 17925)) (lf 14914706959) (lf 10353936901) (lf 65400503)) (node (node (lf 74257) (lf 32241632260) (lf 74257) (lf 74257)) (lf 47802547) (lf 28105347729) (lf 17347437121)) (node (node (lf 5119328341847451660) (lf 13215362728990) (lf 5119328341847451660) (lf 5119328341847451660)) (lf 25952604825) (lf 66962143) (lf 211225)) (node (node (lf 25946307217) (lf 13768341875746) (lf 25946307217) (lf 25946307217)) (lf 8740695599) (lf 66446061) (lf 201031))) (node (node (node (lf 19149317) (lf 221567) (lf 19149317) (lf 19149317)) (lf 90673) (lf 8177645701663940) (lf 9024343486091480)) (node (node (lf 3898878469) (lf 14175560025104) (lf 3898878469) (lf 3898878469)) (lf 5586648824694721558) (lf 22317589) (lf 34560930545)) (node (node (lf 7753502233798796) (lf 13766462820386) (lf 7753502233798796) (lf 7753502233798796)) (lf 25684694683) (lf 24206461156384) (lf 213289)) (node (node (lf 7124306437) (lf 16518473613346) (lf 7124306437) (lf 7124306437)) (lf 25954186911) (lf 15195741743) (lf 218445))) (node (node (node (lf 10342375949) (lf 25796575236) (lf 10342375949) (lf 10342375949)) (lf 15179471377) (lf 54893253) (lf 6849983639570143324)) (node (node (lf 41759383) (lf 13214557422616) (lf 41759383) (lf 41759383)) (lf 16255315509) (lf 59093657) (lf 9059872261923040)) (node (node (lf 4437326353) (lf 14179318126626) (lf 4437326353) (lf 4437326353)) (lf 8740170285) (lf 119461) (lf 215343)) (node (node (lf 10418428882209828) (lf 16520084232226) (lf 10418428882209828) (lf 10418428882209828)) (lf 98881) (lf 25303962933296) (lf 221525))) (node (node (node (lf 73231) (lf 19336273924) (lf 73231) (lf 73231)) (lf 32392960681) (lf 54894279) (lf 6886012573489609790)) (node (node (lf 14864921996436) (lf 12527896904732) (lf 14864921996436) (lf 14864921996436)) (lf 16255308313) (lf 16801634845) (lf 203021)) (node (node (lf 13027783185) (lf 23380646946) (lf 13027783185) (lf 13027783185)) (lf 34006726301) (lf 63296169) (lf 220471)) (node (node (lf 14645748269) (lf 16522768597026) (lf 14645748269) (lf 14645748269)) (lf 25953661617) (lf 16808995381) (lf 216423)))) (node (node (node (node (lf 18949) (lf 219513) (lf 18949) (lf 18949)) (lf 5444222897855679502) (lf 53842629) (lf 25855734901876)) (node (node (lf 23798817423) (lf 10464696741904) (lf 23798817423) (lf 23798817423)) (lf 5550549658663143444) (lf 32405562057) (lf 17346916929)) (node (node (lf 21112892045) (lf 21228438558) (lf 21112892045) (lf 21112892045)) (lf 8738943295645848) (lf 34284617375) (lf 218393)) (node (node (lf 30241272465) (lf 15417615608866) (lf 30241272465) (lf 30241272465)) (lf 17062723119) (lf 32408705709) (lf 209223))) (node (node (node (lf 19157521) (lf 17063399667716) (lf 19157521) (lf 19157521)) (lf 15179472429) (lf 15971964261062) (lf 9024343482937528)) (node (node (lf 11422413333) (lf 16512031147024) (lf 11422413333) (lf 11422413333)) (lf 5588619561848556566) (lf 111303) (lf 34560926401)) (node (node (lf 12758824471) (lf 15415736553506) (lf 12758824471) (lf 12758824471)) (lf 8809175004832938) (lf 34553049761) (lf 220457)) (node (node (lf 47534757) (lf 14045636759586) (lf 47534757) (lf 47534757)) (lf 34276212407) (lf 17074789935) (lf 216399))) (node (node (node (lf 10346568197) (lf 27675630596) (lf 10346568197) (lf 10346568197)) (lf 15183667729) (lf 58038981) (lf 9024618900871388)) (node (node (lf 78487) (lf 20423132184) (lf 78487) (lf 78487)) (lf 7664849433) (lf 33479307929) (lf 199939)) (node (node (lf 8732818969) (lf 16515789248546) (lf 8732818969) (lf 8732818969)) (lf 16794286637) (lf 125637) (lf 202035)) (node (node (lf 8175442375036068) (lf 15420836846626) (lf 8175442375036068) (lf 8175442375036068)) (lf 8739119649) (lf 32409244337) (lf 209247))) (node (node (node (lf 10615537167) (lf 22559081476) (lf 10615537167) (lf 10615537167)) (lf 25950507665) (lf 62758599) (lf 9024756340350174)) (node (node (lf 14868145058452) (lf 14177170637852) (lf 14868145058452) (lf 14868145058452)) (lf 33468804789) (lf 34016180893) (lf 208143)) (node (node (lf 21650815633) (lf 12531118139426) (lf 21650815633) (lf 21650815633)) (lf 25953655453) (lf 33483510441) (lf 217403)) (node (node (lf 5408123594653062180) (lf 32241667106) (lf 5408123594653062180) (lf 5408123594653062180)) (lf 34544646817) (lf 66450165) (lf 209261)))) (node (node (node (node (lf 102031) (lf 203131) (lf 102031) (lf 102031)) (lf 25682075279) (lf 43775463495) (lf 25855734901816)) (node (node (lf 28097987217) (lf 11839088903184) (lf 28097987217) (lf 28097987217)) (lf 5552520258781464596) (lf 8459670569720008) (lf 17345864289)) (node (node (lf 29704403605) (lf 17063668106270) (lf 29704403605) (lf 29704403605)) (lf 16524273195) (lf 34284084895) (lf 215325)) (node (node (lf 7894515137984656) (lf 17479207775266) (lf 7894515137984656) (lf 7894515137984656)) (lf 8471207455) (lf 34019318445) (lf 216393))) (node (node (node (lf 18151616028676) (lf 17475986537476) (lf 18151616028676) (lf 18151616028676)) (lf 8737021457) (lf 106189) (lf 50766870074)) (node (node (lf 24334643861) (lf 10740648392728) (lf 24334643861) (lf 24334643861)) (lf 8668436978558118) (lf 126687) (lf 34560406209)) (node (node (lf 25677872783) (lf 17339889242146) (lf 25677872783) (lf 25677872783)) (lf 8740173341) (lf 9022690991120544) (lf 211245)) (node (node (lf 13836767783) (lf 26870321186) (lf 13836767783) (lf 13836767783)) (lf 34275686071) (lf 34288279215) (lf 200019))) (node (node (node (lf 23260897933) (lf 32241667076) (lf 23260897933) (lf 23260897933)) (lf 25950510761) (lf 106063) (lf 9024618093459644)) (node (node (lf 48053911) (lf 17062862799896) (lf 48053911) (lf 48053911)) (lf 8739121689) (lf 16802691669) (lf 215971)) (node (node (lf 13036175903) (lf 12392873352226) (lf 13036175903) (lf 13036175903)) (lf 16793233949) (lf 31252071) (lf 217397)) (node (node (lf 15967660888740) (lf 17344989535266) (lf 15967660888740) (lf 15967660888740)) (lf 5769115597764845600) (lf 9023792654438608) (lf 217441))) (node (node (node (lf 54338191) (lf 24441799684) (lf 54338191) (lf 54338191)) (lf 8457467243092136) (lf 30253883081) (lf 131713)) (node (node (lf 25140476571) (lf 16513641759772) (lf 25140476571) (lf 25140476571)) (lf 33468804777) (lf 33880905884) (lf 216337)) (node (node (lf 25946308249) (lf 14180391872546) (lf 25946308249) (lf 25946308249)) (lf 34006723245) (lf 121453) (lf 213313)) (node (node (lf 25413638821) (lf 17074673999906) (lf 25413638821) (lf 25413638821)) (lf 34544640673) (lf 33888004788) (lf 215409)))) (node (node (node (node (lf 6562309) (lf 210303) (lf 6562309) (lf 6562309)) (lf 8385998717799566) (lf 103111) (lf 33485083321)) (node (node (lf 7330465535302796) (lf 12801165247504) (lf 7330465535302796) (lf 7330465535302796)) (lf 8597655513548948) (lf 24422981) (lf 34560932601)) (node (node (lf 29703350925) (lf 12392068042786) (lf 29703350925) (lf 29703350925)) (lf 5660817893911712794) (lf 24206461156444) (lf 210207)) (node (node (lf 26147) (lf 14182002491426) (lf 26147) (lf 26147)) (lf 17062194719) (lf 15195754063) (lf 206155))) (node (node (node (lf 3896777221) (lf 23380646916) (lf 3896777221) (lf 3896777221)) (lf 6588486161) (lf 28621389) (lf 66713274)) (node (node (lf 77335) (lf 11977602122776) (lf 77335) (lf 77335)) (lf 94777) (lf 126615) (lf 34559353569)) (node (node (lf 7824008820894862) (lf 12530044393506) (lf 7824008820894862) (lf 7824008820894862)) (lf 16793237045) (lf 92851234) (lf 219437)) (node (node (lf 48059047) (lf 17481623703586) (lf 48059047) (lf 48059047)) (lf 34275684015) (lf 34154060974) (lf 212309))) (node (node (node (lf 23126417549) (lf 8948808670534684) (lf 23126417549) (lf 23126417549)) (lf 32397157039) (lf 29146703) (lf 6886012574028586078)) (node (node (lf 24872563351) (lf 11565820560412) (lf 24872563351) (lf 24872563351)) (lf 16255314457) (lf 16802691613) (lf 211867)) (node (node (lf 8732817937) (lf 14042147085346) (lf 8732817937) (lf 8732817937)) (lf 34007775931) (lf 27037223) (lf 213303)) (node (node (lf 25144679083) (lf 32241657890) (lf 25144679083) (lf 25144679083)) (lf 25954185905) (lf 9023792653377712) (lf 197987))) (node (node (node (lf 54345359) (lf 27669316612) (lf 54345359) (lf 54345359)) (lf 91699) (lf 30253883025) (lf 17347441265)) (node (node (lf 8194897421) (lf 11840967951390) (lf 8194897421) (lf 8194897421)) (lf 33470902965) (lf 17071128095) (lf 200983)) (node (node (lf 30249665183) (lf 16516862994466) (lf 30249665183) (lf 30249665183)) (lf 8740697655) (lf 16805829165) (lf 220481)) (node (node (lf 8316454742348940) (lf 17488066179106) (lf 8316454742348940) (lf 8316454742348940)) (lf 9020487664492704) (lf 16271593015) (lf 221553))))) (node (node (node (node (node (lf 67650564) (lf 214393) (lf 67650564) (lf 67650564)) (lf 5442533085787212814) (lf 11427678725) (lf 66973367)) (node (node (lf 6585328143) (lf 33317471236) (lf 6585328143) (lf 6585328143)) (lf 48851123) (lf 32405562061) (lf 17347428929)) (node (node (lf 5119330266396242956) (lf 13765120640030) (lf 5119330266396242956) (lf 5119330266396242956)) (lf 33470902953) (lf 59096735) (lf 213273)) (node (node (lf 30241274513) (lf 14043220831266) (lf 30241274513) (lf 30241274513)) (lf 8740695583) (lf 63298253) (lf 202055))) (node (node (node (lf 19157509) (lf 19354099716) (lf 19157509) (lf 19157509)) (lf 6589012521) (lf 14871377054916) (lf 9024343486091448)) (node (node (lf 7121154581) (lf 19349390352) (lf 7121154581) (lf 7121154581)) (lf 5588619561984091174) (lf 30714389) (lf 34560930529)) (node (node (lf 7753502637238412) (lf 14041341775906) (lf 7753502637238412) (lf 7753502637238412)) (lf 33738815147) (lf 24206461155360) (lf 214313)) (node (node (lf 7125355013) (lf 17068231524386) (lf 7125355013) (lf 7125355013)) (lf 34276212411) (lf 17074802255) (lf 221517))) (node (node (node (lf 10346570253) (lf 26870321156) (lf 10346570253) (lf 10346570253)) (lf 8737018385) (lf 58041037) (lf 6849983639568037948)) (node (node (lf 24603603607) (lf 13764315333656) (lf 24603603607) (lf 24603603607)) (lf 8739122729) (lf 65385161) (lf 9059872261914816)) (node (node (lf 8732818973) (lf 23107491874) (lf 8732818973) (lf 8732818973)) (lf 8740170269) (lf 125677) (lf 216367)) (node (node (lf 24876765863) (lf 17069842143266) (lf 24876765863) (lf 24876765863)) (lf 8740698681) (lf 12956660217206832) (lf 206173))) (node (node (node (lf 6316368399) (lf 20410019844) (lf 6316368399) (lf 6316368399)) (lf 25950509713) (lf 58565327) (lf 34560931551)) (node (node (lf 7612490269928596) (lf 13215094293532) (lf 7612490269928596) (lf 7612490269928596)) (lf 25952612021) (lf 12252695611349020) (lf 208141)) (node (node (lf 13036175897) (lf 16516057685026) (lf 13036175897) (lf 13036175897)) (lf 25953659565) (lf 65393353) (lf 210235)) (node (node (lf 14642600461) (lf 17072526508066) (lf 14642600461) (lf 14642600461)) (lf 25953661601) (lf 16271059509) (lf 219495)))) (node (node (node (node (lf 35333) (lf 221561) (lf 35333) (lf 35333)) (lf 5444222897720151054) (lf 53579973) (lf 13238136269760568)) (node (node (lf 28093784719) (lf 10739574650896) (lf 28093784719) (lf 28093784719)) (lf 5552520258781471780) (lf 30253879953) (lf 17346912865)) (node (node (lf 29703353997) (lf 15414394373150) (lf 29703353997) (lf 29703353997)) (lf 95803) (lf 66961103) (lf 220441)) (node (node (lf 30249665177) (lf 24454392866) (lf 30249665177) (lf 30249665177)) (lf 17062723103) (lf 66443981) (lf 211273))) (node (node (node (lf 19157529) (lf 12528165338116) (lf 19157529) (lf 19157529)) (lf 8737021481) (lf 15971964261060) (lf 9024343214502072)) (node (node (lf 11416119813) (lf 17061789058064) (lf 11416119813) (lf 11416119813)) (lf 25684176551) (lf 126681) (lf 34560918209)) (node (node (lf 12758822415) (lf 22575337506) (lf 12758822415) (lf 12758822415)) (lf 96829) (lf 9022690991124688) (lf 197931)) (node (node (lf 47536805) (lf 14183076237346) (lf 47536805) (lf 47536805)) (lf 25954180767) (lf 34288819919) (lf 218447))) (node (node (node (lf 10346576397) (lf 16520352668676) (lf 10346576397) (lf 10346576397)) (lf 23802501801) (lf 53840525) (lf 9024618900871356)) (node (node (lf 48050839) (lf 15413589066776) (lf 48050839) (lf 48050839)) (lf 16255315497) (lf 17072551989400) (lf 201987)) (node (node (lf 13027786265) (lf 17065547159586) (lf 13027786265) (lf 13027786265)) (lf 16794286621) (lf 125605) (lf 211253)) (node (node (lf 15966585310372) (lf 27675630626) (lf 15966585310372) (lf 15966585310372)) (lf 5766898775895334944) (lf 34557255345) (lf 211297))) (node (node (node (lf 18564735574031) (lf 23097000964) (lf 18564735574031) (lf 18564735574031)) (lf 32397157033) (lf 62766799) (lf 9024756340341950)) (node (node (lf 79387) (lf 20960003100) (lf 79387) (lf 79387)) (lf 25952612009) (lf 34015124125) (lf 211217)) (node (node (lf 25946308253) (lf 13218315528226) (lf 25946308253) (lf 25946308253)) (lf 34007775917) (lf 32407655081) (lf 219451)) (node (node (lf 5408122769615898636) (lf 33317506082) (lf 5408122769615898636) (lf 5408122769615898636)) (lf 25952608929) (lf 34022484661) (lf 205711)))) (node (node (node (node (lf 85655) (lf 213919) (lf 85655) (lf 85655)) (lf 25681548967) (lf 43781758023) (lf 25855734900792)) (node (node (lf 12116140825740) (lf 11976528380944) (lf 12116140825740) (lf 12116140825740)) (lf 25414690453) (lf 8459670569717904) (lf 17345864257)) (node (node (lf 25409436301) (lf 17475986539550) (lf 25409436301) (lf 25409436301)) (lf 5658706694147429402) (lf 115297) (lf 217373)) (node (node (lf 18979) (lf 13768878748706) (lf 18979) (lf 18979)) (lf 17062196767) (lf 17349582624940) (lf 218441))) (node (node (node (lf 18151616032772) (lf 22575337476) (lf 18151616032772) (lf 18151616032772)) (lf 15183667759) (lf 105676) (lf 34291971771)) (node (node (lf 40972437) (lf 10878087347224) (lf 40972437) (lf 40972437)) (lf 8668024526163094) (lf 114327) (lf 34560402145)) (node (node (lf 6696047194221710) (lf 17477328719906) (lf 6696047194221710) (lf 6696047194221710)) (lf 16794286651) (lf 9022690990071968) (lf 212269)) (node (node (lf 13838864935) (lf 16519547359266) (lf 13838864935) (lf 13838864935)) (lf 25684696735) (lf 34154340046) (lf 202067))) (node (node (node (lf 27555865229) (lf 33317506052) (lf 27555865229) (lf 27555865229)) (lf 23802499729) (lf 24944199) (lf 130687)) (node (node (lf 93847) (lf 17337741755416) (lf 93847) (lf 93847)) (lf 16257413685) (lf 13043542557) (lf 218023)) (node (node (lf 4436800017) (lf 12530312829986) (lf 4436800017) (lf 4436800017)) (lf 25953662645) (lf 29150791) (lf 219445)) (node (node (lf 87595) (lf 17482429013026) (lf 87595) (lf 87595)) (lf 5769115597763797024) (lf 9023792654438576) (lf 218465))) (node (node (node (lf 27824824975) (lf 25786598404) (lf 27824824975) (lf 27824824975)) (lf 8457467243092112) (lf 32401366729) (lf 17347443313)) (node (node (lf 48838811) (lf 17063399670812) (lf 48838811) (lf 48838811)) (lf 33468804761) (lf 114271) (lf 218385)) (node (node (lf 30241275545) (lf 24181237794) (lf 30241275545) (lf 30241275545)) (lf 34006723229) (lf 16806894157) (lf 215361)) (node (node (lf 31859237549) (lf 17349552955426) (lf 31859237549) (lf 31859237549)) (lf 6803665794982048) (lf 126583) (lf 216433)))) (node (node (node (node (lf 10756613) (lf 211867) (lf 10756613) (lf 10756613)) (lf 8386960926004366) (lf 106183) (lf 34559355577)) (node (node (lf 14317315498638) (lf 13213483680784) (lf 14317315498638) (lf 14317315498638)) (lf 8597930391455892) (lf 30718549) (lf 34560932593)) (node (node (lf 7751578088450188) (lf 12529507520546) (lf 7751578088450188) (lf 7751578088450188)) (lf 25685227163) (lf 24202299619360) (lf 217375)) (node (node (lf 84517) (lf 25791856674) (lf 84517) (lf 84517)) (lf 17062190623) (lf 15195754031) (lf 212301))) (node (node (node (lf 6044260869) (lf 24185956356) (lf 6044260869) (lf 6044260869)) (lf 15179471401) (lf 24418829) (lf 129661)) (node (node (lf 7390114327) (lf 12389920556056) (lf 7390114327) (lf 7390114327)) (lf 8739122741) (lf 16934844337302) (lf 34559353537)) (node (node (lf 7824008685366414) (lf 13217241782306) (lf 7824008685366414) (lf 7824008685366414)) (lf 8202770973) (lf 121577) (lf 220461)) (node (node (lf 48062119) (lf 27402475554) (lf 48062119) (lf 48062119)) (lf 34275683999) (lf 123505) (lf 214357))) (node (node (node (lf 27421384845) (lf 14177172233244) (lf 27421384845) (lf 27421384845)) (lf 32392961681) (lf 24944143) (lf 6886012574028586046)) (node (node (lf 29173822103) (lf 11840699515932) (lf 29173822103) (lf 29173822103)) (lf 8739115545) (lf 16801638989) (lf 198921)) (node (node (lf 13027785233) (lf 14179586563106) (lf 13027785233) (lf 13027785233)) (lf 25416264365) (lf 12604128897043494) (lf 214327)) (node (node (lf 48847019) (lf 33317496866) (lf 48847019) (lf 48847019)) (lf 25954185889) (lf 9023792384942256) (lf 204131))) (node (node (node (lf 54353551) (lf 22037508) (lf 54353551) (lf 54353551)) (lf 7933291059) (lf 32401366673) (lf 17347441249)) (node (node (lf 12489864717) (lf 11978407429150) (lf 12489864717) (lf 12489864717)) (lf 24877814425) (lf 17070595615) (lf 202007)) (node (node (lf 21650289297) (lf 17066620905506) (lf 21650289297) (lf 21650289297)) (lf 8740697647) (lf 25030561946188) (lf 222127)) (node (node (lf 8316454338906252) (lf 17488603052066) (lf 8316454338906252) (lf 8316454338906252)) (lf 9020487395008672) (lf 17076899383) (lf 199029))))) (node (node (node (node (node (lf 6661) (lf 215971) (lf 6661) (lf 6661)) (lf 5444222897855681574) (lf 11428727301) (lf 34156441270)) (node (node (lf 9573452042476556) (lf 33855390724) (lf 9573452042476556) (lf 9573452042476556)) (lf 48852147) (lf 30253882001) (lf 17346916977)) (node (node (lf 5119330266396239884) (lf 14039999595550) (lf 5119330266396239884) (lf 5119330266396239884)) (lf 33470902937) (lf 34284617423) (lf 214297)) (node (node (lf 30249665181) (lf 14180660309026) (lf 30249665181) (lf 30249665181)) (lf 17062723127) (lf 63298221) (lf 204103))) (node (node (node (lf 10760721) (lf 20427845636) (lf 10760721) (lf 10760721)) (lf 8737021485) (lf 15970888682692) (lf 9024343486083256)) (node (node (lf 11416121877) (lf 15412515324944) (lf 11416121877) (lf 11416121877)) (lf 5588619149531696150) (lf 11970670339852308) (lf 34560930497)) (node (node (lf 81439) (lf 14178781253666) (lf 81439) (lf 81439)) (lf 33737762475) (lf 30257558225) (lf 216361)) (node (node (lf 24338846373) (lf 17343110479906) (lf 24338846373) (lf 24338846373)) (lf 25954184879) (lf 17074802223) (lf 210255))) (node (node (node (lf 6047406597) (lf 27407194116) (lf 6047406597) (lf 6047406597)) (lf 15183667753) (lf 62235341) (lf 6849983638762731580)) (node (node (lf 41759383) (lf 14039194289176) (lf 41759383) (lf 41759383)) (lf 8739122713) (lf 56988313) (lf 9059872259817664)) (node (node (lf 13027786269) (lf 15416273426466) (lf 13027786269) (lf 13027786269)) (lf 16794286645) (lf 121541) (lf 219439)) (node (node (lf 24876765861) (lf 17344721098786) (lf 24876765861) (lf 24876765861)) (lf 8740696609) (lf 25305976986672) (lf 203103))) (node (node (node (lf 10611335695) (lf 20946892804) (lf 10611335695) (lf 10611335695)) (lf 32397157037) (lf 62759631) (lf 34560929519)) (node (node (lf 14868143221908) (lf 13764852204572) (lf 14868143221908) (lf 14868143221908)) (lf 24878344873) (lf 34016180941) (lf 203023)) (node (node (lf 13036175889) (lf 17065815596066) (lf 13036175889) (lf 13036175889)) (lf 25953659549) (lf 65393321) (lf 212283)) (node (node (lf 14645746189) (lf 17347405463586) (lf 14645746189) (lf 14645746189)) (lf 34544646841) (lf 16807930421) (lf 199021)))) (node (node (node (node (lf 77455) (lf 199555) (lf 77455) (lf 77455)) (lf 23802500775) (lf 101959) (lf 13238136269760568)) (node (node (lf 28097979023) (lf 10877013605392) (lf 28097979023) (lf 28097979023)) (lf 5552519983500118036) (lf 32401363601) (lf 17346912833)) (node (node (lf 21650287245) (lf 21233157150) (lf 21650287245) (lf 21650287245)) (lf 16524801587) (lf 58564255) (lf 197915)) (node (node (lf 30249665169) (lf 16517131430946) (lf 30249665169) (lf 30249665169)) (lf 8471211567) (lf 66443949) (lf 213321))) (node (node (node (lf 18147316867076) (lf 21233155076) (lf 18147316867076) (lf 18147316867076)) (lf 6589010449) (lf 40525) (lf 128635)) (node (node (lf 11422415381) (lf 17336668013584) (lf 11422415381) (lf 11422415381)) (lf 33200369319) (lf 111255) (lf 34560406257)) (node (node (lf 5155429569598862358) (lf 16515252375586) (lf 5155429569598862358) (lf 5155429569598862358)) (lf 8740173365) (lf 7931769028452512) (lf 199979)) (node (node (lf 24204365989) (lf 26865602594) (lf 24204365989) (lf 24204365989)) (lf 34276212399) (lf 34288819887) (lf 221519))) (node (node (node (lf 9434638162336260) (lf 26781700) (lf 9434638162336260) (lf 9434638162336260)) (lf 25950510765) (lf 58038925) (lf 9024618898766012)) (node (node (lf 48053911) (lf 20427850776) (lf 48053911) (lf 48053911)) (lf 16255315481) (lf 113245) (lf 208131)) (node (node (lf 8732818961) (lf 17340426115106) (lf 8732818961) (lf 8732818961)) (lf 8201198109) (lf 101029) (lf 212277)) (node (node (lf 15967659052196) (lf 16520352668706) (lf 15967659052196) (lf 15967659052196)) (lf 5769115597764849712) (lf 34557254321) (lf 213345))) (node (node (node (lf 41755279) (lf 23365960708) (lf 41755279) (lf 41755279)) (lf 32392958609) (lf 62758543) (lf 9024756338244798)) (node (node (lf 7926987291) (lf 15414125937692) (lf 7926987291) (lf 7926987291)) (lf 25952611993) (lf 33881701068) (lf 213265)) (node (node (lf 30241275549) (lf 13768073439266) (lf 30241275549) (lf 30241275549)) (lf 34007775901) (lf 33481396905) (lf 209815)) (node (node (lf 5408123594249619468) (lf 33855425570) (lf 5408123594249619468) (lf 5408123594249619468)) (lf 34544644785) (lf 65399477) (lf 211313)))) (node (node (node (node (lf 102055) (lf 215421) (lf 102055) (lf 102055)) (lf 32123999911) (lf 54366919) (lf 33485089465)) (node (node (lf 14315164081292) (lf 12388846814224) (lf 14315164081292) (lf 14315164081292)) (lf 8597930794902692) (lf 8459670569193616) (lf 17345856065)) (node (node (lf 29704403597) (lf 11842310131746) (lf 29704403597) (lf 29704403597)) (lf 5660817894048293930) (lf 13044070945) (lf 218397)) (node (node (lf 20003) (lf 13769684058146) (lf 20003) (lf 20003)) (lf 8470158879) (lf 122479) (lf 197963))) (node (node (node (lf 18151616032784) (lf 14179318126596) (lf 18151616032784) (lf 18151616032784)) (lf 15179472401) (lf 105037) (lf 66713851)) (node (node (lf 47263893) (lf 11565283689496) (lf 47263893) (lf 47263893)) (lf 8668436978551958) (lf 126663) (lf 34560402113)) (node (node (lf 7821947101064334) (lf 11980286482466) (lf 7821947101064334) (lf 7821947101064334)) (lf 8202775085) (lf 9022690721636512) (lf 215341)) (node (node (lf 13838868007) (lf 17069305270306) (lf 13838868007) (lf 13838868007)) (lf 34275686063) (lf 34154340014) (lf 205139))) (node (node (node (lf 27560059533) (lf 33855425540) (lf 27560059533) (lf 27560059533)) (lf 32392961705) (lf 29138503) (lf 17077952095)) (node (node (lf 78361) (lf 17475181233176) (lf 78361) (lf 78361)) (lf 7664325145) (lf 16802691661) (lf 220075)) (node (node (lf 8732817945) (lf 13217510218786) (lf 8732817945) (lf 8732817945)) (lf 25953662637) (lf 31247943) (lf 220469)) (node (node (lf 7931189803) (lf 30089979938) (lf 7931189803) (lf 7931189803)) (lf 5769115597495361568) (lf 8495820645179568) (lf 220075))) (node (node (node (lf 27829019279) (lf 26862437380) (lf 27829019279) (lf 27829019279)) (lf 8457467243090064) (lf 28105872017) (lf 17347443297)) (node (node (lf 48839835) (lf 17338278626332) (lf 48839835) (lf 48839835)) (lf 25952610985) (lf 17071128143) (lf 220433)) (node (node (lf 25946308241) (lf 15417347172386) (lf 25946308241) (lf 25946308241)) (lf 34006719133) (lf 16806894125) (lf 217409)) (node (node (lf 8316454742348964) (lf 17486992433186) (lf 8316454742348964) (lf 8316454742348964)) (lf 9020487664496816) (lf 17077431911) (lf 218023)))) (node (node (node (node (lf 19145221) (lf 215423) (lf 19145221) (lf 19145221)) (lf 8386960926002318) (lf 102985) (lf 33484550841)) (node (node (lf 14317315498636) (lf 13763241591824) (lf 14317315498636) (lf 14317315498636)) (lf 8597930794895508) (lf 24422933) (lf 34560932577)) (node (node (lf 7753502637241492) (lf 12804386476066) (lf 7753502637241492) (lf 7753502637241492)) (lf 25684698795) (lf 12393708112099360) (lf 218399)) (node (node (lf 7125357093) (lf 15418957791266) (lf 7125357093) (lf 7125357093)) (lf 25954186935) (lf 17075330639) (lf 215373))) (node (node (node (lf 10339228165) (lf 24454392836) (lf 10339228165) (lf 10339228165)) (lf 8737020433) (lf 28613133) (lf 16809507389)) (node (node (lf 37320405015) (lf 12527360033816) (lf 37320405015) (lf 37320405015)) (lf 7664855593) (lf 59093705) (lf 34559345345)) (node (node (lf 82465) (lf 13766999693346) (lf 82465) (lf 82465)) (lf 16793237037) (lf 125673) (lf 210223)) (node (node (lf 24473325735) (lf 15420568410146) (lf 24473325735) (lf 24473325735)) (lf 34275679903) (lf 15195757105) (lf 217429))) (node (node (node (lf 27425579149) (lf 14181198765114) (lf 27425579149) (lf 27425579149)) (lf 25950509737) (lf 29138447) (lf 6886012574028577854)) (node (node (lf 29173826201) (lf 11978138993692) (lf 29173826201) (lf 29173826201)) (lf 16257413673) (lf 12504570397) (lf 201993)) (node (node (lf 13036175901) (lf 23375928354) (lf 13036175901) (lf 13036175901)) (lf 34006726325) (lf 65397481) (lf 217399)) (node (node (lf 48848043) (lf 34124376098) (lf 48848043) (lf 48848043)) (lf 34544647865) (lf 125557) (lf 207203))) (node (node (node (lf 27829026447) (lf 30089954308) (lf 27829026447) (lf 27829026447)) (lf 21035958167074) (lf 30253882057) (lf 17347441217)) (node (node (lf 12498256413) (lf 12390725862430) (lf 12498256413) (lf 12498256413)) (lf 33468803753) (lf 24068753234974) (lf 205079)) (node (node (lf 25946307225) (lf 17341499861026) (lf 25946307225) (lf 25946307225)) (lf 8740697631) (lf 25028950530092) (lf 202053)) (node (lf 8316454742345868) (lf 100933) (lf 66974455) (lf 203659))))) (node (node (node (node (node (lf 10757) (lf 217465) (lf 10757) (lf 10757)) (lf 5444221935647476750) (lf 22276404709892) (lf 127609)) (node (node (lf 23794622093) (lf 34124350468) (lf 23794622093) (lf 23794622093)) (lf 92725) (lf 32401365649) (lf 17346916961)) (node (node (lf 21650290325) (lf 14177439073310) (lf 21650290325) (lf 21650290325)) (lf 33468797593) (lf 30257553055) (lf 217369)) (node (node (lf 25946305169) (lf 24449674274) (lf 25946305169) (lf 25946305169)) (lf 8740691487) (lf 34020383437) (lf 206151))) (node (node (node (lf 19149329) (lf 20964718596) (lf 19149329) (lf 19149329)) (lf 6589012497) (lf 15971962424516) (lf 8777846451450040)) (node (node (lf 11415071237) (lf 19354108944) (lf 11415071237) (lf 11415071237)) (lf 5588619561984085014) (lf 114393) (lf 34560926433)) (node (node (lf 4437323279) (lf 22570618914) (lf 4437323279) (lf 4437323279)) (lf 33737762459) (lf 34553052833) (lf 219433)) (node (node (lf 45437605) (lf 17480549957666) (lf 45437605) (lf 45437605)) (lf 25954184863) (lf 14925209135) (lf 215375))) (node (node (node (lf 10342373893) (lf 15420836846596) (lf 10342373893) (lf 10342373893)) (lf 15179469329) (lf 54893197) (lf 34560407261)) (node (node (lf 48050839) (lf 14176633766936) (lf 48050839) (lf 48050839)) (lf 16257413687) (lf 65385113) (lf 197891)) (node (node (lf 4437324305) (lf 23112210466) (lf 4437324305) (lf 4437324305)) (lf 8740166173) (lf 121509) (lf 220463)) (node (node (lf 12668050427044) (lf 17482160576546) (lf 12668050427044) (lf 12668050427044)) (lf 8740172321) (lf 25305976985648) (lf 207763))) (node (node (node (lf 10615529999) (lf 21215329284) (lf 10615529999) (lf 10615529999)) (lf 32392960657) (lf 54894223) (lf 34560925407)) (node (node (lf 14868145058454) (lf 14039731160092) (lf 14868145058454) (lf 14868145058454)) (lf 24878344857) (lf 30257027741) (lf 204047)) (node (node (lf 21650815641) (lf 17478134029346) (lf 21650815641) (lf 21650815641)) (lf 34007775925) (lf 61182633) (lf 215355)) (node (node (lf 5406433919755634700) (lf 17484844941346) (lf 5406433919755634700) (lf 5406433919755634700)) (lf 25953657505) (lf 25580319861300) (lf 203117)))) (node (node (node (node (lf 85647) (lf 201607) (lf 85647) (lf 85647)) (lf 25682075303) (lf 13845172807) (lf 25854794590264)) (node (node (lf 28093784717) (lf 11564209947664) (lf 28093784717) (lf 28093784717)) (lf 5552520258378024980) (lf 32405562001) (lf 17346904641)) (node (node (lf 25409436309) (lf 16513910195230) (lf 25409436309) (lf 25409436309)) (lf 16524801579) (lf 66961055) (lf 212253)) (node (node (lf 7894515137984664) (lf 17066889341986) (lf 7894515137984664) (lf 7894515137984664)) (lf 8471211551) (lf 62233261) (lf 214345))) (node (node (node (lf 18151611834372) (lf 17338547059716) (lf 18151611834372) (lf 18151611834372)) (lf 15179472425) (lf 86547532) (lf 17078482491)) (node (node (lf 11422411269) (lf 17474107491344) (lf 11422411269) (lf 11422411269)) (lf 6697699689188502) (lf 114375) (lf 34560406241)) (node (node (lf 5155429569598862350) (lf 17065010286626) (lf 5155429569598862350) (lf 5155429569598862350)) (lf 8740173357) (lf 9022690991124640) (lf 203051)) (node (node (lf 85543) (lf 15420031537186) (lf 85543) (lf 85543)) (lf 34276212383) (lf 32409231023) (lf 197971))) (node (node (node (lf 9434640309819908) (lf 30091558916) (lf 9434640309819908) (lf 9434640309819908)) (lf 23802501777) (lf 8318658068973708) (lf 8918858818762940)) (node (node (lf 81559) (lf 16513104888856) (lf 81559) (lf 81559)) (lf 8739121705) (lf 13043542605) (lf 213919)) (node (node (lf 13027786257) (lf 17477865592866) (lf 13027786257) (lf 13027786257)) (lf 16793233965) (lf 16799288625316) (lf 214325)) (node (node (lf 15967660888742) (lf 17070110579746) (lf 15967660888742) (lf 15967660888742)) (lf 5769115597764849696) (lf 34557239985) (lf 215393))) (node (node (node (lf 45949583) (lf 24172839940) (lf 45949583) (lf 45949583)) (lf 32397157009) (lf 8389164252630158) (lf 9024755801373886)) (node (node (lf 37864619035) (lf 20964721692) (lf 37864619035) (lf 37864619035)) (lf 24878338713) (lf 30122809500) (lf 215313)) (node (node (lf 21650813585) (lf 14042952394786) (lf 21650813585) (lf 21650813585)) (lf 25414687389) (lf 17074703667368) (lf 211265)) (node (node (lf 25412589197) (lf 34124385314) (lf 25412589197) (lf 25412589197)) (lf 34544644769) (lf 66448053) (lf 213361)))) (node (node (node (node (lf 26618702990) (lf 221565) (lf 26618702990) (lf 26618702990)) (lf 6697148857535630) (lf 54366919) (lf 34559356601)) (node (node (lf 14317311564940) (lf 12526286291984) (lf 14317311564940) (lf 14317311564940)) (lf 8597930794902676) (lf 173140) (lf 17343758913)) (node (node (lf 25408383629) (lf 11979749609506) (lf 25408383629) (lf 25408383629)) (lf 5660817756472759322) (lf 17339563553) (lf 220445)) (node (node (lf 22051) (lf 14044563013666) (lf 22051) (lf 22051)) (lf 17062194735) (lf 17075330663) (lf 203083))) (node (node (node (lf 72205) (lf 23112210436) (lf 72205) (lf 72205)) (lf 8737020457) (lf 28613189) (lf 66188986)) (node (node (lf 47265941) (lf 11840162645016) (lf 47265941) (lf 47265941)) (lf 8668436843023510) (lf 102039) (lf 34560393921)) (node (node (lf 7824008820896918) (lf 12392604915746) (lf 7824008820896918) (lf 7824008820896918)) (lf 8202775069) (lf 52771) (lf 216365)) (node (node (lf 45961895) (lf 17344184225826) (lf 45961895) (lf 45961895)) (lf 25683648159) (lf 32275012782) (lf 209235))) (node (node (node (lf 27560065677) (lf 34124385284) (lf 27560065677) (lf 27560065677)) (lf 25950510737) (lf 20745743) (lf 17076903519)) (node (node (lf 9855476777102356) (lf 10878624218140) (lf 9855476777102356) (lf 9855476777102356)) (lf 16255314473) (lf 13043538461) (lf 222127)) (node (node (lf 13027785241) (lf 13767268129826) (lf 13027785241) (lf 13027785241)) (lf 25953662621) (lf 31247911) (lf 210231)) (node (node (lf 20486200251938) (lf 26781730) (lf 20486200251938) (lf 20486200251938)) (lf 25954187953) (lf 9023792654426288) (lf 221537))) (node (node (node (lf 45956751) (lf 27400356868) (lf 45956751) (lf 45956751)) (lf 8457467242565776) (lf 32405562063) (lf 17347443265)) (node (node (lf 80413) (lf 11566088995870) (lf 80413) (lf 80413)) (lf 25952610969) (lf 13044063775) (lf 197911)) (node (node (lf 30241275537) (lf 24185956386) (lf 30241275537) (lf 30241275537)) (lf 97855) (lf 15195216429) (lf 219457)) (node (node (lf 8315629705185420) (lf 17350626701346) (lf 8315629705185420) (lf 8315629705185420)) (lf 9020487664496800) (lf 17077431863) (lf 219505)))) (node (node (node (node (lf 10760709) (lf 219519) (lf 10760709) (lf 10760709)) (lf 8386960790473870) (lf 44042587204) (lf 34559341241)) (node (node (lf 76309) (lf 14038120547344) (lf 76309) (lf 76309)) (lf 93751) (lf 30714437) (lf 34560932545)) (node (node (lf 7753502637241484) (lf 13216704909346) (lf 7753502637241484) (lf 7753502637241484)) (lf 33738815155) (lf 12393708112099360) (lf 211241)) (node (node (lf 6050564613) (lf 25796575266) (lf 6050564613) (lf 6050564613)) (lf 25954186927) (lf 17075330607) (lf 216397))) (node (node (node (lf 6047408653) (lf 24991265796) (lf 6047408653) (lf 6047408653)) (lf 15183667757) (lf 11688645605230604) (lf 16807942749)) (node (node (lf 37326699543) (lf 12802238989336) (lf 37326699543) (lf 37326699543)) (lf 7664855577) (lf 65389273) (lf 34557248193)) (node (node (lf 4437326361) (lf 14041878648866) (lf 4437326361) (lf 4437326361)) (lf 16793237021) (lf 119493) (lf 213295)) (node (node (lf 86569) (lf 27407194146) (lf 86569) (lf 86569)) (lf 8950050334534830) (lf 25305976986732) (lf 218453))) (node (node (node (lf 27425585293) (lf 15420836849742) (lf 27425585293) (lf 27425585293)) (lf 23801975441) (lf 11759152057322510) (lf 6886012574026480702)) (node (node (lf 12665898740884) (lf 12390457426972) (lf 12665898740884) (lf 12665898740884)) (lf 16257413657) (lf 16801638941) (lf 198925)) (node (node (lf 8732815889) (lf 15416541862946) (lf 8732815889) (lf 8732815889)) (lf 34006726317) (lf 63296201) (lf 219447)) (node (node (lf 88621) (lf 30091558946) (lf 88621) (lf 88621)) (lf 34544647857) (lf 16808995413) (lf 210279))) (node (node (node (lf 14179607584911) (lf 26756100) (lf 14179607584911) (lf 14179607584911)) (lf 25146780339) (lf 32401365705) (lf 17347437153)) (node (node (lf 5118202441940609036) (lf 12528165340190) (lf 5118202441940609036) (lf 5118202441940609036)) (lf 33468803737) (lf 59096783) (lf 208151)) (node (node (lf 30241274521) (lf 13218583964706) (lf 30241274521) (lf 30241274521)) (lf 17062723131) (lf 25030561142828) (lf 197959)) (node (lf 89647) (lf 11428729413) (lf 34290921143) (lf 211321))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f4c0da5a3418706181bd5f3c6ee1e957cb2dc8ba95f1c46e1a487a95f0c01e04b57bf05881bd56bcb8e56b879954ec8fe23988653ebc2ba1a18fae29055133e984625444faf54e8fad5eed5a22e157b726b8a455ecc8f624388655ebd5c22df57ab01f83cd5e9c5163a68c195e8c2ae26c8a395e7cf4a40d8f155e6c6d60fe579702897393cfcfa2369c87e3698f3d5e4c35e00b578f3ab8e015e2ca46514d45208257873e68a455e0c7021e5577f23b8906219577b1b387f55ddce9a148577302881395dbc4d204d576b006813540cc1e609a4f233fa8f2136ccdb240c576706694b95d8c2e609c575f1c2854d384cfaa384575b29a88c6297575734097532ce8b895d3d4723c8574b02a9739194c3b2194561758584115d1c36e10c554722e8b893a6d5463a6574305c854d5cfc87e37690263cd573b037849e04b54cf0ce86821484e475338e455cdc0a20494e1f0828e1e1e74e4b3fa8e49368cee63688e465ccc0120e0572f179972b06381cd5c9c9f228f97235688b895c7cdb23ef8ab55bccab65bc8b7d5c6cb325bd57172cb8b895c4c9ca29a570f00281095c2c70616387a55c1cd5e2748a695c0c9d632754d35348f495bfd49a1e754e7539854d5bec8fa23888655bdcab62e296f35348fbd5bbc8fa2738a695baccc25b9d41e3b756e323a890221956df23c890a21956db1d584395b5cb0a2ea56d30ba96615b3c2ee04d56cb403959e2e256c71ce85055b0c0a604e56bf2ea8bb63548b715aec0aa5adc4de24381395abc0aa5ab56b3240813a04d889600888495abc4c604e56ab03784ae541888e04d56a712896a30db839d5a7cdae30954df18394dd5a6c88221356972fe89755a4cbda315568f02981295a2d4420e05687273889d5a0c0aa12f812d59fc6820f3567b2d588dd59dc4da0e74e0b3688e0959cc8ea214566f35a8bb559ac72a10156675178a41598c4de23d813518ec3ea18e8509597c36e0e3565b069958d595ca9a212503340c8cc12c4cb12227565318381c9593cbfa314543f50f8c25592c74a15a564739983d5590cd6258fcbd2315563b1a0962158dcce22ec4e3338c90363e556330f5962f2e38e67399962b4098fdd589c68e588c7aa587d44a0f3561b3ff8eaf40d8ead158c73a13f8561585d58a38f4e7b39e9036398560324c8a4551ad46a0424e3b12a960136acdaa38e56133538b713dcc3b20fa4d9f3678f72252560f04d888e049560b0dc8399581c4a6580c36e0e550172cd8b8936bcdae40555ff26081cd57ec9d232855f703884d257cc31a23c813557bc60e07355eb1c38405579ca022954c171e9943e3054e2b36a8e29578c4da2ed55df309954a29155db05d8bf206b8c223848faa40455d70c695d31348139379cde63ea8fed54ed53a1e740eb23c831203a4eb74028eb5573c8f20c680eb03a8135572c10a571cdaa3794eff4068efd570d4ee3f855bf5628dd5401c84e2308855378cdde3788da236990063e8959956ecd2a30955b72b283a156ccb8a56bd59e3ba55ab2b38849569ca462e395a33e8959f3fa8fe5566cd22291959724d8c25564c6d20fe558f037837600b4e873698e85562d03639e55870c385da06f504336b9041544d5121e955830c394a955fcd2a1c387a555ecd0a2ef8c2555dc30e06f5573348956f5538a4155acd223c7d56a3088aa22aa8b8a3c7883d55ad0064038da23698fe23c895672e295632a9883d557cc26252955b40090263dc555727c8a41554ca46553cc22552d4ee3e755474099001550c6aa0ee553f0ec843554ecdae3bc55373488b8d54ccb8e54bcdae3fc552b40d8ffd548d52221155271b18539548ca7e214551f348951b2f18c25545c70634b87a5544cdaa3bb550f50a8e05542c9d62f5543b20c9439541c0de12b8125540cbf230854ff29194fb3bb94f73ea8fa553cc7a650f8c2153bd00a40154a33a194a21e954eb04988ce04e54e71e9949b5268ead538c5ee511c1d225681bd387d44638754df0c481cd536cb8a535ce7a534d0363f64f1f3c794cf4028fe12f5c6e62f58ca1532c3062428a69531c2da2848a5d530c8fe204884952fc4d60e754bb1d3856952dc60207354b33558a0229754af0d4853908dc24608d86c207a54ab263860a07354a71e58de2528cfea3ba549f2618841526d0363b7549708d82461ab81e9524d0263a6548f2b2948b2f68c4d521cc4e2a58399520c37215a547f22f8dd640d8f4951ecc2251dce4a51ccfea403546f2268c9d51acdda519d026399543f50f90053c9cfaa3c954635088cc1517cdae3eb545b34d8ba1515cfea378545338790263e6544f12a8ba9512ce66511d0263b85443391943f4028ee550ec98a211543736a8fa629154330ae85ba1ea542f4028e4550ad02638754271928c713b1d0363b154233e5941f40d903139bcda639b541b382900a3e754174028f1d504c6e20fe4b232c883f9503c43210e873e0ed540b2288865501c47e2e3540319783aa0f453ff11993fb2d08b89) (ReplayFast.packedGroup 6 0x3d84f433bd8f413cbcef63cb494b3ea894922fcfaa22f487f3ea887d2adcfea2ad4f4b3fa8f493d6d00a3d64f3b40d8f392adcfc22ad4f773f18ab529ccfba29c4f6f3ed8a713dacfb229c494b3df89493d8cf822524f5f3de89493d6cf76252492f3db892d3d5cf6a24b4f533d8892d3d3cf5e24b48bf3d588bd3d2cf5222f4f473d388bd3d0cf5a22f4f3b3d288bd21fcf4221f4f333ce887d3cbcf4621f485f3cc885d3cacf2e2174d9b3ca885d001cd9a0014d973658005364cd920014d8f3638005620c49662059370c5993554acbf254a56a312596a1628cbfa628557f0a8957d545c2a2545543334a9431532c30653254cf16794cd500c44a500592312e994d62cc31a648587306498715fcc5ee62c57e713197e55b4c2e25fc55cf03996d1530c4ae57345c72af94c1158c5c6158548f17e948d556cbc616c99665568c2565cc192658596f1d58265658c98a073530b2b3995a2048832212884e240898a4c2918d450d95a45054d7535840925bc95a25b884d657c94a21f99623dd492321989224a0995a657918e2c18ac2135996e578930965bcd524c297cb2c1890e5aa97c9657c4d61809356655995d65ac0c656f595f656995e43cd95a43c59672f1815225249232488865576c4ba4e6c34e0e84923425939a656918e2489309525d95a4e753570e38a820e7530b65690f200c9141248d282248908d4a0d95a4d54923134960e656939a036918e248857217585ea181816a4a080a6525888657452834a080424245283656939e348995a43c930a611920e05095d9248c4d2583928224855db0ab95d958ac59a5764f3721f8b8e58a8f35658d00a3ce54bb0dc98da52e80fd4e6d39a65690f24d5995f00e9141656c00229b90914e4c58255a508f42380024e459531b4994b02b83f94e6c6026548921425c86642580024e64923134839e65589226525957007960d654c86618084d258392830078a820e3506b41a80024a0594f0d286c60fe56c75b18565652c4d25db801e0e759471609501650d8e6219593f063958d64ec6ee33887f164dc90a26081ce07085ee05b80a653287da04e59331f687b2337592f0318109639c98a639592b35f903d649cae62e3592335f891e2985917008801e645541b50681ad3fcc97a3fc588b2fa9889647c19e5fb591b1818aca5a859175958395644c0de643c4be5cd47671d984e1642c06e04259072b1884d640c87208258ff2428a060368a5a22681290b6ca060b658fb2b098f70d38e3963cc4fe14d58ef029819207081ce17d816d5c0cc665c0419706585de07358e72af98e563ac35205b58e723f98d1637c37206985e2637839e638c95204498d9637cc02521c5e252158231789821636c37200b58d72b084aa38e8a8e2ed55e727295e5634c83221458cf1b698cb275824504cc91e04c50272f48a9d3b2d0263b254cb27394ca631c94e29858c33ba879562fc18a0b898ad264c99229555430fb95420fe503f2b08bb540bcef640b42db27382da2964fa729998562974cb33e9903e32c58bb35d8bb562dcbfa621cbd2310503309c874240c503f3ea903d52cc9820c58d56280988652c58b30be816207158af28798a55bbc30a5bb58ab28782ea629c75e09c58a3280897e25d589f1c28cfa2fb8cbb1e996e632e589b1d38271625c3560fe58932818271623cbda2a7588b2cb8cf23f9cfe62e258872218a65620c56a10b856e17283b2141587f25f8c5161ecc6632558772af8bb53a7d00a3a75873262883225d50bb0d390b961bc7561f9586b11a8b3e2e258671c285761e7586335c985f2ae8bb55e6cb1a5e6585b17e83a1615c8862195853219886a2178f2e3d9cffa3d9892d609ca1e1de827156fd70e56f8411597c49659750bf1c087a542ecac213083a13fcc8fa20c9521098c86215c858e16985ba49292e24c2939a21893960dc8d260648782218835242e839a0e381ca0738ace29e844205890f24d5803a45082de0c484a648382624ad90b613f870e3fc50bb0dc83520e3844206389562548982520856600b86ee108982613f81be0588ff242dc86240592b53fcc8623fb8ff23ea8ef63e98ef261390be42e90b60ae86621e8584f21898464e4984b26982ba291539b2189399611c8624745827108886204498254c2c8624c252e321892e1098c18e14c85661578162255896a073802e09881120c858433f68f163ff8b8a2a98aa260fc83e24f8c1160ec65e18955e324395e160dc2ca042583353e87a160bc3ba0fd582b4098f3621f582709880fd608cc02314581f2638c51606c4da04d58170b397bd604c36e03b8439603c87228c580b3ea8fa62905807005883d600c14608257ff11987a55fec36e03d84395fdc59a30854d3033846a22f94d22e257f306097ef1d580ee09c552b0da859a3efcab6308952a3ef561b5868c215fad61a15157e70c097715f8cd2a30857df2d28cc151ccd222e24fe73f9947230857db2b989aa56955a35688a455e7d79e22f57d71a487a1)) (q (ReplayFast.packedGroup 6 0x2e24133137813141ad14243c826265698522198916242928269d9096004800e0108046463924a260819264d8fb663b8fc607393324e7813a4b8857234984be2f1906a30986825dd5a7b56286923b787a169dc8660989142245928243c995a0108046463924a26098ee5ca586325f8d722ae986269a8ba212d8b7169aca023538a65305cbea1c58c15687cae63428f35683cd7a69a8a65450da0e6879141693c6966935787058978569cccf23f88b8969bcfa669ac9626955a6724189ca3598f8d38bc9be38b5a1f43c9a1e2195a635d38c25683da0e43c5a5f2728ca1692c906692484320c897a2048841696cc0225d5a573149a5329e8c49692c4d66925a4f26f8209692cb0664a5a472e28aa23085a432c184c240f544351087995b0c3065b05a3f135903d68ec5f25a45937064993568dc81223e943968cc90a0c696ad245c8122455a2f35f89060c68f8e22696b568ac09211f8aee3cd5a271808ace576568b16e83625a2957d688cf2e39d57730bd9771641cbde327585b0d49859098c262219584f2bb8da54e5c9862b185f259052b718390b93cfca462bc8f3d474c1ce42dc1ca0be816d423c60213583a1248c6e20fd426343c995a614908e47490964e589224cc8d2e641918e0059a1e45099ce4a0804649290b64e7826255a999e119847e61392b641a99130bd991142dc192263930a1838aca0bd81ca613816e3e88352616959e581844242d5a1f656803a00d92824929a1b20c9a17204898a57bcace213530b26395ed248d0f26569906463930a45099ce4a0804624892494c2d95a43c803a00d92824c2924967dc45e2e2553354c8e51641d0f2656804200c803e4a091424e89249611c98e20c881264157d319283b94e8c832204890256a520f2a083f9474d08e43c995a4e8827a67d918e66b928200e914224398464cc82ba0a891d25f4920d611c90e65384de4e99846036828a48359fb2688bbe36759f765682c20b182ae450933265391d138bcbbe1a58e2d5dec30e17b8d6a5de59f32aa8c11321c69232159b70b780da09c58c72ed8baa34d8b715e2c2f65b054970bd98c54e8d08e43c995a5258022171928267c99fa4cc804246393a265680424638b065e299b65ca99f566dc90e66d99f567fce863e859fb243995a5f299f567cd0f2525802217199f9525d08e43c995a67f949667c918e4cc9a164e8cce24e85a17525995a4cc99ae4a0890e5e2812e13699f55e2d95a61480a65e28156611578b614995a01b80a602a984641a89a61a3978962dc81a209802e3c4835e374840e102870e0355497243995a13797ca49293a600f918d4e9c30e04d53a334a8d1e34194964e893a62638aba62d5a132f794ad680c98e2ae9a01683d95a46380324505a0b5779a072688bbe53859ff67f90f1680cbd23568c923288c421b08bfa31c5397656939567fd9ae67ed28200e914167dc04649259f301099f162ecaba62e59f366b928167bc18a62b59df2b18972677896d678cace26299e20e859bb136898e18399ba0e889722a599e567ac3522f78b022a759e71838c4d3e0cbd23e059e32a6835205b896e07259df2a48c4d676c87a2e359d7300948d674c34e5e659cf204890250e59cb0c396a9671caca670c35258259bf0d39605668c6da66859b71368ac206499b604b81ba007967566ecaba136860e0e898ea07259b72b084da5788baa04b80220378b7233399b333289755f2c4de2c18ac25788baa3548b725f287de5a959af20c85c5577c93224f95dd66acbfa31059a713798b9668c9d6328599f3e88f9e3c894ee20f8aaa308599b34a893a2518a4655295b9527c83220488fe527588f0d4988d665cc462558c55664c94a4048c1d3bdcd0a3204e2f3bd8e2e0824e0738181ad5efc2f65ef598f0598539381cd9e381598b2758b110b6c9820b6598702a81393fac1920c481ce064831217f8fe9660c97e634594f0c0994d63fc2ee63f597f03682d204a597b064958165dc70210156db03b96d9659c17606b594f02996b5634c60635e8c512c4c0ae2c458c70299729532c90a5324b0f2c3903d330c9f2330578726385fe071572b24384da04e569b26994e3367978540dc5ba56e501f0be94e1406d69a634500b224888650e4ffb3448c253fac16e0704fd717f898e3124fc7064831217d81cd3f0cbea3084fbb1338bad3edc19253749131c09969210c9122af8841245c97a24588322114fb302886de0fe4fab3498c252b5cad62154f8f6318a693e1cabe24688492b6c9862b6884d3e0cd5a31549230c389213dfc18a09a4f7b255896a2134edb2609729001ceda0014dd33b68dd1371ceda3714dff3b68dfd217cf8e2174f0f3e38f0d3dbcf8e3e14f6b3f58f6d373cfd63734f0b3f58f09365cffa3654efb3fe8ef936ecffa36e4df73fe8df53a4cffa3a44f073fe8f053d4d01e3d44d934078d91396d01e3964f634068f693d3d01a3d34d9b4068d99363d01a3634e1b4068e1937bd01a37b4e574068e553bdcef6) (ReplayFast.packedGroup 6 0x6b89ee385d666385573b1108a6e0ca833200083fe114845e41b90660d399d249290524298d0e26c8a463e78eb65508a760e583a20dc857241e81761ca8541044c3c60008a6e427806e03880de007886641c801a04497ca5ce90a2114845e41b90660d38b1e4d587c60fe573b01b83c60008a6e427801a0c3904a04580e221980225ce57cb01b83c60008a6e427801a0c0904e0c3904a045827a036905a038995a27b80de41c886600880c257590a25cec5c65f29ae20159ab9575ca6e0009aae3a294f628d94732699099006ca6e00080e265680de41c886600680c25ad90a22d0973a6ab95d63a3904a54b8a6e00094aa51c90a55cec00229b80e221996b642880de41c8442114845e04e906e419888a0d39541575ca6e00080da4168296038995a21996b642880de41c8b4227b80c26ab8e8a3a08e8e53d942e54b95d604e888a2908a363388d1634890aa429909a2f489a6668904d575c00229b90a20ca832613484c66ae906e2e0838242c805617085aa42190a64e590750f1c06e29b80025b783c65ce80c203880de219995a41c9a42420831a57596b604e9aba42884426ab8e8250b9ac241299c615c85c268390a56b0d9362195a4329b800203790725b79a421108466115844a4289066425906d690ca6e00096de6b3905a03790721c380e2219908a6b08e823a1942e3ba9ade04e827a0c48306412905e41399c61e99ad64198ce241b9a4237190a16b7d08a3a3952e3a0942e29b80020379072038995a21996de0ca83260449af64289ade13690a66ae9afb16e83816bdcb426b68b856b9c97a20488556b6ca6e0008d2634690a66b690a95ceca6e000806e5b79ace416812e04a844209e831a0c48306420904a413905e6b9906e5ce84be13390726ae90a21c38dc63ba9aeb39299c5371ca6e000879637187a6195869619886864298ce234090aa41f90762f69aea4155ae701b96de04a8306413800229b831a420812e11083c66b95a9f6a783ed6bcc97e5c15aef35b89d22985aeb3198b1a3255ae70259ad66b08ced6b8ca6e00090856b7d6de2188b066185a0f25f96de6835adb2728a696b0ce6a398942e5629ac16b5c32e0c9868e0f44fd32ca8b3e2378a0a4154dc734985be1e94d9b2188ced0f1c3c621e8cee01b8afb5b78a6e00090820c696b65ab906e42c8d6e2728f8d0f1c87a5b7806e0408a6e00083c60278dbe3718fd22be8afe366848a11990666b29071366cd1a3668cee6b4d6de29b800241b9ad23a3952e5ce9ad56b4ca6e0009ac2394952e6b49ad74ff90716b4d6de5ce5aaf0cb832a6ab49671a587a90f1c87a33b806e0f189663928e866b05acf03682ee04a5acb03784a604b5ac70cb832a6af5ac3218800243c96de29b832e0ca908a04a812e0c482ee4179062671906612990726afc70e0348405671c32a0c98381422ca6e0cb832a00080c203780da41c95ea4184cef29b800242249673ba83c60f2806e25996de29b800233b99c604a80de03690621c3907133bc57233b99c70c4905f15c8a6e000904a16f85a216d858a429907641999c641e4cef5b78cee4175abb29b80024194cef5b78cee33887a20a48a6e000904a26081920734cef29b80023e389ce272905241382861e88cee34490562808a6625f90a5413ca6e000904d414ca6e00090a9259c8623ba83c60f296de00089661e68796338827a3e389ce0aa89823e98a062808fea41890560a18cfa41449673ba83c60f2896609e87aa33882ee1bb90621c387161c186fa4158a0229b800242b907241f8cd63378b5a31990b142bca6e0008c0641e49670f183ca01b89666ae90ae4155abb3538d3a42cca6e00090aa2ba90a142bd6de1c5905f41880da04a49672188eea5b78f8e27389ca25987aa1bb96de41780da0679891417ca6e000905e4158a02299897e4298d1242a506329b8002416505f33b8716417505729b800242b49675b780020aa89823e98a06280896604a81c207380de05b85ce41582861c3871642c5057415870a41842ab29b800241282aa4134a6b25f8d5e29a561b0ca83321639a962fb961965dc32e0ca99756adce4e39494f636b95996acc32e0c98aee0f55aaf2d0840d58cc4820cb83262bb808658c4e9b2f18c263a69aab0c9833205485196a9d01a2199aa325d88c62145a9f1af83b96a6d01a21488ea2195a971c28bee1515a930b081ad03ec0fa1d582716a3c0ce0ca832e1035a8b3488a456a1c6da1b580bd3ddcf263dd5a8324384de2c198b969fc90e5f2576717583725d95a7723e8855549c35654956771a783d90d2c5ea0d2952506cc1b200b4dfb2b09675373cdce37e5953086889d63bc6e632855e71ba8ca156dc4c263e9a425848ba94e7cb1e12e834e65453330d483a14b8c37217283994a0c91e2b084da2988136353801e03783962dc8a8e2ea524b18195b5463c9b6687514325f8d72315506b25f95e5098d95a450826241a8312219918e245928201090f1425cac20d3812e0078395391ce46))) (q (q (ReplayFast.packedGroup 6 0x41354730008a6e0f1909e0b18056419806e049935634b86ee10e842e2ca9b4241e86f21c1907e41883b20b4906e4139b1251c8a456d0c00229b80566d090656d1d95a29b80022d09b361c0907a6d0c5e217290a66cfd0766cece9a4265b370cb832a6af5b3329b832e0ca80020db837241c907a2d087026afd4a21024b9334b88622e441b302683c60008a6e427809642881124208d2e01b940221880e253a8cee04b827a21e88762308a463e8959e06c8b8d625c34e575c60e0e841b329b8002119848a41c90660db81b24d5540334b8a6e0008866656940204b8126222827a0bd82de413905a27b8a423e8945e3a18ef257590726029832122847e419906e0db834e4d583ee15c83b21e786fa41f583329b80021ea87a215c86ee1c1907a64f818e0dd896a15a580b29b8002195868e1a1906e6259075575c32e0ca84666af540334b8a6e0cb832a00080c203780da41c905a119870e10182a227b980a3a24dab0d383f9026c3c60008a6e4278096044908236a904a026880e21980e2500883654cca6e000819226390a616e858e41998da41e54030f1800229b909e044908202590a236a904a026880e33b887621e85721108d2e06481ce09e95a5203c572110800229b90a234b8862656880e41c84a61279aba41b85ba1678586429907641e993e06383765ef904e0ae868e3be82de41689ee426896a269856a28f86ee60c4efb254972d203c862656800229b90a234b93fe2d0844234b832e0ca8fee3f694f65629aae10288b6107c78a290409b29b800236a904a11083c6427811242080964288d2e01b8326575827a0ae82a24139062036818204a96e26b8809a21888c62308cee09a827200b887a07886ee107907e41c880e41b84be6ae8dc354c99c5203c65e500944a1e6409b0f1800229b909e1108d2e0408866656886a0268dc236e8efa016886a00099c63938e523c994f654b8b8a22a88b220f8a3224c880d6cbcac66a655d70008a6e57590922188cee21d887a11083c6427811242080964288d2e56955d729b8002044908202590a26cb95d64195b2f11083c60008a6e4278d2e0ca83260e08e52392952e3ba8b8e4ff87aa41c83ca127906d36ac4420f1800229b909e044908202590a234b81aa0b1905e36a886243c95d66ae9b2b0ca83260e08e4e39494f654b8a4222c8b89575c3c60008a6e427844234b84be129906e41c8b426c48a4222d9aae3a38e8654b8eea5755b133e8945e5678ef2575cb860f287a936ac00229b811242083c642782c611080964288d2e2e4ccee21e887656941f303888ea20b952225388dd025c00229b811242083c6427806e5ec81f22198cee038887604b812a11084ce13684b609e906e6ae9072025904e0bd82d2412905e4168056421882e548898642981f734a94fe55f41f35ec800229b811242083c6427806e21890f22c18b9204b813a03080de036827a41c905a27b870e6c4904a5e2904e5759aba115908a3a28e8653d8daa3ba825e07d81f228f94326c8cce261790a5575ca6e00097b204b80de41c909640f906e338844a5755b1329b80025ec806e2e4812e03790720449082036905a1c3886243c83c642789ee04e827a03099ae6b88b060cb832a01590662b0903e2ea8ce22ca8a4267f84152e4c3c60008a6e427886201b99ae6b897b2044908211084ce13684b641b9aba41c9b122e58b922dc9b226c9c0564125b23218800243c8a6e5758d2a34790a642a8bd26c7c98e66a5b1329b800212d90721369aba133906e110886243c99ae6b88b065ec805641295d63388d2a2e88aba42955d75758e863ba8e8a53d8a6e0009af604a80da41682a26c0c9ee2905af729b800209e82de0bd905a413870e1a387a1575d08a6b1812a0b79061044c00229b806e04495d642897b2137812d683cb6241559ef0349aad575c1120f1800229b909e01b9af667b812e04a84c612b827a0ba830241b9072416904e0258cee21890f227b80d257548bf22f8e8967bd9ee15c800229b811201b9a0e412830e04984c641b84d26ae950641c9af60f1909e511819242695824298d2216b9076058904e02589a633b886243c8b422e28fee3f694f65628a3222d9aad67bc00229b811201b9a0e412830e04984d26ae950641c9af60f1909e0ca832667b8cee21e8382394952e2e38d224299adf06494a967bc30e0ca8326000886243c8b420e08e3e394958a54b9aae2e280d233f906267b9055683dade6c081120f1800229b909e01b84d2049827a0ba8302416904e68390726c49b1b41e9b1717583724d55b1329b832a0cc800205d872a6c3c5423af8e126c2c1ae6c1c14a4265b0329b800215c9ad641984d24d5837241e9aff166857e42990760d492496bdc1120f1800229b909e01b844204b812609e82ea0c38302416904a413973a41c9a0e6b7daba6b5dace23a9a416b3c8662409a430159ae1683c27a29b80020db935615c85ea1ed8606175907610e90a641e81462328d2205d97cb6569667) (ReplayFast.packedGroup 6 0x1a180a2413563b09e81160008a6e0479082092907a587825642890721ea879634b870e42782ee418563729b800219586821a4865e41d963642a561f095809629b832e0c980023ba8e6e58784be41b83d60f38dc642c8656197907658dcbde41f835217284fe14a561f3ba8e864228eee38a959e39b800229b82564288372025935604b85e217785ca429904a41d8d26371906e5a080a233b904e2e381461a19901371c32e0c9967d095c3720258a6e0cb83260008ac21368dfa6bf83961728a8e0d3907640f906e3389639092c00229b811e420811609e90720ca83321c0824a0c182d20bd909e416904a41781761508eae3b7957e54590a64288aba1369635092c00229b811e4209072025832e0c9904e09290a2095905e6bf831212f909e41b8d2e6bd868e58742570008a6e09290a2413907204790821c0811609e832e0ca8332371904a0c482de427905a5458d2e3ba8eee3b981b23a194f63ad90921018542218825633b89ae28f4dc729b800241c87020cb832a0c78eea3a1908a22e840a4248b2a2cf88366e5431f29b80021e58dc61a3906d092ca6e000907204790821c0811609e832a0cc8ac21369afe58d8542092909e5b383124168176412424b29b800241c811e42087021369afe09e81162b0909a413809609290620b7904a05297c23388d1e0c7903d5f0ca6e00087a66cd8eee2ca8e2a2ea9a4e0c7cb0242a424b289832a0cc800229b811e42084da6bf90721c0827a0458ac258d824a0c799ba4298d2a6a59b3606c90562ca909228580e2599c83623756370cb832a3ae8eae3a18ede10287a62ca9635047c11609e8a6e00090720c6830e0c082ea134909e412904e4169b1641e81761ca811e1c8ca6e0ca8332000857217a854241d8ebe051857f38481ad047ca6e00090721349b1641e872a05d811e413832a0cc9356007812e15f90a61669b0d15fc1764138a6e000924a0d4834e41d80be051857e21897c9047d04e1348a6e00090720258ce23ac90a23458d2204790aa42986ee1c886061fa86b241f4eb31348ac268f8a8e2c18b0a0e580be5f0411f3388a6e0cb832a0c983320008d163488cfe42a90a64158bd249286062b28c460d4834e2f98bfe41d906e41e869a05d8eb1045ca6e0009072025832e0ca83260cc97b25b7812204790a242781163388d2e3458d2233f908242a90a6415830e0c082ea6748bd249286062b2904a413905a41b8c460d48be62ff907641e869a05d872a3acc5520f394663ac41170008a6e5b7909e5ec90a2045812209e907259990826bf9ba641882d20b7904e4129bae1c0907a0dc819a4d5802e2309b456ebca6e00087a66cd8eee2d094f64249b9e2915bab26b8ced6e9ca6e000870e06c87a64248eee21894f633b9ba34269b9b2678a456bfca6e00085724d5837241e858e15d90a641d93332b29331599c00229b96de4278116048827a41c832a0cc830e0c082ea412904e4169b9a599837241e81761ca9ba26bf85416e8c00229b96de42790723ae8ebe3a194f622e8a460989b9f26b8d99599ca6e000935600b857217585ea230907a41d995a05d81465995b9b29b8002416904a009935615c85d617a907a41d872a5e390996e5c87641559ff67f8a456e4c75e33756cf03696cd6e3c31257f4dcf1c0832a0cc958a3ab997622e85420358dce05e578f0ca833205d8152150978e06b5b8b3938e5253d952e29188722e3441f2d08d2e1198e464ff8fee3f694f65629b5210788b96e1c18a4c25b830309aad6dfcb420cb83260f58e7654b8b816dec9fe29948bb0cb832a10188ba1025b770cb83262bc83d506ec1ba25d5b7327c829628e5b6f25e90056dac97e3518c516d9c2c62914e4739180996d7cb420cb83266d75b6325c9a556d7caea0f58e7654b8b856d6cbde2a754376ac89ae50d8e716d5cd226ca4e1738581ad5a7d69e39448572b18855535c32e0ca94d62e15b530cb832a22c88b61035ab71c09b35061c5de0614e336ad8099096c9f25558e320965b4f33887e9555ccfe5555b4b3a184156d0cd061c49b35528c18e5ef4f4f03784b604b4b9311581b121dca1623743c73e78eb615041b31c394a26b141131779481026c32a0c9848a0e040970f1806e0408a6e000909e044908202590a234b809a06c904a41782c62e48466122847e41c906641b80de0db9aca0d381260e58a762b283ee0fe90a60ec865641f8876219995a21a809e36f98822908a4627b8f4e41889a60b4904d620c36e29b80023e7945e53b8ef2308879e2f986ee1be86f2418907a066988121dc86223297fa33b86ee21d94fe1e74b930f1800229b909e06c904a0449082417809a02590a201b8b9251c9092038812d51cc2c634b8a6e0009b2a4199b3251c9355215c98621554732288a6e0009aca6d190712e4c3c60008a6e42781b2412811242082c6417809a02590a234b806e5b89ae201590662e4995a6cc93566d19072037812651c87a63bb94f62908a4627b90620b4909a6c4c9a6)) (q (ReplayFast.packedGroup 6 0x3fb8fde53d946628c8a4207e83cd15bd09e6b09049092cbfe15b411f047886265697b20458a6e0009072025832e0c9824a583812a13784ce029908241b904e321868e41883ce398958a22e86ee1c0871241e90560668a1e09c424b0929aba04788626568b0629b800241c80960cb832603080da4168cce13784ce420906e6b18c863a08e7e413942e51999ee0f38dc6429869241d90aa3569509333c24a6ae811e218995a2c197b20458a6e0009072025832e0ca813a02a80a641b904e32190826a090a659e867729b832e0ca83260008e8239f942e51983820f38572165865619d87e641e873a41f4c870cb83266b1868e39f94660f3424b04788626568b065ec811629b800241c8ac21369a7e5ca95e22ea8136420889a3388b7233380da6bf9282416909e0a881b1047d7b20458a6e0008866038811e6069065047c8660388cee5ec811629b800241c8102617904a598813604a908213380be3219ae2047823209257cb41690370a89ba5092ca6e000909a06487fe40d81c1047c86629b8002617904a3219ae2669909e03881165ec812a04d84ce02f906e5989082025811e092503720d81922288a6e0cb8002263894e42988de67b8b2a3938e3e3c9958a62d883d321d7b220b8bd72629521092ccee2198a6e0008c8642997ca2f58e7209290522bc967e21f424b2ae8b022f48ba2328824a3244bd729b832e0c980020f58dc66dd8ae241d8bd642a4c8729b832e0c9800267b8e42394946636b83d60f39b7640d8ae219590aa2ee8ca1047c00229b99a6427886603881165ec985e412812a04d84ce02f906e598908233b9072025832e0c98c860f38dc66dd8656197907642a907e0588d5a08e90a607885ba41682a20474c8733b8ce229b832e0ca800239c8e6a3988e7653d942e562902e67b90a65f28d5a3508a3241490562bc8c861c48caa10259ef0ca83266be59a721980e204597b229b8002617904a04a813613380be41b96624208cee025832a0c995fa39a942e6698f8e35c9afa42959a708c8192640c98207055fb29b832e0c980020f583ce3719b762b886561a3907642a95fa413585f5ec88660008a6e617909e61e9a4157ecbde35995f961ec82e61dc97a548585f21980e20458a6e0009072015908607c96622ca8b5642090560b185b66d057cb33b8a6e0008ed32679099092c6c22d58c71047c866038811629b800241c96624208d2a6e9411729b800204790820c3904a0459aba09285c24298ed22199ace01590865f0c8122154ed329b800204790820c3904a0459aba09285c23b490a559fc7fe4264fbb2618ed720b9521092c1166ae832a0c9838229b800204790820c6909e0ba905a0459aba09e90720cb832a3938e3e53d958a09290a63b590a25ec84de3ee88666568b06034967b22e840e1cd8b2a4158d522eb4fbb5ec8a6e000811e4208302413831a427827a21880e233b89ae2918a3633d89e6415883659e4ed76d58d2209888626e28ced092ce3e5628e425198a6e000811e420830e41282ea41681166ae907209290a267b82623b4c056095d0862b1898620b9a99092c09629b832e0c980025ec8aba6698ae22c283d641b411f0459aba09e8a6e0009072047906e3ee8ed2092870e41882ee0b4909e41382563928eea1ea9432338967e34b90a642897b2133985d095ced2095424b3b48fba09e87960928ee93b4cfba0008a6e047906e0459aba09e9072025832e0cc857241785ba161859e0c482de0bd90a641e9076427905a41383562f6870e58e907e07686263b48ed63a18e2a22e82066e7909158ec4fe1ad85293eec00229b811e41b81166ae86563ee857241785ba161859e0bd90a641e907641383562f6866214a84fe41f4fbb0008a6e047906e5f0824a3ee8eea58e90855f0c65629b800241c87021c386f641e906241f82d20b7904e1a1869641d90aa0d58bde13f816614d563b5b8800229b811e41b827a1e997c2338967e42884ce61d4fbb0928eea0008a6e047906e0459aba09e90720cb832a0958e3e562963a10287a62ca8ce259f97c242897b23ee57c309e87a629b800234b909e0c18312413831e412567f29b80022c28b1a4288d1a414563b29b800241c870e41882de6c9561f1c49055095c1166719ab9092c1166ba9ab9047c27a29b800241c811e195868e1a08692197904e41d90aa41f83060b482f62f7909e416905e6e98a6e0008ce234b8d0642890562c09879047c1166ae827a29b800241c80960cb83260f38e6e3ba811e1ea8796338870e1bd8712418907e41582ee0b482de427904a34b8d1e34a805642890aa42990865ec8b022f48c662158c9220489dd047ce6e3ba8e6256281166ae8a6e000907241785ba0c482de6bd90a6427905a3388d1e3418d2e6b190aa41590a24248b022d597b22ae8ba1045c27a29b800241c81160479082092907a09590a2587967e58e905e6bf831212f909e41b8d2e6bd567f0dc8a6e000865658d906e0d384be4d583961728a7641d83fa) (ReplayFast.packedGroup 6 0x42985ba0e08e4238f8e52519958a54b908a4ff90922188cee6ac906e028812907ed6de046801a0008a6e04790a241c809606c8cee21880a66569b5e6b441b3043801a1e0811e045886a21980e204a813602884e1046c01a0008a6e04790a20458d2e3468d2642790aa42996de6bc410f006800229b811e428811604681fa0438d2e3468d2642790aa6bc90a5043c10e33b800229b811e42880960458866038811a643906e6ac8e7253d8256427823606c425707e810e33b800229b811e42880960458866038811a643906e6ac8e7654b8aee41c8b8620d8fd108dc00229b811e428810e33b80960458866038811a643906e6ac8e7654b8aee07e812a00690720a882c62e190624128b3e0609056288953609a90a6084860e06f41fb0438cee0008a6e04790a2025811621980e2046990e41b9ab239d952e39c94f62bb801a5b7909e34b953642981b20a882c64189b8641241b329b80026e8411b0438866038801a0008a6e04790a20459072413811a41b84be04d9afe5b788c64278d2e0ae9bae40d86ee1c0906241e819a09c411b413810e21980e233b801a0008a6e04790a204580960ef80be04a96de4278d2e0ae9435043c01a0458a6e00090720258862656811a043960e04e80da02a80a6416906e321904d043c862656801a047811629b800241c80960cb832612f906e07e80da422810e4168e7e32194664138dc60f583ce41d8ae242c86562f789d608d8ca20588ce2412905e0a481b107ec11a218995a006800229b811641c80960cb832604a80a64138c861a390620f38e6256288ba1bb870241e8372066802e2578271046c00229b811e4289072218995a2d0801a04580960cb83265b7909e34b81fa04684be41b8266095904e0ae9625099c01a047880e417425729b800240d9062099904a0b19b361c082560669079099ca6e000818209588ba39f9466371907617d9815095ca6e00086ee1bd8266078907d07ec00229b811e428801a5b7909e34b811641c960e6bf80da5f2401b0458a6e000908207e8256029856e41984d2574960e5b7801a427456f29b800215b90a6095908259890865b897c115bc1fa0008a6e0ca8326528800229b811e428907209588626568b4207e80a6394952e2e08b8a2be8d22427425733b886607e800229b908204790a204580960ca832615b9aba59f906e6ac8e6a50b825642994a30e0857216585c216b907a41294a241d425729b8002598825559fc4c6542c0a253a456f21980e233b81fa0008a6e420811e428811641c809613495f6643909e41b9ab22bb8e7654b9536429924a1818aca2a5856e2e18b3e4158d4a66546772558c4515bca6e0008ce234587f61b690a907ec00229b908204790a20459072025904e07e8e8a39f8e8e53d946654b856e2198cee0389ab241b84c657c813642788c626b8676419967e4298d222e28a462cf82ae0a29056412906206098a519dc1164a09ae20008a6e5429662429456f0008a6e42081fa39f946604580960cb832619d856e131810e41b801a0f58afa42746770008a6e04790a241c88626568b4207e8e8e54b8e7e519904e04580960cb832658384c641b83d60f390b22b886561a690762f7867642196e204a889a3288ce22e246770c9832e39f9466025800229b84c641b83ce19584d26ae811e42890722d08e8e54b8e8250b811659899c64298b8a15c85963388cf21fb907a1d4905515bc00229b811e4289072218995a2d081fa3a3952e3a08eb6036801e416972a6ae86766b896624298b8a0158d2215b467729b800241c81fa3a08eb600780da416972a6ae904e04580965b896b25ab8ac641b8676429572b29b832a0cc80026c5935641e8572180872a412817615041fb0008a6e04790a2045907207e9066134972a218960e6e099595caca6e000811607e906659f90a6134811e428886633b80e257d94ea5db909e02f88c6348972a15c860217a9b3e412572b0d38a6e00090720cb832a576935629d80265ca87e60fa86ee0ee840a1d18b3e415572b4138a6e00086d61aa905207997da09a828a416567f134924a1818aca0d3839e007995602f812507eca6e00081fa4299662421967b5b88fba21588122194d9b3668261598c00229b805665e904907ed04e07e8262542c86233b800229b811e42881164a09ae2038904e41c809654284c657c909e26b8d225988ae642a86d659e8b8a2cf905634f87f21fd875e15c905a671828a6e2567b3488a6e0008fee3f894f650b8a46671828a15c859641887e61d39079598c9ae29b800259f8f35542ccee0008a6e04790a2045809641b80be6ac8aee04a8e765b7952e54d909d4a0c0e221896e204d812a13180bd07ec00229b811e428811641c80960cb832a0c9885a2d09aae6d48cee030960e131906e6df8ae242c81fa42196e204a889a673904a17083823908e52519952e0f38b8a195869a3389076333cbde32841fb0008a6e04790a241c8b4222880960cb8326015904a6b0909e3488b8a)))) (q (q (q (ReplayFast.packedGroup 6 0xc980025d28896029906e215904e11b868e42983ce512943104cc13209e800229b811e427810e420801a03784b65ec80960cb8326015904a0b782f604b905a41382362188b065d2995a41b89ee11b868e0f38e7239a94f650b8a4267b9b2108dd04e29b80022198cee02f8b5e26b8b0a0088baa3388a822ae8a46429945e16e8ef208d879e195866207483e908dca6e00086ee1be8436074c3b241f413300680de12d97b204d411f00680de12d97b20478b5e008813600680de29b80020c48a4e41288de015882e421411f0008a6e5ec8866047831241280564218abe6b9411f00680de12d960d043c10e2198a6e000801a12d97b203793a64128056045d9ae421410f29b800200684b65ec80de4e9904a2d7810e2c28baa2af9a41043d7b200684b621880de043830204d410f00680de12d97b202f812d008cbae29d8bb1006ca6e00090720068442008810e2188116338811e42796de07490a208d9aba1158446420906e0c68b0a04c8bb62eb80a22a08a7a23598b22789a860fa87f232586460ee42370008a6e07490a2047909e5b78116338810e006844241c95f640f90822c2844a41b41d30008a6e047909e043801a41c8466117908257d9065047c116006844229b800241c81d2419811e42884661148d22420906e429834e492411f04790560008a6e07490660458ce2043801a11097b22b08b562ec411f0008a6e07490660458cfe34190a20479081074c116338810e006844229b800241c8456111845e420906e4288b0a5ec8bae62e8b564298cf641541170438022006844229b800241c81161158446117908241b90a22c297b262e93a6429904a074909e01590862af81f220b884a57397e62ed8b561fe909a416904e35a9056269814a41481fb6dc99fa3e641d329b800200690720458456420844200895f204341170438022006844229b800241c832a0cc906604590a25ec8ac204d812e09e811e420844a6bf906e2c2834e028903e2ea83964138b560dc905641e8712074909e35c8d6642990526a586965bf41d30008a6e4198116428811e42090720438ac25ec801a110844a41b8b0a2ea8b564158712008812e028904e42e9afe04d81d20b785f6416907627c8fad074c10e2188cee008801a110800229b906604590a25ec812e41c811e420844a41b80a241389ae2b08b0a2ea8b56415834e0e5837241e9afe0ca833241281d24299a963af94f66d941d329b800204590a22b0801a11090720479082112906e0d38396009810e5ec8b0a2ea88d6234903e42e8c3e30b8975047c02200684425ec812e04d810e21883023ac80be1f790b9045c10e008801a1108a6e00090721198452420906e57c909e04580a2413811e09e82ae0a2976e4129062231818240c411f043886233b800229b8022006844241c846642095f2427845241b8116028904e26b834e49290a66c5907a04792826b88a463e78f9a53b81d218095da0e38a7629e802606f813e42689de05b87fe67e86c642a87e60fa852a327863e0ee41d329b8002412859a3098bba42681663a6834a41d411f29b800241c832a0cc830e0ba904a4168176166872a0f18a45046ceb63e74117043800229b8022006844241c846642095f2427812609e830e0c082ea412904e5ce9059043c022006844229b800241c88660439082045906669f960e428827a0c6830e0c082ea114909e412904e416906e02a9739045c00229b88660439082006844241c8446117906e4288b0a02a97b25508a825af40230068a6e00090720388022219810e42081166ae8446117906e42896ba171830e6c99ae1045c00229b80e2219810e42080da416995a00780c2006844241c832e0ca9b1669f972a41e90a23ae872a2d09b49043c01a1108a6e0009072119844a11590a241b90665ec80aa425401b29b800241c8096006810e6ae811a413811607480e2036908a656905a3a1870e32182863ba87a241b8b921a1866215c85ba161907641f90a641e8bda0d59639045c01a0008a6e04790a20458ce234b8d2642790a65b79ada25f9b7a21941d3046904e0439aba00687820008a6e04790a2045832a0c981d242196e204a813613880aa2198cee61e8fba42790a60ae85ba6e28381074c1fa394952e0008a6e04790a20748b8907ec10e6ae800229b811e428801a045809a67b905e16190a641e972e3be9531074c00229b811e42890722d090922188cee046904e0068e4e3948f2654b8b8e21b81b242796de3f4881a20f41b30ae9b89046c10e6ae801a0008a6e04790a20459072040811a07e909e06c841e424886203888c633b81d239199c640d8b3e38f9b8a41890560b1819e37382721dd9079074c00229b9072006811e42881fa427810e6ae81b2107909223080e20458572417859e54c81d2058907506cc00229b81fa427811a0439aba006811e428811641c81b233b8862029995a04e8b420998e4507ec11a0439aba006800229b811e428811641c80960ca83265b781fa42a9af2) (ReplayFast.packedGroup 6 0x46904a00699ca21980de4e988c65b4905a07c909e0c3967e413828a230993e41e88ca04390a2051843210d9746009875a6ae905627c958242985962fb9571051ca6e000811a412830e00699ca219967e41380de4e988c65b4905a07688c264f907a1c781f2427828a33b89ae541832e0cc83de05190561d687e61fc85ee3389076291866e3e68eca189414729b8002046904a00699ca21980de4e988c65b4905a07688c264f907a1c781f2427828a33b89ae0c3810e4288096555825a3e6817250a802e081842619b87e617b9075046c01a0378a6e000811a15c81aa417908212b81fe6ae859241e83761d2843a04385c242985aa41d842e0518b662188cee232905604b813609e83020ba823602f905a1c981d1051cbfe352856205187e908dc00229b801a03781aa046905e42081f242784ae15c81fe6ae859241e83761d2842e10e810e428886a21988ca2d888d204b8136415802e0c082ea05c904e02f905a09683b2076907d07fc01a047c36e4d5411b00680de000810e29b90a20ca8332047907a046886633b81fe420823641984a60db831e0f185423af82aa5b7909e34b82ed0aac32a29b8002047907a0cc801a046886607f908208d9066129831e037836e0f185423ab8ede3af94f633b810e4289aca04d827a0aa909e34b9b661e989ae11f904e028906d0f1c17220d802d0c7c6ee1c29a0e5fe42ef29b800253d8ed26d942ab006800229b823641984a6037813609e9aca07f9082046811e41e810e428832a0cc96ce0c1905a02f870605d834e15096063af8ec22b28e1236b90a63498c2606b8257251909908ddad60008a6e07f90820468cee08d80020438a6e428848a00680de0258136127906e6ac8e6a50b809908dc00229b81fe420810e428848a0468cee09e9ad608d90620bb82d2427904e34b89ae6d98fa2392809908dc00229b81fe420811a33b811e41e810e428801a025832a0cc870605d85423ae8eae39b8ede6ac831e41b979641341ff0468cee2198a6e000811e41e810e42881fe427823609e83020ba904e41689ae05d82566ae80566b5908620b952226190a63488a463e78e0a6c2425729b8002047907a08d82ea41681760c0904e09e801a12b811a21980de0db93561ed872210e873268342370008a6e07f909e00684ae04390a208d90660db935617a860641d90a63489b3908dc01a12b80de6b5813507fc11a21994c2006411b006811a5aa811a08d904e07f88626568a6e000811e41e827a0c682ea427905a05d89ee6c18e1508dc01a0c096a9046c1fe218995a29b8002047907a06a801a037832a0cc908208d9066129960e09e82565b7888e222909e0aa904e0b4905a1c1817627b85420468a410aac01a129836e4d5800229b9082037810e4288096602826641b834e0fe96060fb8aca0ec90a6184907e1b8988241489b229142670cb832611f9621095c01a03784a6583827a000810e29b90a2025832e0c99aca5a080a641b904e11f962508dc1fe29b8002047907a04390a200680960cb832a0c98332122805642196e2204974a215906e429809a04c8e4238f8ae242c94663ab83ce3719a96195865e1a39076415907e4138bde5c041ff000810e29b90a23388236095909e07f90823408d263469056429906a42a41ff0008a6e095909e08d831a07f4257000810e29b90a208d82566b8801a34b8d2242090a612b8056646906508dcce200680de000810e29b90a25b78886222909e34b8d2233f8d1642090a641590aa12b875a2f48c923288c661b583b610b9ad60db906507fcce2000810e29b90a20069ada3e3908222684ae04e411f04782366ae81fe6b59a42095c01a03780020438a6e428881221590a63498d2242081f2427411f08d9aba07f886265680020438a6e428801a0479082095827a0c69ad64279b2a11d974a41b4257006800229b811e42096aa07f411f08d9aba07f81aa00680de0008a6e015908604796e209e968e0aa411f07f800229b810e428886265682366ae80564218812122801a0378096095906e047904e0299ad604a88560c190a66d5909d095c2366ae80020438a6e428848a07f8862656801a0ef849e02a9ad2427947201596e242142370068376000810e29b823507fc01a0dd800229b81fe419810e08dd0a21299b16420935617890a634985ca6cf41ff219801a0008a6e015908620b965907cc01a12b96de0c68135077cbc66aa41471b183b504cc32e0c9847e5919405043c10e2b0801a12d97b22dd8a6e0c9833200080de6b2836e58181364d583522a3834e09e857241d903e2ea906e33887de2d68b5e4209056219995a1a0886a029904e04c87161e78ee63a78512056909904cc68209e809629b832e0c9833200090620bb82de427904a27a81461448ea23a98e9e39b8e2a53d8ee60f681fe5e8879e2bd86fe3f28e1a077411f0cb832611b9625043daba00680de12d97b229b80020439082047909e04c908604b82362198b5e07c4237006809629b832e)) (q (ReplayFast.packedGroup 6 0xe4904e0d4813241d4a4b39a801a0008a6e411906e06c8cee218995a4158b3a69c496729b80023a0801a4118e6a41b81b233b8862656872641c84ee419836e02c8b763e78d6e34f909e4158b665b6895f416829e55544ef006800229b904639a906e06c8cee218995a3f884ee3388d3e2e28b3a41544ef02c8a6e0008e82006904639a906e06c8cee218995a1c990722c5832e0c984ee42789ca164904e01f81320f390761958ccd164c6da0c28c9a1fc873e1d68c7113bca6e000906e39a801a41181b233b859242980b23a08862656872641c8b163f88d222598b8a4138b3a1b699a24158bde1d6907642687f216b8e9a0be904902cca6e0008e82006904639a906e06c8cee218995a1c990722c58fe20ca832613b90821289aba25780b2427896641389d61b685924298b8a2ce905634f8ca22ee8bde41d85ae5a78381164cd621644967006800229b904639a81b233b88626568fe2377807e0ad954604240b329b80023a0801a4118e6a41b81b233b8862656872641c84ee42084a26ae8b162728d6e02c495f29b80023a0801a4118e6a41b81b233b8862656872641c84ee42084a26ae8b1633885924298d2242789ca02cc856421881223e897a22796ee02c4857006800229b8052411480f006800229b90460a082a6418904a28496d1164cb16006800229b904639a8bd2668904e04c90764e5872113bc01a0008a6e41b8b761e084ee29b80023a0801a4118e6a06c8cee218995a1c990720db8ee61648a9629e8bde2f4839a41d90a615c868234987aa1e6827a0a682ca0af86ee418909e2159049164ce6a006800229b904606c8cee051904e2758e82218995a1c990722c58ece0cb83321648ce23498d0234b8c9232890a6415909e31686561b0897e41f94c618a86fa416459339a801a0008a6e4118146413836e1ed89d62c58ee6203859241282be1ea87a619596361978c9e41e907e230c70a3199055164ce6a006800229b9046051904e22586561a090760588591225c01a0008a6e4118ee61ea879a09e829a0b286ee418909e215c0ee0609891203c01a0008a6e4118ee639a8a9a0e2835241d868237187aa1e6806e09e829a0b282be1bb889e418909e41280ee060827229281cd1edca6e000876a2a0835241d85a215d85a6412907a4298c0226399e51dac57229b80020e68aca42985be169904a41d81621b985391d2cace40146b71ad850903ac31603a47331a783d11c9c0ce6ab47230149ae109bc1e209b46af0ac896519bcaf209445c70b287a9164c5f614e456f2ae9025138c97a2388ed510cc2a660044270cb832611e86920f3441f0cb832611e86920f443ef3428b8d0f7c9aa29143db282875a2d88cd9094c32e0c982510f5cbc214542ef27a8cea28c42ab06280f9096c9065a1425302183d508dcb0235a82072ed88ca2e941f327a8cf629041b30219ab1051c32e0c9868e5ea41330cb832601f869a0f3411b2f98545043c65664e40eb260860a35e9b6252a409b26982b66a2409724d95b9006c10e006809629b832e0c9800242880de046904a03a844212b84a612790826ae906e0268866051909e5b7831204a9ada029889a04c904e42c868e29a83ce4298e6a50b81fd051c0020438a6e428811a412801a03a84a66ae809a219849e41b84ae4208442025832e0ca832634b813242c81460e08e4251983ce37186561a39076413816202982f6632414702680020438a6e219801a03a84ae420811a2039049026c00229b801a03a849e41b84a66ae84ae4208442046904a04390a2025886233b9ab239a942e02640eb29b8002046904a00680de04390a20cb832a0cc814642081f206c848a419836e4d59afe18385f617790a641d907a349820603a831e427961a4158b625fe877a1da905a41f82a2196879e6208ee63b88a423ad8eca150825218942070008a6e051908204390a2006811a41281f2037820506cc1f20008a6e0519082046904a00680de04390a206c8207219960e02a8312500909d06cc1b20819aba0008a6e0519082046904a006810e428809b026858641e883664f41b30008a6e006811a41280ea42781f204390a22188cee051908234b80de06c9b8a413827a5cd420707c80020438a6e428886233b801a046904a03a909e051908234b80de0db93566bf860e17d85de429907641e831e58690562d897fa1de876a416907e0a8865a62095ae21c8a4507fc5ba02641f30008a6e0519082046904a04390a2006809641b847e07c886203a8cee4278aee6ac8d2e58b41f30008a6e051908204390a211f811a412801a03780960cb8326219960e09e83120bd82de427904e4168d2e1a383ce39b8eea60c414729b8002046904a00680de04390a202599ca0c393a607c886633b950642788ca051906e02f8aee07f83b610d97461d69aba415847633f8b8e3999ab107fc73e1ab97fa1f987f26ae85723388476370414729b8002046904a00680de4e999ca21988ca051907e074c73e54f414729b8002) (ReplayFast.packedGroup 5 0x21880ae65683fa1c9849641c455f1bb8a6e00090561c4870a1c5907241e906203b83b20dd819a078843e09d88d62d9424302c8b1a006800229b90460d58bde14e8536327824217285ce0eddaba0e4c04a412424329b800241e88c2142423b02c8b1a006800229b90463b98ece0cb833209e82b20a682ca0af904e418909e4128182090864e091823a41f80ae075886603c8a0e09c86ee1e686321968c5a6419075090ca6e000801a41182be41282ca427829a41882b2413827a0ca83260cc813e05890764268a062608a5e3578d3a42990562f1851a3a88e963928eae07f9a96419819641e40b32dd801a0008a6e411903a3f88e8239a8dde41b81b233b88622c5995a1c9907202c8392420814641389d60ed8ce21c790762f786e63278c5a090865e41f8c664158b662ce8b860f2855e1e182be225864d1e1c01a0008a6e4118ee637787a604286ee1c280c241e837610e464f09e829a08e81e2418455f1e1878e32f88b6042424339a801a0008a6e41181464138ee60cb83260f384ee01b857229287a21bb855e293904a05882ce090852e19381e9293c57229b800216d85be4199332429455f15c8c5a3b38a6e0cb8332000824608f8162075904a18b85b6162907e419907a193836e069855d292c01a0008a6e411827a0af8246225c162412471f33886821b0c4ee18aca6e000859e6bf906513bc01a0008a6e4118ee61ea889610bc2be41243b739a801a0008a6e411906e06c8cee0e49082051904e27580b23a08862656872641c8b163b3832e0cc896641d868213b9aba1678a4a3288c921b08c5a41f8c720ed862a1c786f21be907a418837603b842d292c59e29b83260cc80022ee8bd214590a63a88e4a07f49672f798ed13bc00229b839242080b241b86826bf8e6a006800229b904641b81b233b8392420814641389d602c8e82218995a1c990722c58b763b984ee4158b66340879a1bb8716604906113bc36e39a801a0008a6e411906e051904e3b984ee1b0907e0ed871e10b80ee416829a1be87951c7c01a0008a6e4118ee61bb877a1e5829a41644ef0db8ca22a58a7a0e5439302c8a6e0008e82006904639a906e06c8cee218995a1c990722c584ee419836e25983924298a4a1d68a4e41389d61b699a232687ea1fc8bde3198572175860209e82d641d909a41f907a412905a1c7978d293c01a0008a6e4118e6a0cb832601f81320f3907619585ea1fa43932c5801a0008a6e4118e6a2f48aca18199a2))) (q (ReplayFast.packedGroup 2 0x41c907a41880ee0ec837610f83f62d9886202d420f1bb80b22c68a6e000855e41f86fa19686f61bf86f2418907641c905641e8bde259824203b819a3278cc609d820e09c455f02c8b1a2dd801a0008a6e4118f9e3a0855e3198c9a3278d3234e8a96429909e4268e326a290662678cee) (ReplayFast.packedGroup 1 0x83c0b22c68b763b9801a29b800208e87aa1e986ee083904e1a1866241d907e0d58bde3278c6641587121c28716))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,107234308),(6,74275),(8,17624595013808),(37,6777677826881782328),(38,6345333362702694929),(44,14794845420019747),(58,33479295641),(62,4006492920516525718),(67,6802699949735485),(68,8668436840657558),(69,16588935303172),(70,5593158345983550502),(71,24742289065),(76,5406187629149174289),(81,5406609841614240273),(97,6450375200420500),(101,14868013203609),(108,5408300684744607249),(110,4439366595265245846),(116,4294230303280290446),(119,5552697898628826649),(124,12393642614627872),(125,572302671130303787712543),(126,158763983600299805630485246484),(127,10422904378642979),(129,9023792384941744),(131,1016694479729520928492642339),(141,8918238725243568),(146,4602445609877195926),(148,5408124762884163089),(149,15730223620),(150,4349789042046483084),(152,105550),(153,605506323898298958364684),(155,4005894371860626070),(170,4006492920516525721),(182,7930804927543961),(187,12393643151505487),(199,1912414714654055231011),(210,8598273987531412),(228,10459061428740),(237,5921433570779652),(241,27826658327),(245,2843054648604677661732),(246,4620675243432575663),(247,12393711870974496),(251,12956455133304880),(263,5408725029795153425),(265,5408722072170668556),(267,5355042676941316),(268,2621097097837985145356),(312,59088585),(315,3876973283292626313251),(344,8668643539643046),(347,8918789696620708),(351,15097948218338324),(356,1211263592069629625851549),(369,2953788312161668325393),(394,12103367027235),(398,2180163178006006815396),(404,4510297602474466989),(411,5408722897209673233),(413,9024343214502584),(427,2953789297323547834897),(429,13012456269485),(432,1985020393311551049981987),(456,26854311441),(457,5444329619203048977),(460,2769267214430890120228),(466,14871242836137),(473,2217074786448379564191),(474,1197012273228257757000227),(493,2337914596147977286179),(515,4601601389994197533),(528,32405560009),(533,19157539),(535,106208332),(541,8988398089768078),(543,15101529697847308),(549,6379180331118596),(558,10631117543595555),(559,10668436522568718),(580,266271142288414381973447173),(581,30252831377),(584,4565958796201511052),(587,208980),(594,15102079455758356),(599,3249477708131651035652),(601,9024617015503517),(603,31191304343),(612,4620462418813886617),(658,2032534934206946756129),(668,105958434),(685,14961481826995238),(693,8494305050462377),(694,17138179475625),(707,4620604253930873001),(708,4349224923861965469),(712,4564868562106534028),(757,27970079897),(773,310085868485984664814632991),(812,6363595017253608542),(814,310085877745068840146984992),(816,3525638437626680998943),(819,9024617015507125),(827,53516323),(867,101991428),(868,103040004),(869,104088580),(870,20486179),(871,14679866990692372),(872,11298038184430597),(873,14960792209491980),(874,8316454742348428),(875,221049),(876,7444458927283551294),(878,203529),(881,5406610185616901644),(884,209679),(888,4922195880453632032),(889,189201),(891,199447),(893,203543),(894,16586134342801),(895,209687),(897,548644595860532684401684),(898,215833),(900,219929),(903,309920068175959094151358476),(906,219933),(907,591413371996046756161548),(910,16592578368164),(914,217897),(917,199467),(918,201515),(923,217901),(926,155437),(929,217903),(932,203571),(935,215861),(939,211767),(941,215863),(945,211771),(950,15486626381977),(957,3507137474642550511708),(959,199495),(961,203591),(962,205639),(963,207687),(967,1182775345859026513968),(968,217929),(969,219977),(970,103849036),(971,15171898442024972),(972,14784870349047820),(973,1182631053993712836620),(974,14538717452340238),(975,605617581950839624581132),(976,15172036149939214),(977,14785008056962062),(978,14960929917406222),(979,16589357130380),(980,201300),(981,204884),(982,14820604479047700),(983,14926157595314196),(984,102026274),(985,203348),(986,105172002),(987,207709),(988,4258025584400882340),(989,11583782106467366),(990,33212699332),(991,7821947101065870),(992,8918789695582392),(993,16588423661713),(995,17622442811552),(1001,9022690990070944),(1002,13237654560997944),(1003,1182342329178909600285),(1004,4257778537476471441),(1005,8776399567794833),(1007,1182775522265950351398),(1008,13238137075846712),(1009,7931351464751761),(1013,9024343486065305),(1017,2310108442330165296),(1018,8776399564386961),(1020,59087561),(1022,13237930110779960),(1025,15971963998916),(1026,29715960473),(1029,12956660215341103),(1030,15971963474630),(1031,13287193653908),(1033,8918789024483492),(1035,221053),(1037,1182341308211762316831),(1039,9023792378634409),(1040,221055),(1043,40912412),(1044,66123811),(1045,66649123),(1048,41436702),(1059,8495402540419225),(1061,4348800508071584396),(1067,34290297891),(1068,17349548988963),(1069,3897913330446447254),(1070,32394795689),(1071,2953787185642613005856),(1084,54041604),(1104,8777708609847992),(1123,1155105228512048472076),(1140,7613111973524118),(1155,8319548730202764),(1170,17137099952804),(1197,17143541617305),(1208,15967527981732),(1218,17133874524822),(1237,24742285990),(1252,572450444368347892836912),(1254,15967660890793),(1255,14113442189981),(1256,27567411857),(1257,7331635915989646),(1278,12956660209049647),(1279,12956660209058351),(1282,104527),(1283,4294229547231038606),(1284,4565958796604950668),(1285,215881),(1286,12423935939587092),(1287,211839),(1288,196449),(1289,34157192875),(1290,213789),(1291,215849),(1293,310019533289797545720035852),(1294,27970078873),(1295,22076163680312),(1296,5354784432046764080),(1297,24738083476),(1299,4349860170331938473),(1300,6362323763550496780),(1301,217873),(1302,4602589859456078032),(1303,221025),(1304,6363595016714632254),(1305,213805),(1306,10593798833052684),(1307,4566455715202693261),(1309,193321),(1310,20426896239672),(1311,9612905359903758),(1312,8668436978553494),(1313,4494256556352557734),(1314,8777844836626613),(1315,17144223984297),(1316,213813),(1317,8493543890170513),(1318,164663),(1319,17143557102281),(1321,4920222045949681696),(1322,17137095750294),(1323,8597930794898068),(1324,17553719394969),(1325,7613109955015318),(1326,595766140456797433971944592),(1327,8495402544353958),(1328,15489716018833),(1330,17622438853265),(1331,5552520601974100500),(1332,1182631124500164926993),(1333,1182631125459950132771),(1334,20839210998832),(1335,4493516578710957201),(1336,1182684710162222039060),(1337,310042849704372900868931606),(1338,14248596021900),(1339,215929),(1340,1182775519168067297312),(1341,220001),(1342,181057),(1343,22076157376544),(1344,13238136265797687),(1346,7295282911984273),(1347,146201),(1348,3258158463271271415825),(1349,2953518096183488962591),(1350,13238136261079093),(1351,6777678926930276405),(1352,29045658310),(1353,8598274392283796),(1354,1182775240305504181785),(1355,221041),(1356,3916101515387105827),(1357,12956179180339760),(1358,63283913),(1360,4258200750078118028),(1362,193377),(1363,24275186936888),(1364,2310108440177963040),(1365,12393641540861983),(1366,2310106651854662169),(1367,1182775450657839149076),(1368,22554913575492),(1369,3400114143652439427120),(1370,1118067274156929478704),(1371,2310108440178487328),(1373,6803248771573905),(1374,13237930110003768),(1375,2953662211371562982943),(1377,6803180052097169),(1378,211759),(1379,13631064190097),(1380,4258200749941537420),(1381,13238136263191096),(1382,3474333219220098412576),(1383,217969),(1384,25374692259872),(1385,2309826278006480928),(1386,14320680929449),(1388,22076161580080),(1389,1140271225443541497240233),(1390,13237654556803640),(1391,520033028529355552463877),(1392,193393),(1393,219921),(1394,15097398460423180),(1395,16589227638417),(1397,8776875235428505),(1398,15968870947497),(1399,2310106995452309536),(1400,4620181701089645201),(1401,4620604463851330205),(1402,2786630983118581415438),(1403,14870436743337),(1404,7930734601904782),(1405,15489716015761),(1406,1418936833475110069618188),(1407,15486620349078),(1408,12393708109728288),(1409,15966451091601),(1410,15967662723748),(1411,14111157068430),(1412,9058977157848238),(1413,5354150905308269582),(1414,4512343258328611),(1415,17463487782435),(1418,1182774990711258100244),(1420,4511375274821137),(1422,4402105382887316132),(1423,9024618763497656),(1424,8918788483416760),(1426,4438345286137236630),(1427,9024756202451128),(1428,8775774780075156),(1429,15970888682661),(1431,12667917259428),(1433,16385086430862),(1434,2786450839133486595598),(1435,4566138505561998000),(1436,8177645567446161),(1437,2769267214430486677516),(1438,65376913),(1439,7296451143088785),(1442,572358101433967572174879),(1443,7332458403275406),(1444,9024341599678645),(1445,8989155885419670),(1446,1182684709678894561812),(1448,15967660628649),(1449,15968870948521),(1450,14113442709649),(1451,7332462836662417),(1453,8493547112178316),(1454,8493547115593873),(1456,7930804932000401),(1457,2272433032862666673302),(1458,25924452277296),(1459,15489845771921),(1460,15281673813657),(1461,8495820102000813),(1463,59089553),(1464,54891153),(1465,196417),(1466,5787134264411208766),(1468,1182721303149241207846),(1469,1182721303148561457190),(1470,59089609),(1473,4566419222476963997),(1474,2953789156585925263391),(1475,9573452042476549),(1476,4620603155493788320),(1477,12956662097038896),(1478,1182721302664303894566),(1479,14539269361929254),(1480,24275184835632),(1481,605636317559985794990111),(1483,17140188790937),(1484,10418428882209797),(1487,9612767651989516),(1488,5589784495359290918),(1490,14321211759249),(1491,193353),(1492,12956662097026608),(1493,12956591489581616),(1494,9022690721636000),(1495,2861537316265887812630),(1496,4061063673318550670),(1497,16930943357599),(1498,14317315501713),(1499,7331634978300558),(1500,7330467283284625),(1501,6795513755935721492),(1502,4566135543770985105),(1503,63292113),(1504,2952652102614655196704),(1505,8773368391479958),(1506,7332460550763153),(1508,26614504487),(1510,8914932665239692),(1511,11583230196878350),(1512,6345580477943396889),(1513,605581067608315995120676),(1515,25924452277356),(1516,63283857),(1517,12393708107612189),(1518,12428894635874352),(1519,6486383802002577),(1521,2953789297323547054624),(1523,5771336542935080992),(1524,33735662763),(1525,2953789297324353149472),(1526,2310248834064998432),(1527,3525638437625740688431),(1528,13237654825239096),(1530,6795584262119384102),(1531,7824216992857750),(1532,7613111564841622),(1533,13238136269729305),(1534,8388131036421801),(1535,2953788875111890181664),(1537,44042587141),(1539,12393709723499597),(1541,6486384071488150),(1543,9024343482921113),(1544,9024341599678121),(1545,8984062307675278),(1546,14679317232781324),(1547,4258025515412441228),(1549,4903333751884618764),(1550,2897311940967757272090),(1551,3473901120499049861702),(1552,3802339387281551692336),(1553,33474056857),(1554,12393708109726237),(1555,7660101533120354828),(1556,54044750),(1557,58041038),(1558,17142335758505),(1560,2300969426219290935441),(1561,2953789367692830730784),(1562,12956662097010193),(1563,3483406242334720159),(1564,33075860121),(1565,30253617862),(1567,9024343482942136),(1569,9024618767175896),(1570,4476745505599536),(1571,8777157636614825),(1572,7929561937161358),(1573,8776875236479641),(1574,4005999650098982030),(1575,600867977766966145081376),(1576,17556945865878),(1577,4601495834897230990),(1578,8985299121676942),(1579,8985299258256526),(1583,17549412348558),(1584,7640396220881461280),(1585,2337862914847746384046),(1587,4564868903552231564),(1588,4494256557569180329),(1589,17624587132585),(1590,13631062617230),(1591,8776876174951057),(1592,3915575402722307217),(1593,32400315033),(1594,22726129813),(1596,4402140773417830548),(1597,16592578370217),(1598,32392436393),(1599,15490927115921),(1600,15483397287060),(1602,9579845105230350),(1603,6098531479003790),(1604,6169176309052049),(1605,8177094999757455),(1607,15281673814175),(1608,8316799010820748),(1609,12956661828590128),(1610,4349789042448359593),(1611,4901608478557872652),(1612,4602343360534246065),(1613,15489447572113),(1615,13631064191633),(1616,32400577177),(1617,13238136265797173),(1618,4258623787445340317),(1619,16588959201937),(1620,2180686300833049295509),(1621,14111158911121),(1622,54041635),(1623,1071859954127918344204),(1624,13837352907414),(1625,5046005691366257172),(1626,520033028529355556135429),(1627,3482947193942912142),(1628,27026079897),(1629,5442639120075343374),(1630,33470886545),(1631,14315033010828),(1632,8777844838990505),(1633,7332460554961041),(1634,4566136577789614749),(1635,4402140566986504344),(1636,1118157803204327272468),(1637,17625670340792),(1638,2183160953634308117),(1639,6363594602374793272),(1640,4620604463847408285),(1642,9024756205605080),(1643,63281865),(1644,4638688885627522198),(1645,7824008685104273),(1646,4494080628176794257),(1647,15966452142737),(1648,15967662729897),(1650,14113442706065),(1651,27567403665),(1652,8914932665242252),(1653,17140188801705),(1654,12956660208525325),(1655,17140193521815),(1656,7084726840277145),(1657,4494257383142412953),(1658,8918238722353833),(1659,10422897931735587),(1660,13238136269229639),(1661,12956660217175593),(1662,7516410553063213076),(1663,20839206795296),(1664,4566420324676090521),(1665,1182847684517334892564),(1666,1182847684517331746836),(1668,8914590143697556),(1669,14114522485401),(1670,27567411865),(1671,1155105228993084809228),(1672,10597930070476812),(1673,13838564283033),(1674,1182630490011758516741),(1675,16591646720657),(1676,15489447582353),(1677,30252831385),(1678,9024341599683253),(1679,9023792378643113),(1681,3474621696438762762288),(1682,16591646720681),(1683,2621692453423137695756),(1684,9024343483199672),(1685,17625670856888),(1686,8776193416982166),(1687,4620604463852657340),(1688,22625919494200),(1689,17418433174176),(1690,8988606532264096),(1691,4620462418004897952),(1693,8178265251746500),(1694,2796991972697821960736),(1695,8493617450930833),(1696,17143550018193),(1697,17413458721421),(1698,12393229224032288),(1699,5444224066086782481),(1700,5047448318399490065),(1701,2861537421819004085286),(1703,2337771185336848042124),(1704,4439719678900014230),(1705,8671327496277142),(1709,605478653641382592005664),(1710,44060707),(1711,310005070772509462537718816),(1714,14317183640204),(1719,33470890137),(1720,52465699),(1723,4565574590310727837),(1727,12117327770147),(1728,12393708108136479),(1732,10733281913379),(1733,25952084137),(1734,6802701150612484),(1735,9024756205605017),(1739,17140193528977),(1740,409406744862415680473941536),(1741,605478653852557544015392),(1742,1182774955598425108996),(1747,6803665794982017),(1750,8917895124970148),(1753,12393708111561241),(1754,8989159110853304),(1755,15973171958468),(1756,6345580615381827097),(1763,15486618512529),(1764,4620674970303431327),(1766,12393708109732384),(1768,6345578897390977028),(1770,14031816771101)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35716,get4 s35716 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35716 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b8e6a00690462188cee06c906e2a58a8602c819a1aa86d21f08c6e02d83da550419b006800229b904602c90522188cee2b983b63558a0a39a81b241b8a962a18bba40a819a0c2975a299899a23288e24269ae21ff8f3201b83fa1ec99323368c2a3168ef642943b702c90523f88a6e000897e092c3ee429419b2188a9229e8a962a1801a0008a6e41180b60fe84ba6ae9b6e1c840b30008a6e066908209283b621980b2427801a0008a6e41184e26b8804e014904a180906509dc98225e820f412804e6b840b30ed8cee219801a0008a6e411819a08390564208f9e02c8bd242690a626782766a240b30ed88660008a6e06690820069046083905602c827709e82c20a7904a418818203c98ad02cc00229b819a083905602c8b1a42086d634f8c963198ca226683b6219824a09d84ba12687d66ae90720ee86f20fd9aba3e78a6e0009a8a19790a51bcc866006800229b9046377806e02d810a085804a03080c641290622858f7d09dc01a0008a6e411819a083905602c8b1a42086d634f8c963198ca20ed824a3a0827641c83ba16a83f21bc87f109dcb1a1b58d3e3288866006875a2d887f25fe82765e686f308a80b509ddaba2898a6e000865e4298d2209d465f2a68a8229b8002182904a015908626190050edc00229b819a420801a411820e4158d3e09280b21b58b1a3e78e82218995a1c99072126875a1fc827a0ed909e10f8ca2266889a67483fa6a29aba2a090a61828bfa4128c420158986421443f3e78a6e0008a962f4979a42690a602b9b126a243b709e886265686d62c6801a0008a6e4118dde27282f2328905a2a580ca6429799083c24a0008a6e0669082006904608390a6181860a0ed420f32980b20008a6e06690821b58b1a3f8801a33c843e41c849a083909e35b8b8a2ce8262218859202d83fa0fc8a960ec8c72325459335b89d2164420f0008a6e066908202c843e41c849a33c824a08386d600690463f88f9e19786f641986021bc904a1fc82c21d5955641646f733c832a0c983822e28b8e3948b3a36b8262308886232b980e33b46f30008a6e066908209287da1ee8f9e19780b2006904637799d2180806e41282c2290955604289e641880c2067827110fccf20008a6e00690463f89869092c0b20008a6e06690821b5801a4118fe23e7824a3388d6e34f909e415843e19787e6126986a41c465f09e8a425558a4627a906209882d62189baa413443f006800229b904606690820928d6e4278d3e4158f9e3a085aa41c8756257424b02c800229b819a42086d62c6801a4118e8210f85aa41c849a1cf875a1fd8c723268c962a5979a08a824916ac6ee0cb832a101840a0318b3e418875e415443f02c800229b819a42086d600690463a087ea1fb84ba1269aba41c8726098886233b83e31978391083c0b20008a6e06690821b58b1a00690463a08572083843e4298bd23588ca232585061fa87ee12690721c982622188cee12e9aba197904a16a90760d5952658e83e1197c27a006800229b904637782fa0b8904e416808264b45071ce875231c443f0838a6e000843e41d85ae41984eb12e9b1510fc20e15c86d62c6801a0008a6e4118f9e0d58bde549963a08c899a0f88c9635b909e6a282b60b0889641343e3069853e1b5801a3238c7242b875215a87ee0dd82220ee83f6092c89a02d42333288c9e34f8c71083c5721b58b1a0068a6e000907a08390a6160859a165907641290660d58bde54984ba648852a05883ea02d850a192946d083ca6e000907a15c86d62c6801a2f48d623288c96083907615e90662b295d9083c356549852a142864a0fd889a08c80b5066c0b23a08a6e0cb832a000819a15c820e41e8586162858e15d906641290a641d83522b28bd25a8839a41c801e00a870254c840a3158b3e08ecd32415420f066857202c8b76006800229b90463b9820e4298d2616e85a641990760d483722f7963a1da965e41f904e41c82b219886f61e8420f08e85721e08b1a0068a6e0008bd208390760d5963a09083720dd84ea0ee83e9090c00229b857208390760d5963a41f853a00690463b982426ae85b6412818e058904e0ac8662300856a3f586ee33887a1090caca0e6420f15c8a6e000859e419834e083423b15c8a6e00086e241d862a16785a615d83e241990a641e820f2b29609066c0b22c6801a0008a6e4118ee60838ce23498d0234b90a6415909e08e86561b886be1ba850641f904e0ac87961bb86fa1bd86f2418907241e8376066824908ecbd23b98a6e0008ca2325824227289d23198866413907e20d8662628879606986f241e420f1e080b22c68b76006800229b90463b98dde08e820e09087aa1e9843e4138686198907641f835609d89ca2198cee02d883602083fa0fd810a0ec80c241c84ea193c7021c3907a418855f06698d909dc99a0008a6e3e7827510fc242266800229b8f9e2748277291909d090c01a0008a6e41182b20b2904e274909d08ec6561ba87aa0ac904d) (ReplayFast.packedGroup 6 0x2b90a21358ac2006904639a832e0c98ae22a38b022c183a24148cee17a808659d9075094c00229b80ae428801a4118e6a11383b22b88b060948ced0ecc00229b80ae428801a4118e822e982062ca9a8e65640b30008a6e02b90a21358ac22c2834e09083a2429857217a85d641d907a02c9072550824a68f82062238865092c32a0cc8ce235a8d5241490562f0872e2fb97ea30640b3006800229b904602b90a22b0834e423904a2c2819a42782c209090a61358f9e07c8ce235a8a4602c905107cc00229b80ae4288f9e2e982062d6995a07c9055066c4d65df992902bc01a0008a6e41180ae1248482123908241b906606682432b28241066c00229b801a41180ae120906e123906611a9072124908211090a6066909e29b80020d381ea412836e0e5935615c85ea41d9b3a29e8a760068a6e0008ce234290aa5e685921b59a5e02d41eb180965d066c00229b801a41180ae123906611a9072120906e12490821108d22066827a0ad82c20a7904e41290621b4860261b419b0008a6e006904602b848241b848e419834e11a907212490821108f9e291899a02c90aa2c686d60fa83b208c843e426899e33b40b326a89b233b939e41340af02c905202b8cee2b98fe20008a6e06690823468b8d066c19a33881e9066c19a09e800229b80ae33b80b24148ae621981ea3398d16342905642790a60fb8a0a0ed8a662328bfa33742430d3860612e83a107acfe202c905215280af02c90522dd801a0008a6e4118fe23a08e6a0cb8326218995a1c99072090827a0f8908202b907607a906e42c83d2195867a41f873e0fc87ee17c82490fcca6e0008e820069046218995a1c990720f8908202c8b7609080ae41d81ea41b90b23f882a73388b8d07ac8622c7849a0a983561b1994902bc00229b83e2420824209e8e820069046218995a1c9907202c90522dd8ece13b906e2c7849a0a980ae1b483f20ec907e19c81ea42782c20a7904a41896d21d587f21f9860a2878d8107ac32e0cc89ce08f81d607a862e1d58c5e1fc8d5641542a7126827a006800229b904641382b60a98282427904a418880e03b87560608b6665b84360ec81e513bd05239a832e0c990b21cc43e30908a6e0008e820069046218995a1c9907202c90522dd8d1a0f882b20b2906e413909e27380ae1b790761a284ee41984961b044ef29b80020908b7602c83e241b801a41182ca42782b241389ce02b86de41d859e13b46df006800229b90460ac904e1b78a4913bc00229b80b200690464148d1a3a08862656872641c868a13b424329b80023a0801a4118862656872641c80b24148b76066908234683e241b8666090834e0d59aba1679075090c5720008a6e3b986f6429871e6ae859e16185b641d907a4128bda0dd818e090963a195907e1e886ee1bf856a2ff90551c7caca1bc46f715c8a6e00085ba5979065199cb1e006800229b90463b987aa1ab8656199868a413907e41d80ae0ec83560fd46f30d386ab0db865f1258395152d92633b44e35a490750f8d052006800229b904639a90b210742772049a75066c0b2414801a0008a6e4118fe239a819a09d886633b81b22b9906e138909e0ed854a3388ce6342905642983ee28299aa2e08b2a3378cda30c8c6e1aa83e1152c0b2414827633b8ae63f88b8d138c0b2414827633b8f9e34583dd09dc00229b80b24148f9e42682764278d16197427729b80023a0801a4118862656872641c819a02c90522dd8fe209d84e22e08b8a2b890b23388ce6342906e41590a61268a022fe871e3e98c4a310889a1f1920d138c01a0008a6e4118862656827602c90522ca8b3a41583ee13894b22808cde412871e25a804e22195224214277006800229b8276411419b02c905206690563398bba006800229b904640a8fe239a909a15282622188cee06c8ae626d906e2e18c822ca8b3e317907241f80f6074c49a074454b02c905206690563398fe25d4419b0008a6e02c905206684e21bc909e1bd90a634285491c7c866006800229b90462958fa623e831608346fb0139049152ca6e00090a63a0801a411995a1c990722198bba02c832a0cc8be252c8a0241286fa2f9895642b8fa616682f2306905a3ff81763ab85491bec3ee2a58a860008a6e02c8b763f88cde3358b2a31b8b861a990b241b849a3dc46f72198a7a006800229b904652c8bfa41299820129ab91bccf9e29b80023458431197c9a229144e33e78a6e0008ce2355909e10cca460f6c9a2426419b0008a6e02c90523e7886233b819a3388d560f7909d066c86233b83ee2ee800229b80b24148432427819a0f683e110ccae640a8fe23e78d1626a8a3e3208b862798c5a2ca8cd90f8c00229b8e6a006904606c906e1fa87ee12e849a6ae83e241c43ef006800229b90463a085aa1d690710f6c19a355800229b8e6a00690462188cee06c906e02c90522a58a8638886561aa86c61b48c6e41d904e02d83da270808210c9542082904a1f3813e511419b3558002)) (q (ReplayFast.packedGroup 6 0x26086f912cc4c208144730b28d2a6e6445b0008a6e116906610d81b60f68816426843233b80b242080ae4288f9e25f856e263909e414904a2678d1e6d9445b0f688566b8443706d8cee0008a6e02c9082006904639a83520d3907641b847a0218dc510cc1b633b800229b80b242080ae428801a4118e6a2c28b0241b905211e866d0f6c1b633b800229b80b2420801a4118f9e0f6909e0b2843226190a634a9ba110cc00229b81b6219882e02b90a20fcd53a54843db06d886620b800229b80ae428953a61d41b70008a6e02b90a206d909e0f6884242143db0008a6e02b90a202c908200690460f6847a118848641b907263e90650f6ca6e00080ae42881b642783da35c90a63539056338801a411886265680b24208e820f890720fc9aba16e8436586843241e43f329b80023a0801a411886265680ae42881b64278d4e41583e241c8d664148ce25df80b24208ee612a83f21ab904e273843609e829a0af9062412843f2818982296443729b80023a0801a411886265680ae42881b64278d4e41583e241c8d664148ce202c90823b987aa199869241b4433069827a0a6906203b876e62443f30008a6e02c9afe42043e32d49a8d0d6c4aa0d643db0f6800229b80ae42881b6427977e2c180b2420801a4118442121903e41943db006800229b904602b90a206d909e5df8b060f6903e0f543db29b80023a0801a41180b2420886265681b642780ae42883da41c84aa0f543db22e9a8e1c386ee1c487022ca90624158a1242b8cdd0d6cba241c8b2a6a341b7006800229b9046218995a02c90820b28f9e06d9056094cd0609241b729b8002218995a09490aa06d801a41180b242082ca02b90a22c18f9e0c98332426835a4298d2a291899a24e89a624d904e2599076169851a3aa8dae56e435b29b8002218995a09490aa06d801a41180ae4288aba2fe8bd23109b1e261820d0bbc51641d4253006800229b904602c90820b28f9e347843106dc01a0008a6e41180b242082ca02b90a23e78ce22908a4627a905634d83da41440b30008a6e02b90a23e7835a29f80b22188882656909a0948d6a35f8d52414909e415819b26882ed02cc00229b80b20f8909d02cccee219835a29f819a02c9aba06d800229b80ae428801a4118e8239a832e0ca83265df8d7e2e882062ca8b562d78442132905641c906e10280861bb87360f3906219582f21fb43e333b88660d68a7e2a4819a02c9aba06d800229b80ae428801a4118e8239a832e0ca832628983e242a8d6a08d844213284b241b907202183ce1958ca220589de54e8ba22ca8b5610290561bb87361fb82d641843e333b88660d68a7e02c9aba06d800229b80ae428801a4118f9e26a83f20818ce23548a32291905627c827a0b0906241281820f843f30008a6e02b90a2006904639a844213283ef19b906d0f8c0f202c9aba006800229b90463b38e820cb832a0cc89e603e827209a90721bb87421d781d6116840a41f905632a86310d6c00229b80ae42883e24218abe54e835a219882e21243e3006800229b904602c83d70149ab90d6ca6e00080ae428835a35f909e354905635a90523e7886265683da0bb435b29b800202c9aba02b90a200690460d683b754e87210d6ca6e00080b26ae80ae428801a411835a218995a0ed82510ecca6e0c98332000979a0fe905219586c641d85ae0f5425302c9aba06d800229b80ae428801a4118e822e882522ed435b29b800206680b26ae81b602b90a200690463a08e6a0cb832a0c9886633b83e22e88bb62ca8b5e11084ca41c906e103840a031866e02186ee41890aa0f3835a1958bde1fb90760b583b10f8c0b26ae800229b80ae428801a0ed90450d6ca6e00080b26ae80ae428801a411835a0edcabe1c8435b219819a02c9aba06d800229b80ae428801a4118e820cb832a2e88bb62a78b2a2d78442132835a41c86ce103840a03186ee41887ee0b88391094cb2a11084b26a3907106dc00229b80ae4288b020949051066c19a02c9aba0008a6e02b90a20069046012805241290861768abe639886620b88e6212885206d8a8a08184b22e8837a236802d0ecc13241342530008a6e02b90a2006904639a8b0a2c1906e33b847219b419b066800229b80b26ae801a41185ee0e4424b27a8a41066c00229b80ae4288d7e4278d6a41487ca1ee8ce215c801a411819a41e85da41282c20008a6e3e7843107cc0ee418419b0008a6e02b90a235a905235d90a641d8bc2354905631a8ce20c9833214f8bee092850230690724009492145869e19c906e194907d02cc00229b80ae42883260cc84d602c906e0668ce235a8d76354905242990566c5907a2fb81f215c85ea41d8bc21a797a507cca6e00080ae42884d60668d764299b1641e8ac20e8835241d96a641c8582092419b0008a6e02b90a202c906e1358ac209490720db94be0008a6e02b90a20ec819a42784d62b080b241b825241c801a411860618090a641282c207c43b30008a6e02c906e) (ReplayFast.packedGroup 6 0x5df81d610f80b22e8443f006800229b904611e81123388d6635c905242986920fb87a910ccb5e51343e3006800229b9046044977e09e82b20a682be413906241281d621989ce10f41d729b800200690460af904a0a6906206082b2413827a0cb833228380f209c826a1bb81d6078983a41f420f3988ec6006800229b904611e81120cb83322a38a762a28b022c190522198cee1a48086083827a0ac829a0af904e418904a0608a0e03c827209a86ee07581e2189907d083ce6e3ba8e625628e7257181125df801a0008a6e411810a0309b6e6b8805201390664128e3a41c843203190620b98182283827223786ee00a879615c8399047c4aa04741130008a6e427801a411909a0838cee2188b06656811641984866b883e2140888613b859e412854a41c8462044454b2b080ae3a78a6e00084aa0db8e3a4d583520d3860e41d906e13890a513bcac229b80020fb90a66239076168862a15d904a2e7907a2639821044cac2006800229b90460b2859e41281123a285f253d8a9616d89ea22c905613b860e17790a641e8d2a6ad44ef2b08a6e000909a13b83a24298b9e2638bfa0f64113064801a0008a6e41180ce04443e30008a6e04590661219ae22b0801a41188626568b060b28a922a68892152859e412819238e907211880ce17c811322e83e265d86ee415907a42b811117cc00229b909a3a28e8653d8eea16d89ea41585f23388d2a6c790a517cc01a0008a6e41182ca29187aa268865642a8d3632845b729b8002426801a41182ca28d8a4226889a634a90aa4139a02429459f006800229b85930139045152ca9a2b0801a0008a6e41185720fb83a242984aa41c80ce1be8a6e0008ac22a683a212a9072130906e1108a92263839a6798c560dc8bfa3388d5a41e9056414870a69e9975140c00229b909e0838cee0008a6e04590661219ae22b08b060069046013904a152850211e846241b98fa41c454b0648a6e00085720fb90a64c2898e072988e05b8222654450329b800204590661219ae20069046013904a0648ac22c1909a02b8e9e14090a618392b626381ca41b813e14f988e41d453f0c983321a08511140c8626568b0602b8e9e29b83260cc800213b85f641d8bc61458686138868a413906e66290a913bcd2a2b0801a0008a6e41182ca02b8e9e42e906e13890760d48e3a2a7839a41c8bde0dc80ce414907a26899fe65d44e30c983322f1868214544872b0881254e88322124117006800229b90460148115083ca6e000801a411820e10dcabe2b083d66b8420f21a886620d801a0008a6e411820e6ae80520129086412953a2f543cf29b800215c85ba16185b616790a641e904a41d8c022639489083c20e338886a219883629b8002426909e267801a41182ca0f390a63508d5a41590520fc88162918fa25178e6e3bc848619b843641b85721309399121c01a0008a6e411844211e906e2c2834e2a78c360e84437006800229b904619b87a641b87121bc90710fcc9860fc43cf0838ce221a886620d801a0008a6e411909e42682ca0fb84723e8945e39b8e863bc84360f3908654e83f2595894e38e907210c957e23780f241844370008a6e006904611e846241b98f641c420f21a886620d801a0008a6e411909e42682ca0838d2a11c8fa25178e6e3bc83ee10d848641983f26b883ce110847a0818b0a41b43cf29b800200690461be87a61bb87aa21a886602b8eb629b832a0cc800206483ce17785f641e90766a5970a1a19056418904e28580f20b38271121c01a0008a6e41180ae50b848510dc01a0008a6e411820e21a886620d80ae50b894e2558436132daba121c48667b445b262904910dc3ee006800229b9046427909a11c8fa23a18e6e303886a2198436265953a21296562a28e3a0818ba241c844210c443721a886602b8eb63a78a6e0ca83260cc80020f385de17d907a41d9a962f1851641586561a286821968b5642a906e41f8cd23378b02130834e19183e90f3c01a0008a6e411832e0c990ba41b847a051866e02183ce1a0904e42a865641d816268443ef29b800215c85ba169858e41990766709079083c86a2198a6e000801a41190a606d8986263820d06dc0ae3ad8a6e0ca833200081b641583da2f98c0241e870a151857215d84e10f6c0ae3a78a6e0c983320008c5231085722ee8bda2f49076414868a14541b720d80ae3ad8a6e0ca83320008b562858bfa25d8c52337817206985721bb854241e40b32d7843241c40af0008a6e3a080ae42880b242081b621983da6b8801a41180524198ac210d8e3a41c846210c83ee42784ca415804e412845a33b8f9e20d8192285909a25d84722fe90a5132c00229b80b2420801a41182ca06d8cee3e78d066e844330cb832a2ca8b5658784090fbc00229b80ae428977e02c908200690460f69ae201490662b0843638e9072118843206d8cee39a8ba22ea8d6613083ee414445b06d8cee006800229b90460f69ae202c90823e7909a11690a611c909e))) (q (q (ReplayFast.packedGroup 6 0x2c90a242681164198ace20c901a33b886654888e2427899e21387fa2a681fe4208492080906e23381b641d80ae382849641c820e15c860e0e1904a05483c66a4420f0008a6e02c90a204590662b38832406886654888e24278cee21387fa2a6909a26781fe4208d2e00690460b284922a481b641d839a31383722fe907a41585761c28b3e6cd41ff0008a6e045906602c90a20069046090924a41b844208041b70008a6e04590662b381b6219881220c884d06dc20e0008a6e04590662b380b2428801a411886220b900633b95221fe88ce238909a427899e06d9056080906e07f90820b28d2e0bb90a60fb9a8a5178ef21bc87a619390710d6c55e41e42ef2fe948d083c00229b811641983522b380b2428801a411844212483a217a908106dca6e00081164198ace401909a2188cee20b9522238909e26787fa02c90a2006904606d906e080c1b22bb808668841b70008a6e045906620b9522238909e02c90a233f8ace2188cee0d4883a006904602b8eb60cb832a0cc81fe42082ca08096a20e6907200983722cf87126a8907a10294d66cd8be63a2887a06d8552571810a01980c636d8dee05e42030008a6e045906602b8eb60ca833215c85fa17290a66a5907907fc5ea57641b70008a6e04590662b385720e695da0dc90821629079045c00229b801a41183920008a6e02b942e006904602c90a20149086045908207f90a606d89862b180ae3ad8a6e0ca8332000819220c9aa62f98bfa300905641e870a15141b70008a6e02b942e006904602c90a20149086045908207f90a62b183cd045c00229b811642982ee26181b6080818e42d972d080ca6e00081b641d81164298ac60bb8986590905241e857a02b8e9e29b83260cc800242681922f281ca04f851906dca6e00081164298ac602c90a2006904612382ee26196424149a3a2f68ce235e8c4e42781926118f7a42697f233b87fa268904e2b980823cd41170008a6e02c90a2006904612380ae50b832a0c980520e0908615c85ae165907641e818e045997220c898a09e83160be901a548884e42781b62198cee2a28a922a68d2223397da58c802e42a906e0dd86e258e982d045ca7a2a08a7629f8a6e000832602c90a2006904612380ae50b832a0e0859641e818e16b907615c80524218e9e426943a65c898a09e82e20c582fa072905a427904e04f8d222699a8a3e88f9a39b959e50a8b8e04581b6080906e0ec86c658e83f612683b9080ca7a29d800229b80b2428801a41181b242c8cee1b3888632841b722380b5045c27a29e8a8229d8a6e000832602c90a2006904612380ae50b832a0e0859641e85ae41d85723a787e21f4852a13f907e076820201b807e0ec906d02cc20e0008a6e02c908204590a635d81b641984d604cc60604c83a106dc00229b801a41183b606d42ef006800229b90461828391096cbfa6da41332a59995045c00229b801a411811654e9ae20f581160008a6e02c90820069046135811209683a242a8a962a383520d38d6a08d907641b8ba6219995a6158b2a6688ca2324904e1ac8c722d690721139a8e39e8131045c00229b80b242081b641984d60459052096c11202b8e9e29b83260cc80020e883520d3907641b8bc21a785161609b1906dc01a0008a6e41180524218392639886620b898a21441172c0966d044c0ae3a78a6e000857218085ea4129076077909902cc0ae50b8a6e00081125df80b241b8b0a083825a2ed84421309aba04599ee4294117044820e0968116219897e06d41170008a6e02c906e2c2820e044977e0968bb613081166ae425b044801a0008a6e41180ae50b8d7242984ca0f881123599052083835a219825a413869629b800235390560cc832a35c90a602b8eb60fb9a9641e80b241b8b0a3a78326130834e0e88a9e1728bba0bb43e30448d66414820e0d68866096904e1a58a6e0008d4e41583320ca8d7242980ae3ad83ee6a5907a02c906e3a783262a6909a0458bbe4198516130907617283a10d6ca6e000811235c90a6006904602b942e1328a6e000811235390560cc832a35c90a602b8eb60fb9a9641e8ce202c906e2c2977e006904610c84c20d390720e88baa11887121778b2a41282be6cd425b29b80020448d724298d4e41580b241b977e02b8eb60ca83322738b122a68a7e0fb81166a5906641e84c20dc839502cc112006800229b904602b8eb63a7832a0cc847a08380b2051904e0f88cee2c18116419835a01b825a4268a9a1098d4e35c905642983ee1389a9641d92e241e4427006800229b9046044847a08380b20f88cee051904e2c1835a01b825a2049ae2273977e3e382fe1be435b006800229b904611e820e02c814641381120f88cee2738b060d643e311e808657e435b371842641d90aa3598965083c01a0008a6e10d904502cc20e39b8eea3988ec6562801a0008a6e411847a044977e02c886665681160f8906610f835a40f40b30838e6e3ba8e623b1958a006800229b904611e8112) (ReplayFast.packedGroup 6 0x1b8ae222a883e1fe95de227857207381ca07f82220c841f30008a6e04590660db80ae505801a41180b2428811a6b881b6348823e013904a064909a03f881a25a883e07c89320d485f6291965e4d581ca3e8906e128816239b9082051904d08fc00229b80b24288116419801a4118492120846a420906e41c81120d3965d07ac00229b80b24288d220459066006904658c906e0d3823e07a849211a908241c8112597423f0008a6e02c90a234881b66e841eb0008a6e0459066006904602c90a2348811a6b8963241b834e289886a24a886606d80ae5058fa251794565678ef254d8b8a21e886e2ca810a20f804e030881a41288de08f90720db81ea125965e420843a15c97cd08fc20e61a90622889055080cb4253440ff0008a6e03f904a077c00229b811a6b8801a16440ff2558952253895a29b800242681b6045906602c90a2006904626390a634881de41681f217d8202420849203f90720db935600b80f6108995a52089ee41e8a4216394fa54540ff0008a6e02c90a20069046426895a254895626390a6348894e077811641981f217d82024208492416832e0ca83fe40d80c61c3953210180fe3a2886253d847233b420329b8002416811641981b602c90a200690460cb832a080907a07f836e41c846a031966a3a28e8e53d952e2918a422e2899e22c8d9907fc00229b811641980b2428801a411935600b84ba12881fd080c00229b811641980b2428801a4118372636964a13a81ff03f906e218963233b41f30008a6e045906602b94ee41d8bc606c8c2641e8572169837215a96c642041df0008a6e02c90a234880ae53b81de42081f241d85a654641f30008a6e02c90a20069046124811641981b60468a260d485f6605904e2698a463e88e6e56781462e2906e2ca965e41c93fe424886203c892a23741df0008a6e02c90a2348811641981b6006904602b94ee18096d25d982e241c907a11a81b241d981641389a62918fa23a1872616a826203c827106ccbc606c41b70008a6e045906602c90a2006904602b94ee09e82ca0ad829e0b0908241390624128602060981652d9076426898e25590a65d98d222f1907a06cc582309411b006800229b9046046897a42781fe0008a6e02c90a2006904604590662b381de046898642981b60fb9082576906e120897a4278d2207c82622188cee06c8e7253d9ba107cc00229b80b2428801a41181164198ace077811a26190a606d83ee42095da41b84825a9907225e909e34888a21c98b420808e8a3a3807e53d952e4138a422e189ea27b90b241590621b6875e34f82d61fb41b70008a6e046897a42780b242889864298d22006904607c995a06d907211a872608f8e8a41694f60a79b0106dc1de0008a6e04590662b3836e0e6835206d907508fc1f265681de0008a6e046897a42780b242889864298d2204590662b3801a411846a08f906e0d395da0e690820b29b3108fc1f2080806e0008a6e02c90a26568b42046897a42789864298d22006904611a87263a3952e2e18ae23a18eea21990b201f83ca413823e171908108fc9d602b8e9e29b83260cc80020b586da633823e04f81e214482322f79075080d95a006800229b904602c90a211a87263a295c6033811a25e909e04281ff0b0845907cc1de0008a6e046897a42781164198ace02c90a20069046218882e33b81f241c846a07f9082576906e06c808639c95c6083906203c82020d6420f0a7992d080ca6e000886233b81f241c80b242881164198ace07781fe42095da41b8aee046897a42789864298d22006904611a81b239d952e2e18b3e4158e6256285aa02b8eb6288820209e82c209c818241242032bb846a06c8e7654b8b86398958a16a8e7257180860ca833250d810a41384020b5854205c827107fc00229b80b2428801a411886233b81f241c846a20b811a25e909e26190a6348811641982ca40d906203c855e41e87021e98eee53d847242641f3077800229b811a25e909e02c90a226190a634881164198ace00690460db96a65a8839a420906e0d482ca02182661a09075077c00229b811a25e909e02c90a226190a63488116419801a4118572044908212482ca0779076172907a42681f22188cee11c8fa25178e6e3bc81b21e9906e1c09072125831d07cca6e000811a26190a604590660779076172907a15c909a20c895a0d4897a427801a411811242082ca02c90a21248d222b3886665688126cc884a00b888a2a78bde41489a22918fa25178e863bc872654581f241c41df15c81b729b8002046898642980ae3a7898a42681de412411b0008a6e04590662b380b242880ae53b81b641d8832426901a548884e2198cee23188e21fe909e267811a4298bc63488f5a04f8152412987206481ca2f98572306411b29b800242681164198ace20c901a33b886654888e2427899e2138a9a1fe81b641d80ae3ad832a0cc81fe420820218a83a20e585e2009836e41e9aa241c870204642030008a6e0069046)) (q (ReplayFast.packedGroup 6 0x9389259c0024f2495f00093ed23ec0024f948db000931d230c00249748bb00093f5227c0024c8489b000910d225c0024ee489300093f1221c0024f74883000934d21ec0024b3486f000938d215c002457484f00093e9206c002467480f00093191fcc0024f847eb00093c11f5c00244047cb00093051f0c0024e047bb00092f91edc00245d47b3000926d1e3c0024b4478700092e51dbc0024bd476b00092ed1d7c0024b7475b00092f11d5c0024a1474700092291cfc00245b473b00091211cdc00249c473300092691c9c002435472300092951c7c0024a346ff000927d1bec0024a446f700091d51b7c00246f46db00091d91b4c00245846c300091c11acc00247746af00091cd19ec002445467300091e519bc00247846670009179197c00245c465b00091a1194c002465464f0009189191c0024604633000911118bc0024b1462b00092a517cc0024aa45e30009151171c00244b45b700090c116ac00249e459f0009365164c002461457b0009351157c0024d6454b00092d9150c0024da453f0009371147c002472451b0009301145c00248145130009139140c00243a44ef00092ad13ac0024ca44e3000935d132c0024ba449b00093cd116c0024a2443f000931110ec0024ec4437000919110bc0024ea4427000930d108c002451441f0009349105c0024cb44070009335100c0024b543ff00090e50fbc00248f43e300092fd0f6c0024d043d700092650f4c00249343cf00092450f2c00248d43c7000911d0edc00249543b300092590e4c0024cf435b00093ad0ccc0024f5432f000937d0cac0024c5432700093d10c8c002438431f0008412105844a0eb42f32d189ea3ce42d72ef8d12557426f2b48d42099cbfa183981d096cd0226789f20a88a3d095c7122d2841108fd71e3ff8c1d071c1620b381c507cd47a0e041df3348cde1d18c6d061c2f228498a5046c162511411701f8109044c2d609b40ff03d802d03bc18203c802d02cc2ce06140af2f185a656e401b2b2823e3588675000c0ae53b8a6e00080b2428811641980fe429801a15c81124208d260778c2641285f641d8bc6426401b0469ae229b8002006904603b86f9051c6ce33340ef0008a6e051908203b909e0459066075c316064898252d41470008a6e02c90a203f90a603b909e045906600690461248d26077904a095905a0a681d641c836e4d5849641b963233b886265680ca064898207382fe413807e51a8145075c01a0008a6e411829a02c90a203f90a6349849207c90922188cee03181d63a28e8e571952e6768109095c2e606095fd075c32e0ca80c657a41b70db84a24d540ff0008a6e03b909e045906602c90a22b2897e03f9082075825a415823a34081b6414423b357963d06dc00229b80ee42781164198aca075825a41580b242881b641b834e0e8849641c8b3e006904603f9082124832e0ca87121028e863ba897e0469ae21be839a00981ce09e82fe1e8869641341d70008a6e03f9082045906602b8e9e0c9833215c85fa41d81d6414868a1458bca42641d729b80020459066178907a15c80fe42080ee427897e2b280ae3ad832a0cc8d5e2f483da2f985461c281ea41541b70008a6e03f908203b909e25f81164198aca02b8e9e0c9833206d8d5e2f48c5615c85fa41d8682145825614f41b70008a6e02c90a2006904603f90821248116419905242c86921078e6e3ba81b615c860e10b87a906dc00229b80b242890b2006904603f908212490521078e7654b8b8604590662b280ee427825a4158b3e06d907241d836e0d4839906dc00229b80b242890b2006904612490521078e7654b8b8639b8eea3988ec61a480ee4278b3a2cf909241c80f607587a21ea98661bb8716168907a418904a0638a0e5d840ff0008a6e03b909e25f81164198aca02c90a2006904602b8e9e0cb83260cc8606090823e6348d7a4268c5641b905242c8bfa68e8bba120905641d8ce61a783d21478e7624e902e32240ef0008a6e045906602c90a2006904603b90a603f81b61248482420824241b40ff0008a6e045906603b90a62b280fe02c90a234b8d16420823a42a423f2b2823b181964107fcbd207acbfa34c8c4106dc00229b811641980ee4298aca06d811a02c90a2006904607a907207c90922188cee58c97da41b90aa0d38b1a2f488162a741eb0008a6e045906603b90a62b280b2428801a411836e07a8cee58c906e0d3865d07ac00229b8116419836e03b90a62b280fe06d811a6b880b200690460cb8326218995a013904a18396a65a8839a420906e2a5835231590761a081ea3f7959e5198eea05183d21ea904e1ed90b107ac00229b80b24288b8e5d5823a42c40ef0008a6e02c90a2006904634881ea33b8862656823e07c80ee41c41f31c98b4253640ef29b800202b9416006904602c90a20469ae206d8d2207a8cee218995a08f804e412819242681164198a2624980fe0db81f200b80c203b905a27b8a423e89456567810a54d8b8a) (ReplayFast.packedGroup 6 0x35f499335c8991427d47e5c3507f41f80022ff886620d842200c803a4278436262855d427c03a548855d3b1cd4e3b1509b1ea8ee63a7800e1485093515970d422c03210d50876198bf61c296e9420c0360f4507f2ff800210899ae41ec03a15750772c08d5a2ed4faf1368ba93d5d6de35c90553c2c44a1c487a25b997dd3b1cb560084ccb2b295d526bc4ce5b5497b27f8ec5200ccca302425f0c49901000c25e20d80e222888622ff878624b8f563858dfe3c28fae0f48eca109897a20089ae5ec96de10e842e41d8c861608d22000900e4048f2256794f620f80422098aaa2ac84362a990320648b7e39c88722bb824e2918756101827a643860205b9575000d94600050772ff897a3eb83d241c906b0648b4126bc25e218897a2ff8e160388fae0f488363b2906a10e8ac213681360d689ae01084360bd99b926bc4da04d88021098786321858226b9073010843526bc27a40a82f60c484061bd842e26b8d2a41bd99e291506b25e825e2ff80e23eb83d220d8eca109892e37f8786010843640c819239c8b4200b8c860d785820d68bf22cd824e101830e5db424f34987021198b8a3f88fda5678eb65628eea15384121e9824e05e50672aa8ab2153497b09780e23eb83d220d8eca1098f563c288a215788225b88ace413952256a9656321894e25e898a2a2835a581966610b843639c8b2a419843a3489529419c4da40f81360e887de1844faf0978bfe3d0c8363d096e23a34f43011855e548898a0c7c03e10d425f2ff825e219831e10d8ed36738e8f011855d397cb321228d2e2e2431f2ff803e097418f179818e5cb831e072425f3b4825e0f44b43263930a594831f0bd816d097d8522198bfe1e184360649062101825e11084da12984be10e8e721d58b421a0831e28182de4c28c860d6906e673855e38dcb8a3fb8f26416431f6148b423d581921c3831e10b89820c494de6e38c8615c906e56c87990c7c70e0348b420a889ee34b87a23ba8e863d284122ac8001097d85221990621018f663978fae0d7836e655837239c835a09e82f60c482de1098b4e67386f610b8a061c1855e27b80d22078f4a3d08e363a3825e076831d3ebd852219819241884061e190660bd83120b7816e1bd842e2818fae321898e5944faf34a85a627b935617784261c18fad419d8523d98e5e3d58192219960e4c280c203680de3218a0639c85a61c393561778426419906e41a8eea3b980023a18eb62fc8b4e0da831e13d854541bcd2a33e8d2610b889610e89825b79a6941ac5a63ee879e10e868652586f5419c8660a182a21bd842e5b79789418c4d20c38602417d9564d54ed32ff8ed20f493a24174fd70dc8fd5417c042157505b2079805415cb06414c4da40f47431a28d1e1e741131d08111413c9866cb504b0de802d411c70211894e540dc70a34194e540cc19203fc36e03f502f18084ba1f9502b13793a53e9c97a5be9521287c19e1dd8a1e3e98c05401c36e037802d3f5caca5214fd327f8fcb2d780f65994c07301877615a4fc30b782693eecd265ff4fab3ce8fd92c3d7b234d8b0d24ac2ea134960d249c92a2188925297c74209c41f316b84760ce81f1274cd6e2748a5d35fc9fe35f40ff20d80fd045c4820454fa700782713dcc7020da84113dad59e3d8455b20d80e227f802e15689753d8c45e4fe463f18f85093bec3125b78ea93bdca165a54ed721890f13b4d40a614401b2f486060064ecb06998d933cccf23f04d7f35f88ee29942ab28682e20aa4ec725f9a593afcd261638c213aecace0e6476709c826a04d81e61d0876523ac8ea5484eb3064997207085ee05b4eab27f89822994baf5ec8bad3a9c9fe25f830623c8a653a8c5be3ea493b348894624e8c265529a893a6c9862b19005000c0023da4e970008f61364c0023644d8f0008d8d001c0020014d970008d9529cc00229c43af00083ad3a2c0024a74e83000929939fc00247a4e7b00091b539dc00246e4e7300092b939bc0024a84e6b0009125399c00244a4e630009159391c0024db4e330009325388c0024ac4e1b000913d385c0024dd4def0009149373c0024af4dc70009379370c00248c4d9b0009261360c0024904d63000925133bc00246c4ce7000922d336c0024714cd70009135334c0024ce4ccf0009275331c00246a4caf00091a532ac00245a4c9b00092c9323c0024554c8b00093c5321c0024ed4c83000934531bc0024e14c6b0009199319c0024b04c5f000914d314c0024ef4c4b000936130fc0024f64c3700090c930cc0024364bff00090f52f8c0024314bd700090ed2f0c0024374bb300090d12e9c0024414b9f00091092e4c00243f4b8700090f913ec00213e4b67000917d2cfc00248e4b3b00091312c6c0024864b1300090cd2bec0024594af700091ed2b4c00247f4a87000922529fc0024854a6f00091f129ac0024824a4f0009119292c00247d4a2300091ad284c00247e4a0f0009201282c0024884a070009211275c00248749c3)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec80e201585022088abe59c895a253802e237835e2ca8b563ef8bea226527f49f8be14a0cb922f892820988bb21f5804a20d85c23648b860ff85b63c089fe3f488ee0388c3223783622ca8b562268cfa2fa8fbe01588214a0cbe22288b8621987d62ec884249d52732e48be249c927e0988bb217087d64a092870128be142cca1a42c52832188bd616d899e13797b2008889a2fa8cf6308901253d9b725738b1149fc7d62ec885a2f599ae49dc056140527349c885a0988b861f58bb249d927b01285b549dc4de03895f149ccb862f587d62109a2e140891b01385b5234cac25ec88ea24688d22a28fad49bcd22538526b2cc972261246df61286dd499cae243552635d380ad445c68a445525f2fe8d4a695525b0a78b19495c5ae54752532f18e65493cd422dc5247114873d068c1a214552433458a45241c60e241523f0c49861486cb46486523b2fc971d48dcbbe2f187b93e3cf8e2e24ab72ad971e4038f1660f523324f883d43ed58a43e522f577956948ac2ca577810a6678dde29194ee5654cbf5078cbd278cbfa3518c422958bd227852270ab89a66a252235588b7d441c5be34a9105487c99e34b9b660b185be577999e46d8061486cbea5c752171ff8d263c74ffb2ef8ff935cc9fe25f8d7230192132958ea6278520f25f8d7a2b28c55481ca1a03e50272cd99f53a0d0263a048f327f897e23c9205482caee1cf45a3168858a15299d6146520735e831a29940e703998a9480ccc607f8cad47fc2c247051fb53d91c147dc2c634a85be47d42bf0af82c637b51f7291999a50651db2cb96ca33c4eab1ff91d935fc31635f499326488ee35c8ea9264c8ee27f82fe278899147ccd723be41d307482311d2c98a1d251ef182860223051eb34f9b91479cbc630751e32918fa23c8959e55951df12287fe34985ba3c74fe72a98aaa3f951db26794e1475c2a227e51cf02b86b2472c76a471c5f604651c32679a8946fc5f6177878d46ec2ba5ed51b73e88f9e56794ee46d4f5f2f281523d751b712285ba2e28aa25f851b33088aae0e051af335846639a51ab2b98aee3a051a72bb8731468cb3611796f5467c1ae54382093c2c6923c2519b12284e9465cae632b4a373e88a35464c2ae5ed518b2d8877a33748e72398abe2125187461864617083ed461c5be16e8ca9460cd2a34883d9455cd6234a83ed441d99e6d949072b2897e2418d722c191562e8903e2fe910545fc0ca5c3411b0bd8119379d11e0338de545ecfee53d95c645dca4222d970d071c47a5f5418b06281c545cc2b6452516f2b0908d45ac4d20c087f51b2c53214a86ca0594c4f2b189863135167577999e20f974e566516322d8a41457cfee3f894f653b959a2ff515b4488fa1455da5261f51530bf89e1453c176153514b0559699451c68226c513f0d49b5944ecd223095137348911e3e3d5c2309490b2728d6e2424dab1a789b1242c90a0c68f8d050c2ae0504b1f02a84be2c78da9379cde65c3409734a945e36b8096291513324e9a0930ecc3a2a7512f0d796f144ac3660e08e5254b911d449c9361485123567911f2cc8b89446c93e533511734789a253f87a9247c982247831269a479b50f8799444c47a0a68795443cbc6309900e4008f22524883e25094cd26cc15e0d18bc65dd8c25050c08a26c814251497a1442d4765cc510712a8b71440cae643fd82a3f78b7d43ecb362ac840d2c8c6d62c850f72798a3943cc44a5e0509717594b9130c4c24254dff34a8dfd07dc2a207d4c1733e8c1524bcbc624b455b069855943bcd0e6814feb2638fe920ac82a6a850eb1159689439c58e62741332b28131438c58e6a5507725699dd3f1c9823f14fb72608fb5411cac24114c072ae9075068c1a23014fd323b8fd1274c8323b2430b0c289d1060c18266d50df24296c1436c30259f456f2c0856d435caca62350d30c29aed431c4ba6744ad71379779246c91a2b5501f058901d26acae626a9829429c98a07050831e9949a15148535eb81b120bcabe262953a214882e65044b32b084b1306c59a306504713582350f7cd0e0f74e072c09459306ccf62fb8c1937fc2ca11c8702544492f05485b2381478721a8865000c786000843523fc83220495ed238c8322048ad9000c0024298bfd1e1c8fe10e8bfe000842200e8bfe00087862388192101855e262803647486020f448e3108907a262892e21888e2385492f20c908221948e3124807a2198836064952223388c6238897610b8be60b28d2e24b8dea54b8b8e21c945e291492f064883600b835e24b8dfe06a810a00d83d240c98da39c8426031857605e9045420da1642048ab2e288aa601507f20c8fa535dc702151418703c818523fcbfe00090c6108907e23f907904cc4d635d8131433c4d61809355432c60251150c72ff800241f8e16216985223990a9430c372177839d42dca1a62b90b325d82721d38c0942bc03610850ab41e8421429c03210850a32638fd73008fd5008cb56354802135fc982) (ReplayFast.packedGroup 6 0x7d851a145837203b421708583f210c86234a4859110ccabe0fcc8360fc42172b0821618c865a191843215c85a616387b6670866510cc862193807a202883610c86523e9861b00e859110cc8621938c6a2b08d2a26782ca11c8fa2667945636985922b8953a10c865e1188dfe042866603089d1085c21613ec032323421708585be0af421708582bf00c8cd5085cac220d8d122af953a2398a8a0858ce234a8cfa2e88b5612642173448abe2b0883654e965638e88e62a282be0858b5621d8baa38180f211084fa3bc87a600c8e6a1c38a4d13ed45e36b8c2624d8bbe35d42172c28d122af8ac2218883654e965638e88e62a28a921fe82be05380322158dee3868e6a2fa899e1c482d6085844253c42173988b0a2d287122fa8836548894e2569656053839664583a20d7837218485c6143861a06b8176293821632d903a5078eb63b790e21e9879e13c844a19585361ce83fa05982120868269085ca4e14388a22188c5a13e844a1ce86e20fe8c9e02d822a085826913ecb4a1c487a64208eea3a1825610280d61888dca3a484f9186ce0238292823ab941e3b98e924388cb61e790221868c6135dca462594d1320d8fa62af4bef3388cfa344903e2c088b92c2c03231748d30538b0e20d88622b084da5ec80e21c5887604d812e3b2827a12c92960108b0a234884a595894e2a28a9258183a20e5966641486120d78b2a3388d864a88fb208a821a0898c9e14d8c5a13c8d761c78392221832a3198bee4ab4d77086822614d84f20b4827a34392a64ac8d763e58ffe30989364a78ec24108e8a6dc8cb61c48a493a2ce8a21e889e1c092a935dceae5078d764388cb61c486294acc49a10f8dce11692af1c292ab11290814a9c41633488820f885f2283899e1cb9b725088cb54a8c16627780be1b88c9e0fa942614d529f0b4821a089853613c8d766dc90e22b44d7721e8d762274d0f2fc8bea2274b0b2b0881615e84ea138880a2678d2a0b58e4667a854a184914642e85a912cc8622b0830202f8b0a12c87de5764b0f09888661218d0e19685922c3929300e86312c3c86669f86464a48f224038b0e15c858e37e837219952934168c692c3d7b24158ce21368c6a3fe8c2232b8bea2c38cc5343c8661218d0e4a4929b01085414a4c8661218abe4a4929715c85be1668dfa0dc83e14a4d2925ec8866136814e2c18ac201084e213a80164a598c639189a20b552975ec90563388ac258198fa0d491094a4d7b221990563388b062b08fae289817e35383520d38b7204785720108842442c54a45185a9343c86669f8abf00c8042144468701881fa10d803e0f441fb07e80620ec803e20641fb01892924a580623b1883621881fa32a8c6a193880a003804600d859218c953a2af88ea038895a253887600b8fca331835e1978bea33d868646186463088456442468713786852e5cbea33d8c111a1cc6a08d802232b8cc63438bbe67e8bea4008c1107ed296018929a07e866300c83c507ecec621883ce267880a0ed814e20d97b203888760f58bea33d800a0108d822af8f8623a96562a28a92256894e00b8fca237837a3398b2a07e91860fb82c60b5871236686621a184421338b961e987463b791465078dc232d86e6387cc5a32546871c4813604b822608a82d20288c9e2bd874631689f21128cb9198c16633b8e1e19886561a18b3e63c8dc107eccf621883ce267880a05384de08d95ce36681fa2bd529b00f80614a5c0623b1929632a865220d8fa644152970188ec620d803e3588fa60108d814a4c65a00f88c14a3c03200d8ca9210ccd221084e93b1c8663b18caa66b91053b1c0423b188654a2d9ae653851d441c04616450470108c493c0c6921e64ec766b8a5300f8d8126fd9ae68b894713886970118d61018c0622ff43df13585ea0e8417f58195e25848fad018cf021f58ba62e48be21a589be218883601883de2b08d922f583fe37c899e16f8d2a11c91063e7850238294ee54e96563098e3a2518c326a48dfe11881f605f43df2188ac213590460b08bd62e78d0e2ef83de3e794ee2948c25018cbe23b188620df8d8e2f583fe36d910601852833808e0a3ab941e3b990e232d879e18684f9441c99e1ff91053b1d04613588622f585b62e7899e5ec8d0e2ef95ce6c580222c483222268c1a5529b7126fc26221989be16d848623b4a5315c85b20e883522f049bf2198b062b099ae69f95e214083fe338881e16f82c6577910620f893669846971a589be20d8b863e988ed26fc8662e1884223bc04e14046971a58b8616d871723b89fe20d88622b084da0388ec604d812e3b2830602f8c0a0d38b0a12c8396294802625d46974a08ac22198b062e185b60ff95e25df84da16f8ce23598d4e3eb96ce4378b9e2268b722c48c3626f8f4e0a48716052869601b8e1d4a0d27e2e195f616d527f2199a4a2e14f033c08bfd21dcb5621d527309e81ad3c0cba649c928249f8bb21f5826220d8b922f885c236483fe4a18f0234a85b6)) (q (ReplayFast.packedGroup 6 0x648836038802e0d78b9206e8e922e18bb223d887640a8102228899e3658ba60ff889a37285ba34a8bea2528c2209e82a240381360358e8611084b60958c31056c0222188bd60088b76018882e2e485b61408ba61ff815a0ff80522ec8ac21538b862678d2a0b2906e14bc572141c5a616382072f099c20c8415b0088b9220b85021ff8d7e2e1899e056850636780524008bb22e58ac242384d62268a8e3548205141cd7e00888622ee8bc62ef8bc22e785ee1b38d6a2c08ca232589de0be81621fb852e141863d056c02220b850204f80522ec8ac2432908e0be835230d815a2f0456f26d8d1e0b194e1155cbba1b24023008856e1558fd2312902301183b53f4c8362dd882e41386853e1c03e31a455715b802220d8b7615586864138f863f2cd823f0c04232a4f8715b88360088b7615586863cfd04e3b0c0462d7c03e164455715b80e220d88f621d8022218819220b902a1798e922d78d820f388c20fb91560f58d622018bea267800a00385562528a463aa90ee15c85a61638fa23e68f962ee8d9a37083ca3c8942a5078b025ef958e20f8cee2778ce62a9820a1c48cb61958c5a32745573a48d6223d80e240a83ee064883600b827a0ae82a204d812a33b8af612d8a1a3f081820de821215594452d7c02215b8e92179882e038883623d8876011853e15084e22fa8b5d3a4c0e2064883600b8fd215683792d7c56e23d80e240a882e13a883621d853e00885e61508cfa16e886215e819200b835e26797e2403901239294f65cc8442115813613b827a43d8fc9179c0e2064883600b88f6218898e2ae8e920bd818e0de8b5e3d389ae02f418f26385e6300948a063455b06489821569b8d3a4c1365cb84b60de4e8b00d8c5d356c2c20b2864515bc02215b8d5a381c3c636ac03e18c4d5b008928d353c03232a4ceb00e8c1b2af8631062c98e064883609e82ba0a8867a2938a1a03c827209a89761bb81e22f98c022ce85c60d9858615184f639985fe06249c3218899e26889c115bc82e008856e2fbc51200d8d81252cbea33d9551235c03638648d328698991d0c19220d8af6286869f5fb80f209c874e412467735885d700d8ded15bc02208ac03a08a44b332382ca320422b01183c5089c03a3354023089802206e883608a904e4118c6908ac22600881ba31a88d20cc422700881ba23d84da038813604b84b201b827a20d88763b28862089904e08a857a10cc042193422b2b084da616886220588f63018d72202822a13a85921468e4614f84e2053858a1c289b615287422f2894a3bb422b23d84da2188d7208a838b010865108ac8f61368c06010899e20286463318cae3418a463e88f9e0038da63d68ae22f290d61ed4227089802206e88f613680e204d812e12c827a20d88763b28ac22188c821c588922368c8a1968bf616280421508f865958a922a296060e883964148c9a184835e36192a23ec82d21c88a0a112817640d422700881ba2188c0e08988d219341bb23d88360388876136812e3b2813621882f606e80be4ad8c09089c80a00888f613680e204d812e12c827a20d88763b28ac22188c0e1c58c0a06e88d219186661948cc62fb858e267906e1648f865958a922a296060e89052197861236192a23ec822a0b482261cf8afa327844a27c8c5a43941bb23d84da038812e04d8ac220d886206482f602f89ae42e88d606e42372b08d5a2f48b0215b82060e286763e0421700c8c69008c21604c84d62b0823620d886210c8d4e1a783de0e88cea1758daa39985c614486323238e1a3988bc654e8fa620289b60088dee36788564008c1936ac86236a8df700c864d36ac13236a8daf00c865936ac4d62b0823604c869e0e885720f78cea01e880a36a89b62ef8d9e3d6900235d8ce20818ae23cc4dab1358ac208d803232b469f2b088362a6834e0d48a8e0818ce223985921508e4616a854a1a785b226c4d7748d8c25353c432344c03a010863133ac14e05787b510cc21604c84d62b08236180882e45b90c257683522a382063388cea00e854216a851a39184321524ceb323873a1718e6239984331608da9085c21620b8432318ccd600e84e910cc21620b84322e8cc5e1dfc03a3124433085903220b81922b0886210c898e18390a24ad826e4c28f8209e89921df880600e8dee386873a2158e62267809233a8f3d1dfc862144857a13884ee16a851a14f8e46202807a2678702071ccea2bc81c63cb8ef110cc21620b8ac215384321df803a2d5c57232385a61638e6667085c51e7c58e10f477f15c8542169858e15299c2146454f0648ac220d89fe26089761538c0a0dc85de065839a07282fe63a454f26089fe5df88623538b5669a8a56381915110cc21620b8432201903206481aa20d88a2218803a3238dee3868d2a267999e46e8a32291867a279827a0a88a4e03b80f209c826a0d783721bb81e2171877e2fc8ca65f889fa3ff8f8a3ab8df605e854d10cd03220d8862144857a138854213b899e1188dfe) (ReplayFast.packedGroup 6 0x3dc8252290851a14f89ee0dc85de068444f01d810e00881922b08262113826e263860e42892b64c28f82047827a00e8e6a1ce85c62158e6234189ea2fd8f09113c0760438ac212d844e0478e3a15c85f60d3803a323873a3998d2a45144b70088262207880601d810e0648ac2110803a3238d2a20f8f223ba8fa2403984a02b867a399835217d98160e68a4e0dc82a25c285c5113c022098881e01d810e2b090c200e8c8e1718e6a34a8bf2163836a2d38fbd0a1c2861ce84621cc428711e844a39a4077043802221984862e8810e0088866121807604c8c6101dc10e008819221984862b082620a1851215084ea135860245b90ce6c595da5a983360d4835e007851a16a84ee15291d201d80ce2d3844e0578bc6160894e12d820e042851609e98be297853e38c8cf615bc66a26c44b73758dda377958a52494ee104852230986ee1959b4d0a1c10e0a184b6008826220788060438ac2430803a32385c639a8bf20da8b4e3dd883d12dc10e0db90ce089439f20787221cc87362d392390a1c4d6089413b2ca8ce20088262207810e2b0811e0e78b720d78d5232083e22fc8ab5043c0222198b0615b890e66b828604e8d820438d6248f8fc1043c022219856e66b813a36082860438fc2008886666b826236083b62078aba243818e0f28ad611084b63398b4e2c082de2bd89ee03488bd2c0c3b62d3898e0648446029997e04a8af603089ee22fc8be27d4ad700882622ae818e0f288660ed890e2c1978a2ea8bb633b8b2a3388d4261283d63e589ea2fd870a36c413b04e802221999ae3b049bf24384ce661413b008886666b867e00888662c1856e243828648f99ae04e879701184e104ec0220a18aba15b818e21999ae243810e011851a0d9858604e827a0b782f6145851e1c189be368879527dc0d23dc479700888662438b061e98796338868e2ed84ce16a49bf11b84560acc5aa5d284ed04ec0220988aba063886666b851a1618366263819224384465e1813a2ab80a65e2854a13b997e04a84ce2d3870214580c216a84120a886823a198c10a1c022219856e66b890e04382623b181920a183b62308d8220182b2358831224789826e39a662ab83d663f85723668ce633e8bea1c48af63fe89f63ff833f50797dd0acc02209883b621999ae360881e2438d2a20f8f223ba8fa2403984a02b8cee37082f6029978a0468aae65f844215c8ce655f8af50a1c02215b8ec6064886666b890e04382620cf89be0a183323128c5216e88060c4891e2609a662ab888663f81c230f8c6633e87122c6813e2ef8ffa2d489f6557879a3ff8c7a32f42870088866043856e2438ec60cf89be66b8286011854213885ba0c4891e2609a6614f98fe0ac8e4526fc46e115813a0c48dce5d284590a1c33e008856e3b1886666b810e09e89be01184e214789820a198fe1454aaf03784b604d413b110846e115813a04d80aa037873126fc02215b8ec621999ae243810e09880a65e2997e3d3812a11080c2011854214584ee16e8b4e0d8870e58597310cfc02221999ae0cf867f0118c490cfc022219856e66b810e2c189be0cf8046150851e34a85ba61280963e78e5253b97e23fe8aae2fa8e465cc853e110845634d8bae2d684ed0cfc02215b8ec621999ae243810e029978a19f8f4e133804615084ee16a833e43a49bf008886666b810e0ae82a219f8046147467f008856e21999ae24380a665f8046145462708a8d810b6c03614442b31458bbe305429b0ac829a14782da14545630b282c618c410f008886604385620fb80462104563043802221989be15b44df01184e9111c1c207385fe05b410f008886615b99ae04381db13a80460fb410f008886666b890e0989a821378ec64e98192672830e030801e03696ba5ad806e2c0928a1508d8231284ee14585aa26981562d3836227b828a111810e5cc857216585ae00581ce146854a25585661588ad615a84f238c8e461bb867e0ea81da1898bbe3d68ecd043ce4e38f8e2a53d958a0828a3a04384112c0d0220088262219890e3b184de4e980da03099ca20780463398af62d389ee5e798052a3c0360fb49930f1804614448f72f495e5179caba527456f0088ec6650823708a8bed056c9ea021d00e3e88b9633d893628c402300888622f5815a20d808641388f6008886214082362e191f235c8be213680562ec423700889920ff815a20d808641385021ff88622058aba17981ba13682362f8985a2e78bc22f2815215b45e7008808620d815a41385022ec85e607149930568836021904e008850204c997a23bcbb2071c0562f8408700888622f5815a008886216d80862e181c60fc8816140823626487ef0138be1071c02216d8bb24a180221fb4087008815a0218be20fc88ed021c0222a383fe0b2899e056886220b881614087fe0148bb240c92b609b823630c87262268b9e1c480860714a8f056802204c8bb24a1802205681322ec87ef20b863f0148501056c0222188bd60088b76018815a))) (q (q (ReplayFast.packedGroup 6 0x3d5923e23b409701d87ee0088076219808a2e1807e01489062ec407f00880760228b865df88662dd80622e9819201f85b668b83122479b8e0ff89be2ab9a6622685721c98c322e78cfa1c4844a2ef8f0101fc02209880762e48ba62dd80620228b865df881e21980522ec8ac249f88be0ff872611e852e01f85de17d83222f08bf22f18682307900e4008e863c8949220f8942148833638e8c320338b4e3dc407f008826201d88665df88be1c9847a2608192073811e09e82fe0b98c3230d8b12033868e01f870e5298109022c0222198b0609880762e48b7602280622f88aba02585b62439a820ff82c60278bb241584da3eb839e3388d426168b2a2dc87262268bc22ab868227a98de4218321027c07602281c5025c0761fb808b01d8d8e36d81aa0278bb20228ba60258102016408b008826201d8b9204c826e263860e42883fe226808a0c88d0627a8b461c28bf65184097008826201d85b60278bb22e4881e04383fe0b28d2a025857217d95de2f0926220f4097008826201d8b92207809e2ec810e0ff8d2a16d82ca2b0819242e811e1c9828630c80ce141922a025807e3bc8c361ea957e1a08b126058bc1043cac2008826201d8b92135860242390ce6c596a60d4835e0c88c322f08bf22d38bc6160823d027c02209880762e4881e219805216d810e0ff809e15c81422e98aba06385fe0c88bc20d9819a1c9846e0ce83823938e423c9949220f8942446419b2ae890e2c184ce5d289ae4938bb5050c09e15c802209880762e4881e01485b604383fe219890e34a81421c9910e2f085ce0c883662fc8fbe5f88b4e22c901230c94f62ab827a290409f008826201d8b92207805216d810e0ff81923638dbe216819a2e98aba263818e0228f8207381ca0c88f9a5178b9e09e82f604f858650a8ef23478c3669397c6027419b008826201d8b92207805216d810e0ff819216e8d2a05087264438bc25ef8c3661282ba577999d050c5ba0088866243807613389be5dc974a0b78c3630c8b12269845607d410f0088866243826201d8b9265399ca40a8c3630c80c203689a62d38b1227b828a3d28a35022caba01d80220988f822e7819a2268d42593407700882622198b060438ac212180762439a7e41584da3eb8ce22ca839e0228b0e3d58c06350985a2dc9aca2ab80a609e98de13084ea164851e16a84e2391853e1a389ea05044c30e2813a13086930108c69130c042199873e32b8cc61ed869227a908504ec042191408b008886604380760e7890e4158ce269f8486064949604e85aa13a851e055868e022844e1388fc605b825d113c9a60ae9452612413b008810e2b0807613681920a68866525839e24390563389a7e04e86ba15c85f605b844e097845a1308c89113c10e0088ac201d886669f84da2439056338839e064829a04e86ba17d85725258cda1138cce100869a26c46bb064829a4309b8e0e88cd210f845a322835216384c345184c90a6d85a2d0413b008880601d810e21994960e7890e4158ce204e829a15c85f6130876a1ac83322f182ba45244c320184c21ae867226982ba055868e612808a51446bb201914666786dd130ce7a1c8999e612439f24380aa130429b04e8806008810e2b0807613690c2219949624390563388b060988dfa42e83a2047835e00799560d498c604b827a01b829a1da86b20cc8c3e0578e2d0a6c39e201829a00386ba326876e257844a44546bb43b91461ee439f0af88da15d876d0afc5a6163878d0a6c39e39e8f96612413b00888060438ac201d84da43088665258b062438fae4159a7e0e48cda0f88c8204e89a60558bf215c85f66648bc610040770088866043848601d866a04380220af80772108076008886604384861ae8512138829a24185410a6c022219810e121977e22f85aa11e829a2b5857217785f6146854a0578bc60d1868242685223388e9e6358ee643c84ed2b5c022098886604384865df88be16a847a2608c4a0648ac204781ce07284ee0bf82e60338b4e147816e145868e0d4870e0e6835e0dc84121468e861638eea44446bb01d810e008886600e8dee1ae890632346bb008803a219810e01d8dee5df88be1ce8c5e21086ba15c85de17d85c63998bf20578bc60d186825dd8c1d1aec02200e8866043807637b977e22f873a260880606488422c181ce072827a0bf813e19e816e0228e2e39889ca3598bde2958c923288a021ae8c7122fcac22c195b5210c07622f803a008886604384862109a4a13848bf01d810e00888663359a4a37b444f04380222198c826928c8901dc022219810e1218076113866b144803216444b700e8c5d113c02201d810e0afc8661218ce9068c2be1914077008886604384862e88076043802221984862b0826211385120b281a2150826e263860e42892b614f8f82047851a16a8d0627a8bf63918f0a13b41a3043802221984862b0826234a81a213b811e38e857217d834e44241a334a82ca0338b4e118970e3758dea562945e) (ReplayFast.packedGroup 1 0x9440630d485f60e8402301d8b76022806201f802221985e6140408b01f80760089942140407f01d80222198b060228b865df807e02585b6)) (ReplayFast.packedGroup 0 0x1fcb6a59940770bc8f96))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,92244),(1,209412),(6,34022458025),(8,123477),(24,15967258235545),(29,1173227150049376747534),(31,4584116754405219470),(33,7642581712182230101),(43,13237652003521077),(44,6450375065678484),(57,8986265760115857),(59,14251550391961),(63,27829031574),(68,7824218603207318),(69,4903895325304168974),(70,12668718363281),(71,32394796713),(78,13214559797253),(81,9024617015509685),(86,7642581712182225487),(95,583818867427093246585948305),(96,15281266963089),(97,8987504598662806),(98,384364436180271550253286834704),(104,13214578409477),(108,13238136261078581),(109,25952345769),(110,16589221343889),(113,20420252164),(116,612870921568519225505307278),(117,30249669273),(118,13769709223941),(119,4620675383698242753),(122,8989434394562776),(124,1182775522465391333926),(126,17065018712149),(127,17557489045720),(128,2309825313512119825),(129,8175441405306884),(131,4903332583522968076),(133,20427842053),(137,13213486055429),(138,22586364421),(140,4566244057063717050),(141,26887659525),(142,8918788485787832),(144,33470896809),(146,12393712139410976),(147,344440449253152350140874116120),(148,12393639388676640),(149,2787749812204392434702),(150,3248918768094849303071),(151,15482456975505),(153,9024756202427033),(157,15973174319817),(166,4493760120536509585),(169,25323291072560),(170,14250881662617),(172,3754221449626278956),(175,12531135709753),(181,1155104489639025864724),(182,13763241595397),(187,17556943497897),(194,8917137873797789),(199,20423135749),(200,47737860),(201,62972006),(202,47762486),(203,53529676),(204,65073254),(207,3811562970768238738479),(214,52308),(226,15413589086725),(228,50383936),(235,40012109867),(236,32256352296),(237,44092456),(241,22586347536),(242,24471694376),(243,27424495656),(244,44083240),(245,34135407656),(246,32262643776),(247,8495402543567524),(248,25817546806),(251,25813876776),(252,33483497161),(255,50364420),(256,25817022516),(257,50374720),(261,27430787136),(263,33873262656),(264,37791760),(265,47753270),(267,58769492),(268,14039194309125),(269,39888920),(270,62971988),(271,30112530486),(273,8775773572903574),(275,1182342012519285270540),(278,30109909036),(284,6345332261578375697),(289,32400315049),(294,34150087776),(300,8738937776423457),(301,19354128901),(306,30112006196),(311,13769681949189),(312,30117249096),(314,26893914176),(315,26889195566),(318,17061789053445),(320,52465668),(324,26881331216),(325,26885001246),(326,26891292726),(327,26884476956),(331,8174404173591044),(335,34143796296),(336,33338486856),(338,26890768436),(339,8742315925263001),(341,3483265298953482357),(342,15489713386129),(343,52471880),(344,10464713277985),(347,1182774357670665411077),(350,27432884296),(356,26883428376),(359,32264740936),(360,2300517795752577364505),(362,26888671276),(365,37756932),(369,24465402896),(373,15412515328517),(376,32250060816),(377,33483496137),(380,25815449646),(390,13764302742021),(392,13764334202885),(393,13766481694725),(394,24473267246),(395,32257925166),(396,20438855696),(399,26854302212),(401,25809682456),(403,27420301336),(404,30104666136),(406,33325903896),(407,23393754136),(408,11564209943045),(409,24467500056),(410,13764334227461),(411,32253206556),(412,33326952476),(413,15415749165061),(414,20975728656),(415,26870305285),(417,33330114672),(420,20427870725),(421,15415736570373),(423,2051324552464346201750),(426,15966452142756),(427,27421349916),(428,40946716),(432,24468548636),(434,4402316488850622616),(436,20977825816),(438,30105714716),(444,31184476841),(445,40937500),(446,32257400876),(447,27425544236),(453,8742315925262993),(455,45141036),(456,33331146796),(457,45111300),(460,23398997036),(461,24472742956),(462,23123220496),(463,23125317656),(464,3735782641662971934),(465,23129511976),(466,14251960914585),(469,45131820),(470,32259498036),(471,27427641396),(473,297643356334080647951086592654),(474,47238196),(475,33333243956),(479,26870292997),(481,105549),(483,24474840116),(485,15420031521285),(486,1182775448799324172336),(487,7893822558208569),(492,24204306476),(493,24199063576),(496,32265789516),(498,27428165686),(501,62971908),(506,32271032416),(507,20420239876),(508,33348972656),(512,17694256389814),(515,32260022326),(518,32252157976),(522,8671327497851542),(523,63279769),(531,34154282096),(532,1182775346344764927541),(533,34129116176),(539,34144844876),(541,8988604248198286),(542,34136980526),(544,34141699136),(545,66649190),(548,34156379256),(549,66649172),(550,66649092),(551,34139077686),(554,3400114143649218191365),(558,34157427836),(560,33330098216),(564,3735783672456752270),(565,14038120550917),(566,33333768246),(568,33474056873),(569,16589229755588),(570,14871242837137),(572,17141403058833),(573,4620604807448713885),(574,33885845616),(575,29044871849),(578,17416280441489),(582,19346502148),(585,16522794078352),(586,7226081861771918),(587,1117688336473974125078),(590,2183724730905804821),(593,15420050423813),(594,2292093010876330016),(599,33887942776),(601,33881651296),(606,8776398367452822),(612,13766481682437),(618,7516410003305302028),(620,1182774357739384887813),(624,17345116682837),(628,27025822350),(629,32253730846),(632,1206504260041159057971356),(637,1427171107017772912107039),(641,41461790),(642,33327476766),(643,25811255326),(644,24200636446),(647,17548210684063),(648,21247310876),(658,23395327006),(659,21244165136),(660,13766462812677),(663,4005999924976888974),(666,27421874206),(667,23126890526),(668,206950),(671,30106239006),(673,34132786206),(675,13216704897541),(685,605581067400168597654566),(687,26881307141),(692,24469072926),(701,22590017566),(702,21246262296),(706,19354104325),(708,41434116),(710,41471006),(711,14112771101329),(712,4564868905703917708),(718,25002275856),(719,25008567336),(720,8773300878912657),(725,4475745237612130832),(727,13764315337221),(729,25004373016),(737,58769412),(740,52228),(743,66123780),(745,65073156),(748,44060676),(752,47212548),(757,53516292),(760,39858180),(763,13766481711109),(767,43012),(774,13764334198789),(780,45636612),(781,40908804),(782,4493904712769303204),(783,66123878),(786,52481096),(787,17144231334584),(788,58772576),(791,37800976),(793,45665326),(794,39898136),(795,33339535436),(800,33336389696),(801,65073236),(802,33344778336),(803,33323806736),(806,33331671086),(810,22588444696),(811,33862776856),(817,34131213336),(818,17134816413849),(819,25814925356),(820,30115151936),(821,25807585296),(822,25810731036),(825,23397948456),(827,22589493276),(828,13238067548966456),(835,17479206497895),(836,20438880773),(851,11565283680773),(854,13214566072849),(856,30108860456),(861,6782292688049056312),(864,26887622696),(867,199172),(868,201220),(869,203268),(870,33866971176),(874,10464698572805),(875,17062862791173),(880,24203257896),(881,30118297676),(883,30110433326),(889,605507009113395900195333),(891,30102568976),(893,14039194280453),(895,572302545452346237541905),(897,11565310943237),(901,53520460),(902,27418204176),(903,9024618093443195),(904,27426068526),(908,26892341306),(909,1182631125118641004549),(913,33875359816),(919,6633281576681374249),(920,33860679696),(921,24196966416),(922,23391656976),(923,24204830766),(924,45656110),(925,23394802716),(927,33863825436),(928,2300879211491547478060),(930,19354112517),(931,26865586693),(933,199270),(934,33474581188),(936,13237654560997913),(937,9024340657781393),(938,1182684709680113270804),(940,7613662932056217),(942,13837355273380),(943,13237654829433399),(946,26623169166),(948,7223329841762821),(949,53779460),(957,8989155077754006),(958,17622439375505),(975,8774535545639429),(976,14244415296005),(983,7642509348149684761),(984,12956660209049129),(986,14962169418112553),(988,2787443567430671031822),(993,20427854341),(995,2310108304891211824),(1001,59085510),(1002,12990605080431630),(1005,17141393076881),(1006,2953662774322323807776),(1008,11565292343301),(1009,15486220055185),(1010,13766483791877),(1013,33476931241),(1017,2310108097380380720),(1018,17141389669009),(1025,13629988875409),(1031,25951550105),(1032,22575354373),(1033,12956660215340585),(1035,3483476885552578713),(1036,27829031577),(1041,26870297093),(1042,6979036016356494),(1043,33473006737),(1044,9023792378630801),(1046,22553833542149),(1047,7225464328634513),(1048,14113441133201),(1049,5588092415683620374),(1050,17135353279121),(1051,605580796726036592095264),(1052,20423152133),(1053,33472999575),(1054,26865574405),(1055,115401),(1056,310042849704372901139991584),(1058,20423123461),(1060,14956660972067845),(1061,1163605743079612559469712),(1063,520328735690816452041733),(1064,33468273305),(1065,13834129845396),(1066,26881337349),(1067,19349393925),(1068,615307459236303534907272334),(1069,1173142872071914156534926),(1073,17411977073292),(1074,13285583827604),(1076,8917137871700637),(1077,17142876564137),(1078,14250881137297),(1079,15489443117713),(1083,2256063799923589140),(1086,3811291907128456664078),(1087,1182631125463984277516),(1088,1182847403936653281292),(1089,13764307202053),(1093,1154671896408190378016),(1095,12956660215356976),(1096,14962169424420400),(1097,2842476921214979033108),(1098,605507009113946733957668),(1099,1542613132699960921670),(1100,1182847685618461601824),(1101,1118121669611719782448),(1102,13237654561014328),(1103,8917895124970153),(1105,1182774358082982271493),(1106,1182684709678894561797),(1107,2861373215735851531801),(1110,12428894634024496),(1111,6651578137356288004),(1112,12393708108136463),(1113,310057460265714241926361120),(1114,4618489546242603665),(1116,1182684709678893769221),(1117,1664784068425468210061829),(1118,3405733542928008094213),(1119,4902699262812103173),(1120,16518478099041),(1121,13216728019513),(1122,4620674968152006303),(1124,12393708107610649),(1125,8876922322065944),(1126,7050083742802473),(1127,435012128680431310088204),(1128,1182721302663089902118),(1129,6133915688671790),(1130,17340423264845),(1131,6767375987008016),(1132,1778342225789299485332004),(1133,3258160437107123061289),(1134,12393708107629085),(1135,12735826127924),(1136,6345333362702719520),(1137,12460949320337),(1138,5956968414235700),(1139,909911710078079863526556188),(1141,6309479387762295329),(1142,2310319754719293488),(1143,1118067273332833944105),(1144,605507009749741753884704),(1145,13237654822088757),(1146,4602590203049771679),(1147,13287729459240),(1149,2183161437357355542),(1150,7732442047932832288),(1151,3248810681703792390673),(1152,4493762867026786328),(1153,7296451411525270),(1154,6062172554959384),(1155,8777706452119721),(1156,620162356677075931498387601),(1157,572450443946410979389488),(1158,7444423328573197350),(1159,327109264998857409526776471556),(1160,3400114143653118382660),(1161,6345333362702694937),(1163,310057460265714241922687008),(1164,22555714163270),(1168,12393504101939232),(1169,6062172539215384),(1172,6343098851699216),(1173,6777678926930274857),(1174,10871392977425),(1175,17556943504056),(1177,17137503916653),(1178,605507009749261522067485),(1179,572478294629751507140628),(1180,9862695543385108),(1181,26854306308),(1182,19338113540),(1185,20411851268),(1190,17069305246213),(1192,161305416131272513749943745327245)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x548894e115408702581461a18b32228886609e81f223083ee32a8d220b082960f18af606780da62b83d627a808656783362e241f30518096228886607c865a05082ae0a5867228280a6010840e15041f3051809607c839e00f8645103c90265f439f1a18d2209e8b322288866008804600f80125aa839e1978832204890211783623d8884a21196ae3f88fda2a08a7a256894e1cf942e53b958a11583824958afa15c85961ed80d219986ca10384fe0ea8b65115c0da04a80a61d9439f348827a21985921708296145819e03698ae14f91da0cdc44258341f308f814702581460ed8e8a2288866673867d051c096228819221980220cd814623083ee0ec8d2207c99ce0c399ca3608b6e201881e601800e4598f2243b85723e8815a36681ce29083d6253895627b91ea2bd41f322880220ec8d222cc88660f18016003822a43b8d82366883226281f22c5901a54882fa0b88a822238cee2bd809a45c80ca3e88bc65158dc25c381161b384420cec3fa1d141f3262833a3ac414722888660e788a2064886605199ce07c8d2211599ca01184ee11783623d88fee3f894f650b94ee6a2973249589a615c854a5ef851d115c8a2219814667384dd07cc8a221981466738022066414722888661158b32348846e3358016011800e43b85123988832262900a2c5901a5488a8229e888e07c82fa19e89a64528a462f18fa2399959e0518b8a1f884762c8873907ccb16262819242999723ac816217699a239985c61f683662fc8b2207c873911bc48e45e8b89115c02210ac036178433702588a2219802209e833623083ee0ec8d222cc842a6738d8220798065058fe22e2844258380c20368f4627b8af510ac8a200883b22cc8d2209e88660f182b633b86260cec0220ec819220c898a204997240697f250e85722a08a76370888e2f18f8e110848256487450cdc8a221983360ce839f00d8c8e673835701185410cec27a22881922198d220ce99ce13799ca01184ee11783623d88fe250b94ee5cc925615c859615281ce14697be253851e0a285161d381810cecd2209e88a206488660ce80360058046004800e144883226299724068eb25fc952215c85da2a08e6622385c649583662fc912a40081f211099fa1ce8b22398433b3488b3209e819233582b61238cda2e280463f884ea53b90a649581621004337228886600880360bcc5e2673819b011859d025c09606682873e183b5066c0961a182622188a2606682860f388c20fb8caa202899e4708d22053955a53890ee3e68dc22ee8d9a198800a60a8ae22bb87461318356436979a27792a234f81450a1c09609888620a182db00f864d0a1c0961a1819a098823e09b80e2267880a20d88624708d223e88f9e56794ee409803e495864619787b612b804616496e223a813604b895a253830201b802e59980be369842a0d586c62b883e909bc03e196419b025826220d827a0a1819a0fb8caa0b082960f1826e2bd428709e8836218841619382c20a58e1a29a826f038819e2868285066c19a09e80961a1826220d823e038826e1968c82150829623a8a0a256894e0a1c8d25fb904909bc0e2267880a09e8d2200f800a16486465b8813611084c64828f3508fc03636a42333568cd507dc19e48141d316482c2144419b09e80960988836289883a26580460fb8caa0b082960f18af6038819e03990b1050c65a0b08c8d043c27a0a78d5a0b08afa647865d025c26202583b60118c4a04c8e89027d25a3174097098819220d88622898022025809e04383b20f38d8223083ee348880a267898a04c9a8a54883c63e88f9e3e688c601e94ee61c8da626a8be62b88aee3668c2230487461b585722ee997247482fa0d589de02d852a08c8142327410f0988096027883621880220438132167857a1508d222679a8a3e88f9e56794ee40984ee64f851a1659501043c10e00d8c8d063c50a050c64a0fd410f0988836025809e0b68862262952223288ce289802200d8016002800e1788e1a33590ee34891c22678e625388fa22ee8bc65678da639990262b88aee40786ce39a873a27781d1027c192218802209e809e0ec83ce36088c20fb8d22202899e429997204f857217b955e2f18dc1027c27a0648836218802202780e200b8132167857a13a8542348880a267810e00385160a2851e407854a16b8bc6557413320d898a23a410f0aa88d20de409f09e819220d8862043809e34882da26290a665c952204f857223188ce61c802e0d78be6308900e39297321238e1a335880a26785ee494955d027c27a06488363238c82150829e2628a0a03c809d043c27a064883600883da16785e2262829e54889d6233809f62f90b1025c262218802220e88062b7881608a809601183b20f388c226791c20038f9a0028089025c86220e88160088ade201827a01183b20f388c20fb899e348800a003808a3c68fde60187422a9828a2df8cee2bb90da1d1408b00883b260a8d9e2b88aee2ee8bc61d18a9e0d58dc1) (ReplayFast.packedGroup 6 0xa580e25db8a0a5b889960ee410f09e80221fc886231b899e20288360df819240c91ee43294b63269962253810e03884d2636814753a828608b990e45a87223388211043ca260088c8e249829e0558a09023c86202181460788d22043808e105864647080423e784ea53b803233580e227483e22fc97f5023cd2220d886211580e23b284ae0ba84c60c081662188a2627782ea20d80e23b284d234891c23e78f9a53b942a0238ace5b8884a04b96562a48a8a02f83a20d285721f787c63288d75023c4c2267880a059859219986d20038eaa41b9946023820a2ee85721ed865652b44af20d84560388eca3488862289976e5b889960ee84ae131c64e1f28a6a053962912bc4d253a806e038976e5b888363b28d22202899e4708fa23e78f9a36994ee26a8aee12b84c30538042146962a14544af267880a038976e5b884d253a88363b28862164866632b873e0038eaa41b99466a1834e4368bba15c998e1ed4457218839e2b3845637d8e19115cd22202899e4708fa23e794ee115955a00c8e6617a96a65768e6a0848739115c80a18c807a3698aee1cf84ba5769b1615c9502199439f2af8621043c1e234880860518836218827a04384161918232202899e0ab82960388cda283990e0678cce40180920e785f1043c27a20d8862289810e03884d25db94ea3b288ca5b8806e26583ba1158a6a0a5864d115c27a348880a26784560ab82962888ad26438bf21668a6e308984e4034457267827a1348afa0a286d2643873e0e7865e0db940d043c27a3488a26103819e28680f223498ae29783ba343850a2658ace04388623868632171880a267814e556859a399999217a8352155410f34888620b0810e1938cc611a880a26791da0848572576873d103c40e18c8296293440f0a782c22be43bb20d819e03c90b5078c08605180220f6881a07883ba17884d2038814e21880221f0880a20d8a2643b88fa010859e2b396e25db812e21296560c09a862a48a8a0e889de1f78ca10eec02207cc03220641e3008881a20d8a2609e82c20a585e227580e25db819e03996e226590b1051c8362188a2606490320518d2207881f210585f2202899e4708b360848fa23e78cce56794ee0d38b7e2e28ae22b9844211a841e33580e204c98da13a83e20038eaa41b81b22ee857210097be1b889de0fa833714a97d232741f33489032064883621886020ee80e213481320c3957663694ea04f806e0a180a240781f20cd857a16a880a267839d0eec3ba0be8d2240c886210384563888e1a1ab8b3611a972202644571808d2226791c23e8959e1158b362e2844211a99e214444572028e6a13b807a68991a6369440f003840d0eed032064860265890ca04f8d2221883ba407840e15e851213b91c211a8b365c8440f21880b6348880643b84561038806267821200e873a4318e61115c03a39a43bb21883ba15e854a202899e2f1926d0eecd2221883ba103c03a38643bb3aa8bc600e8e6507cc86238884ee39b8bc63aa41e30518d2240c886209e81f210585f2202899e2cd81e233580e20848cce0d384be64394ea04d8cda01b88c60a28a0e0608f7e079863619083ea2b890fd084c0920e741e3051903207c85f22188416267880a09e8d22064829e0ad807a11a8a0e336839e3cd9a1e28680f23df8cce2b8841e078834e1ba83ba00e83f613a821242941f309e90320648836218860243294b6658813e25381f203884d263694ea01b8286643901e0cd857a13b880a103433721888060cd840e1f286fe1d784524e4440f348899e0e787b21cd8bc6160955d0e7caee1148f350cdc862388873239b899e2bb8bc6657428718080be05b834e57686c640b8a7a29d863a14a41f32898022249815607c85120a7851507ccd22218880600e8e1a293899e0a2867a4078e662f18d9e3c6900267c9805055c0f262f807d051d032064883621880220f687c218b8602202899e051815603884d20c3976e55d98da53a88c604f880e07c90ee2fc89d623e872a6a187f63388d3e291884e3e589f20cf4157051886200887c2202860228985e202582fa277866e05590ee23e803a16799e21d287ce1f88a922a28ca1025c02217886020648095051c86200887c2267880a180819220d827a43294b604f894e05185e203884d263694ea20381f2275828a19b901e08b875a1fd8bc61608ce255741f33df8a5e08481e5051c022064827a025d96200e859d021c1460a1809605186862288866021833623083ee32a8d2205380320f180423608832204890207c952221283020ba895a2a08a7633b8af6489962a3e883ca567958e4478ce611084521d180aa55041f334888a2219802224081f25ab96aa2bd874633989ee114915a29043370218096051868609b8b32348823e00f86460cd830201188a221985921b489022698a463e8959e3d88b8a19784765d2873d0cdc8a2348823e2198022011803e16481f222888662be89ee5aa8a421978f6a3e841f3067883224096ae)) (q (ReplayFast.packedGroup 6 0x8b82fa0b88a7e0c38dc61b689ba20280221fa8dee01e846a463896602d90c6031845a5c38aee5cf422f00881d61fa84fa08b40fb03e886620d82123e984c308284af2d78d81078cbbe2b9995d03ec86603e81e20448bee044822903ec1e225140972198836021827a0258cd210580fa3e984ea04e808f00883da20d880a27f819240c898225d81c2073819617c8be604f857217d83e22cd84022f199922668872130808d03ec0860258cd241f81da025c27a2198836021809612b84c63e984fa19480fa37b828f03896e25db40fb09e828e29f819e28680f223480fa62b843e373849a166846a62244fb064898a52d44c712b827a219822e13195f6135c652133c04213844c709e84ae0e7822f219883606481d640c86024328dc63738b3612e80e213498da049843e0a180a208b901e116916a1328aee130cce221444bb138803a37b44af219883600887ea0c2d5f60a0c1d6085cfa60e74097219883602180960788fa6084cd6200f8651078c86620d81323e98675061c036358409f008907e1fa4097219808602580e202781e2360857a138880a27f96de0449666164814e170818639189b6084418727f827a0088d6e4348a66147895a09f818614541e302180960788209061c18603e8b69084cbbe342955d082c0463f041e32198696044c836038819200b855a5308379027c0e200887ea07e89fe3be96de35596665308b69025c27a2198836078822a360857a1388512123880a01e89fe4638e46025895a26085920a3869e145409727f827a0ee830a1458282147408f2609759021c08602383320e48096027886604481b331293a220c9a160858c5d044c09e219803a31790621a4409f29c8f0e008832621888a220d832e209899e6a28fa23e78f223829806312809e31780e204c96e23b28c6a5db832a053859a0ba81ae05d8b19027c80a008832601e8da62bb871e6898215025c27a025885a0cb809e134960e65580da4d58b1a180829631a409f31782c231a9a1a1df409729c8f0e0088326348827a098885e209886220d880a267809603884d23b281265db832a01b96e231298063c68f2260a89aa4038aee30f81b21c7876a43685ea2f795260a18165025c27a2898022317809e0b0819e28680fa0ee8c6a055898a249408f021808e21980963208112196820a4e89299082c86604484fa196415b0d384ba1aa9541044c602686854200e820a3234097023886609880860258112056821233593a2115c13a13a4213021808e098886602581120568032191415b00883da460809668684ea207905a4598f2215c8fa2403815a6a28a42220893626989ee3048cda2838bf20b38a1e0f84113219826204482124e884d26c583aa34884560538042146962a14580da24a44573488b320ab859206d881e0f0c57245943ab008881a0adc0421674213098886604482b62cc8d220ea8ace20c88122128f7a25b888e222821218c845644c8e6244f90c6399873a2f189b244e91360f097ad115c57216696a642585c5084c2b6348826221981120848032197836e12881b60e5802e15c834e0308de21cf84825c343ab0988866044839d0adc2622198112008881a00c85e1044c602044820b134830e417411318081b66868112348820a14484ee084c46a379420b3488602416820a3c8941624d8fa24038fe23048a424478bf227b84426c593563438ad200798bd044da1a0784097025811219182c233593a201084e9044c02202583da2cc918209e9a1a13a881e416803a3c594163358fe2447844258380c20368f3a27b8a0d025c27a02581124e884d25aa960e6c580da0848b3234882ae0a585162b48a4a20795290abc66619785922fc836a2078ab5084c02220682962754113025827a103819e0848b32348839e2b3881223f8f7a25397665fb82b618c85c639a82ae2fc859a0da952a19e8c2222b939e044900e1ce8b3a3a184521c684110adcd222cc82b60b086d2199865e4e781122fc846a0da80ce1cf8b6644796f60ea90fa3f64213008881a0b085e1025c27a1808096041c4d2417409709e819252d89520258b323488212207905a0828f163c8941624d8a2a4038fe23048f3a4478bf203081063b285c5084c096348827a06494b6255894e1809962144829e0ad851614797664e7901e044851a16a854a38c858215b420b3488b32180881e4168f225058fa23f88a3244789ee1109b164d5835e0078ab62fc8d0e62f8ad1025c27a02541e30088147167810f00e85e1023c086289886220d808e31b8c82267810e051865a053803232380e21348eca23680421508ace5b896565db95aa04b83a20c082ea2a48a8a01b85721f785ea1f189de19c8a0a1db8ca205d895e1a8919d051c0221fc886231b899e20288360df819240c91ee32681e203884d20c398da0519575078c0221fc8c6e267880a323807a11a81e20be82e202d8a0a0838dda60a89aa2bb895e4318721078c37e47b8192658814300e8541043ca2609e810e1968142) (ReplayFast.packedGroup 6 0xdf8836228806a16486321308db623a80e22cd8efe2568eca00b8822199835e2fc96f50d2cd2611f846612e84c226785be47d9b6605c8f9e53b8c222fc80fe13b8e6a18a80e227442d7021840211984c5035c086219808a02380f6003801620d88a21e080221fa85e2167918226780e22b381325b888ea3b2884a595881a256894e2038a922a2960616f82c600b96662fc862e0b5835e2ca8b6a1c088fa329834a53987a605d8eea3bb8e8653d841228e80d627e8dd23e4434b008960618b886620d80e23b280861e0844211283a204b86fa18480a21b889de05983ea32797d214d40f7003801620d804213f8d260d2903203d836e1948eca00b899e199819e1638afa0a8906d0d2c016003804213f88360d28dee37380e21198eca1e792150d2cd2600588362679a2a0d284662cd92166108b8a163958a3fb8f2653d980629191ba2ac827a1e284120308eca171873664386c10d2c99e20d8e6a1cc80e23b2862a163999e41b91ba0d244ff20d878200887ea178881a460899e0388eca203858e667955e46e8bc619b91c61d644cb03896e223a85be3b2895a2538fe610f802e5998bf20d78b2a5bd44c70218d261008b362e28fee3f894f653b84c6064808634988362b381322628b566a98be630844c7349880a138851226791c246e80e268a827a147990e16a44bb37b845a37384ba13844c318c8592197873e12ecace66f440340c84ee04c8e690eac466405434b09e990e39d408f022886620d8086008810202389fe3e9800a00e839e167819240c8982349849225d84ee2f98b362e28fee3f895c653b822e3af851908bc1963b2827a0308109023c08a21988a2021800a00c803a0d28d26124808e3ca857a1938f06208822d023c4920ea84020238651100c49234982ca11c8fa23e7945656794ee0428b8a0308aa22cd89d23af862a40c86650eac49234984e2164847240c8fa213b959e405434b219883600887ea1f0881a1679032262862e54888ce274880e0c2c58e37f422f2b3886620d819240c898a20a8e225488be62cd821723397925bd408f2b38d2620d819240c898a5488dce6a988ce2cd8be6274802e10f835e1638fe65bd408b219883602289fe085822e02383ce0f1880a3e98d82002800e08281e206489821568efa366897634e8c09023c22e219808a27f883600f80463e982ea144819226096de038855a3be808e25d42eb3e9859108bc08a219883600d803a3e98d81085c08a027ca2600883b20278199025d6de038855a3be808f2009665022c086023808a025803e358409716f8d2621988360b18032010803e0f383c6360899e47080e223a96e22528fa225383d656796662ca8b622e28466339408b023886602180960228dc6358865237b813247784e1022c08634988660088016002800e08583ce32a83c626781322b78d82205808a3c68f9a3f790026019a8a2a98aaa2e287925f842170038016349886616e848a085804609e82ba0a8822e193823e1b4859226780e25b89a2a04a80a21cf422f2198836064822e038813200b85164768a1a060853e60987760de422f0648e1a144867a26790a655781624944217349886616e848a48b8216061864e04c8579061cd2606142173498e1a061d1b647040970618102025823e32a409702380861248102349886620d819200e80362fb83ce262952211c88c62338fa23e7987200b959e53b8be62e28ebe2cd83ca0dd8ce5023c86600881fa0ec803617881320664087021808e0e4809631481d631a82163fc9045085c1d621988360854097023808631483b600d8c5e025891619f4097023808631483920ed803631788660448f85023c0860238c82322809608b88c23fc81d615082af010865908bc09600d8c8e2458355025c86620d830a025421300d88c1025c8c221988363e98355023c0860238862098809633482123fc84ea4168f22403803a335813a0c48192260819607383e215c85f62fc91e610042130fb8a8e33589161374097025821208b8ff20ba83aa0ab814e0d284ba14484d25b7890a5b39b1639185161468d0a58a44bb01082ad0d2c21208b80320abcff20ea834a0ab831a18c434b3fc86190bac096084822e0ba827a3fc834a0ab84ba14484d25b790de5b3851e09f851512ec27a0ba80420abc8620988b323fc8632134890a5aa9b1632b8d0a0ab434b084822e3fc81020e742eb3fc83a908bc212194822e13893a2131422f0e282130759a1a41884b903ed17e145409702580fa41f84c1076c10241f823503ec212025c09664d9a3608d4097358803637b99ce1e5408f021886620d809603e8cd210581da3e984ea04e88363e984ea023831208941db021809603e8cd241f81d903ec86620d80fa08b82ea085d5f608542eb03e822e2198dc6194880a05384fe03884d26c5843e2fc859a141976e04b83020ba86da05980be29f89ba05d999224b8bba0d284c9141d6e213344ff03e822e19484c700c8ded078c9b6078422f21981d640c8dce))) (q (q (ReplayFast.packedGroup 6 0x258c8e0238c8a5b780221fc806a021847e11987225d28c99023c08a02388c200887f201a8862098808634b809632393a215082d6416844211f84663c887223268fa202a80de612812619c82f60ab409701a808a02388c200e854220c9a1636b408f022808e322804641f8541023c02202287f201a88620988b32021878234b8046150803e19699ce32384b211b408b01a88620988086022808e3fc809634980fa0d2859200c85125b782b20d5912240343575b785be3fc83ea3a88cf255e851a2f1853e3918372069854a28089ca34e85ca2988a5663893550acc47e11982b10d2cff203e8862098809634982d6124847e1198c1a5b781e3010873e5d2865d03ec1920258d263fc886209880fa07885120978fc66e3816e1528572437914607ec4be16a41e3349905a0b58f22110846640383ea078935615c85de17d8c262f1878d03ec9822cc8d261248b8a0b58fee3f895c653b83ea146819609e82e603e40973fc802216780f63fc8022167819200e85e20978fc66e3875a05b857253290de33884be45186f9023c08a01a8086023907e2188262349809607681fa0b584ad025cd262188262064898241f809607e82d6360851216e96de09783126e3834a4038e4a5cc83660d8851a13b85ce037968e05b434b33c957a14f8e4634e97110b5cb3238d41fb122847e11983c61d18ce6027d6de5d240970408235023c09e022c06a021808a07e8862098808e2cc80960b5834a37b86524e884cd0d2c8620988b323498b8a3fb8fe23c994f653b905a0bc85924e886310bcc5be0b195990b5c862098808e2cc81fa025847e119834a1358862098808e2cc81fa025847e119834a34982d613082c60bc434b4e88ace1ce86f239a42f314485aa005800a0038b1e43b8656391844e1ba851d0b5c862098846611f8442349804220786321cf865e02a834e0378126597826f09e83c1025cd261248b8a3fb94f65718096084c03219441fb21882620238b323499a1a05081fa2e28fee3f88f2653d94ee41683ea14484e2146984a02b85de147811a15241fb349814211f846607e84e21168dce416834e3c8965e40385de0fa843d07ec46611f8d2607e900e4048f2253d905a612851216a84ee644851d07ec46611083ea02b81e246f9355078c3720db8629050cb321248b8a3fb8f2653d95c6124905a13880970b29175023c0221fa808e206804200c859e4e885e1023c782008918221882620649a1a167881e6018f223e8900e61280ae19b875a05885f606f981609e9b02275408b01a80860238782025918621882622cc8d26022820a05081e23588caa44d82c62e2893656841e3004803e1948e5e3f8942e53b81e1050c48a11f84660f18d821d18ce65b89749025c862098808a2cc8d2600481422e28fee3f88f2650b94ee4168096078cd2616e91b1050c8620988442122847e1198d620f1874633999ce02a80de360812641682f63c88cee3e89849025c3c66738d81023c08601a8862098808a00881fa0bc83b1022c08a1248d264478fee57194f6002803635898360b29161022c02200d83b101ac86620d806a0228c8a023865a3e99299023c86601a808a32289fe20d819226089760238096323408f01a808a322907e050408b01a8c6e20280221fc886620d808634b899e68a8722022834e023865a01082c66d985425178ace3bc86aa326846600c8c8e03884be3b283a2236857242f408f022806a0218c6e20280221fc8d2e2679a2a1c8886640c8c9a0238c8e03883aa3fb94f629191ba09e990e19c408f008806a1fc886602290323268b3602184660648c6e2028d2e2679a2a1c8834e20d81020b2803a150898a1d295222a288ce00b98da0d788da1c095be0318a0a2918fa25178e863bc840a1e987a20e9857219583f665882ce02d408b01a88c209b806a0228c8e230886604c8355022c21201ac86620d8086008808a023806a27f8fa60788e1a15e96de03896660358431078c2d6349886620d8fa627f800e078839e5b780e25998eca2ca834a0ba851a16f8bf23af900e404959e38483aa2e284ee110900604d817249c434b3e9839e5b7880a01086661638bf23af92164038ffe11084663c88eae5b3865e20f8afa4018ab21c19741078c2d634988660d283aa3f894ee3fb89fe064883626089762f99032003800a20283ea3088c1207885721698bba24d9b8e0738e6668a887e1ce8e6217182fe0d486e22b8963a02d982d0facbf23af434b27f802240c8e6a5b780e203596650b5c86620d8fa627f8022178859e5b780e259980d603dc04220640d727f883606490322608efa66c8b6901ac08e022837e2198836228808600880d63ca87c23718e1a3c18dba34980e23b287ca16380f615e882201a8ace5b888ea595894e58196663888b2a54a40f700887c20058866010956a193846640c8e21035c08e022886620d808603d80d634982d60d283ea37b865213284e10facd26005899e68a83ea16f9b663e88f9e56794ee69143eb) (ReplayFast.packedGroup 6 0x1b982e1c9409f023849211f846616d87260278c3102bc04a21882620178b860238d2616e848a026907e140409b2cc8b8a3fb8f2620792323e3405f012808e21882622cc8d260178bb20268b8a3fb8fe253d94ee61280ae0bc83ea30d8bc22f88322058819217d81be02c827a035db022c4409b0128862098808e0178bb23498442124847e11985b61c98c324e880aa0db80de14081264d5881e09b405f3638db634985ba1228e5e44d8fee24d893e53d956a6d99a8a0b2805d012c08e00888662f588360128bb20268b8627f8fa614087fe03985b65b780e25998eca03583222f8858e2fc83ea485900e3ff84423c88eae5b3883e2c48ab21c1914d039c08e20d8fa614087fe34984923c7857216f858e2f8832206490323b698da30c827a0bf80c20ea8c363fb8082572409b3638db620d808e349809a16d921e0388be23b2903204c832230c850216384661ff8f1d026c08e34984723e88f9e56794ee0ea83ea30c80fe0698321012cd963e288662288bd602391de14080fa12285ba349899e06191b647691d628c400701a808e00183fe0128b860268bb20758be203985b613496de24290de5b38b9e6c58c362c48d0a0c8814a09f9629039c04a2e1809a2ec8ff214081d61fb409b0268be20128b8603985b62459275039d286026c04a2e1993668d809718f85b5012ced60238d220128bb20258be20268aaa229881e14093a22b385b604482c255b409b0258be20128bb20238d223b58b3202685b64e884d21409b160c8859a54a80e6459409b0258be20128bb20238d223b58b320b0804e14088322048ace2128112223888a457815a2e284821c940970128bb20238d223b59a1a180850241881b620785b630c820211a89ee27a8b1222682e228783222fc836a5c6404b0238d223b588620258be2170804a16d809a2aa88a6308900e404959e53d8f6229080e730c827a5aa409b023804a16d80e61708d222cc805614088325b89522256894e255809a00b40e7170808e34880de0368c322c48f620a5915d026c08e008835e3ef8bea2fc889a0c883761d48c322db8cde1178d3e3e38bbe2e740970238d223b58b32064809616d830e67299ce30c850211783623d8881e6108ab64868fee3f88bf22268f2653d94ee0c8883e49585da56189322f08a1e0588a462c4828a30d40970238d22123911e3fb8fe253d94ee026925630d901e2f0400701a808e2f583fe219883600180961408fa62b38b8634880e62f8811204691c247f827a0a385b5046c08e3e88f9e56794ee3088aa22fc8b8a0c884426c5411315c859a16c8205039c37e3638db606a8065025c006219806a02581d657d891a2f8409701a808e2f587fe20e80062198b862678d220258be2265804e16d84d26c58322166906e09e82960ee8b11025c08e2e18bd60df8d8e36d886606a903230c8b360168c320238d22267883a008810211a89262e28fee53d91c228c829e27981562c4400701a80063c48bd62168bb2025850220880e603ed07e2e140e721988362f5808e34880fa2f885c201285b603896e2548895a253802e599835e2ca8fbe2fa889a0398b622c48c320a5915e40940fb0238d2220d819204c898a02185b65488be6233802e0d791a230c82aa0dd8b120c8829e165954e470409701a8bb2219809603e805216d40fb2ec8112071409701a8bd62198b86071806a0238d221ff883606480963c7857216585ae0c88bc201485b6038830e64f88d20468c322c48c36409828a47e8fed025c1920238d2226787fe20d848e11d845e16d872630c90da0aa958e30d8b120c8828a165906d023c0221f5408720d898a61c88c6548406b01a8332021808e03e8c523fc8c4a1a480960ed80fa3148ff2312808a201886a29c8f6e3498192260803a31783123f198fe09781961da82be2c6813e05b832a2f1870607b90de5578442271868a1e640fb02583b606c869202583b60228862098803a3178d2603e822e3c8959e22a422f0228d263e8900e61291cd03ec0960ed808a00e8c5e349844211f84661c78c660d380aa2c780de5978126195857209e82f624e86b2002844d025c046312803631799ce3e1408f01a8a723c380860cc8022219832e2288836209808e0258c5227f8fa631298063c894164038dde03e8c5e5b780e259980d61a440fb022807a124803231a8192260822e25d832a2f98ebd025ca723c38866228882620d832e0228d2626780963128ace03e8c5e03881325b88eca31a96560ca85be0b19b66581945e3198ef21c08fb903eca723c388a22098096312808a20d810201e849211c8b0a3e88c6a5159032262822e319830a0ca4097022899e34998063c88fa2403847246e9b6602b8c5e1ac91ca31a408f01a83b62198036317808e31281323e1408f01a9021022c0220c9406b021802201a808a1fc808e3228ff2150809632396de03e8ce23408d1a224895e28089ca29589820ab40fb03e808a01a886209880221fc808e3228ff20b5854103ec08a)) (q (ReplayFast.packedGroup 6 0xb835e0429a2a01e80220f5837a1d18b2e05581ce0728c56362815a10680b6086821e0fd40b702d892205b415b056821a08783f9056c0b6504816d055c00630083ca1c28be6202857217f8c2e1e990823708ee23b784f626a941e2cf8d9a32d86be387410b001886620d898e0648ef6004805e00883ee22083e21839032594930a3328b2e31585f21398d8a1cb95be031810a283414b001886620d898e0648ef6004805e0088d8213a853e24990324288b2e13b8b6a146836a1c095be03080c65998a1a14540ef26791e1028c0062638192017880a30391ee65e80a203b8ac665c96424749a3a1f880620f18d9a01e8ae626a8fde0a940ef001898e06480222058d8200682422c990d647440a3001997a219883626381923bd805e00e815a052404b001886620d898e0648ef6017899e202801209e930a0f58cfe01283ee68a82ca0a887460f18af603880ee028972e1278379012c27a0018c0e012406b001886620d898e0648ef6004805e110806a05581b206f81c607b904e0618d8107bc99e2028cd668a815d071c49211a83ee40c85f106fc05e001886620d898e0648ef605581b2110899e2028a46002803a3e88f9a3e5982a3c8941e2bb8b7a20f8aaa05780e206183ee0f5874611980a233982de64f8af60f2870633041872b28299057c0060f1873a2b29895055c442001886620d898e0648ef60178c0e47b997a055814a0578ac665c91d24078e9a0189a3a02d8a9a2a283c61f484820ce415f0018d82144824212085a9052c83a2058149055c0063388cfe02683d5052c00665e8c0e47b898e064899e2028a463e8800a00e8da647492660f1406b00488660018c0e09e806a012d1ee65c804901ac006064827a4c2844221988362638ef6017899e20281b20fb9a2a12482ba1d183c65428ced012c27a001898e064802252d997a0f189260a7804a2bd4013017806a05580121058dc634b82da21988a23ca8f06017883600181922638ef621b8b2e011857a20880865488be60854013004886620d800601184e241385d5004c15601a886620d8012011815e0408149057c23e004c05e219883600181922638ef606c8046004904e03884ea14f802e2cb835e2e28fee3f894f650b825a5cc851615c82de0734013017815e001886620d81922638ef606c80460048036335885606185122cb80ee0218b8a0d78c023f885c650b85860e041b333f8d2e220415f2198836001815e356818a011904e04581970b184e9063ca160018bfa1918cae34b82a20ea8d322be918a197418b1588231057c27a017886620d8006064898e3bd815e41380e200b81ce0d785725cc8e5254b804613a853e34b9715057c006263819209e886620d804605799725488572233802e0d7973238f8eae00d80060628cd5057c4ea0b28511055c1560b6800665e88d5055c006055997a21988363cf4157175823e055806a0178006263860a497815e0b88036061c99e2158a4e33f8b2e5c9415f6b78005056ccfe21541572198156001997a20d81020118149055c23e001819209e94a901ac866017848e01a804620d814b00f8115046c836045800609e811a41384e213b829607d8515046cdee02b8e69045c006164904e18c411333f8cc502bc27a07d840d01ac05e123848a2198836001806a335904e13740a304980a2111406b001898e064805e11d848e110886665e860a1ce80461448e9a65c91d22a68a8a0be86c602d83f9017c86620d802201a83da01780ae2068fa60ad40fb14c86b614e40af27f800625f8836008819225e98a225d880e213870a03985e203e83b240c80ae4c2862e09e82e60da8b4a65a89d503ec02241f8199039c1923be8c2e6e3405f008886620d8006017881a00c80e5017c006008886601783b22b28192263860e40c81ce03e85e20a680e22d0812252382ee01fc96201f40fb008806a0f6886601783b200190a2203903218b87020da8192263860e073827a594883603e8aca040803a1678ada0218a9a2a48a8a2fe83a2315884e1398d8a2d295be03189d6042c2ce27780b605b86e214a818e32740fb001883600880ae20680b2039c5e241382b502cc4420018aca008846211e862e1be836e0d3839502bc4420018aca008819240c829a18b846217840931c287a501ac0222198836001806a23c80920a083b1026caca1818c562a583a1024c022219800601a88f210a406b00887c220280061fa899e01a83b22b28606006824223e86fa0248af23cb8f3237a809a0e8844213484a2178862e08389d607c809f067898e0b894b5026c0220d4875a0578bca3d6406b219805f20d80220018036178904e066405b249804b28682aa055400701a8b9201a8ba601a808e0018d2601288620988b323638db60178b8602b8bb23fc8502207809e2e2809a3fb8fe215c85be16385a63c995c653b8be201683222f0852e20f819226081ce0dc835229d893e072827a0bf82e63048c362c48be62fa80ca15a8566226810a04587621498772) (ReplayFast.packedGroup 6 0x1b8431027d8a24018b6901fc836069897900cc00a21988360038fa600e8579002c86600389fe001897e20d802200c80e25b788de0028bd23578ea601f8aca2788c422da8972401407f21988360038032001904e25f806e0828a520ba405f4668d81002c86600389fe20d803203896de2378006008809e3518b6a00284a64019aca2b2976a58183060d380bd002c05e001886620d8032413800e5b7809e33889fe03888de2ca880a028800a01f40a33668046391409f27f897e484407f26d910101bc9fe20d8192039897500cc006003897e219883600c8aca3e9807e017803201b880a39889b62b9809e0288cd6346812502bc1924c240a32198836003828200c409f017886620d800e3e9800625f844202491ae40c839d024cd7a026406f219883600380323e980062b2897e01b807f08e860e0e7406f01e805e219883600380323e9837e202803a0e78e4607581c60048d1a13a406b13a8d0214f4033003907e26481da003401326d8ae63cd400f2198836001801200383ce00c904e15e8432012c0e220d8006008819226390322d0930a0618ef6523812201f40330038e1a37d800e219805e386800600483ce2b288360088192263860e40c90a2594930a3bd8e221f2827a21b8b6a2cd836a11a872e56f80c20318a6a286809e012400f0038032194886620d800601a8dee41384cd01ac00e084803300180120038d622b2805e219883600881922639032428930a3bd8dce10f8b6a2cd836a00c80e22d0829a5238122258966500cc86640c8dce00190a210f8836064898e3bd849a1cb803233484660088b6a4c2827a594860e2b28dee56f80c20318a7e286804b0b388de05b89262f680620d48ada31584e62a280b6362403300181924c2827a65e809e37b8a7e11a9969003c05e2198836001804a00c904e01b800e34b8455003c032017801201280062198836413806e3f28aca205810201a899e202800e13a811668a814e16a94e2291834e1aa8bba3e88a9e13b959e2b884662e3400f001805e004804a219883600c904e3f28aca205806a267880a0038eaa0028bba02e8ae22bb811a2a7406f00c804a004800601b8aca18184d24928a960248ce2311895602640930018012202899e017804a00c806e2b284d2616801a09091aa2198836413800a02e80ad01bc006042886500cc04a01780f200c8d2e0684033001805e004804a03c806e01a899e202886620d8d1219a89862b68a9a2a4952223389d205280a22b98aee0018aca291945e3bc816a00c8cd639885c607a858a024885505aca465178ef23e5941e3e88e860018aca30386461998cae1cf81ea1aa800e331816a19794e22cb870a2fd85760da840a1e88cb62f3861e3fd8e560eb416b191865e42f8665052c0062b284420e5836e052803246b414b191849218c40f301a804a01780122198836001806e2b2860600682420e789862b68a9a2a4924a315844246a8ce2028c99e569406f35383c501ac04a017899e20280122198836001806a062904e20580a2044806e11084be03c812634b813903cc0062b2805e2bb811a03c41270028f3503cc0062b88ae62bb8e8101bc05e001886620d818a413811220580e209e899e202813604988c601b80f221f80ba3fb8d1606c804206340f30018aca017886620d8ae22bb811a0e5802603c411b0d380421cf40f32b283a22a780f230a8975044c19616440f32b28c3a0e840bb21f982a3fb8f1a48840a30fb82c632a406b09e804a01780122198836001811a01a904e0388fca2b2801a5db84d261688c62328126055806e02b80a2010811102bc99e2028592391854a2b98da63d740a3012805e267880a3cd8042465406b09e886620d8006008840e02b806a028819e28680f229798ae09a82722da8aca006824207987be1eb88de27680ba091892605a898668e411b004805e219883600184420288102413814a181824206d815a010811a11485a9056d24619741572fe8d4a077414b219801211080a2001810b20d904e3f240a309e8836001802210380ae0678a1a03c98ae2da88de2498ac601a86062b68a9a0e8406b0f182c232a404b017899e2028012219883600181922638ef601a804a02881b203b810a4138d8213a818668a81f9042c05e202806a0128006219883626381923bd801202881b203b8022042851233583c621581ee2b1808618390324289652100930a2b684e62f985c61c08a9a2a48a8a3158d8a02d81620b3821e0888e662938c9e15d89f23168cb9042c05e202806a0128006219883626381923bd801202881b203b80220528ac60218e9a5488be63008a9a2a48a8a233802e0d7810a055860e40c96524c28cca31584e636280b608681620b3821e0888c9e0fd8c5a0e9815a2cb81be09689f232c41bf2848ad229285761c29abd056c89e21e8a862cd891102dc9de05b80b61b88335055c99e202805e001886620d898e0648ef6004806a01280a206c80ee0528ac60218c023a68a9a2a48a8a54888ce)))) (q (q (ReplayFast.packedGroup 6 0x1c18b322e28fda567958a3ba89f61e9865e09e80de129813502ec00625f8fd63ed86662b2857215d823a04187b632b873e0d4948e3468aea0e68be644b40b3001802e25f800e01d80923ed8139017c00600b800e0178075024c4d2024407700f800a21882622078006003802e25f809a01d8b32029839d02ad20200140a72b2897e064860e59480ae0bf816e2f683525238c560e68be6338835e5bd4077008810d00fc006003802e002803e5b78fb601d80a6119847e07840a7001800e110803e00b8fb625f809204e4077001800e00f802e017cfb600880f500fc00a00f800600b800e25f84420df809a017849211f815e0e7405f001802e003897e1108092089403f001802e003897e110809200883da02c85e1003c006002802e25f809a01d8d822d7802e00396de001800a25f809a01d803e13a805e36081923fa831207098fe5cb9b8e53281625c185161468572338854a39183661c1868a510973100fc006002802e25f809a01d88623608b5e35e860a0c5803d017c076001800a00b897e0268d82008859e017848e11d851268c85a9026cac609d4077001802e25f800a2188262207822a5b780762cc809a08280a321882623fa831227394ca0298a5a338812a2798b8a0308fa9026c00a08a802e00184424378fea082407708a802202883b100fc97e69b402f002800600f88e200b84e20268dee01d8ce200c838901dc02e0268dee00288620988076001803e23884e202a8cd20b580062b2846611f8dce66f845902ac03e00b809a37b800600288e213890620e2409b002800600f88e200b803a138402f01d8006002803e23880ba00b80aa3388cfe3458d2e02684e902ac03e02e802e036800a01d80062388aca034859205380f213a810215c85fa152810a4458e4602a85aa0d186821ea8eee3b994f63a7912629140ab2c5834e02a8b1e12f96066a7410b0018aca119847e13b99be16a4103001800a00f88e200b80f213a8862098807602e80d216480da2cc8aca040810616a810a3918bd2044853e5c88251044cbfa34c8c45042c9a22ba97ba6d941070d384be0e841030018aca110847e0e8834e16a40f300b8006002803e2388862098807602e80da2cc8606006824206d8e4616a84ee2688aea11497ba29140d3036800600288e22b288620988192263860e65e80ae41a818613a82de04083520bb844212985163e8839a14f84ee0348e860d78255036c00600288e209e80ae02f811100bc0ba01d800600f802e3388cfe3458d2e00c813a026c00a2188006008860600684d206d809a22e8b6e253815500ccaca263860e5a4906900bc02e01d88060028862098881e20f8f223e8803e02e80062b282d62918a42092844226889a627b985a41a803201086462be8cc61b4846606780da0b498261974033002800600680be0c08e7d00bc076201800a2188262207883e3c5803e02e8b320018aca09e80ae02f80f23388d1634b8a2e00c81b21078f3a0a58bfa2f480c22838c42311960e06789520e1802d03cc006002803e02e827a02f80ae01d88062188262207883e3c88fa25058b322b282d6110960e65580c203780da0e58f460d389ee28a815a6d98a0d02ec006002803e23880ba144807603c84ea34b8862050826102ecd120028862098881e201807620f94163f88f223e880f202e8022001803e23889262b28192263860e59480ae0418ce209981b1041c8620988b320b58b7e29184422b8899a0e880622a6995205b40f3002800600f88e20e780e71818aca064898e02b91d201887e268e40bb00f800609e80ba02b818902ec27a001800a00f88e26b781d2001803e09e9ade006807602e8d16398804e32b40bb00288620988076001803e09e9ade09082d60108632120873d01dc006002803e23880221fa859e03d802203c83da03980ba001800a238859e218826220781922638b424c281860bb82de129884e275862e034807503cc0ba008800600288e2167906203d40e702e800a001802209e80be0f682c60ae881a19b81925e18b4102fc60604140bb008800600288e2051403f00288620988006003967a02e8b3200f8d623608806207883e3c894163e88fe202f83ee34b82d66128b7e4ff844211f8cee2b88ce61d180de0398a46092899a26883d63668d3223d40e7002827a58340bf001967a360997a082403f001800e59e879600f80ba02f8006003967a03980f20028862098800659e804616484ea01781922638e5e3fb8fe253d942e040972e073851a15c83665cc4103001967a002886209882f60b7851e14589a627b8a3d039c0be02e80e600340f334b84dd039c27a001967a002886209880e61228e5e01182ba3f88592147942e064898e5e1972e073854a14685720d083660e040e7001967a13740bf003803e001997a59e910502ec006003967a008819a0ec40a3001802259e8199003c00e381800e08f8d4d00cc65234b8645003c006002984608d400b001886620d800e25f800a3e9857a00c8e1a) (ReplayFast.packedGroup 6 0x11c0062814023001802210e804601580520d640572b080060008bda17e9141014c00600080220d4843a2b080465df805210887162198b0605f4053001908a008800610e80022b083520f7800e011898206485f615380624b8811e0e681ce09884421098e720d7827a1c080ce2d395bd011c00610e80220d6800a00180022b083520f7800e0118bda17e83a211084aa13684220b299963508b9a4358052098886639c889617980ce2d389ea157881e427405321883f220540472b0800600083520f7800e321803e01182622198486157881e6018f2240397e22fc92e210940470018c860008ac20d483de0038d2a00f886220d804610d82c601484225ec84da58180e20e5813604b92e201388760d7802600b8c0a2fc8702015804a2398a922a2905236192a21b98fb2086853613c90821128755015c0065ec88360388876321800e34a883a26597e225d8ffe22589e60cf40530018046422404f0018e71012c0061574047001882e06e90a900fc006000835215c858e0e6837200b402300183d20088036108967a3a3403300180022f68c021748c4d00bc0061094023001843a1a180060f4882e3a3401b0019079004c00642b400f0018405002c42e001c00a2e48012001800e2b2800a0238d960088bd63ca88e22cc8502207801a0ff804600b8b8625f80322e2804e3fb8fd616d8e123c9832263f883e1628b1225082926594033002808e0018d1a3408b9e07f889900bcd2e0b18b8a3fb8f2653d960220f401b00280062388502023801a09080322e787262ba8b823fb8f2653d883e24c804e16d80be09e831a4908b85008c00a004800e00180221e1883600b8b8625f8fa627f807e14083221ff803e0ff858a01385b603896de237809e05c8972067948e2c48bc20a4870605481ae3838e023c88eae419883d00fc012002878620d802e2e18fa6140800623c891900bc012001800e2b2800a023899e00f83fe34b82c66d98fa2517959e3bc80462e3802e2bb85021c989860d386aa3f58c320c8870216287a5011c0062b2800a0238492119847e16d8c3266f872500fc00a023899e00480060038aca0068b9e2b98d1600c8b8e3fb959e53d8a460b085b659e84d261685022f087fe3d7403300280060908726181808e11481b630c4013003800a02380062f88d960048bd63ca98462cc8502207803200f80a62e1403f0038032002808e2cc800603983fe02b827a34b926a2e28c363fb82ce53d80d500cc00a00180e60ff81920238442124818616d401300280060038be203983fe02b860e26381922b2808e1e188360128ef616d889a1248d0200c8fa608e82fe1408b9e30d87fe020801100cc00a00380062f8878620d898e0648ef622680e60ff808e340804a16d84923638db602b827a0df8b86019802f1ff80ed003c02e00c803e002808e003802e12280062f88bd62638ed66118b32140881e0118b8601485b65b780a1011c00a023881e2cc8006263800e00b848a34b8e5e49a8fee3f68c360148f2653d958a16d883e0bd89325cb8a4628c83220a889e627a88b62c481822268f721de8c3100fc00a023800e00b848a001885a0988be206488362638ef62268b2e3408b8a3fb94f600f825a2e1907e01b809500fc00a023885a098800620d8be226381923bd889a2cb800e00b848a3408b8a3f88eb63648df22c4817a28689762f98c020c88366161975d003c02e00380330028006015850259e927900bc00a2ec400f003800600283fe03a8be1003c00a003803200b8be100cc00a0ff402f001800a2f5997a6118095003c00a023800621682620ff8be22e18836064898e65e899e3bd85b6226848e2cb8cfe2e28fee53d8a46002800665e85b61828b86008827a0a799720168b11002c00e002808a0018c4a2b18832261967a31780320e4849200b83b63e988e22b68c520cb87fa2a68a9234b82ca01e899e0048f3630f8aee07a871e22186aa31995a261a403300280060038c4a59e8c5e20c808a00b83b63e988e200682422b68c520cb886630f89c21c791aa1fe807a34584823cd402f00280060038c4a59e8e89003c00a1a4800e00280460ed802e3a58ff6201800630380222638fb602b906a00c82ee314827a0bd850e3388d8a1ac8c762f3914900bc00a001800e65e8691003c4b6002c006008800a00b897e026800e00f859e01784ea01a80763ed810a16498fe3f5814e0248516146829205d87061e9857e3bb4077001800a00b897e026803e14480760e7406b001800a00b897e026803e01784ea008859e0038aca338806a3468bfa6218e45024c006002802e25f809a00f805e13a85a20034077001800a00b897e026803e01784ea008859e1248862098800e2b28192183965202b823a04f827a0bf82e6391851e145807269380ca4248e25017c006002802e25f809a00381d6024839d00fc00e001802e25f800a2188262207803e01d98fe01780b20108b32001897e3f58fb65b78aca1998afa02e80d23468d0202a40d3)) (ReplayFast.packedGroup 5 0x20018bfd000c0060d6800600080120d480162b285fa002967a0e884422f699963388022009800600080120d480162b285fa002839a00a801e0e88106581967a2f699960088b76218881601290d62c98d322da907202b898e679812225888dd002c0060d6800610880120058aca000835217e83a21108bda6658ce2008800a25f920e357948e0038be625a8c023e9801a21880270148261006c0120058aca00180020d485fa0e884422f6999633880222dd802e20590d62b88b262e383be12583e63f88fda013852a3ad958a2cd87023dc836a13c850a151855210280c6185858a05e83ae3968df1002c0061088012005800a21988e241e400b002800610880120058aca000835217e83a21108bda6658ce20088b762188836006800e0b2803a01289862b6803241d8c4e3ae82ee2a2802e03f8be60d78d8a01384e61b8870203e80b614a816213c84361629081006c01200580060399089005c0060d680063218012000801a005800a3f1843641f8042012401700480220018d2200582621e188662cc8f664e88fce157881e41682d63c894161108fa24038fe22df802610d8036003847e3a89b6631f8afd00dc012001800217a81b66c58e7254a8425009c0220058262001801221993a2157905a3c8900e34882d611080020d485f6418838e00383720fa8425005c022348801200180020d4886220d80e23b2802e2fc8026003801610d83ea403901256794f638591920ea9b661bd804e21c84a65818b8e29d847e3ec8035005c01220d80e23b2802e0088bf2009800e163813240c804a01384660059569009c01220d80e23b280223488006000835217a84d20e383a20d78a7a00984361b2859a13c850a30886a63ff853a3ab816615183021bb87e5009c4d200180020d485ea0e3802620d80e23b288620c39576407828653a401b001842200f801a2198ff241e401b001842200f88363e9801900fc00a0018c864228022348800600080120d485f600f82622199a1a15782d6110846a0e3836e39c403f001800200485f606a8022348835240c804e2cd846a2e28fee571804600382ca00e970e0128f5203080862b38eba37c89d22f9803e0d7824e00b4047008801240c804e11a8d222cd8b8a3fb95c6001800240786f601c803a083804a01182e213e40530b5855d00dc0061d5401300183d200180120c7800621980363b48421004c0063d08011)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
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
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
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
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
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
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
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
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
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
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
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
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z601:=zu 11 1 [10,27,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z644:=zl 12 0 [14,8,4,28,44] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z680:=zu 13 0 [12,5,45] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z706:=zu 13 1 [12,5,45] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z737:=zu 14 0 [12,10,46] (by decide)
  have Z742:=zu 14 0 [10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z777:=m.sepC 15 (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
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
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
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
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  intro h3 h4 h5 h9 h40 h44 h45 h52 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u68 := (R u4 (m.sepC 3 (by decide)) 4)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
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
  have good : Claims4 f s35716 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1,(zb 59 1 (by decide)),bk1.1.1.1.1,bk1.1.1.1.1⟩,(zu 22 0 [30,6,54] (by decide)),(zu 33 0 [35,37,1] (by decide)),(R u107 (zu 58 1 [59,42,26] (by decide)) 107)⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [37,35,7] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,(zu 27 1 [31,19,11] (by decide)),(R u107 (zu 46 1 [47,42,62] (by decide)) 107),(zb 11 0 (by decide))⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,(zu 30 0 [31,26,22] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114),(zb 34 1 (by decide))⟩⟩,⟨⟨⟨(R u4 Z156 4),(zb 62 5 (by decide)),(R u4 Z156 4),(R u4 Z156 4)⟩,(m.sepC 23 (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z470,Z470⟩,(zl 26 0 [27,24,30,18,10] (by decide)),bk41.1.1.2.1,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,(zu 28 1 [30,20,12] (by decide)),(R (R (zl 47 0 [46,43,39,63,15] (by decide)) u40 40) u44 44),(zb 19 1 (by decide))⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,(zu 30 1 [31,28,14] (by decide)),(zu 54 0 [55,38,22] (by decide)),(zb 37 4 (by decide))⟩⟩,⟨⟨⟨Z262,(R (R (m.outerC [1,31,50] (by decide)) u66 66) u115 115),Z262,Z262⟩,(zu 23 0 [21,7,55] (by decide)),bk101.1.1.2.2.2,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,(zu 27 0 [26,25,59] (by decide)),(R u107 (zu 43 1 [42,47,11] (by decide)) 107),(zl 63 1 [62,61,59,55,47] (by decide))⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,(zu 29 0 [31,25,21] (by decide)),(R u114 bk113.1.1.2.1 114),(zb 22 2 (by decide))⟩,⟨⟨(R Z1011 u52 52),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(m.sepC 31 (by decide)),(R (R (zl 55 0 [54,53,51,39,23] (by decide)) u40 40) u52 52),(zb 41 5 (by decide))⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,7] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,(zu 23 1 [21,19,55] (by decide)),bk101.2.2.1.2.2,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z613 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z613 u68 68),(R Z613 u68 68)⟩,(zu 27 0 [19,11,59] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zb 5 2 (by decide))⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z795,Z795⟩,(zu 29 1 [28,13,61] (by decide)),(R u114 (zu 51 1 [49,55,19] (by decide)) 114),(zb 26 5 (by decide))⟩,⟨⟨Z1110,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1110,Z1110⟩,(zu 31 1 [29,27,23] (by decide)),(zu 57 0 [59,61,25] (by decide)),(zb 50 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u4 bk1.1.1.2.1 4),(zb 59 4 (by decide)),(R u4 bk1.1.1.2.1 4),(R u4 bk1.1.1.2.1 4)⟩,(zl 22 0 [23,18,30,6,54] (by decide)),(R u114 (zu 33 1 [35,37,49] (by decide)) 114),(R (R (zl 59 0 [58,57,63,51,43] (by decide)) u44 44) u52 52)⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,(zl 25 0 [24,27,29,17,9] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z702,Z702⟩,(zl 27 1 [26,25,31,11,59] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 11 4 (by decide))⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,(zu 30 0 [31,22,62] (by decide)),(zu 53 1 [55,37,21] (by decide)),(zb 34 5 (by decide))⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (m.outerC [1,13,59] (by decide)) u66 66),(R u4 Z160 4),(R u4 Z160 4)⟩,(zu 23 0 [22,21,55] (by decide)),(R (zl 35 1 [34,39,43,51,3] (by decide)) u68 68),(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,(zl 26 0 [24,30,18,10,58] (by decide)),(R u107 bk105.2.2.2.1 107),(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z737,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z737,Z737⟩,(zl 28 1 [29,30,24,20,60] (by decide)),(zu 47 1 [43,63,15] (by decide)),(zb 19 5 (by decide))⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,(zu 30 1 [31,26,62] (by decide)),(zu 54 0 [62,38,22] (by decide)),(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z266,(R (R (m.outerC [1,38,50] (by decide)) u66 66) u115 115),Z266,Z266⟩,(zu 23 0 [31,7,55] (by decide)),bk101.1.1.1.2,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,(zu 27 0 [26,19,11] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 0 1 (by decide))⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,(zu 29 0 [31,21,61] (by decide)),(R u114 bk113.2.1.1.1 114),(zb 24 2 (by decide))⟩,⟨⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,(zu 31 0 [27,23,15] (by decide)),(zu 55 1 [54,51,23] (by decide)),(zb 46 5 (by decide))⟩⟩,⟨⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z320,Z320⟩,(zu 23 1 [19,31,7] (by decide)),bk101.2.1.2.1,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R Z617 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z617 u68 68),(R Z617 u68 68)⟩,(zu 27 1 [26,25,59] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 6 5 (by decide))⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,(zu 29 1 [31,21,13] (by decide)),(zu 51 1 [55,59,19] (by decide)),(zb 28 3 (by decide))⟩,⟨⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1117,Z1117⟩,(zu 31 1 [29,15,63] (by decide)),(R u114 (zu 57 1 [59,61,49] (by decide)) 114),(zb 53 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.1.2.1 67),(zb 60 2 (by decide)),(R u67 bk65.2.2.1.2.1 67),(R u67 bk65.2.2.1.2.1 67)⟩,(zu 22 1 [23,30,6] (by decide)),(R (R (R (zl 34 0 [35,32,38,42,2] (by decide)) u3 3) u33 33) u43 43),(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u44 44) u52 52)⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zl 39 1 [38,37,35,47,55] (by decide)),(zu 63 0 [59,55,47] (by decide))⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,(zu 28 0 [24,20,60] (by decide)),(zu 46 1 [38,62,14] (by decide)),(zb 13 2 (by decide))⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z827,Z827⟩,(zu 30 0 [28,22,14] (by decide)),(zu 53 1 [61,37,21] (by decide)),(zb 35 3 (by decide))⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (m.outerC [1,14,62] (by decide)) u66 66),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,(zu 23 0 [22,31,7] (by decide)),bk101.1.1.1.1,(R (R (R (zl 60 0 [61,56,52,44,28] (by decide)) u45 45) u53 53) u57 57)⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,(zl 26 1 [27,24,30,18,58] (by decide)),(R u107 bk105.2.2.1.1 107),(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨Z758,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z758,Z758⟩,(zu 29 0 [28,31,13] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zb 21 0 (by decide))⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z943,Z943⟩,(zu 30 1 [28,26,62] (by decide)),(zu 54 1 [62,38,22] (by decide)),(zb 40 1 (by decide))⟩⟩,⟨⟨⟨Z287,(R (R (m.outerC [1,50,55] (by decide)) u66 66) u115 115),Z287,Z287⟩,(zu 23 1 [22,19,31] (by decide)),(m.sepC 38 (by decide)),(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,(zu 27 0 [25,31,11] (by decide)),(zu 45 0 [47,41,61] (by decide)),(m.conC 8 (by decide))⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,(zu 29 0 [25,13,61] (by decide)),bk49.2.1.2.2.2,(zb 25 3 (by decide))⟩,⟨⟨(R Z1041 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(zl 31 0 [30,29,23,15,63] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide)),(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,(zl 23 1 [22,21,19,31,55] (by decide)),(zu 39 1 [38,35,47] (by decide)),(m.sepC 63 (by decide))⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,(zu 27 1 [26,19,59] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u106 106) u109 109),(zb 7 3 (by decide))⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,(zu 29 1 [25,21,61] (by decide)),(m.sepC 53 (by decide)),(zb 31 1 (by decide))⟩,⟨⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,(zu 31 1 [23,15,63] (by decide)),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u121 121),(zb 55 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(zb 62 0 (by decide)),(R u4 Z152 4),(R u4 Z152 4)⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(R u107 (R u67 (zu 34 1 [35,42,2] (by decide)) 67) 107),(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,(zl 25 1 [24,27,17,9,57] (by decide)),bk41.1.2.1.2.2,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,(zl 28 0 [30,24,20,12,60] (by decide)),(R (R (zl 47 0 [46,45,43,39,63] (by decide)) u40 40) u44 44),(zb 14 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.2.2 49),(R u49 bk1.2.1.1.2.2 49)⟩,(zu 30 0 [26,14,62] (by decide)),(zu 54 0 [55,50,38] (by decide)),(zb 36 4 (by decide))⟩⟩,⟨⟨⟨Z258,(R (R (m.outerC [1,22,50] (by decide)) u66 66) u115 115),Z258,Z258⟩,(zu 23 0 [21,19,7] (by decide)),bk37.1.2.2.2.1,(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,(m.sepC 27 (by decide)),(R u107 bk105.2.2.1.2.1 107),(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,(zu 29 0 [28,25,61] (by decide)),(R (R (R (R u49 (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u33 33) 49) u50 50) u53 53) u57 57),(zb 21 4 (by decide))⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,(zu 30 1 [26,22,62] (by decide)),(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u115 115) u117 117),(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(m.outerC [13,22,62] (by decide)),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(zu 23 1 [22,31,55] (by decide)),bk37.2.1.2.2.2,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z597,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z597,Z597⟩,(zu 27 0 [25,11,59] (by decide)),(zu 45 0 [47,61,13] (by decide)),(m.conC 6 (by decide))⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,(zu 29 1 [28,31,61] (by decide)),bk49.2.1.1.2.2,(zb 26 1 (by decide))⟩,⟨⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1070,Z1070⟩,(zu 31 1 [30,27,23] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide)),(zb 48 0 (by decide))⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,(m.sepC 24 (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩,⟨⟨Z679,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z679,Z679⟩,(zu 27 1 [25,31,59] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 10 1 (by decide))⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,(zu 30 0 [31,28,26] (by decide)),(zu 53 0 [61,37,21] (by decide)),(zb 31 5 (by decide))⟩,⟨⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,(zl 31 1 [30,29,23,15,63] (by decide)),(zu 58 0 [59,50,26] (by decide)),(zb 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(zb 59 2 (by decide)),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,(zl 22 0 [23,20,18,30,6] (by decide)),(zu 33 0 [35,41,1] (by decide)),(R u107 (zu 58 1 [62,42,26] (by decide)) 107)⟩,⟨⟨Z361,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z361,Z361⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [37,47,55] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,(zu 27 1 [31,19,59] (by decide)),(R u107 (zu 46 1 [47,42,14] (by decide)) 107),(zb 11 1 (by decide))⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,(zu 30 0 [31,26,14] (by decide)),(R u114 (zu 53 1 [55,49,37] (by decide)) 114),(zb 34 2 (by decide))⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (m.outerC [1,7,50] (by decide)) u66 66) u115 115),(R u4 Z157 4),(R u4 Z157 4)⟩,(zu 23 0 [22,21,19] (by decide)),(R (zl 35 1 [34,33,39,43,3] (by decide)) u68 68),(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z471,Z471⟩,(zl 26 0 [27,24,30,18,58] (by decide)),bk41.1.2.2.2.1,(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,(zu 28 1 [30,20,60] (by decide)),(R (R (zl 47 0 [45,43,39,63,15] (by decide)) u40 40) u44 44),(zb 19 2 (by decide))⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,(zu 30 1 [31,28,62] (by decide)),(zu 54 0 [50,62,38] (by decide)),(zb 37 5 (by decide))⟩⟩,⟨⟨⟨Z263,(R (R (m.outerC [1,35,50] (by decide)) u66 66) u115 115),Z263,Z263⟩,(zu 23 0 [19,31,7] (by decide)),bk101.1.2.1.1,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,(zu 27 0 [26,31,19] (by decide)),(R u107 (zu 43 1 [42,35,59] (by decide)) 107),(zl 63 1 [62,61,59,47,31] (by decide))⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z780,Z780⟩,(zu 29 0 [31,25,13] (by decide)),(R u114 bk113.1.2.2.2.1 114),(zb 22 3 (by decide))⟩,⟨⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,(zu 31 0 [30,29,27] (by decide)),(R (zl 55 0 [54,53,63,39,23] (by decide)) u40 40),(zb 45 4 (by decide))⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,(zu 23 1 [21,31,7] (by decide)),bk101.2.2.2.1,(zu 62 1 [63,60,46] (by decide))⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,(zu 27 1 [26,25,31] (by decide)),(R (zl 45 0 [44,47,37,61,13] (by decide)) u45 45),(zb 5 5 (by decide))⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,(zu 29 1 [31,25,21] (by decide)),(R u114 (zu 51 1 [49,59,35] (by decide)) 114),(zb 28 0 (by decide))⟩,⟨⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,(zu 31 1 [29,27,15] (by decide)),(zu 57 0 [59,41,25] (by decide)),(zb 50 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u4 bk1.1.1.2.2.1 4),(zb 59 5 (by decide)),(R u4 bk1.1.1.2.2.1 4),(R u4 bk1.1.1.2.2.1 4)⟩,(zl 22 0 [20,18,30,6,54] (by decide)),(R (R (R (zl 33 1 [32,35,37,41,1] (by decide)) u66 66) u97 97) u106 106),(R (zl 59 0 [58,57,63,51,27] (by decide)) u52 52)⟩,⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z388,Z388⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z706,Z706⟩,(m.sepC 28 (by decide)),(R u107 (zu 46 1 [42,38,62] (by decide)) 107),(zb 11 5 (by decide))⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z822,Z822⟩,(zu 30 0 [31,14,62] (by decide)),(R u114 (zu 53 1 [49,61,37] (by decide)) 114),(zb 35 0 (by decide))⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (m.outerC [1,14,26] (by decide)) u66 66),(R u4 Z161 4),(R u4 Z161 4)⟩,(zu 23 0 [22,19,31] (by decide)),(R (zl 35 1 [33,39,43,51,3] (by decide)) u68 68),(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,(zu 26 1 [27,30,18] (by decide)),(R u107 bk105.2.2.2.2.2 107),(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z742,Z742⟩,(m.sepC 29 (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 20 0 (by decide))⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,(zu 30 1 [31,22,14] (by decide)),(zu 54 1 [55,62,38] (by decide)),(zb 38 4 (by decide))⟩⟩,⟨⟨⟨Z267,(R (m.outerC [1,38,55] (by decide)) u66 66),Z267,Z267⟩,(zu 23 1 [22,21,19] (by decide)),bk101.1.1.2.2.1,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,(zu 27 0 [26,19,59] (by decide)),(R (zl 43 1 [41,47,35,59,11] (by decide)) u106 106),(zb 0 2 (by decide))⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,(zu 29 0 [31,13,61] (by decide)),(R u114 bk113.1.2.2.2.2 114),(zb 25 0 (by decide))⟩,⟨⟨(R Z1038 u68 68),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z1038 u68 68),(R Z1038 u68 68)⟩,(zl 31 0 [30,29,27,23,15] (by decide)),(zu 55 1 [54,63,23] (by decide)),(zb 47 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(zu 23 1 [19,31,55] (by decide)),bk101.2.1.2.2.2,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z618,Z618⟩,(zu 27 1 [26,31,19] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zb 7 0 (by decide))⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,(zu 29 1 [31,21,61] (by decide)),(zu 51 1 [55,35,19] (by decide)),(zb 28 4 (by decide))⟩,⟨⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1118,Z1118⟩,(zu 31 1 [27,23,15] (by decide)),(zu 57 1 [59,61,25] (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.1.1.2 67),(m.conC 7 (by decide)),(R u67 bk65.2.1.1.2 67),(R u67 bk65.2.1.1.2 67)⟩,(zu 22 1 [20,18,30] (by decide)),(R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43),(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u44 44) u52 52)⟩,⟨⟨(R Z400 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z400 u68 68),(R Z400 u68 68)⟩,(zu 25 1 [24,29,9] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(zu 63 0 [59,55,31] (by decide))⟩,⟨⟨Z711,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z711,Z711⟩,(zl 28 0 [29,30,24,20,12] (by decide)),(m.sepC 47 (by decide)),(zb 13 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.1.2.2.2.2 49),(R u49 bk1.1.2.2.2.2 49)⟩,(zu 30 0 [28,14,62] (by decide)),(R (zl 53 1 [52,55,61,37,21] (by decide)) u117 117),(zb 35 4 (by decide))⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R (m.outerC [1,19,50] (by decide)) u66 66) u115 115),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,(zu 23 0 [22,31,55] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zu 60 1 [61,62,28] (by decide))⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(R u107 bk105.2.1.2.2.1 107),(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,(zu 29 0 [28,31,61] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 21 1 (by decide))⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,(zu 30 1 [28,22,14] (by decide)),(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u115 115) u117 117),(zb 40 2 (by decide))⟩⟩,⟨⟨⟨Z288,(R (R (m.outerC [1,50,59] (by decide)) u66 66) u115 115),Z288,Z288⟩,(zu 23 1 [22,19,7] (by decide)),bk37.2.1.1.2,(m.sepC 62 (by decide))⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,(zu 27 0 [25,31,59] (by decide)),(zu 45 0 [47,41,13] (by decide)),(m.conC 9 (by decide))⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,(zu 29 1 [28,31,25] (by decide)),bk49.2.1.2.2.1,(zb 25 4 (by decide))⟩,⟨⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,(zl 31 0 [30,27,23,15,63] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide)),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,(zl 23 1 [22,21,31,7,55] (by decide)),(zu 39 1 [38,35,55] (by decide)),(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(zu 27 1 [26,11,59] (by decide)),(m.sepC 46 (by decide)),(zb 7 4 (by decide))⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z810,Z810⟩,(zu 29 1 [25,13,61] (by decide)),(zu 53 0 [55,61,37] (by decide)),(zb 31 2 (by decide))⟩,⟨⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1136,Z1136⟩,(zl 31 1 [30,29,27,23,15] (by decide)),(m.sepC 58 (by decide)),(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(m.conC 6 (by decide)),(R u4 Z153 4),(R u4 Z153 4)⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(R u107 (R u67 (zu 34 1 [38,42,2] (by decide)) 67) 107),(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨(R Z404 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z404 u68 68),(R Z404 u68 68)⟩,(zl 25 1 [24,29,17,9,57] (by decide)),bk41.1.2.2.1.1,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,(zu 28 1 [29,30,12] (by decide)),(R (R (zl 47 0 [46,45,43,39,15] (by decide)) u40 40) u44 44),(zb 14 3 (by decide))⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z883,Z883⟩,(zu 30 0 [22,14,62] (by decide)),(zu 54 0 [55,50,22] (by decide)),(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z259,(R (R (m.outerC [1,25,50] (by decide)) u66 66) u115 115),Z259,Z259⟩,(zu 23 0 [21,19,55] (by decide)),bk37.1.2.2.2.2,(m.sepC 61 (by decide))⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,(zu 27 0 [26,25,31] (by decide)),(R u107 (zl 42 1 [43,46,34,58,10] (by decide)) 107),(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,(zu 29 0 [28,21,13] (by decide)),(R u114 bk113.1.1.2.2.2 114),(zb 21 5 (by decide))⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,(zu 30 1 [26,14,62] (by decide)),(m.sepC 55 (by decide)),(zb 41 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (m.outerC [13,38,41] (by decide)) u106 106),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(zu 23 1 [22,7,55] (by decide)),bk37.2.2.1.1,(zl 62 0 [63,60,58,54,30] (by decide))⟩,⟨⟨Z601,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z601,Z601⟩,(zu 27 0 [31,19,11] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 3 0 (by decide))⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,(zu 29 1 [28,25,21] (by decide)),(R (zl 50 0 [51,54,58,34,18] (by decide)) u52 52),(zb 26 2 (by decide))⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(zu 31 1 [30,27,15] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide)),(zb 48 3 (by decide))⟩⟩,⟨⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,(zu 24 0 [25,26,28] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z680,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z680,Z680⟩,(zu 27 1 [25,19,11] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 10 2 (by decide))⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,(zu 30 0 [31,28,22] (by decide)),(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u50 50) u53 53),(m.conC 11 (by decide))⟩,⟨⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [61,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,(zl 31 1 [29,27,23,15,63] (by decide)),(zu 58 0 [62,50,26] (by decide)),(zb 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 bk1.1.1.2.2.2 4),(m.conC 8 (by decide)),(R u4 bk1.1.1.2.2.2 4),(R u4 bk1.1.1.2.2.2 4)⟩,(zl 22 0 [23,20,18,30,54] (by decide)),(zu 33 0 [37,41,1] (by decide)),(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u115 115) u121 121)⟩,⟨⟨(R Z377 u40 40),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z377 u40 40),(R Z377 u40 40)⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [37,47,7] (by decide)),(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,(zu 27 1 [31,11,59] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zb 11 2 (by decide))⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,(zu 30 0 [31,26,62] (by decide)),(R u114 (zu 53 1 [55,49,21] (by decide)) 114),(zb 34 3 (by decide))⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (m.outerC [1,11,50] (by decide)) u66 66) u115 115),(R u4 Z158 4),(R u4 Z158 4)⟩,(zu 23 0 [22,21,31] (by decide)),(R (zl 35 1 [34,33,39,51,3] (by decide)) u68 68),(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,(zl 26 0 [27,24,18,10,58] (by decide)),(R (zl 41 0 [43,45,33,57,9] (by decide)) u44 44),(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,(zu 28 1 [24,20,60] (by decide)),(zu 47 1 [46,43,39] (by decide)),(zb 19 3 (by decide))⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,(zu 30 1 [31,26,22] (by decide)),(zu 54 0 [50,62,22] (by decide)),(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z264,(R (R (m.outerC [1,37,50] (by decide)) u66 66) u115 115),Z264,Z264⟩,(zu 23 0 [19,31,55] (by decide)),bk101.1.2.1.2,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,(zu 27 0 [26,31,11] (by decide)),(R u107 (zu 43 1 [42,35,11] (by decide)) 107),(zl 63 1 [62,61,55,47,31] (by decide))⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,(zu 29 0 [31,25,61] (by decide)),(R u114 bk113.1.2.2.1 114),(zb 22 4 (by decide))⟩,⟨⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1026,Z1026⟩,(zu 31 0 [30,27,15] (by decide)),(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u40 40) u52 52),(zb 46 2 (by decide))⟩⟩,⟨⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,(zu 23 1 [21,31,55] (by decide)),bk101.2.2.2.2.1,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R Z615 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z615 u68 68),(R Z615 u68 68)⟩,(zu 27 1 [26,25,19] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zb 6 2 (by decide))⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,(zu 29 1 [31,25,13] (by decide)),(R u114 (zu 51 1 [49,59,19] (by decide)) 114),(zb 28 1 (by decide))⟩,⟨⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,(zu 31 1 [29,27,63] (by decide)),(zu 57 0 [61,41,25] (by decide)),(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.1.2.2.2 67),(m.conC 0 (by decide)),(R u67 bk65.2.1.2.2.2 67),(R u67 bk65.2.1.2.2.2 67)⟩,(zu 22 1 [23,20,18] (by decide)),(m.sepC 34 (by decide)),(R (zl 59 0 [58,57,63,43,27] (by decide)) u44 44)⟩,⟨⟨Z389,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z389,Z389⟩,(zl 25 0 [24,27,17,9,57] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z708,Z708⟩,(zu 28 0 [29,24,60] (by decide)),(R u107 (zu 46 1 [42,38,14] (by decide)) 107),(zb 12 0 (by decide))⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,(zu 30 0 [28,26,22] (by decide)),(R u114 (zu 53 1 [49,61,21] (by decide)) 114),(zb 35 1 (by decide))⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R (m.outerC [1,14,50] (by decide)) u66 66) u115 115),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,(zu 23 0 [22,19,7] (by decide)),bk37.1.1.1.1,(m.sepC 60 (by decide))⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,(zu 26 1 [27,18,58] (by decide)),(R u107 bk105.2.2.1.2.2 107),(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,(zu 29 0 [28,31,25] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zb 20 1 (by decide))⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(zu 30 1 [31,22,62] (by decide)),(zu 54 1 [55,62,22] (by decide)),(zb 38 5 (by decide))⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (m.outerC [1,41,50] (by decide)) u66 66) u106 106) u115 115),(R Z269 u5 5),(R Z269 u5 5)⟩,(zu 23 1 [22,21,31] (by decide)),bk101.1.2.2.2.2,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,(zu 27 0 [26,11,59] (by decide)),(m.sepC 45 (by decide)),(zb 0 5 (by decide))⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,(zu 29 0 [25,21,13] (by decide)),(R u114 bk113.1.1.1.2 114),(zb 25 1 (by decide))⟩,⟨⟨(R Z1039 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1039 u68 68),(R Z1039 u68 68)⟩,(zl 31 0 [30,29,27,23,63] (by decide)),(zu 55 1 [53,63,23] (by decide)),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,(zu 23 1 [19,7,55] (by decide)),bk101.2.2.1.2.1,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,(zu 27 1 [26,31,11] (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u106 106) u109 109),(zb 7 1 (by decide))⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,(zu 29 1 [31,13,61] (by decide)),(zu 51 1 [59,35,19] (by decide)),(m.conC 5 (by decide))⟩,⟨⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1120,Z1120⟩,(zu 31 1 [27,23,63] (by decide)),(R u114 (zu 57 1 [59,49,25] (by decide)) 114),(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.1.2.2.1 67),(zb 61 2 (by decide)),(R u67 bk65.2.1.2.2.1 67),(R u67 bk65.2.1.2.2.1 67)⟩,(zu 22 1 [20,18,54] (by decide)),(R u107 (zu 34 1 [35,38,42] (by decide)) 107),(zu 59 1 [58,57,27] (by decide))⟩,⟨⟨(R Z401 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z401 u68 68),(R Z401 u68 68)⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,(zl 28 0 [29,30,24,20,60] (by decide)),(zu 47 0 [46,45,15] (by decide)),(zb 13 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.1 49),(R u49 bk1.2.1.1.1 49)⟩,(zu 30 0 [26,22,14] (by decide)),(m.sepC 54 (by decide)),(zb 36 0 (by decide))⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (m.outerC [1,21,38] (by decide)) u66 66),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,(zu 23 0 [22,7,55] (by decide)),(m.sepC 37 (by decide)),(R (R (R (zl 60 1 [61,62,56,52,44] (by decide)) u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(R u107 bk105.2.1.2.1 107),(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,(zu 29 0 [28,25,21] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 21 2 (by decide))⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,(zu 30 1 [28,22,62] (by decide)),(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u115 115) u117 117),(zb 40 3 (by decide))⟩⟩,⟨⟨⟨Z289,(R (R (m.outerC [1,50,61] (by decide)) u66 66) u115 115),Z289,Z289⟩,(zu 23 1 [22,19,55] (by decide)),bk37.2.1.2.1,(zu 62 0 [60,54,46] (by decide))⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,(zu 27 0 [25,19,11] (by decide)),(zu 45 0 [47,37,61] (by decide)),(m.conC 10 (by decide))⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,(zu 29 1 [28,31,21] (by decide)),bk49.2.2.1.2.1,(zb 25 5 (by decide))⟩,⟨⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1044,Z1044⟩,(zl 31 0 [29,27,23,15,63] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,(zl 23 1 [22,19,31,7,55] (by decide)),(zu 39 1 [38,35,7] (by decide)),(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 27 1 [25,31,19] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 7 5 (by decide))⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,(zu 29 1 [21,13,61] (by decide)),(zu 53 0 [55,61,21] (by decide)),(zb 31 3 (by decide))⟩,⟨⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,(zl 31 1 [30,29,27,23,63] (by decide)),(zu 58 0 [59,62,50] (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(zb 62 2 (by decide)),(R u4 Z154 4),(R u4 Z154 4)⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(m.sepC 35 (by decide)),(zu 59 1 [57,43,27] (by decide))⟩,⟨⟨(R Z405 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z405 u68 68),(R Z405 u68 68)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),bk41.1.2.2.1.2,(zu 63 1 [62,61,47] (by decide))⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,(zu 28 1 [30,24,20] (by decide)),(R (zl 47 0 [46,45,43,63,15] (by decide)) u44 44),(zb 14 4 (by decide))⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,(zu 30 1 [31,28,26] (by decide)),(zu 54 0 [55,62,38] (by decide)),(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z260,(R (R (m.outerC [1,26,50] (by decide)) u66 66) u115 115),Z260,Z260⟩,(zu 23 0 [21,31,7] (by decide)),bk37.2.1.1.1,(zu 61 0 [60,45,29] (by decide))⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,(zu 27 0 [26,25,19] (by decide)),(R u107 (zu 43 1 [42,47,35] (by decide)) 107),(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,(zu 29 0 [28,21,61] (by decide)),(R u114 bk113.1.2.1.1 114),(zb 22 0 (by decide))⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(zu 30 1 [22,14,62] (by decide)),(zu 55 0 [54,53,23] (by decide)),(zb 41 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (m.outerC [28,38,41] (by decide)) u106 106),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(zu 23 1 [21,19,31] (by decide)),bk37.2.2.1.2.1,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,(zu 27 0 [31,19,59] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 3 2 (by decide))⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z793,Z793⟩,(zu 29 1 [28,25,61] (by decide)),(R u114 (zu 51 1 [49,55,59] (by decide)) 114),(zb 26 3 (by decide))⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(zu 31 1 [30,27,63] (by decide)),(m.sepC 57 (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,(R (R (zl 24 0 [25,28,16,8,56] (by decide)) u9 9) u57 57),(zu 39 1 [37,35,47] (by decide)),(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z687,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z687,Z687⟩,(zu 27 1 [25,19,59] (by decide)),(R (R (zl 46 0 [44,42,38,62,14] (by decide)) u43 43) u45 45),(zb 10 3 (by decide))⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,(zu 30 0 [31,28,14] (by decide)),(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u50 50) u53 53),(zb 33 2 (by decide))⟩,⟨(zl 21 1 [23,17,29,5,53] (by decide)),(m.sepC 33 (by decide)),(R u107 (zu 58 1 [59,62,42] (by decide)) 107),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 bk1.1.2.1.1 4),(zb 59 3 (by decide)),(R u4 bk1.1.2.1.1 4),(R u4 bk1.1.2.1.1 4)⟩,(zl 22 0 [23,20,18,6,54] (by decide)),(R (R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33) u50 50),(m.sepC 59 (by decide))⟩,⟨⟨Z382,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z382,Z382⟩,(m.sepC 25 (by decide)),(zu 39 1 [37,55,7] (by decide)),(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,(zu 27 1 [19,11,59] (by decide)),(zu 46 1 [47,38,14] (by decide)),(zb 11 3 (by decide))⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z820,Z820⟩,(zu 30 0 [31,22,14] (by decide)),(zu 53 1 [55,61,37] (by decide)),(zb 34 4 (by decide))⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R (m.outerC [1,13,50] (by decide)) u66 66) u115 115),(R u4 Z159 4),(R u4 Z159 4)⟩,(zu 23 0 [22,21,7] (by decide)),(R (zl 35 1 [34,33,43,51,3] (by decide)) u68 68),(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z474,Z474⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(R u107 bk105.2.2.2.2.1 107),(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z729,Z729⟩,(zu 28 1 [24,12,60] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zb 19 4 (by decide))⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,(zu 30 1 [31,26,14] (by decide)),(zu 54 0 [50,38,22] (by decide)),(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z265,(R (m.outerC [1,38,47] (by decide)) u66 66),Z265,Z265⟩,(zu 23 0 [19,7,55] (by decide)),bk101.1.2.2.1,(zu 61 1 [60,63,45] (by decide))⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,(zu 27 0 [26,31,59] (by decide)),(R u107 (zu 43 1 [42,59,11] (by decide)) 107),(zb 0 0 (by decide))⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z782,Z782⟩,(zu 29 0 [31,21,13] (by decide)),(R u114 bk113.1.2.1.2 114),(zb 22 5 (by decide))⟩,⟨⟨(R Z1036 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(zu 31 0 [29,27,15] (by decide)),(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u40 40) u52 52),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,(zu 23 1 [21,7,55] (by decide)),bk101.2.2.2.2.2,(zu 62 1 [63,54,46] (by decide))⟩,⟨⟨(R Z616 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z616 u68 68),(R Z616 u68 68)⟩,(zu 27 1 [26,25,11] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zb 6 3 (by decide))⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,(zu 29 1 [31,25,61] (by decide)),(R u114 (zu 51 1 [49,35,19] (by decide)) 114),(zb 28 2 (by decide))⟩,⟨⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,(zu 31 1 [29,23,15] (by decide)),(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u50 50) u57 57),(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.1.1 67),(m.conC 1 (by decide)),(R u67 bk65.2.2.1.1 67),(R u67 bk65.2.2.1.1 67)⟩,(zu 22 1 [23,18,30] (by decide)),(zu 34 0 [35,38,50] (by decide)),(R (R (zl 59 0 [58,57,51,43,27] (by decide)) u44 44) u52 52)⟩,⟨⟨Z394,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z394,Z394⟩,(zl 25 0 [24,29,17,9,57] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z709,Z709⟩,(zu 28 0 [29,20,60] (by decide)),(R u107 (zu 46 1 [42,62,14] (by decide)) 107),(zb 13 1 (by decide))⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,(zu 30 0 [28,26,14] (by decide)),(R u114 (zu 53 1 [49,37,21] (by decide)) 114),(zb 35 2 (by decide))⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (m.outerC [1,14,61] (by decide)) u66 66),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,(zu 23 0 [22,19,55] (by decide)),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(zu 60 0 [61,62,28] (by decide))⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,(zl 26 1 [27,24,30,18,10] (by decide)),(R u107 bk105.2.1.2.2.2 107),(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,(zu 29 0 [28,31,21] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 20 2 (by decide))⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,(zu 30 1 [31,14,62] (by decide)),(zu 54 1 [55,38,22] (by decide)),(zb 40 0 (by decide))⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (m.outerC [1,47,50] (by decide)) u66 66) u115 115),(R Z270 u5 5),(R Z270 u5 5)⟩,(zu 23 1 [22,21,7] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,(zu 27 0 [25,31,19] (by decide)),(zu 45 0 [47,41,37] (by decide)),(m.conC 7 (by decide))⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,(zu 29 0 [25,21,61] (by decide)),(R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114),(zb 25 2 (by decide))⟩,⟨⟨(R Z1040 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(zl 31 0 [30,29,27,15,63] (by decide)),(zu 55 1 [63,39,23] (by decide)),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,(zu 23 1 [31,7,55] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,(zu 27 1 [26,19,11] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u106 106) u109 109),(zb 7 2 (by decide))⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,(zu 29 1 [25,21,13] (by decide)),(R (zl 51 1 [50,55,59,35,19] (by decide)) u115 115),(zb 31 0 (by decide))⟩,⟨⟨Z1129,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1129,Z1129⟩,(zu 31 1 [27,15,63] (by decide)),(R u114 (zu 57 1 [61,49,25] (by decide)) 114),(zb 55 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),(zb 61 5 (by decide)),(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(R u67 (zu 34 1 [35,38,2] (by decide)) 67),(zu 59 1 [58,63,27] (by decide))⟩,⟨⟨(R Z402 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z402 u68 68),(R Z402 u68 68)⟩,(zl 25 1 [24,27,29,9,57] (by decide)),(R (R (R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u43 43) u45 45) u57 57),(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,(zl 28 0 [29,24,20,12,60] (by decide)),(zu 47 0 [46,63,15] (by decide)),(zb 13 5 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.2.1 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.2.1 49),(R u49 bk1.2.1.1.2.1 49)⟩,(zu 30 0 [26,22,62] (by decide)),(zu 54 0 [55,50,62] (by decide)),(zb 36 2 (by decide))⟩⟩,⟨⟨⟨Z247,(R (R (m.outerC [1,21,50] (by decide)) u66 66) u115 115),Z247,Z247⟩,(zu 23 0 [21,19,31] (by decide)),bk37.1.1.2.1,(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,(zl 26 1 [24,30,18,10,58] (by decide)),(R u107 bk105.2.1.1.2 107),(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,(zu 29 0 [28,25,13] (by decide)),bk49.1.1.1.2,(zb 21 3 (by decide))⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,(zu 30 1 [26,22,14] (by decide)),(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u115 115) u117 117),(zb 40 5 (by decide))⟩⟩,⟨⟨⟨Z293,(R (R (m.outerC [1,50,62] (by decide)) u66 66) u115 115),Z293,Z293⟩,(zu 23 1 [22,31,7] (by decide)),bk37.2.1.2.2.1,(zu 62 0 [58,54,46] (by decide))⟩,⟨⟨(R Z588 u44 44),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z588 u44 44),(R Z588 u44 44)⟩,(zu 27 0 [25,19,59] (by decide)),(zu 45 0 [47,37,13] (by decide)),(m.conC 11 (by decide))⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,(zu 29 1 [28,31,13] (by decide)),bk49.2.2.1.1,(zb 26 0 (by decide))⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,(zu 31 1 [30,29,23] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide)),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,(zl 23 1 [21,19,31,7,55] (by decide)),(zu 39 1 [38,47,55] (by decide)),(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,(zu 27 1 [25,31,11] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 10 0 (by decide))⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z812,Z812⟩,(m.sepC 30 (by decide)),(zu 53 0 [55,37,21] (by decide)),(zb 31 4 (by decide))⟩,⟨⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,(zl 31 1 [30,29,27,15,63] (by decide)),(zu 58 0 [59,62,26] (by decide)),(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(zb 62 4 (by decide)),(R u4 Z155 4),(R u4 Z155 4)⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(R (R (R (zl 35 0 [34,33,39,43,51] (by decide)) u40 40) u44 44) u52 52),(zu 59 1 [63,43,27] (by decide))⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,(m.sepC 26 (by decide)),bk41.1.1.1.2.2,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,(zu 28 1 [30,24,60] (by decide)),(R (zl 47 0 [46,45,39,63,15] (by decide)) u40 40),(zb 19 0 (by decide))⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z895,Z895⟩,(zu 30 1 [31,28,22] (by decide)),(zu 54 0 [55,62,22] (by decide)),(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z261,(R (R (m.outerC [1,28,50] (by decide)) u66 66) u115 115),Z261,Z261⟩,(zu 23 0 [21,31,55] (by decide)),(R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40),(zu 61 0 [57,53,45] (by decide))⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,(zu 27 0 [26,25,11] (by decide)),(R u107 (zu 43 1 [42,47,59] (by decide)) 107),(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,(zu 29 0 [28,13,61] (by decide)),(R u114 bk113.1.1.2.2.1 114),(zb 22 1 (by decide))⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z989,Z989⟩,(zl 30 1 [31,28,26,22,62] (by decide)),(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40) u52 52),(zb 41 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (m.outerC [38,41,47] (by decide)) u106 106),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(zu 23 1 [21,19,7] (by decide)),(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R Z612 u68 68),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z612 u68 68),(R Z612 u68 68)⟩,(zu 27 0 [31,11,59] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zb 5 0 (by decide))⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,(zu 29 1 [28,21,61] (by decide)),(R u114 (zu 51 1 [49,55,35] (by decide)) 114),(zb 26 4 (by decide))⟩,⟨⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1095,Z1095⟩,(zu 31 1 [30,23,63] (by decide)),(zu 57 0 [59,61,41] (by decide)),(zb 50 0 (by decide))⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z350 u69 69),(R Z350 u69 69)⟩,(zu 24 1 [25,26,28] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,(zu 27 1 [25,11,59] (by decide)),(R u107 (zu 46 1 [47,42,38] (by decide)) 107),(zb 10 5 (by decide))⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,(zu 30 0 [31,28,62] (by decide)),(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u50 50) u53 53),(zb 34 0 (by decide))⟩,⟨(m.sepC 22 (by decide)),(zu 33 0 [35,37,41] (by decide)),(zu 58 1 [59,62,26] (by decide)),(zb 59 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
