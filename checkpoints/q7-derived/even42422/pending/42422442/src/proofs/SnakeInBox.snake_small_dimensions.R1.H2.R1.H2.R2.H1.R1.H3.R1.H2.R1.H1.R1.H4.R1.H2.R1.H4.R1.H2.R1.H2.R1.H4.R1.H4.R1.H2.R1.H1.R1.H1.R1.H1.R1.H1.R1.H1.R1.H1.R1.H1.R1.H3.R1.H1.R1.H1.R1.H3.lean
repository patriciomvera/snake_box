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
private def s35716 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (lf 61027123585039) (lf 42336097181701) (lf 16712130743)) (node (node (lf 1187857) (lf 131948911804420) (lf 1187857) (lf 1187857)) (lf 12215287987) (lf 114912724066449) (lf 70927023743041)) (node (node (lf 85837127537679366701088780) (lf 864777994168975390) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115288604825) (lf 17114603743) (lf 3375385)) (node (node (lf 106113677893777) (lf 900819985864507426) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211759) (lf 16980517101) (lf 3211591))) (node (node (node (lf 4899151877) (lf 3539327) (lf 4899151877) (lf 4899151877)) (lf 1450033) (lf 8560262142083443769540) (lf 9445854497302812360920)) (node (node (lf 15944596496389) (lf 927820693310291984) (lf 15944596496389) (lf 15944596496389)) (lf 93694038668630720082395158) (lf 5704818709) (lf 141304358969585)) (node (node (lf 8117414155484147122316) (lf 900812289282998306) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015911211163) (lf 1585337444088922144) (lf 3408169)) (node (node (lf 29139809902597) (lf 1080969471201902626) (lf 29139809902597) (lf 29139809902597)) (lf 106115691405471) (lf 62129856700463) (lf 3490125))) (node (node (node (lf 42333143965709) (lf 105559961894916) (lf 42333143965709) (lf 42333143965709)) (lf 62125695672337) (lf 14027432133) (lf 114852675792889672658419804)) (node (node (lf 10671562903) (lf 864774695634092056) (lf 10671562903) (lf 10671562903)) (lf 66524279136309) (lf 15101272217) (lf 9482770506747171700960)) (node (node (lf 18144022470673) (lf 927836086473162786) (lf 18144022470673) (lf 18144022470673)) (lf 35738221977645) (lf 1908901) (lf 3440943)) (node (node (lf 10920724719606218145828) (lf 1080976068271767586) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1581121) (lf 1657386792662171696) (lf 3539285))) (node (node (node (lf 1171471) (lf 79167119032324) (lf 1171471) (lf 1171471)) (lf 132503030833321) (lf 14027448519) (lf 115457138711701987074490430)) (node (node (lf 972865490711134356) (lf 819740897712554012) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524279021593) (lf 68725718491165) (lf 3244301)) (node (node (lf 53328528744465) (lf 95664357097506) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021021) (lf 16175145129) (lf 3522871)) (node (node (lf 59927477755949) (lf 1080987063388209186) (lf 59927477755949) (lf 59927477755949)) (lf 106115557171377) (lf 68727597867061) (lf 3457383)))) (node (node (node (node (lf 303109) (lf 3506553) (lf 303109) (lf 303109)) (lf 91277957943850287122137102) (lf 13758963909) (lf 1693423836756623476)) (node (node (lf 97317584773263) (lf 684626310479413264) (lf 97317584773263) (lf 97317584773263)) (lf 93089501971846011145191444) (lf 132506252353737) (lf 70926889590849)) (node (node (lf 86322065875085) (lf 86867056017438) (lf 86322065875085) (lf 86322065875085)) (lf 9150449853405433594008) (lf 140202833862815) (lf 3490073)) (node (node (lf 123705863905425) (lf 1008906378532012066) (lf 123705863905425) (lf 123705863905425)) (lf 69823350956079) (lf 132507057627309) (lf 3342663))) (node (node (node (lf 4899282961) (lf 1116978477548142596) (lf 4899282961) (lf 4899282961)) (lf 62125695688749) (lf 1044953874766045382) (lf 9445854497302006923448)) (node (node (lf 46732801155093) (lf 1080943082922590224) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730988573316399126) (lf 1777863) (lf 141304358904001)) (node (node (lf 52228882915351) (lf 1008898681950502946) (lf 52228882915351) (lf 52228882915351)) (lf 9224227824150620029098) (lf 141302345441441) (lf 3522857)) (node (node (lf 12148088997) (lf 918844280247222306) (lf 12148088997) (lf 12148088997)) (lf 140200686117047) (lf 69826438094895) (lf 3457359))) (node (node (node (lf 42334217674757) (lf 113256543404036) (lf 42334217674757) (lf 42334217674757)) (lf 62126769446929) (lf 14832738501) (lf 9445872513900345131228)) (node (node (lf 1253527) (lf 83568521134104) (lf 1253527) (lf 1253527)) (lf 31339772715033) (lf 136904298930329) (lf 3195139)) (node (node (lf 35736342749209) (lf 1080958476085461026) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311917) (lf 2007237) (lf 3227955)) (node (node (lf 8560118009301034123428) (lf 1008919572671741986) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35737953509409) (lf 132507192074417) (lf 3342687))) (node (node (node (lf 43433863667727) (lf 92361661366276) (lf 43433863667727) (lf 43433863667727)) (lf 106114751733905) (lf 16040714439) (lf 9445881521099734106334)) (node (node (lf 972878685320454292) (lf 927827290380058652) (lf 972878685320454292) (lf 972878685320454292)) (lf 136901614297269) (lf 139103322218653) (lf 3326223)) (node (node (lf 88521357631633) (lf 819754091852234786) (lf 88521357631633) (lf 88521357631633)) (lf 106115557073053) (lf 136905372803241) (lf 3473723)) (node (node (lf 90673421238059478307651620) (lf 131948912361506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728417) (lf 16980582645) (lf 3342701)))) (node (node (node (node (lf 1630351) (lf 3244411) (lf 1630351) (lf 1630351)) (lf 105015240155279) (lf 179225630408775) (lf 1693423836756623416)) (node (node (lf 114910844690577) (lf 774698303697993744) (lf 114910844690577) (lf 114910844690577)) (lf 93091568025198314593222676) (lf 8855446076609906966728) (lf 70926621089889)) (node (node (lf 121506840682645) (lf 1116979577059819550) (lf 121506840682645) (lf 121506840682645)) (lf 67623924949035) (lf 140202699514015) (lf 3440925)) (node (node (lf 8265006124671624773776) (lf 1144014369366392866) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576082975) (lf 139104127393965) (lf 3457353))) (node (node (node (lf 1188989886728896516) (lf 1144001175226662916) (lf 1188989886728896516) (lf 1188989886728896516)) (lf 35737416622097) (lf 1695949) (lf 207816020156474)) (node (node (lf 99516339658901) (lf 702645107035439128) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361651925158) (lf 2023647) (lf 141304224751809)) (node (node (lf 105014166282383) (lf 1134999473395925026) (lf 105014166282383) (lf 105014166282383)) (lf 35738222026781) (lf 9445746397716005126304) (lf 3375405)) (node (node (lf 56628003282983) (lf 109958008471586) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 140203773255855) (lf 3195219))) (node (node (node (lf 95118293082253) (lf 131948912361476) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 1695823) (lf 9445872510601273245884)) (node (node (lf 12282224791) (lf 1116976278524936216) (lf 12282224791) (lf 12282224791)) (lf 35737953542169) (lf 68725987057749) (lf 3449251)) (node (node (lf 53330676293663) (lf 810743593928343586) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 7986864231) (lf 3473717)) (node (node (lf 1044936280432255140) (lf 1135020364117164066) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 96718788228421268288176160) (lf 9445818464107210014928) (lf 3473761))) (node (node (node (lf 13892722831) (lf 100059182284804) (lf 13892722831) (lf 13892722831)) (lf 8855301943827497320616) (lf 123709085573321) (lf 2105473)) (node (node (lf 102815008792731) (lf 1080949679992356892) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 138553297830044) (lf 3457297)) (node (node (lf 106113677910169) (lf 927840484519739426) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 1941613) (lf 3408193)) (node (node (lf 103915728511141) (lf 1117024657037197346) (lf 103915728511141) (lf 103915728511141)) (lf 141300197630113) (lf 138555110105268) (lf 3441009)))) (node (node (node (node (lf 1677860869) (lf 3359103) (lf 1677860869) (lf 1677860869)) (lf 8781442908838841073806) (lf 1646791) (lf 136905775456441)) (node (node (lf 7674638256168252850316) (lf 837748699420704784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002839869819446395028) (lf 6241820741) (lf 141304359002361)) (node (node (lf 121506572181645) (lf 810740295393411106) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124557991190806554) (lf 1585337444088922204) (lf 3359007)) (node (node (lf 417827) (lf 927847081589604386) (lf 417827) (lf 417827)) (lf 69823216672799) (lf 62129856897103) (lf 3293515))) (node (node (node (lf 15944059559941) (lf 95664357097476) (lf 15944059559941) (lf 15944059559941)) (lf 26941055115281) (lf 7315628109) (lf 17047707834)) (node (node (lf 1237015) (lf 783709901133463576) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 2023575) (lf 141303956250849)) (node (node (lf 8191210140627843072142) (lf 819749693805658146) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570860085) (lf 23757373474) (lf 3506477)) (node (node (lf 12282306727) (lf 1144024264971190306) (lf 12282306727) (lf 12282306727)) (lf 140200551833775) (lf 139654017433774) (lf 3391829))) (node (node (node (lf 94568470151309) (lf 9371729701549977747484) (lf 94568470151309) (lf 94568470151309)) (lf 132504104607919) (lf 7449862223) (lf 115457138711704186634747998)) (node (node (lf 101715631349911) (lf 756690501989842972) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 68725987057693) (lf 3383707)) (node (node (lf 35736342732817) (lf 918829986595848226) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472891) (lf 6912794663) (lf 3408183)) (node (node (lf 102816082665643) (lf 131948912214050) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 9445818464106941382832) (lf 3162467))) (node (node (node (lf 13892837519) (lf 113254932430852) (lf 13892837519) (lf 13892837519)) (lf 1466419) (lf 123709085573265) (lf 70927023808625)) (node (node (lf 33537051025421) (lf 774706000279388190) (lf 33537051025421) (lf 33537051025421)) (lf 136902151184565) (lf 69825498701855) (lf 3211543)) (node (node (lf 123708011454623) (lf 1080962874132037666) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 68726792233005) (lf 3522881)) (node (node (lf 8707709976289488486540) (lf 1144050653250650146) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9445602264933595480224) (lf 66528440279095) (lf 3539313))))) (node (node (node (node (node (lf 17314365444) (lf 3424633) (lf 17314365444) (lf 17314365444)) (lf 91276186993368266130636814) (lf 46734143692805) (lf 17114783927)) (node (node (lf 26940249612303) (lf 136347495186436) (lf 26940249612303) (lf 26940249612303)) (lf 12483723443) (lf 132506252353741) (lf 70927023611969)) (node (node (lf 85837127663781805736280076) (lf 900806791724810270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184553) (lf 15101321375) (lf 3408153)) (node (node (lf 123705863938193) (lf 918834384642424866) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211743) (lf 16175177933) (lf 3227975))) (node (node (node (lf 4899282949) (lf 79171682435076) (lf 4899282949) (lf 4899282949)) (lf 26941189365801) (lf 972891882211819716) (lf 9445854497302812360888)) (node (node (lf 29139004497941) (lf 79170474622992) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407855654) (lf 7852433429) (lf 141304358969569)) (node (node (lf 8117414157133615890572) (lf 918826688060915746) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 138001528610987) (lf 1585337444088905760) (lf 3424553)) (node (node (lf 29140078338053) (lf 1116998268757737506) (lf 29140078338053) (lf 29140078338053)) (lf 140200686117051) (lf 69826438291535) (lf 3539277))) (node (node (node (lf 42334217707533) (lf 109958008471556) (lf 42334217707533) (lf 42334217707533)) (lf 35737416572945) (lf 14832771277) (lf 114852675792889672121417788)) (node (node (lf 100615985504407) (lf 900803493189926936) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558569) (lf 16711885001) (lf 9482770506747171569856)) (node (node (lf 35736342749213) (lf 94563637493794) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977629) (lf 2007277) (lf 3457327)) (node (node (lf 101716705222823) (lf 1117004865827602466) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260921) (lf 13577380161132323242032) (lf 3293533))) (node (node (node (lf 25840603766799) (lf 83565165608964) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766673) (lf 14966989007) (lf 141304358985951)) (node (node (lf 7969822190145161576596) (lf 864776894657347612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 12839492374438441746460) (lf 3326221)) (node (node (lf 53330676293657) (lf 1080959575597105186) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138605) (lf 16712016073) (lf 3359035)) (node (node (lf 59926672416781) (lf 1117015860944044066) (lf 59926672416781) (lf 59926672416781)) (lf 106115557171361) (lf 66528305913909) (lf 3506535)))) (node (node (node (node (lf 565253) (lf 3539321) (lf 565253) (lf 565253)) (lf 91277957943849737030778894) (lf 13691846853) (lf 13872528070710259515448)) (node (node (lf 114909770817679) (lf 702640708988928016) (lf 114909770817679) (lf 114909770817679)) (lf 93091568025198314593337380) (lf 123709085524113) (lf 70926889525345)) (node (node (lf 121506572230797) (lf 1008893184392314910) (lf 121506572230797) (lf 121506572230797)) (lf 1531963) (lf 17114587343) (lf 3522841)) (node (node (lf 123708011454617) (lf 100062403674146) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 16980484301) (lf 3375433))) (node (node (node (lf 4899282969) (lf 819741997224148996) (lf 4899282969) (lf 4899282969)) (lf 35737416622121) (lf 1044953874766045380) (lf 9445854496202495295672)) (node (node (lf 46731190509573) (lf 1116971880478425104) (lf 46731190509573) (lf 46731190509573)) (lf 105015777091751) (lf 2023641) (lf 141304358772929)) (node (node (lf 52228882882575) (lf 92365822165026) (lf 52228882882575) (lf 52228882882575)) (lf 1548349) (lf 9445746397716005191888) (lf 3162411)) (node (node (lf 12148121765) (lf 927851479636181026) (lf 12148121765) (lf 12148121765)) (lf 106115691307167) (lf 140203907735759) (lf 3490127))) (node (node (node (lf 42334217805837) (lf 1080977167783411716) (lf 42334217805837) (lf 42334217805837)) (lf 97318524526761) (lf 13758931085) (lf 9445872513900345131196)) (node (node (lf 12282175639) (lf 1008889885857431576) (lf 12282175639) (lf 12282175639)) (lf 66524279136297) (lf 1117015867454455960) (lf 3227907)) (node (node (lf 53328528793625) (lf 1116987273641295906) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 2007205) (lf 3375413)) (node (node (lf 1044931881915957412) (lf 113256543404066) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 96716463925156082222497824) (lf 141303419363505) (lf 3375457))) (node (node (node (lf 1216014782356914191) (lf 94560953057284) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 132504104607913) (lf 16040845519) (lf 9445881521099733975230)) (node (node (lf 1269787) (lf 85767544389660) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 139103053652125) (lf 3375377)) (node (node (lf 106113677910173) (lf 864790088797028386) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 132506789159081) (lf 3506491)) (node (node (lf 90673421184014633310388236) (lf 136347495743522) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 106115288670369) (lf 139104933028021) (lf 3285391)))) (node (node (node (node (lf 1368215) (lf 3416479) (lf 1368215) (lf 1368215)) (lf 105015105904807) (lf 179227241070663) (lf 1693423836756607032)) (node (node (lf 792721505079378060) (lf 783705503086952464) (lf 792721505079378060) (lf 792721505079378060)) (lf 103915996995733) (lf 8855446076609906933904) (lf 70926621089857)) (node (node (lf 103914654638221) (lf 1144001175226695710) (lf 103914654638221) (lf 103914654638221)) (lf 94902964506261946789871642) (lf 1843297) (lf 3473693)) (node (node (lf 303139) (lf 900822184887795746) (lf 303139) (lf 303139)) (lf 69823216705567) (lf 1135039063399170220) (lf 3490121))) (node (node (node (lf 1188989886728962052) (lf 92365822164996) (lf 1188989886728962052) (lf 1188989886728962052)) (lf 62126769446959) (lf 1687756) (lf 140204713140411)) (node (node (lf 10470228117) (lf 711652306290196504) (lf 10470228117) (lf 10470228117)) (lf 9076626847213796245654) (lf 1826967) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 1144006672784883746) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311931) (lf 9445746397715736690848) (lf 3391789)) (node (node (lf 56628540153895) (lf 1080973869248479266) (lf 56628540153895) (lf 56628540153895)) (lf 105015911243935) (lf 139654084813006) (lf 3227987))) (node (node (node (lf 112710479126669) (lf 136347495743492) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 6375989319) (lf 2089087)) (node (node (lf 1499287) (lf 1134990677302853656) (lf 1499287) (lf 1499287)) (lf 66524816023605) (lf 53332555767837) (lf 3482023)) (node (node (lf 18143888220177) (lf 819750793317302306) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187765) (lf 7449927751) (lf 3506485)) (node (node (lf 1400875) (lf 1144027563506122786) (lf 1400875) (lf 1400875)) (lf 96718788228421268019740704) (lf 9445818464107210014896) (lf 3490145))) (node (node (node (lf 113810124972175) (lf 105557411512324) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827497320592) (lf 132505178595529) (lf 70927023841393)) (node (node (lf 12483526811) (lf 1116978477548191772) (lf 12483526811) (lf 12483526811)) (lf 136901614297241) (lf 1826911) (lf 3490065)) (node (node (lf 123705863954585) (lf 98961684070434) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971869) (lf 68727060930637) (lf 3440961)) (node (node (lf 130304812916909) (lf 1135039055815114786) (lf 130304812916909) (lf 130304812916909)) (lf 7121298999747529801888) (lf 2023543) (lf 3457393)))) (node (node (node (node (lf 2751602693) (lf 3383707) (lf 2751602693) (lf 2751602693)) (lf 8781505959783715651726) (lf 1695943) (lf 141303956283577)) (node (node (lf 936845490254913678) (lf 864770297587580944) (lf 936845490254913678) (lf 936845490254913678)) (lf 9002857884217955877012) (lf 7852499029) (lf 141304359002353)) (node (node (lf 8117288054694580748428) (lf 819747494782369826) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105016045559963) (lf 1585320401457348640) (lf 3473695)) (node (node (lf 1351717) (lf 105558753935394) (lf 1351717) (lf 1351717)) (lf 69823216607263) (lf 62129856897071) (lf 3391821))) (node (node (node (lf 24740152582149) (lf 98962892029956) (lf 24740152582149) (lf 24740152582149)) (lf 62125695672361) (lf 6241755149) (lf 2072701)) (node (node (lf 30238650343447) (lf 810731499300339736) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 1108007568620961942) (lf 141303956250817)) (node (node (lf 8191210140077751713934) (lf 864785690750451746) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 33539064438813) (lf 1941737) (lf 3522861)) (node (node (lf 12282355879) (lf 112155823800354) (lf 12282355879) (lf 12282355879)) (lf 140200551833759) (lf 1974385) (lf 3424597))) (node (node (node (lf 112160656195725) (lf 927827290783072284) (lf 112160656195725) (lf 112160656195725)) (lf 132503030849681) (lf 6375989263) (lf 115457138711704186634747966)) (node (node (lf 119309428007063) (lf 774704900767760412) (lf 119309428007063) (lf 119309428007063)) (lf 35737953443865) (lf 68725718556749) (lf 3178761)) (node (node (lf 53328528777233) (lf 927837185984806946) (lf 53328528777233) (lf 53328528777233)) (lf 103916399665325) (lf 13208400242012120989734) (lf 3424567)) (node (node (lf 12483657899) (lf 136347495596066) (lf 12483657899) (lf 12483657899)) (lf 106115691389089) (lf 9445818463007429755056) (lf 3260771))) (node (node (node (lf 13892968591) (lf 5637423108) (lf 13892968591) (lf 13892968591)) (lf 32439284441139) (lf 132505178595473) (lf 70927023808609)) (node (node (lf 51129237069837) (lf 783713199668346910) (lf 51129237069837) (lf 51129237069837)) (lf 101716973658265) (lf 69825364353055) (lf 3227927)) (node (node (lf 88521223381137) (lf 1116991671687872546) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244527) (lf 1639378441600868428) (lf 3547567)) (node (node (lf 8707709974640019669132) (lf 1144052852273938466) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9445602263833815416992) (lf 69826975162423) (lf 3178869))))) (node (node (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (lf 91277957943850287122169894) (lf 46734412128261) (lf 139654621749430)) (node (node (lf 10035244966473436872716) (lf 138546786877444) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 12483739827) (lf 123709085556881) (lf 70926889590897)) (node (node (lf 85837127663781805736230924) (lf 918821190502727710) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136902151184537) (lf 140202833862863) (lf 3424537)) (node (node (lf 123708011454621) (lf 927841584031383586) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 16175177901) (lf 3260743))) (node (node (node (lf 2751668241) (lf 83569729011716) (lf 2751668241) (lf 2751668241)) (lf 35737416622125) (lf 1044949476249747652) (lf 9445854497302812229816)) (node (node (lf 46731190542357) (lf 1008885487810920464) (lf 46731190542357) (lf 46731190542357)) (lf 93696104703966975552176150) (lf 12544308438262509764628) (lf 141304358969537)) (node (node (lf 1302559) (lf 927833887449874466) (lf 1302559) (lf 1302559)) (lf 138001260109995) (lf 123710025179345) (lf 3457321)) (node (node (lf 99517413531813) (lf 1135012667535654946) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 69826438291503) (lf 3359055))) (node (node (node (lf 24740957888517) (lf 112157031759876) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446953) (lf 15906513101) (lf 114852675792886373586534460)) (node (node (lf 10671562903) (lf 918817891967844376) (lf 10671562903) (lf 10671562903)) (lf 35737953558553) (lf 14564270233) (lf 9482770506746634698944)) (node (node (lf 53328528793629) (lf 1008900880973791266) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311925) (lf 1941701) (lf 3506479)) (node (node (lf 101716705222821) (lf 1135019264605519906) (lf 101716705222821) (lf 101716705222821)) (lf 35738356228129) (lf 1657395039200722992) (lf 3244383))) (node (node (node (lf 43432789811215) (lf 85764188897284) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607917) (lf 16040730831) (lf 141304358953199)) (node (node (lf 972878684850667668) (lf 900805692213182492) (lf 972878684850667668) (lf 972878684850667668)) (lf 101717107974313) (lf 139103322218701) (lf 3244303)) (node (node (lf 53330676293649) (lf 1116988373152940066) (lf 53330676293649) (lf 53330676293649)) (lf 106115557138589) (lf 16712016041) (lf 3391803)) (node (node (lf 59927477723149) (lf 1135030259721961506) (lf 59927477723149) (lf 59927477723149)) (lf 141300197728441) (lf 68727329169461) (lf 3178861)))) (node (node (node (node (lf 1237135) (lf 3187075) (lf 1237135) (lf 1237135)) (lf 97318524510375) (lf 1630279) (lf 13872528070710259515448)) (node (node (lf 114910844559503) (lf 711647908243685392) (lf 114910844559503) (lf 114910844559503)) (lf 93091568007182266614972436) (lf 132505178546321) (lf 70926889525313)) (node (node (lf 88521223348365) (lf 86868263976990) (lf 88521223348365) (lf 88521223348365)) (lf 67624059232307) (lf 14966972575) (lf 3162395)) (node (node (lf 123708011454609) (lf 1080963973643681826) (lf 123708011454609) (lf 123708011454609)) (lf 34638576148527) (lf 16980484269) (lf 3408201))) (node (node (node (lf 1188972293469110276) (lf 86868263944196) (lf 1188972293469110276) (lf 1188972293469110276)) (lf 26941189333009) (lf 647245) (lf 2056315)) (node (node (lf 46732801187861) (lf 1134986279256342544) (lf 46732801187861) (lf 46732801187861)) (lf 135802102669479) (lf 1777815) (lf 141304224751857)) (node (node (lf 86441664369572614550798358) (lf 1080956277062172706) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026805) (lf 8302034753247350751392) (lf 3195179)) (node (node (lf 98967590600869) (lf 109956800512034) (lf 98967590600869) (lf 98967590600869)) (lf 140200686117039) (lf 140203907735727) (lf 3539279))) (node (node (node (lf 9887797112474236461060) (lf 6845792260) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783085) (lf 14832738445) (lf 9445872513899808129212)) (node (node (lf 12282224791) (lf 83569729093656) (lf 12282224791) (lf 12282224791)) (lf 66524279136281) (lf 1810525) (lf 3326211)) (node (node (lf 35736342749201) (lf 1135001672419213346) (lf 35736342749201) (lf 35736342749201)) (lf 33538661785629) (lf 1613989) (lf 3391797)) (node (node (lf 1044936279962468516) (lf 1080977167783411746) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 96718788228421268288241712) (lf 141303419347121) (lf 3408225))) (node (node (node (lf 10671497359) (lf 95660598902788) (lf 10671497359) (lf 10671497359)) (lf 132503030800529) (lf 16040714383) (lf 9445881521099197104318)) (node (node (lf 32437673631771) (lf 1008892084880687132) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 138553499295948) (lf 3408145)) (node (node (lf 123705863954589) (lf 900818886352863266) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 136904835670185) (lf 3350935)) (node (node (lf 90673421238057828838834188) (lf 138546787434530) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 141300197695665) (lf 16712114357) (lf 3375473)))) (node (node (node (node (lf 1630375) (lf 3441021) (lf 1630375) (lf 1630375)) (lf 131403384971431) (lf 13893181639) (lf 136905775554745)) (node (node (lf 936836693155233932) (lf 810727101253828624) (lf 936836693155233932) (lf 936836693155233932)) (lf 9002857885867424759972) (lf 8855446076609772716176) (lf 70926620958785)) (node (node (lf 121506840682637) (lf 774711497837576226) (lf 121506840682637) (lf 121506840682637)) (lf 94905178124558541550665770) (lf 53332690051105) (lf 3490077)) (node (node (lf 319523) (lf 900825483422728226) (lf 319523) (lf 319523)) (lf 34638307647519) (lf 1957999) (lf 3162443))) (node (node (node (lf 1188989886728962064) (lf 927836086473162756) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 62125695688721) (lf 1679437) (lf 17047716091)) (node (node (lf 12080840853) (lf 756688302966587416) (lf 12080840853) (lf 12080840853)) (lf 9076653869361651826838) (lf 2023623) (lf 141304224686273)) (node (node (lf 8191075032088930599054) (lf 783720896249823266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 33539064504365) (lf 9445746396616225063072) (lf 3440941)) (node (node (lf 56628540203047) (lf 1117002666804314146) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 139654084812974) (lf 3277139))) (node (node (node (lf 112711552868493) (lf 138546787434500) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 7449731143) (lf 69827243663455)) (node (node (lf 1253401) (lf 1143997876691812376) (lf 1253401) (lf 1253401)) (lf 31339638497305) (lf 68725987057741) (lf 3514795)) (node (node (lf 35736342732825) (lf 864786790262095906) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 7986798663) (lf 3522869)) (node (node (lf 32438747504683) (lf 123151745450018) (lf 32438747504683) (lf 32438747504683)) (lf 96718788228420168508112928) (lf 8892402629997261095088) (lf 3514795))) (node (node (node (lf 113811198713999) (lf 109955994894340) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827497287824) (lf 114912858284177) (lf 70927023841377)) (node (node (lf 12483543195) (lf 1134992876326109212) (lf 12483543195) (lf 12483543195)) (lf 106115288703145) (lf 69825498701903) (lf 3522833)) (node (node (lf 106113677910161) (lf 1008905279020367906) (lf 106113677910161) (lf 106113677910161)) (lf 139100905906333) (lf 68727060930605) (lf 3473729)) (node (node (lf 8707709976289488486564) (lf 1144046255204073506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595545776) (lf 69827109511271) (lf 3482023)))) (node (node (node (node (lf 4899086341) (lf 3441023) (lf 4899086341) (lf 4899086341)) (lf 8781505959783715618958) (lf 1646665) (lf 136905641107641)) (node (node (lf 936845490254913676) (lf 900799095143415824) (lf 936845490254913676) (lf 936845490254913676)) (lf 9002857885867424645268) (lf 6241820693) (lf 141304359002337)) (node (node (lf 8117414157133615939732) (lf 837761893560287266) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 12987084341976450695200) (lf 3490079)) (node (node (lf 29140078370853) (lf 1008911876090232866) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 69826572574799) (lf 3440973))) (node (node (node (lf 42332338626565) (lf 100062403674116) (lf 42332338626565) (lf 42332338626565)) (lf 35737416605713) (lf 7315496973) (lf 68727731888189)) (node (node (lf 152834129723415) (lf 819738698689298456) (lf 152834129723415) (lf 152834129723415)) (lf 31339772813353) (lf 15101272265) (lf 141303956119745)) (node (node (lf 1318945) (lf 900814488306286626) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 2007273) (lf 3359023)) (node (node (lf 100067236446375) (lf 1008918473160097826) (lf 100067236446375) (lf 100067236446375)) (lf 140200551768223) (lf 62129856946225) (lf 3473749))) (node (node (node (lf 112161729937549) (lf 927843783457488954) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766697) (lf 7449731087) (lf 115457138711704186634616894)) (node (node (lf 119309428072601) (lf 783712100156719132) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023593) (lf 51132995575837) (lf 3227913)) (node (node (lf 53330676293661) (lf 95663149137954) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 16712081641) (lf 3473719)) (node (node (lf 12483674283) (lf 139646433132578) (lf 12483674283) (lf 12483674283)) (lf 141300197744825) (lf 2007157) (lf 3309923))) (node (node (node (lf 113811198828687) (lf 123151745040388) (lf 113811198828687) (lf 113811198828687)) (lf 1378133375302656034) (lf 123709085556937) (lf 70927023808577)) (node (node (lf 51131384602653) (lf 810734797835223070) (lf 51131384602653) (lf 51131384602653)) (lf 136901614280873) (lf 1576329145188204574) (lf 3277079)) (node (node (lf 106113677893785) (lf 1135006070465789986) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 1639371844329504812) (lf 3227973)) (node (lf 8707709976289488437388) (lf 1613893) (lf 17114800375) (lf 3252619))))) (node (node (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (lf 91277957880799342247591950) (lf 1459212463857246212) (lf 2039929)) (node (node (lf 97316511015053) (lf 139646432722948) (lf 97316511015053) (lf 97316511015053)) (lf 1482805) (lf 132505178579089) (lf 70926889590881)) (node (node (lf 88521223397525) (lf 927828389891686430) (lf 88521223397525) (lf 88521223397525)) (lf 136901614182553) (lf 123710025097375) (lf 3473689)) (node (node (lf 106113677861009) (lf 100061195714594) (lf 106113677861009) (lf 106113677861009)) (lf 35738356146207) (lf 139104396091597) (lf 3293511))) (node (node (node (lf 4899151889) (lf 85768752300036) (lf 4899151889) (lf 4899151889)) (lf 26941189365777) (lf 1044953874296258756) (lf 9187586568371679461560)) (node (node (lf 46730922074117) (lf 79171682582544) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730989123407757334) (lf 1827033) (lf 141304358904033)) (node (node (lf 18144022421519) (lf 92364614205474) (lf 18144022421519) (lf 18144022421519)) (lf 138001260109979) (lf 141302345490593) (lf 3506473)) (node (node (lf 11611218085) (lf 1144019866924613666) (lf 11611218085) (lf 11611218085)) (lf 106115691372703) (lf 61029808201775) (lf 3440975))) (node (node (node (lf 42333143932933) (lf 1008919572671741956) (lf 42333143932933) (lf 42333143932933)) (lf 62125695639569) (lf 14027432077) (lf 141304224768221)) (node (node (lf 12282175639) (lf 927825091356803096) (lf 12282175639) (lf 12282175639)) (lf 66524816023607) (lf 16711884953) (lf 3162371)) (node (node (lf 18144022437905) (lf 94564845453346) (lf 18144022437905) (lf 18144022437905)) (lf 35738221912093) (lf 1941669) (lf 3522863)) (node (node (lf 828759099802173604) (lf 1144026463994478626) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738222010401) (lf 1657395039200706608) (lf 3318163))) (node (node (node (lf 43433863553039) (lf 86863700541444) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 14027448463) (lf 141304358887647)) (node (node (lf 972878685320454294) (lf 918820090991099932) (lf 972878685320454294) (lf 972878685320454294)) (lf 101717107974297) (lf 123709890863261) (lf 3260687)) (node (node (lf 88521357631641) (lf 1144009971319816226) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472885) (lf 15638012073) (lf 3440955)) (node (node (lf 90671650296583557193433100) (lf 1144037459110920226) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 106115557105825) (lf 1675407239156768820) (lf 3244397)))) (node (node (node (node (lf 1368207) (lf 3219847) (lf 1368207) (lf 1368207)) (lf 105015240155303) (lf 56630151028807) (lf 1693419988264583224)) (node (node (lf 114909770817677) (lf 756683904920076304) (lf 114909770817677) (lf 114909770817677)) (lf 93091568025196665124454420) (lf 132506252353681) (lf 70926889394241)) (node (node (lf 103914654638229) (lf 1080950779503984670) (lf 103914654638229) (lf 103914654638229)) (lf 67624059232299) (lf 17114587295) (lf 3391773)) (node (node (lf 8265006124671624773784) (lf 1116992771199516706) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 34638576148511) (lf 15906480301) (lf 3424585))) (node (node (node (lf 1188989885655154692) (lf 1134993975837704196) (lf 1188989885655154692) (lf 1188989885655154692)) (lf 62125695688745) (lf 22146564172) (lf 69827377979451)) (node (node (lf 46732801122309) (lf 1143993478645301264) (lf 46732801122309) (lf 46732801122309)) (lf 7010591510958326464662) (lf 1827015) (lf 141304224751841)) (node (node (lf 86441664369572614550798350) (lf 1116985074618007586) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738222026797) (lf 9445746397716005191840) (lf 3244331)) (node (node (lf 1368103) (lf 1008916274136809506) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 132507191861423) (lf 3162451))) (node (node (node (lf 9887797121270329483268) (lf 123152148201476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524526737) (lf 8707854109071898083468) (lf 9335178535360133824700)) (node (node (lf 1302679) (lf 1080947480969101336) (lf 1302679) (lf 1302679)) (lf 35737953542185) (lf 53332555767885) (lf 3416479)) (node (node (lf 53328528793617) (lf 1144008871808172066) (lf 53328528793617) (lf 53328528793617)) (lf 68723570810925) (lf 1099008067021340836) (lf 3424565)) (node (node (lf 1044936280432255142) (lf 1117005965339246626) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 96718788228421268288241696) (lf 141303419117745) (lf 3440993))) (node (node (node (lf 11745239183) (lf 98959536439300) (lf 11745239183) (lf 11745239183)) (lf 132504104607889) (lf 8781650092566125265038) (lf 9445881518900173848766)) (node (node (lf 155035032076315) (lf 85768752349212) (lf 155035032076315) (lf 155035032076315)) (lf 101717107875993) (lf 123160135041180) (lf 3440913)) (node (node (lf 88521357598865) (lf 918833285130780706) (lf 88521357598865) (lf 88521357598865)) (lf 103915996946589) (lf 1117024664621220008) (lf 3375425)) (node (node (lf 103915460059277) (lf 139646433280034) (lf 103915460059277) (lf 103915460059277)) (lf 141300197695649) (lf 16980549813) (lf 3408241)))) (node (node (node (node (lf 108862792450190) (lf 3539325) (lf 108862792450190) (lf 108862792450190)) (lf 7010555477762724118670) (lf 13893181639) (lf 141303956299961)) (node (node (lf 936845489248256140) (lf 819734300642787344) (lf 936845489248256140) (lf 936845489248256140)) (lf 9002857885867424759956) (lf 2768980) (lf 70926084087873)) (node (node (lf 103914386137229) (lf 783718697226534946) (lf 103914386137229) (lf 103914386137229)) (lf 94905178115550791936065562) (lf 70925010329633) (lf 3522845)) (node (node (lf 352291) (lf 918839882200645666) (lf 352291) (lf 352291)) (lf 69823216672815) (lf 69826572574823) (lf 3244363))) (node (node (node (lf 1155085) (lf 94564845453316) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 7315497029) (lf 16913490106)) (node (node (lf 12080873621) (lf 774702701744504856) (lf 12080873621) (lf 12080873621)) (lf 9076653868811560468630) (lf 1630359) (lf 141304224555201)) (node (node (lf 8191210140627843104918) (lf 810742494416699426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 843811) (lf 3457325)) (node (node (lf 11745435815) (lf 1135017065582231586) (lf 11745435815) (lf 11745435815)) (lf 105015642808479) (lf 131957436039342) (lf 3342675))) (node (node (node (lf 112711552966797) (lf 139646433280004) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 5302181903) (lf 69826975227999)) (node (node (lf 10330428900450345598996) (lf 711654505313452060) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279119913) (lf 53332555702301) (lf 3547567)) (node (node (lf 53328528777241) (lf 900815587817930786) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 7986798631) (lf 3359031)) (node (node (lf 1342104577746755618) (lf 6845792290) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 106115691421873) (lf 9445818464107209818288) (lf 3539297))) (node (node (node (lf 11745353871) (lf 112155286585348) (lf 11745353871) (lf 11745353871)) (lf 8855301943827363070096) (lf 132506252353743) (lf 70927023841345)) (node (node (lf 1286173) (lf 756691601501470750) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 53332689936415) (lf 3162391)) (node (node (lf 123705863954577) (lf 98962892029986) (lf 123705863954577) (lf 123705863954577)) (lf 1564735) (lf 62129722466349) (lf 3506497)) (node (node (lf 8707655931444491223180) (lf 1135043453861691426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9445602264933595545760) (lf 69827109511223) (lf 3506545)))) (node (node (node (node (lf 2751668229) (lf 3506559) (lf 2751668229) (lf 2751668229)) (lf 8781505959233624260750) (lf 180324806475844) (lf 141303956054201)) (node (node (lf 1220629) (lf 918813493921333264) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 7852433477) (lf 141304359002305)) (node (node (lf 8117414157133615939724) (lf 864783491727163426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 138001528610995) (lf 12987084341976450695200) (lf 3375401)) (node (node (lf 24741763391493) (lf 105559961894946) (lf 24741763391493) (lf 24741763391493)) (lf 106115691405487) (lf 69826572574767) (lf 3457357))) (node (node (node (lf 24740957921293) (lf 102261426962436) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 12249124504285601103884) (lf 68727329366109)) (node (node (lf 152835740385303) (lf 837753097467215896) (lf 152835740385303) (lf 152835740385303)) (lf 31339772813337) (lf 16711950553) (lf 141303419248833)) (node (node (lf 18144022470681) (lf 918828887084204066) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860061) (lf 1908933) (lf 3408175)) (node (node (lf 1384489) (lf 112157031759906) (lf 1384489) (lf 1384489)) (lf 9371810785588751548590) (lf 1657395039200723052) (lf 3490133))) (node (node (node (lf 112161730035853) (lf 1008919572671791182) (lf 112161730035853) (lf 112161730035853)) (lf 97318390276241) (lf 12322920488879339913230) (lf 115457138711704186097745982)) (node (node (lf 828750302635278484) (lf 810733698323595292) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524816023577) (lf 68725718556701) (lf 3178765)) (node (node (lf 35736342700049) (lf 1008901980485435426) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021037) (lf 16175145161) (lf 3506487)) (node (node (lf 1417261) (lf 123152148201506) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 68727597867093) (lf 3359079))) (node (node (node (lf 927837191354318991) (lf 6845382660) (lf 927837191354318991) (lf 927837191354318991)) (lf 102816619602099) (lf 132505178579145) (lf 70927023743073)) (node (node (lf 85835946946058649289785356) (lf 819741997224181790) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136901614280857) (lf 15101321423) (lf 3326231)) (node (node (lf 123705863938201) (lf 864791188308672546) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 1639378441399271468) (lf 3162439)) (node (lf 1433647) (lf 46734412161093) (lf 140204444672183) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p35716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa60368b468187030c06f4be786ee0f4a5f2c5b90ba92f8e11b834907a92f86007809697bf02c406f4ad78b8e2b5c1e64a9d88fe11cc21947d782ba0d0c3eb852095131f4c1188a888faf2a743eb4bdd95a2170a5edc4d70a452f6623d848708652f5e57085be97ab00fc0f34bd385161d343064bd182ae136428e4bcf8f4a206c3c54bcd86d607f25e5c05117391e7e3e886d3887e1b4c3cf4bc9835e005a5e3c7570e012f162918a29945204125e1c7cd0a452f061c083ca977f11dc2418432977b0d9c1fd4bbb8e9a0a425dcc05101392ede134809a976b003404d481981e604d23c8c7f50f211b6636c88189767033452e4bb182e604e25d7c385054d1c263ea8708975b14d4231852e97571a045d4c59d0b892e9e51c8790974b01545ce432983b20ca2585cb0b04112e8e0db8218954711742e2474d95461d325d0c0b9054d2e7e21f86ed10261e6a5cec06f049e025a533c19d06820a42391ca670e452e6e02880928e1f041438783ce8e4b1fd439246d18ee61b443918b99801207025cbc2f3172b031c0734b9389f2147c5c8cad10b892e3e36c87df0ab52de62ad8b790b7d2e362cc8b7a9717165c2e24b8989ca14d25c3c00501092e161c182c707a52e0e35784e90a692e06275864e94d329a43d24b7f949a0f3a539ca73054d2df623e847108652dee2ad85c516f329a43ef4b7788fa139c29a4b758cc22dce507876e96e311d4240843296df11e4242843296db0eac10e4b6b8b0a17525b4c17516612d9e0bb809a96cb201c56785c496c70e741414b6180a602725afc5d50bb61aa42dc4b5d80aa2d6e137848701392d5e02a8b5696b3120404e809b089600442124b5784c602725aac06f04ae2a0c223809a96a709445a8c1b7039d2d3e36b861294df0c1c5374b4d8882109a5a5c5fd09752d262f6862a968f014c04a4b45944207025a1c4e7089d2d0602a825f012d2cfe1a081e6967b16ac2374b3b84da073a382c6d10e092ce623a8428966f1ad42ed4b35872a080a599ca2f0a412cc6137847b01350c760fa831d05092cbe0db81c6965b034c5634b2b8a9a109240cc8190cc116262c4844e96530c1c0724b278bfa18a250fca1f0c252c961d282b496471ccc0f54b218d622c7e2f4862a963b0d045884b1b8ce2176238cc71910361f2a58cc1eb162f171c399c733162b204c3f74b13868e2c461ea8b0f944a079a586c7ff0eaf206c3ab42b1873a09fc1584b0b958a1c7a39ec73d10361cc2580c4990a4528d651a80848e3b095458046d58daa1c72584c6a70b711ee60ec81f48d9f1b3c3dc84a4960f026c2238092960b06e40e64b0384a62c060db81ca9017166c2e246d78dae202a57fc4c101cd2bf6274865095f701c41348af9831a11e404d4af7860e039a57ac38704052bce280852a8c170f4c50f860a8e2b1b5438a4af184da176a577c613154a148a576c0bb0bf2035c30887090faa2022575c18d15d309a404e46f38de61f543fb4a9d953a0f3a03ac479031201d23adc8050eb52b9e23c818d00eb01d404d4ae5810a2b8e36a86f28eff20343bf4ae194ee1fc256fcac50dd5200e213846108551bc637786f10da21b4c40187d115992b7634a861295b715940e84ad98b8a2b5e567877495ab159c2124ad38a46171c568c7d1159f1fd43f94acd8d22148c565c49b0c252b261b481fc958f01bc0dd80168e871b4c3a14ac590361cf2561c18705da037a410c6d710412a2654483d29583061c52a4abf8d2a0e1c1e94abd8d0a177c3094abb830e037a55cc691156f2a9c2904ab58d221e3e55a86110aa215542e2878f083d2ad640188070da21b4c3f8879115671714558c553083d2abe30984a5155b200440987b8955713e42904aa98a462a9e3088aa594ee1f3a551c81310012a861aa81dc953f076410d4a9d8dae1de254dc6910b8d2a662e38a978dae1fe254ac81b0ffd2a46548842295270d8c14e4a918a7e10a2547c691151b178c3094a8b87061a5c1e94a898daa1dda543ca150e052a1627585ea943b106450e4a8380de095c0494a818bf2184253fc52314fb1ddc53dc7d50fa529e61e98a1f0c2129de402880294a31d0c52883d294eb024c233809c94e70f4c526ca4d0ead29c617b8a2381d212b406f470f94461c3a537c18901cd29b62e28a6b8e7a29a640d87ec8f1f1e3c533c8050fe117ae1b985eb0ca129960c184850a69298e0b685090a5d298623f84090849297e13581ce94bb0e9c15a4a5b8602039a52cc6ab0a0214ba52bc1a90539046e091811b06c203d252ac4c7060a039a529c3cb0de229463fa8774949f130c2104a4d90361dba525c11b02460d5c07a4a4990261d32523c565148b17b43134a438c4e152c0e64a4183720ad251fc45f0dd6206c3d24a3d8c2228ee3928a398fea201a51bc44d0c9d28d63768a3390261cca50fca1f10051e4e3ea8792946328443304a2f8dae1f5a516c69b0ba128ae3fa86f094531c3c40987cc944f09542ea4a258e66288e409877094431c8c50fc8050ee52876262842294371b543e985229433057416e83d4942f20143914a1590261c3a509c3250c711d8e40d876294231f2c507c81b10311cde3698736941b1c1440287ce941720143c74a0986e207f22c8c59103f9281e10c821d073e076a502c4510865280e11f85c694030cbc0ea81e893ff08cc4fec5a10b89) (ReplayFast.packedGroup 6 0x1ec23d0c77b0f411e5e3bd8796894b1f54252445f8faa117a21fc7d5087d156e3fa855a8f4b1fd43d247ad900a1eb23cec81b0f39156e3f0855a8f771f8c2ad45398fba14e23dbc7db0a711ed63ec8538894b1efc25247b18f8212923d7c7bd09491eb63dd84a4892f1edc24b47ab8f6a125a3d4c7b1092d1e9e3d7849688bf1eac22f47a58f52117a3d1c7a708bd1e863d6845e8f3b1e9422f443f8f4210fa3ccc79d087d1e5e3d1843e885f1e6421747958f2e10ba366c795085d000e36680028d971b2c00146c98d92000a363c6c7000531061258c409937062c64d4a958bf22a525a8c24b16a131462fe8c50957f054455f4a8b82a22a2a50cc695143129960c18a6494cf0b3c5334a01844a2802648c25d194d31660c68c909873032461c4bf985ee31625f9c26317e52da60b88bf895cf01cc5b44a6184ae2b9a171c55f14c10ac617182b0948f0bf45234aad8bc60b646598aad0c2532e60648cb0996f0eac0994cb1898a039a4c2c567195a102420c8425084e12042628985118d228665688a094d729ac10244b7895a12dc2134caf894a10fc65887ba892310cc2488941195a32bc46385830ac209ac65b8af1130932de354898517cb160c2438b5517c932be1358301135632ac6574cb580c62b7a657ccad195e21e665688789967178c05484a4892312442194aed84ba27360d381d08923212c4e68cad118e12444c24a4b995a273a4d5c1c70a82073a4c2ccad10f200644504491928212444234941995a26aa248c269160e32b44e6806d118e124415c82eb05ea0c0c05a894100a6292c2218ae8928325040108848928332b44e78691195a21e44c28c23120e0284576449184d22c1c4a0849095db055c5764b15859a2bb23cdc43f0b8e2c543cd4cb1900a1e7252ec1b918da297403f49cd939a32b443c89ab195f00744504cad800214dc42449c985822ad2423c84700022722654c369194b015c0fe49cd860232a4248484b8866212c00089cc892309a40e78cab09223292655c00f160d32a6219830104d22c1c4a0c00f0a82071a41ac83500022502653c1a506c607f25b1cb63056532961348bb7001e073a651c2c1150132866398432993f031c5634c9d86ee19c41fc4c9b890a130407380e105ee02dc0298a6507da027264cc3ed07b219ba64bc063010931ce2628c72992b1afc40f4c938ae6171a648c6bf091e14c2645c011001e322a506ca0d01ad1fe625e87f8988b17d46224c8f819e2fda646c3030aca2d42645cb2b039532260378c8784be2e6a1d9c3b304e1321601b80849907158c2134c818872041263fc4850a0601b4296844d012905b6281816c98fb158463dc1a70e3931e613f829a98ef014c06480e101ce0bec05b4b818c662e02065c0cb05de039a639c55f18e531d60d480b698e711fc6344c6f8372034c1788c6f039e31c6254808918d931be3008a4385e2290a608c2f1182131b60dc801698d7158412a871d0a8e176a579c4e515e531a620c842898cf0db4632c4eb024502662478098902717a42a7476590261d92532c4e714ca318e253853098c31dd41e54c5f818a05c462b44c9899214aa550c1f7154207f240fc5610bb5205e3bd881682db139c0b6852c8fa714cc615852e8cb31f4c40f865898bb1aec2ed4c5b8bfa310e2f48620903304e41d08818903f1f5440f4a598982062c35585011886296262cc17d0162038a62bc50f18a52dde0c28b7698ab143c0ba8c53875e04e2628c501097e12ea627c3850cfa17dc32ec3d316e61972626c3a70271312e0d581fc9893140c09c4c478bda153a622c5970cf21fce3f985c49887110c2994c41856a085c15b82e503b20a0a61fc4bf0c5130f6319864a9877157c2ed474f900a1d3a61cc4c5083212ea42ec1a710b930de1d583f2986b08d42cf85c498670e1415d83ce98631ae4617c55d0bb52f362c68bcc985b0bf40e84c2b888610ca614c433086a10bc3cb87b38ffa1ecc24b4c138a1e0ef409c4adf970e2b7c1044b2f84962cba42fc38107a521762b0826103a11fe623e8419152104c621882b9058e0b4c16e892512e226144e68431139606e434980c9078210c40d4885d039a071c07280e70ace14f411080b110f226ac00e88a102de062412989070262256c42d827f070e1fe242ec1b90352071c11080c7095612a42608a410566005c1bb8211182609fc06f80b10ff2216e218880b12b51fe621887f70ff21f543bd87d30ef2309c42f885d10b6057419883d0984f10c461189c9184b134c0ae8522939b10c44e64c23886223a2609c211086202246094985886226124b8c43112e104c6063829905660abc05884ab096a039c00b813101120642610c7ed0f161ffc2e285530aa2307e20f849f0c113076197831295e3121c5784c1b82ca021260cca7d07a1305e0ee81fa982b204c3cd843e982704c403f4c118c0218a2607c4c70c513036136809a9817059c5ef4c09836e01dc10e4c0788721462602c7d50fa61482601c00b083d3006051810497ff08cc1e94bfd836e01ec10e4bfb859a1842534c067046a117c53485c497f303045fbc3ab00ee04e254ac1b5059a1f7e2ad8611152a1f7a586cb0d0c212fd658682a297e706045dc4bf18d2a18425f7c5a50cc128e634885c48fe71fcc51c861097db15cc26a8ad295a32b442914bcf979e117a5f5c34907a1)) (q (ReplayFast.packedGroup 6 0x171204cc26f013120d64508879026232b46148433091612144a08d3b1096002400380210046231c49284c10192326c3ed8c770fc6039c4cc89cf013a25c415c869304be178c41a861306822eea69ecac506921dbc1e84d3b886604c4450848b128221e465680210046231c49284c118ee2e52618c4bf0d7215746188d350ba2096c2dc4d358a021a9c299460b8bea0e2c3054d0f8ae61a143cd4d078d7a34d429948a19a0e343c4504d278696349a5e1c0b1178534e633c87f10b8934de3e98d35896234aa699c48309ca1acc3e3471789be1c5a687c8791a1e10ca698cba70c25341e68388789a5f13943284d2589063492210c419097a10242104d2d8c0212ea695c6291a5314f43124d2584d63492693c4df020934962c18c949a4717142a886109a43160c130881e944328841e64b6183062d8268fc26b103d347617c8b489937032464d4d1b881211f450e4d19890a06345ab448b8812122a68bc6bf090606343e3844d16b53456024823f0aee1e6a689c3010ace2bb25a2c2dd03622d1455f4d118f2e1cea5dcc17b1771320e2f7864e985b06a46164131826210ca613c5770da5272e261856305f22c824adc30710b91e7e29185790f3d23a6073885b81ca05f405b4847860209ac0e8449186e207ea098c879195a30a442388e91096272c24889990d2e320c463800b1a1e228467389410046249442d89cf02622ad46678233047e309c4ad8835191305ec644485b8192131c4c283070aca05ec0728c27016e1f440d48c2d159e2c0c110885a9a1f32b400e801b12822494686c4191a1710242628af78ace109a4c2c4c715ed124643c8cad1906231c4c288a119ce25040118491124926166568879003a006c4a08985124933ee11785c495332a643944c8390f232b40108019003e250445089d11249308e26384190812320a5f4c32503b9274620c840909022b52483c54103f923a64238879195a274409e8cfb118e335c4a0801d1142121c611899902ba05444748be9120d308e2438ca704de274c611806d028a241a67ec4d10bbe1b3a67dccad02c2058c0ab88a11332329c47447178bbe0d2c38b4bbd830e0bdc35a8bbc99f3155430446438692190a66dc16f00da04e2631c5db0baa1a6c2dc4bc582f62d82525c17b18c527464238879195a292c00882e3128233e467e89990042231c4e88cad0042231c2c18bc519b62e5467d4cdb890e336c67d4cff8e861f4267ec487195a2f9467d4cf990f2292c00882e319f9292e4238879195a33fc5258cf9118e266468589d18ce22742685ca4b195a266466b8941090e2f1404b826d19f52f166568c2900a62f140558c22978b30a4656803700a60154611883509a60d1c5e24c5b881a104c00b8789035e1ba41038205070e01aa525c487195a09bc5f2892513a6007c46349d3830e026a4e8c6950d1e1a0c52589d113a6131c2ae8c5a9a1317bc52b4d01898e15746804d07995a231c00c88a09a0b2bbc681c4d10bbe29c267fccff10f134062f486ad0c92194431083610bfa18e24e5ccad139533fe66b8cfd928200744504cfb8046249267cc02119f131762ae8c5c99f3335c4a04cf7818a315a677c563097233bc25b4cf18ace131467881d099bb09b4263830719ba074425c854b19e533d60d485ef0b02153a679c3070c4d1f062f487c099e315340d480b7096e0392677c5490c4d33b621e85c699d718045234ce9834e2f32673c40909022872672c18716a9338e2b28ce183522c1266fc1a7160533461b68cd099b709b42b080c919b6025c06e800f167533762ae826d060e074463a80e499b715841368af10baa025c008806f0b72199c66cc66509752f9613785830ac22bc42ea86a90b722f941f78b5299af10641714aef8932127c5774cd58bfa1882669c26f18b933462758650999f1f443e7879114ee107c2aa8610999b1a5424e84a30a462a9456e4a4f8832102423f8a4e988f06a46234ccb8c4612ac3154cc9894a2024307477b8d0a190238bc77b0e2e0412381c70301ad2f7e0bd8bde998f02cc14e47038d9e1c0a662c4eb0b1105b6260816c9987015404e47f58192062407380c903120bfc3fa4cc1897e31a2653c181194d31fe0bb8c7e997f01b40b48094997b03245604cbb8702080a5b6c07716d932ce05d80d6994f014c5ad4c6986061af4314458980ae1622631c053172929962428a648b0f161c40f466189f219825e1c4c705fe038a5cac48704da02725a6c4d314e31b3c5e1481b85ba2b72407c17d14e120365a68c68900b11242218a1c8ffb1a2430947f5816e03823f5c2ff098e18923f1c0c903120bec07347e18bea18423eec2670bad1f6e0648a6e89130e0465a44218912157c210448b897a122c20c84228fb301441b781fc8fab1a4c309456b8ad610aa3e3cc630a691f0e2af848d084915b6261856d084d1f06356862a8923061c24847bf818a04d23dec4ab096a109a3b6c4c11729000e3b680028dd31db437446e38eda1b8a37fc76d0dfd10be3e3842e8f0f1f1c3c347b78f8e1f0a3dac7eb0f6d1b9e3f586e68f0b1fac3c246cb8ffa1b2a3bec7fd0ef91b763fe86dc8df71ff437d47498ffa1d223c1c7fd0f051ea640787a88d93203c364472d901e1cb23d8c80d0f691e9e40687a68d9b203436646c7901a1b1a386c80d0e191bde40686f68e572034395477b8ef6) (ReplayFast.packedGroup 6 0x35c27b870b96661c2a5cec2210a6e06540cc800103fe08a411788371066069c67489251052214c34384d90a461f3c3ad8aa10a76072c0e881b9057220f405d8395054102260f180010a6e213c01b807100de003c2198839001a02245f28b9d10a208a411788371066069c2c789ab07c607f25cec03703c6000429b884f001a061c412808b00e210cc0088b9c97cb00dc0f180010a6e213c0068181104e061c412808b027a01b44168071195a13dc0378839086600440308aeb10a22e761718be51ae200ac6ae4aeb8a6e00046ab874514f6146c51cc4d31099003629b800100e232b40378839086600340308b5b10a216845ce8d5715d61d1c4128a970a6e000452a8a3910a52e76000853700e210cc5ad885100de20e41108229045e027441b8833088a069c5504aeb8a6e0004036882d029601c4656843316b6214403788390b4213dc0308d570e8a1d043a38a7b142e2a5c575809d088a148428d86710d161a4442a8853109a17a42698cd1104d2bae000853710a206540c9826904c6357441b85c10382216401582e105aa210c42989cb1075078e01b853700022dbc0f18b9d00c201c40378433195a20e46908841031a2bac5ad809d1aba21441108d570e82285c6b0882519c60ae41708d0710a5358664d84329a4314dc000806f10722dbc6908221046608ac11288511066212c41b4d218a6e00045b78d67105a01bc41c838700e210cc4228d610e821d0c50b87751ade027409e818903062094417882719c60f4c6b588330ce220dc69086e310a135be4228747152e1d0450b8537000201bc41c8071195a10cc5b78195032602246bd88511ade09b44298d5d1afb0b740e04d7b8b4235b42e14d73897a10242154d6d8a6e0004349868d10a635b442a4b9d8a6e000401b8b6f1ace20b404b8095044204f40c68189030621044128827105e35cc41b8b9d04be099c41c8d5d10a20e1c37187751aeb1c9467146e38a6e00041e586e307a60cac1a583310686214c338868110aa20fc41d85ed1aea20aa6b9c03716de02540c18827000214dc0c68841012e08840f18d729a9f353c0fb4d79897e2e0a6bbc6b709d214c26bac6330b1a192a6b9c04b1ad6358433b4d718a6e00044214d6f96de10c42c18c309a0f12fc5b78d069adb139429a4d618e6a1cc450b8ac51ac135ae0cb8193068e07a23f4c5950b3e11bc282882a8dc71a4c16f83d28d9b10c433b41e383c610f433b80370afb2dbc29b8001108206345ad8b57106e216435b84e50f8d078e21e8b6f006e020429b800103c6013c36f86e30fd215f42bf86cd048a08cc4198d6510711b3634686cd0cee35a65b78537000220dc6b48747152e2e746b54d698a6e00046b08729152e35a46b5c9ff107135a65b78b9c9aaf065c0ca8d5689670d2c1ea41e3887a19dc01b81e309661c943a18d609acf01b40bb80949acb01bc12980969ac7065c0ca8d5e9ac310c4000887916de14dc0cb8195108a025404b818902ee20bc4188ce31066094c41c8d5f870e01a41014ce3832a064c0e048458a6e065c0ca800100c201bc036883915ea20c233bc53700022112259c77503c6079401b84b316de14dc000867719c60254037806d10620e1c41c4677857219dc671c189105f0ae429b8001104a0b7c16882db058a214c41d883319c620f233bcb6f0cee20ba6aec537000220ca33bcb6f0cee19c41e881490a6e000441284c10192039a33bc53700021f1c27384e51052209c0a183d10cee1a2441585010a6612fc42948278a6e000441348298a6e000442a44b388621dd40f181e516de000425983cd079619c409e87c709ce055426087d30a0614043fa88311056050c33e882889671dd40f181e5096604f41ea867102ee0ddc418838707160e0c1be882b0a0214dc0008857107220fc335866f0b5a18cc42c48578a6e0004301883c8967078c0f280370966357442b882a9abb1a9c34e88598a6e000442a857510a1215e5b7838b105f20c40368094896710c43ba8b6f0f8e139c27284b307aa0ddc5b7882f00da033c624482f8a6e0004417882b0a0214cc25f88530d122152418c537000220b2417c677071620ba415c5370002215a259cb6f0002055426087d30a061404259809501c2039c03780b705ce20ac0a1838707162162415c82b070a20c20aac537000220940aa88268a6b12fc3578534961b06540cc82c71a9617dc5864cbb832e065465d4d5b8e4e1ca453d86d7159935660cb81930aee07aa6abc5a1040d2c661208197032615dc0218b188e9b178c309874d1aab064c0cc80a90519354e40684331aa312ec23184289a9f0d7c0ee4d4d901a10a423a84329a970e142fb82a29a93058406b407d80fa0eac09c4d4780ce06540cb82069a8b1a442914d4386da0dac02f47bb8f261eea6a0c48704de160c62e4d3f890e2f925d9c2eb03722eca69dc47d08552a4e0d58a9296770d3c0f641a585ea069454940d981b2005a37ec56116751b9e37386fc995304342274c7786e61942579c3750ca12b6e1308c7d1a422c242ea49cf8b1e09740d38ca8933306a40e8497183720b940e64941891e1584136853101361a9c007806f039616e42a385d4924b0c0c56d48c789b6343a450c4bf0d7218aa41ac4bf15e504c665688a1026220d40c48433118e122c4a0802110f1212e2b081a7012e003c0e547238e46))) (q (q (ReplayFast.packedGroup 6 0x209a51cc0010a6e078c4278163005620cc01b809313561a5c1bb821d042e16546d0883d06f20e0c41f883103b205a441b88271b1228e42914da1800214dc0158da11065368e6568537000216846cd8381107a368617882e510a6367e41d8d9d8e9a21326cdc197032a357a6ccc537032e065400081b7037220e441e85a10702357e52882048b931a5c21885c881b301340f180010a6e213c02588510112210434b8037140210c40388a750cee025c09e843d0876118429187d1159e03642e34c4b834e2bae18381d081b314dc0008233048a20e441981b701b226aa500c6970a6e00042198cad1402025c0498445027a05ec0b78827105a13dc29087d1145e1d0c3bc8aeb1072301460c8245047e20cc41b81b7034e26ac0fb82b903b20f3c1be883e983314dc00083d507a20ae41bb8383107a327c06381bb096a0ad2602c53700020cac1a38343106e312c41d4aeb832e06541198d5e94031a5c29b8197032a0004030806f00da20e44168233070e080c0a884f7180a1d1236ac1a703f901360f180010a6e213c025808910821b54412804d080e10cc0388a0108362a6629b80010192131c42982dd058e20cc636883c9403078c0008537109e0224420804b10a21b54412804d080e19dc21d843d0572088434b80c901ce04f4569440785720884000853710a21a5c2188cad080e20e4129824f1aba20dc16e82cf0586214c41d883d193e031c0dd8bdf104e05741a3877d02de20b427b884d096a134c15a851f06ee30623bec4a9172d101e2188cad000214dc428869713fe16841108697032e06543fb87ed14f62b146ab820508b6083e1e28520809b14dc00086d5104a08840f1884f0112210402588510d2e00dc0c98aeb027a05740a88827106201b4060809516e235c4026843108c6118433b81350272005c21e80f106ee083c41f8839080e20dc12f8d5d0dc32a646714407865e280451283cc809b078c0008537109e088434b8081086632b421a804d0dc21b743be802d086a000467187270e521e4c53d8a970b8a115422c841f0a3212642034d978ac63532575c0010a6e2bac42484310cee10ec21e822103c6213c04488410096214434b8ad295d714dc00080891082012c4288d9715d620ca6cbc22103c6000429b884f0d2e06540c981c10e521c9454b87750b8e27fc1ea883903ca093c41b46d58442078c0008537109e0224420804b10a21a5c06a8163105e1b54218887915d635746cac19503260704393872914f62a5c29084590b892bae0f180010a6e213c110869704be094c41b88390b423624290845b1aae1d1c3a18a970eea2baa6c4c7d1145e2b3c3bc8aeb8b8607941ea46d5800214dc044884103c6213c0b182210096214434b85c98cee10f421d8ad281f301c423a84171522129c237404b800214dc044884103c6213c01b8bd901f210cc33b80710876025c04a822104ce09b412d813d106e357441c804b104e05ec0b48825105e20b40158843082e2a44261885301f71a5453f8abe81f32f640008537011221040f1884f006e10c443c85830b92025c04e806100de01b409e8839105a13dc1c38d89104a2f144138aeb1aba08ac42287450e8629ec36a8775025e03ec07c851f143236463388c2f10a52bae29b800117b2025c03788391096207c41b8671044a2baa6c4c53700022f6401b85c9012e01bc41c8089108201b44168387086221e40f1884f09ee027409e806119ae35c42c18197032a00ac4198561103e175433885950a4233fc10545c983c6000429b884f086200dc66b8d7117b20224420822104ce09b412d88371aba20e46c485cb0b9216e46c88d93805620926c8c431000221e429b8aeb0d2a1a3c42988550bd2363e2638cd49b1314dc000825b107209b46ae8267106e0884218887919ae35c42c18bd90056209457586710d2a17442ae885295d72bac3a187750e8a29ec29b80011af60254036882d02a2360627b85209af714dc000813d02de05ec4168827070e0d1c1e84aeb908a358c04a816f106102260008537006e0224575885117b209bc04b4d078b6220aa67bc0691aad2bae04481e3000214dc42780371af633dc04b809504c6095c09e8175030220dc41c882d104e012c33b843110f213dc0348aea88bf117c3a24cf799ee0ae40008537011200dc6838825030e024c131883704d2357454188391af6078c4278a230192213456088530d220b5c41d80b1104e012c2698677086221e42d085c50fee1fb453d8ac50a32116c6ab4cf7800214dc04480371a0e20940c3809304d2357454188391af6078c4278195032633dc33b843d03821ca454b85c70d22214c6b7c0c914a933de0c381950326000421888790b42070438f8729158a2a5c6ab85c500d219fc4188cf71055341e6b78d810112078c0008537109e00dc1348093027a05d40c0882d104e341c41c8d891b1b20f46c5c2eb037226aa6c4c537032a066400080bb072a361e150875f0e12361606b8d83814a21326c0c53700020ae46b5883304d226ac0dc883d1aff0b3415f8853107606a44924d7b8112078c0008537109e00dc1108097012604f40ba8187030220b44128827173a20e46838d6f9aba35ae6b384751a41359e21984811a4300ac6b84d07827a14dc00081b713560ae417a83db06060bac41d821d10a620f405184650d2202ec5f2ccad1667) (ReplayFast.packedGroup 6 0xd0c0288826963b04f404580010a6e023c4208125107a2c3c095885110720f541e58697070e213c0bb8830963714dc000832b06820d24197883b16362152587c12b009614dc0cb819300021dd439b8b0f04be20dc0f581e70dc62164195832f10762c6e2f7883f03520b9413f8294961f1dd43a188450eee1c545678737000214dc09588510372012c4d5809705e20bbc1728853104a20ec34986e3106e2d040288677104e171c051834319011b8e0cb8193167d04ae0dc804b0a6e065c0c980010ac209b437e8d7f03960b942a381a71076207c41b8671163904960008537011e2104045813d107206540cc8381024a060c0b4817b109e20b4412882f01760a843ab876f157e2a2c42988510aba09b458d4125800214dc04788411072012c0cb8193104e0494428812b105e35fc0c4825f109e20dc34b8d7b068e2c3a095c0010a6e049442888271072023c4208381011604f40cb819503321b8c412818902de213c4168a8b0d2e1dd43bb877301b21d0c53d875b1092080c1508431025619dc26b851e8dc714dc00088390702065c0ca818f0eea1d0c422845d040a21242ca859f0836372a0c7c53700020f2c3718347106d049629b80011072023c4208381011604f40ca81990ac209b46bf8b1b054204944278b67031220b405d8824824b14dc0008839011e21041c0826d1afe04f40458561109a209c0258125106205bc41280a517c219c4347818f103d2f8629b800107a6366c3bb85950e2a1754693818f8b022152092c513032a06640008537011e21041368d7f10720e0409e808b0ac22c6c092818f19ba214c34a8d4b1b36036441585951092142c0388b33883611ba58dc197032a1d743ab87430ede08141e985951635023e045813d0a6e000441c818d030e06040ba8269109e2094413882d1b1620f405d8395011e0e4629b81950332000415c82f5054220ec3af80a3057f1c2406b408f8a6e000441c82691b1620f41ca80bb011e209c0ca81991356003c04b82bf10a60b346c342bf8176209c29b8001124a06a40d3883b00be028c15f843117c9023e41382690a6e000441c804b0ce21d64428868b0d22023c42a885306ee0e4418183f506b220fa3acc2690ac2347c2a385830b0a072c02f8be0811f19c429b8197032a064c0cc80010d161a4433f885510a620ac2f489250606159431181a9034e17cc2ff883b106e20f41a680bb0eb1022e29b80011072012c0cb8195032606645ec8b6f0122023c428884f011619c434b868b0d2219fc420885510a620ac0c3818102ea33a42f48925060615944128827105a20dc31181a90be617fc41d883d069a02ec1ca87598552079c51987588117000429b8b6f109e2f64428808b012204f441c8b33108235fc6e9883102d205bc41388251bae0e0441e81b9019a26ac00b84611b45375e29b800107a6366c3bb85a114f621246e785229bab135c33b4dd38a6e00041c380d907a621243bb843114f619dc6e8c84d1b9b133c2914d7f8a6e000415c89ab037220f416382bb10a620ec4ccc56513312cce000853716de213c0458091027a20e40ca8199030e06040ba8825104e20b46e68b33037220f405d83951ba235fc1504dd1800214dc5b7884f10721d743af874314f6117429181311b9f135c3664b338a6e00044d5801705720bac17a8461107a20ec65680bb01462cca6e6c537000220b4412801313560ae417582f5107a20ec1ca8bc71099372e21d882a99ff33fc2914dc9875e19ba5b3c06d16cd371e0c48afe8dcf0e040ca8199158a1d5c65d845d054201ac37380bc978f06540cc80bb01520a845e380d69b8b1c9c3948a7b152e148c21c85c6841f168434b82330e4627fc3fb87ed14f62b146d4820f08b9370e06289849b8301846ab4dbf8b42065c0c981eb0e762a5c2e04dbd89fe14ca22ec197032a080c22e82049b77065c0c9857903d5037606e84ba9b7313e40a5851c9b6f12f44014db5897e1a8c3144db382c6148a391c723009936be2d08197032636ba6d8c4b91a5536be2ba81eb0e762a5c2e14dad8bde153a50dcd5909ae286c39c4dab8d223652385c70b01ad2d3e5a787288857158c2154a6b832e065453585c29b53065c0ca845908b6081a6adc3811b35030e17780c28e33356c026412d89f22aac38c812c9b4f19c41fa4aab8cfe2aaa6d2c7430415368634183891b3529460638bde8f4f01bc12d80968b9308ac06c443b8a1611ba0f1c7cf0eb60a8206cc38714a2358a044c2ef148101360ca8193048a0702025c1e3006e020429b8001109e0224420804b10a21a5c02680d9104a20bc0b185c90466091411f8839106620dc03781b71aca069c04981cb0a7615940fb81fd10a60764195883f087610cc6568435009e1b7c62085210a4613dc3d3883109a605a44134c41836e14dc00087cf145e29dc3bc8611079e17cc1bb837d06f220c441e80cd188110ee218846517fa19dc1bb843b14fe0f3a2e4c1e3000214dc42780d9104a0224420882f009a012c42880370b9228e44248071012d28e60b186970a6e00046ca88331b3228e44d5442b898610aa51cc4510a6e00046b28da3107117260f180010a6e213c06c8825011221040b1882f009a012c4288697006e2dc46b8802b106617246568d991356368c41c806f012628e41e9877714f6148429184f7106205a44268d8989a6)) (q (ReplayFast.packedGroup 6 0x1fdc3f78a7b1466146429080fd03cd0ade4278d61104904962ff82b6811f023c2188cad17b2022c29b80011072012c0cb8193024a2c1c04a826f04ce014c4208837104e190c1a3883103ce1cc4562845d06ee0e041c4883d105603342878138824b04946ae808f086232b42c18537000220e4025819703260184036882d0cce09bc1338841106e358c32187410e7e209c50b8a3319ee079c3718853069220ec42a86ad1509199e0928d5d011e10c4656858317b2022c29b80011072012c0cb8195013a01540298837104e190c4208d4110a62cf419dc537032e06540c980010e821cfc50b8a330382079c15c82cb06560cec1f9883d073a20fa321c1970326358c1a3873f1466079a092c08f086232b42c18bd9011614dc00088390ac209b469f8b9515e2175404d8841089a19c42dc866700da35fc4a0882d109e054406c408f97b2022c29b8001086601c40478c0d1065023e21980710cee2f640458537000220e40408c2f104a2cc404d80951082099c02f86431ae2023c08c812497cb20b440dc1511ba5049629b8001109a03241ff881b01c1023e2198537000230bc41286431ae2334c427807101162f6404a809b04ce017c41b8b311082012c04781249037106c06484510a6e065c00084c7094e214c2378cf70b2a1c9c38f8793158a316c20f464397b2105c2f5c4c51521049633b84330a6e0004321885317ca17ac39c8125105215e459f843e824b15742c085e90ba2194409286488bd714dc0cb8193000207ac3718dbb0ae220ec2f588548c8714dc0cb8193000233dc390872914661b5c0f581e71b76206c2b8832b10aa1774328408f800214dc669884f086601c40458bd9185e209404a809b04ce017c41b8b31108219dc41c804b032e064c32181e70dc636ec195832f1076215441f80b10d5a047442980f105ba20b40a8808e8c8719dc3388537032e065400087390e6a1cc439d8a7b142e2b1440b8cf710a62f9435686a10a3220a441585790c860e2432a820499ef06540c98d7c99a710cc038808b17b214dc0008c2f104a025404d826700be20dc59888410cee012c0ca819315fa1cd450b8cd30f8e1ae46be885299a704640648c818982038257ec537032e064c00081eb03ce1b8c6dd857106560d1c41d885515fa209a617cbd90866000429b8c2f109e30f46904afd8bde1acc57e4c3d882e30ee25e8a90985f10cc038808b0a6e000441c802b108603e459885950b562104415816305b636825f2c6770a6e00043b4c4cf109904961b085ab0c71023e2198071011614dc00088391662210434a8dd2811714dc000808f1082061c412808b1aba049417088530ed210cc6b3802b10862f86204842a8ed314dc000808f1082061c412808b1aba0494170876910a52cfe1ff884c8fbb130c3b5c417152104960458d5d032a064c0e085370002023c420818d109e05d4416808b1aba04f441c8197032a1c9c38f8a7b158a0494429876b10a22f6413787dd086632b42c18069167b1174103839b0b2a20ac35485d68fbb2f6429b8001011e21040c08827031a213c09e843100e219dc26b85230a3619ec279882b08362cf23b5cdab0d2204c42188dc50ced049638f8ac50e4228cc29b8001011e21040c3882502ea20b40458d5d107204944288cf702621da6015812b9086158c26184171a9904960258537032e064c0008bd90aba334c2b8858503d620da047c08b1aba04f429b80011072023c41b87dd0ed204941c3883102ee05a4427882702561c943ba83d5143219c459f869710a621445ec8267185d04ae3b4812a824b1da43ee813d079604943ba47698fba000429b808f106e022c6ae813d1072012c0cb8199057220bc16e82c3059e06240b7817b10a620f441d884f105a209c0d585ed070e2c7441f80ed06261da43b587430e2a11740818dcf10912c7613f835b05291f760008537011e20dc0458d5d06561f7415c882f05ba0b0c167817b10a620f441d8827035617b4198829504fe20fa3eec0010a6e023c41b8be1024a1f743ba8b1d10852f861958537000220e41c0838706f620f4418883f02d205bc4138343069620ec42a81ab0bde09fc059829a963b2dc40008537011e20dc09e83d317c219c459f885104ce30ea3eec1250eea000429b808f106e022c6ae813d1072065c0ca812b0e3e2b1458e820507a616543388b3f17c221445ec87dc97c304f41e9853700021a5c42781830312209c0c78824967f14dc00085850b1a21443468828963b14dc0008839070e20c40b78d92961f0e24415412b8116338c6ae4125811635d46ae408f827a14dc0008839011e0cac1a3834106920cbc413883b10aa20fc0c1816902f617bc427882d105e374c29b80010ce21a5c34188511056160461e408f8116357409e8537000220e402581970326079c39b8775011e0f541e58671070e0dec1c48831107e20ac0bb816902de213c41286970d1e1a54015885110aa214c4218bd90b0217a4319842b0c921024277408f8e6e1dd43988ac50116357429b8001107220bc16e818902de35ec429884f105a19c434786830d2e358c42a882b10a221242c085ab17b215742e8408b827a14dc00088390116023c4208125107a04ac4288b0f167e2c744178d7f0312097c42788370d2e35ea59fc1b90a6e00041958b1b106e069c12f89ab03960b9429d883b03fa) (q (ReplayFast.packedGroup 6 0x214c16e81c10e421c7c3948a33158a2a5c42289ff109210c433b8d59106e014404a40fd96de023400680010a6e023c42888390096036433b843100a632b46d78d6881b3021c00683c1011e022c21a843300e2025404d805104e1023600680010a6e023c428808b0d2e1a34349884f10aa214c5b78d78810f00340008537011e2144045808d01fa021c34b868d0d26213c42a8d7910a5021e0438677000214dc04788510096022c2198071011a321c41b8d590e7229ec095884f02360362095c0fd010e19dc0008537011e2144025808b086601c40468c87106e356439d8a970aee20e42e1841b0fd1046e0008537011e214404386770096022c2198071011a321c41b8d590e762a5c2bb80fd012a003441c815102c6170c41888250b3e03044158511153604d44298109060e037a07ec0870cee000429b808f10a2012c045843300e2023464388371ab21cec54b873914f615dc0068b6f109e1a5c54d885301b205440b188311b86209206cc53700023742046c087086601c400680010a6e023c428808b1072209c046883704be026c6bf8b6f08c6213c34b815d1bae206c1bb8381106220f40668138811b209c043843300e219dc00680010a6e023c428808b0096077c02f809516de213c34b815d1435021e006808b0a6e000441c804b086232b40468087160e0274036805500a620b441b8643104d021e2188cad001a023c0458537000220e402581970326097c41b80fd00da2114043882d0e7e190c51988270dc607ac0f3883b0ae2216419585ef09d6046c32880b10ce22094417814901b103f60468431195a00340008537011620e402581970326025402988270c860d1c41881e70e622b1422e8377070220f40dc80cd002e12bc09c408d800214dc0478851107210c465685a1001a022c025819703262dbc427869701fa023412f8837026604ac413815d162504ce006808f080e20ba095c5370002206c4188133104a058c6cd83810256033441e41338a6e0004060812b08ba1cfc51986e310760bec605412b8a6e00041bb837b026603c441f40fd800214dc0478851001a2dbc4278697011620e45838d7f00da2f92006c08b0a6e000442080fd0256014c15b883304d22ba45838b6f001a213a15bc53700020adc429812b10822cc44218b7117c10ade07e80010a6e06540c98a51000214dc0478851107204ac2188cad0b4203f40298729152e17042e2857d0d22213a095c677086603f400085371082023c428808b009606540c982b71aba2cfc41b8d590e6a285c095885314a3070415c82cb05c20b5c41e882514a220ea095c53700022cc40954b3f84c62a160288a74856f10cc038867701fa000429b8841011e21440458839009609a457d8c87109e20dc6ac85770e762a5c54d8853124a0c0c2b2854b056e170c2cf882b0d4a332a19dc4ab0c450ade29b80010ce21a2c1fd836d10a903f600085371082023c428808b1072012c41380fd0e8a1cfc3a38a7b14662a5c15b84330cee01c46ac883704c62be404d884f08c6135c19d8833167e214c34885c50a46167c0ab81451056209441880c118a50cee04589411ae2000429b8a851662214a15bc0010a6e210407e873f1466022c025819703260cec15b8263010e20dc00681eb0afa213a19dc0010a6e023c4288839086232b42d080fd0e8e2a5c39f8a33104e022c025819703262c1c131883703d6079c42c857106560d3441d85ef0676210c5b88095089a194433885c48677064c0cb873f1466012c000853704c620dc0f3832b04d235740478851107216843a38a970e82285c0458b3119c6214c2e282b9059619c433c83f7107a0ea441542b7800214dc0478851107210c465685a101fa1d1c54b87410eb601b4007882d172a357419d8d711662214c2e2802b0d220ada19dc537000220e407e87410eb6003c036882d172a3574413808b00962dc45ac8b570ac620dc19d8852972b14dc0ca81990002362c4d5883d05720c041ca882501760a8207ec0010a6e023c428808b107203f44198269172a10c45838dc119592e5629b8001011603f44198b3f10a609a40478851086619dc0388afb14ea2edc427805f08c61a445ca82b906020bd46cf8824972b069c29b80011072065c0ca8aed135614ec0098b9507e607d41bb81dd040a0e8c2cf882a972b209c29b800106d60d5441480f317da04d40a2882c967f09a449283030aca069c0e7800f1956017c04940fd8a6e000407e88531662210c59ecb710fba10ac20484328d9b1b340984b31800214dc0158cbd104903f641380fd02622a162188677000214dc0478851011625046b88071104e20e40258a8504c62be442784d70d222cc42b9885506d62cf42e2859f10561a7c1fc83fb075e0ae44168ce3028a371259ec6910a6e00043fb87f114f6285c2918ce3028a0ae4165883107e60e9c41e4b3189ae14dc0008b3f0f352a1633b80010a6e023c428808b009620dc02f8d590aee025439d8b6f152e2a6c427494180e210c45b8809b012a098c02f40fd800214dc0478851011620e40258197032a064c21685a11aae36a433b8061160e098c41b8dbf0ae2216407e884316e202542268ce7104a0b840e087210e5228cc54b81e70b8a0cac1a686711076199e2f7865081fb000429b808f10a220e42d084510096065c0c9802b104a358442786910b8a) (ReplayFast.packedGroup 6 0x64c0008ba50896014c41b842b104e08dc1a3885303ce289450c4099813204f40008537011e213c0438841001a01bc12d8bd90096065c0c9802b104a05bc0bd8097105a209c08d84310b062e94656883709ee08dc1a381e70e721cd453d8a170a4233dc6c8411b904e14dc00084330cee017c2d784d70b0a00442ea86710a8215742918853145e0b743bc811b079e0cac19880e903e9046e29b800106ee0df410d80e983b220fa04cc00d00de096c5ec809a811f0034037825b17b2023c2d7801101360034037853700020624293882508de00ac20b8842811f000429b8bd90866023c0c488250056210c2af8d72811f0034037825b160d021e04384330a6e0004006825b17b201bc4e988250056022e66b8842810f14dc000800d04b62f6403789d3104a16bc04385850baa157c690408797b2003412d843100de021c0c0809a810f0034037825b17b2017c04b40118bae14ec2ec400d8a6e000441c800d044200440438431011619c4047884f16de03a4428811b1aba08ac1118841106e06342c280990bb6175c02885410a7a11ac62c84f11a8607d41fc864b0646077208dc0010a6e03a4428808f109e2dbc0458671010e0034110883915f6207c4208585044a20da074c0010a6e023c4278087001a20e4119822f10822bec419408f811600341108537000220e40748833011e214411982290d22210441b8853034e2492047c08f1056000429b80e91066022c3388087001a08845ec85610b561762047c0010a6e03a4419808b0cfe1a0c428808f108103a60458671010e00341108537000220e41158223045e210441b88510b0a2f642eb8c5d0b56214c33d882a8117021c008800d044214dc0008839011608ac111822f108220dc428858517b231744e98853104a03a4427802b1086157c07c8417084a2b9c5f985db0b560ff4426882d104e1ad441584d3014a20a407ecdb919fa1f32074c5370002003441c808b04562104110801115f2021a045c087002200341108537000220e40ca81991066022c4288bd90ac2026c04b813d011e21041128d7f106e16140d38051103e17540e588270b5606e4415883d071203a442786b90d66214c4148d4b06962dfa074c0010a6e20cc0458851011e210441c80870ac22f640068221044a20dc2c285d50b5620ac1c48011012e0144413885d1afe026c074816f05f620b441d84f90fad03a604384310cee00440068221000214dc419808b10a22f6404b8839011e2104112883700a2209c26b85610b0a17542d5882b034e072c0dc883d1afe06540cc882501d2214c6a5875f14f636ca074c5370002022c4288561001a088441c808f1082089441b81a70396004c0438bd90b0a17542358469103e217430f86170975023e008800d04422f6404b809b010e10c40c0875900be0fbc42e408b810e004400682210a6e000441c82330452210441b8af9109e022c0288827011e04f40ab8145176e2094418846301822062047c087086219dc00085370022003411088390466210457c884f045220dc0458051104e135c0d3892510a6362c41e808f128235c429187cf0f9a29dc074830115da071c29d853d0026037c04f884d09de02dc1ff8cfd06c621541f981f5052a193c18f81dc81d314dc0008825059a184c2ee884d01661d340d2883a811f14dc0008839032a06640c38175104a20b405d82cd072a078c291408d8eb61f3a045c087000214dc008800d044220e4119884115f2213c049813d030e06040ba8825104e2e744164087802200341108537000220e421980871082022c4198d3f160e214409e818d030e06040ba8229109e2094413882d106e01545ce408b800214dc2198087108200341108839044608bc41b88510b0a01545ec8aa10a822d7a008c00d0a6e000441c8071002210cc043884101163574111822f106e21445ae82e3030e364c6b8408b800214dc0388433010e2104036882d195a003c030800d044220e40cb81951b1634fc5ca883d10a21d741ca85a11b49021e00682210a6e000441c8233044a08ac428883710662f6402a884a801b14dc0008839009600340438d5d011a209c04580e900e201b44228cad105a1d0c1c3864302861dd41e888370b920d0c19882b905ba0b0c41d883f10a620f42f681ab1639022e00680010a6e023c428808b0ce21a5c349884f10a62dbc6b684bf1b7a10ca074c08d104e021c6ae800d0782000429b808f10a2022c0ca819301d2210c5b88095013609c402a84330cee30f43ee884f10a6057416e8dc5038103a607e8729152e000429b808f10a203a42e240fd810e35740008537011e2144006808b009a33dc41782c310a620f45cb877d153103a60008537011e214441c85a1109210c433b808d104e003439387290f262a5c2e3843701b2213c5b787e9081a107a06cc15d1b8902360438d5d001a000429b808f10a2022c41c8081011a03f442780d9041e2124218807108c619dc074872319c6206c2cf871f1b8a20c44158163019e1b9c09c83bb107903a6000853710720034047885101fa213c0438d5d01b2083c424846100e2022c15c882f059e2a6407480b110750366000853701fa213c04680871aba00340478851011620e406c86770862014c656809d0b4204cc39140fd811a021c6ae800d000214dc0478851011620e4025819503262dbc07e88551af2))))) (q (q (q (ReplayFast.packedGroup 6 0x234412800d19ca10cc03789d308c62da441680f9109e061c59f8827028a118464f883d08ca021c42880a30432086c5d18013075a357441584f91582214c16585f71571028e29b8001011a20940c3800d19ca10cc59f882700de274c2318b69105a03b42308c9f107a0e3c07c884f028a19dc26b8a83032e06640f780a310560eb41f983f905ee19c441d8523066e1f343b28312814714dc000808d104a0034672843300de274c2318b69105a03b42308c9f107a0e3c07c884f028a19dc26b8187010e21440258aab025a1f3405c8a15002e040c109833707e60bdc41d408d801a01bc29b8001011a0ae406a882f1082095c07f8d5d059220f40dd83a5043a021c170885305aa20ec10b80a30b6610c433b84651056025c04d813d030205d408d805f105a0e4c07440a38bfe1a9415880a307e9046e0008537001a01bc06a808d105e210407c884f04ae0ae407f8d5d059220f40dd83a5042e08740438851086a10cc23285b108d2025c04d882b002e06040ba80b9104e017c416812d03b203b441f40ff801a023e0db89aa811b00340378001010e14dc42881950332023c41e808d086619dc07f8841023620cc12981b7031e078c150875f02aa2dbc427869702ed05560ca85370002023c41e8199001a023421980ff1082046c4198253031e01bc0db81e305421d5c3b7875f14f619dc04388511aca026c09e8155109e1a5c6d983d309ae08fc4138051106d078e05c841b002d063e1bb83851a0e2ff20bbc537000229ec3b48db282ab00340008537023620cc129806f013604f46b280ff10820234047883d010e21440ca819916ce060c416805f070602ec0d382a116061d7c3b085650e121b5c42986930c26035c095c4a31099046e6b580010a6e03fc420808d0cee046c00080870a6e2144122800d00de012c04d824f106e356439a8a170099046e000853701fe21040438851048a023433b813d1ad6046c418817702d2213c413869709ae36cc3e887250099046e000853701fe21040468677011e20f40438851001a012c0ca8199070602ec150875d0eae1cdc3b78d59031e20dc5e5882681ff023433b84330a6e0004047883d010e214407f884f023604f40c08175104e20b426b80bb025635740158d6b1086105c54884c310a61a4429187cf0e0a3612095c5370002023c41e811b02ea20b405d8181104e04f40068257011a10cc03781b713560f6c1c8821d0732341a08dc0010a6e03fc427800d04ae021c428811b106606dc4d582f5060620ec42986911b39046e006825700de35ac04d40ff811a10cc530800c811b00340468b55011a046c41380ff086232b429b8001011e20f409e818d02ea213c41680bb09ee360c385411b801a06045aa408d81fe10c465685370002023c41e80d5001a01bc0ca81991082046c4198253160e04f40958b6f088e11144278155104e05a44168383017613dc150808d0a4105560068253036e26ac0008537108201bc0438851009630140998837034e07f458181f70aca07644298309107e0dc4620882909b2148a099c197032608fc588412b801a01bc1298b07027a0004043853710a2012c0cb81931aca2d040298837104e08fc589411b81fe14dc000808f107a021c428800d0096065c0ca819303320914015884316e210245d2842b106e214c02680990e421c7c2b8885914661d5c0f386e31a960cac1978347107620ac41f88270bde2e0207fc001010e14dc4288671023604ac42780ff10821a04349868d1056214c41a885481ff000429b812b109e046c0c680fe82570004043853710a2046c0958d71001a1a5c348884110a6095c0158c8d1065046e338800d00de0004043853710a22dbc2218445109e1a5c348867f0d162104429882b10aa095c1d685e90c921944319836b03b6085c6b581b7106503fe3388001010e14dc428800d1ada1f1c420844d04ae0272047c08f0236357407f8d6b1a4204ae006806f0002021c29b8851081210ac42986930d22210407c884e811f046c6ae80ff086232b400080870a6e2144006808f108204ac09e818d1ad6213c6ca823b174a20da095c00d000214dc047884116aa03fa047c11b1aba03fc06a800d00de000429b802b1086023c5b8813d168e0552047c0ff000214dc0438851086232b408d8d5d0056210c2048245001a01bc025812b106e023c41380531ad60254215818310a636ac427412b8236357400080870a6e214412280ff086232b400681df049e01546b4884f147200ac5b88842823700340dd8001010e14dc08d40ff801a06ec000853701fe20cc043811b90a2094c6c5884113560bc4429869305ca367a07fc433001a000429b802b1086105c59640f9801a095c5b7818d013503be2f18d5481470d8c0ed4099832e064c11f8b231405021e0438561001a096c5ec85bb0a6e064c0cc800100de35940db8b03013626ac0d48547034e04f415c883b103e175441b867107de16b42d78841105610cc6568341086a014c413809907160f3c3b9874f051202b44264099868204f40258537032e064c0cc8001106205dc0b7884f104a13d405182890ea21d4c3a787370e2a29ec3b981ed01fe2f441e7857b06fe1f9438680ee811f065c0c982371625021e6ae800d00de096c5ec85370002021c420808f109e02644218097023610cc2d780f8823700340258537032e) (ReplayFast.packedGroup 6 0x72441381a9013220ea292c735001a000429b8823106e036433b8431195a20ac2ce8d38896714dc0008741001a208c39a883701b219dc2188cad072620e413b8833036e01642dd87cf0d6e1a7c427882b0b662db4257c82d029e2aaa13bc00d000214dc4118735106e036433b8431195a1fc413b86710d3e17142ce882a84ef016429b80010e8200344118735106e036433b8431195a0e4c41c858b032e064c13b884f09ca0b24413803f0132079c41d832b0ccd0b261b681850c9a0fe41cf83ad0c7109de29b8001106e1cd4006882301b219dc164885300b21d042188cad072620e42c587f10d2212cc2e288270b3a0db4668882b0bde0eb441d884d07f20b5c3a6817d1049016629b80010e8200344118735106e036433b8431195a0e4c41c858b0fe206540c98277108209446ae84af00b2213c259882709d60db416488530b8a1674415869f0ca217742f7883b05ae2d3c0e042c98d620b22259c00d000214dc411873501b219dc2188cad0fe21bbc01f815b1546021202cc53700021d0400688230e6a20dc06c8677086232b41c9883904ee21041288d5d0b16139435b8058895f14dc0008741001a208c39a883701b219dc2188cad072620e413b884104a235742c586710592214c348884f09ca01662158843081211f425e844f16ee0162215c00d000214dc0148822880f00340008537104605040a98831104a14245b442c98b160034000853710461cd42f48cd1104e026441d89cb072109de00680010a6e20dc2dd83c104ee14dc0008741001a208c39a80d90cee10c46568393107206dc3b982c90a9614f42f785e9039a20ec42982b906821a4c1ea83cd027a05340b2815f06ee20c4427842b10490b2639a800d000214dc41180d90cee028c41384eb0e8210c465683931072162c3b3819703320b2433886930d021a5c324865110a620ac427862d06560d8425f883f14c60c541be882c85931cd400680010a6e208c0518827036e0f6c275858b0ee6101c164882502be0f541e9832b16360cbc327883d107e11861c2863310550b2639a800d000214dc41180a3104e112c1958341107602c4164444b801a000429b88230ee60f541e6813d029a05941bb8831109e10ae03b80c11891101e00680010a6e208c3b987350a9a07140d4883b06821b8c1ea83cd006e04f40a6816502be0ddc2278831109e209403b80c10272149407343db8a6e00041da8541035220ec16882bb05a6209441e88530c02131c67943b5857214dc00081cd0aca214c16f82d3104a20ec058837305390e962b3880286b70d6c1424075831601d21ccc34f03d10e4e0338d56872300a46b8413781e204da1abc15909650cde2bc812885c705941ea42c985f60a7215bc55d102509c625e84710ed508660a98c008427065c0c9823d0692079a107c197032608f41a481e883ef1a142e341ef89aa148a0f6c505075a16c43364129832e064c09441eb8bc20a2a0bbc4f50cea14620aac0c500f904b62418b428253010c0f5411b8b021ad4081c5db08ca174a07cc4f50cf6148206cc0431ab1028e0cb8193068e2f5204cc197032600fc1a681e6811b17cc15140878656327203ac4c1060a1af46d88a54809b134c0ad8d448097126c56e400d810e00340258537032e064c000885100de023441280750442095c129824f1082357441b804d0866028c4278b6f031202546b68053089a02644138859068e14d40f388530e6a285c07f40a38002021c29b8851011a2094006807504a635740268433049e20dc12b88410442012c0cb819503261a5c04c8859014607043908a3303ce1b8c19583471076209c058805302f63192051c04d0002021c29b8433001a01d412b8841011a101c412404d800214dc0068075049e20dc1298d5d04ae2104110808d104a021c428804b086219dc6ac8735142e013203ac53700020234412800d00de021c4288197032a0664051884101f203641228833036e26ac6bf830705f60bbc429883b107a1a4c0818075031e213c586882b0b622ff41de83b5105a20fc0a8832d079e31043b987710a421d6c3b282a102520c4a081c0010a6e028c420808710a20034046882501f201bc08140d981f2000429b80a310820234412800d00de021c42880d9020710cc58380550312280442740d981b2040c6ae80010a6e028c420808d104a00340438851009b0134161883d0836327a06cc0010a6e0034046882500ea213c07c808710a210c433b80a310821a5c03780d91b8a209c09e8b9a820703e400080870a6e21442188677001a02344128075109e028c420869700de06dc4d58d7f060e0bec1778853107620f40c78b0d105616c45fe83bd076a20b441f8151065a310456b84390a4503fe16e804c81f3000429b80a310820234412808710a200340258837047e03e421880750cee213c2bb8d590d2e2c5a07cc0010a6e028c420808710a208fc0468825001a01bc0258197032610cc583813d031205ec0b7884f104e20b434b834703ce1cdc3ba8c18814714dc000808d104a0034037808710a2012c672818713a603e421986771506213c23280a3106e017c2bb80ff03b6086c5d183ad1aba20ac11d867f0b8e1ccc6ac40ff873e0d5c5fe83f307f2357415c867104761b82051c53700020234412800d00de274c672843308ca028c41f80e9873e2a7a051c5370002)) (q (ReplayFast.packedGroup 6 0x93441c8393026210c433b825d1aba0cbc41282d5107606ac5498b1d03e10cbe09e800d000214dc41186ef02fa05c4413882d0082325a141c39d075218e210fc1070a6e000410f883b05ae20cc13ac25d1b15087e08382b906d6163400680010a6e208c3e781ab0bde2a4c58e8119099a07c432586b7109e35140ad81610896209a0f8c0d3053e0dac00686470c72215c1d482b507ee06ec08881dd03f60496226805a82331944327869f0c71041e15c836b0b1a003429b8001107a041c42982c1059a0b2c41d8825106606ac2f78a9304ba324414a80b103ea016c1428325146d041e29b8001107a0ae41b5858d001a17a435886510c96041c41d82bd10661594576410783562a4c14a8285064a07ec226811900b5033602c87410a6e065c0ca8001019a0ae4083883d05860b1416382bb10662094429883b035215942f48b51039a20e4007801507022a64102862b0b3e047634c882a820f033415c80590b760034000853710461dcc08388530d260b741698833107606a40dc85ef163a0ed4597883f104e20e40ac833106f60f42083c11d05720f042c6800d0a6e00042f48107107606ac58e8121037206ec13a81dd03e9048600085370572041c41d81ab163a20fc14e800d10461dcc0908d5d05b6209406380b1104e05641988601056a1fac1bb867107a104862b281cc820f0ae429b8001059e20cc0d38106823b0ae429b800106e220ec18a82cf05a60aec0f8883310a620f4083c5651609033602c858d001a000429b88230ee6041c33886930d021a5c429882b109e0474195837106be0dd4141883f104e05641e5837706fa0dec1bc8831107220f40dd80cd024904762f487730a6e0004328864b0242139427486330866209c41f841b066231441e580d306f220f2083c3c100b216342dd800d000214dc41187730dde0474083812107aa0f4c10f882706860cc441d883f035604ec27284330cee016c20d804103fa07ec04281d900c220e413a832787020e1c41e8831055f0334636413b899a000429b87cf0275087e09084cd000214dc3e784e90277148c4274121801a000429b882302b2059441384e9109d0476195837507aa0564413410780b216342dd8773001a14dc000811d07aa0f4c1bb8107104e0d0c198883b107e06ac2f7864f0c6620ac1c48385071620e441e883100ee07640dd821f03f616cc218805a820f0ddc02c858d0a6e0004157883f06fa0cb41bd837f06f220c441d8839105620f42f784b3024201dc066864f0cc604ec0838138855f01642c685bb001a000429b88230f9e1d0415786330c9a193c34c869d0a96214c427884d0e32351441984cf0cee10c402b8cad03fa0e4c1258838855f0ddc29b800110560e241c2838b107220f4418807703b206ec06680f1043e04ec23585b2824301642c6800d000214dc41181ab0bde0a7414d864f02420b9417381db9aba07260128824824314dc000883d08c20a1208ec0590b1a0034000853710461dcc3b38197033204f40ac814d02ca057c4138831109e20940608121064e048c08e883f00ae03ac21980790a0e04e41bb83cd06320cb43168c831075048629b8001001a208c0af882502ca213c0a6883102b2209c09e81950326066404f80b11076213428184c10a5e1abc34e88531056178c14687510e961c943ab80ff1a9620cc065883c80b316ec00680010a6e208c40e87f10e821cd4377883701b219dc218858b195a0e4c41c805903922104051882709d6076c338838f107617bc1b9864f0c5a0484197883f0c6620ac2d9859d0b86079415783c302be112c19343c3801a000429b88230ee61bbc1e9808506ee0e14030883d03760872193c13d029a04740788830855f0f0c1e3865f08b60212090c735001a000429b88230146209c3b981970326079c13b8037057214941e88377055e149c41280b102ce048414b832701e9149e15c853700020b6c16f88331332214a157c2b90c5a1d9c29b819703320004091811f016203ac412831705b60b1441f8833107a0c9c0db80d3055d149600680010a6e208c09e815f0246112e0588824871f19c41a0836184ee0c5629b8001059e35fc4194277801a000429b88230ee60f54225821782be20920edc735001a000429b8823106e036433b81c91082028c41384eb00b21d042188cad072620e42c58767032e0664259883b068209dc6ae82cf0a4a194432483610c5a20fc31c81db062a0e3c1bc837d107a20c40dd8077042d149616785370326066400085dd0bd20a2c42987510e4a03fa259c5ef18ed09de00085370392210402c8837068235fc39a800d000214dc411883701b219dc0e488410146209c27580590e8210c465683931072162c2dd877304ee20ac2d98681079a0ddc1c58c09106109de0db8735001a000429b8823106e028c413877304ee0d8441f81db071e085c03b882d029a0df41e5438f801a000429b88230ee60ddc1de83cb029a20b213bc1b70ca2152c29e81ca8393016429b80010e8200344118735106e036433b8431195a0e4c41c858b04ee20cc0db84b30392214c29283ad0a4e209c275836d19a219341fa83f90bde18cc15c82eb060204f40b5883b109a20fc41e8825105a0e3c5e34527801a000429b88230e6a065c0c9803f0132079c41d832b05ea0fd20e4c58b001a000429b88230e6a17a42b2830319a2) (ReplayFast.packedGroup 6 0xccc1a28827107e20ec02b81d9035607ea1bcc1a706ab06dc197c24b03950a96649867684e32d2441d41f190520034000853710461cd442c820e8277102469d40cd80b220a400680010a6e208c3f88735019a04ec219867701b215cc41b8271109e076c15286710ce61a14415885303ee141466a85c10b2a19bc33686190c6e0d540f842a580b220a409d86770ae61fc42e3427180b220a409d86770f9e1a2c0f7413b800214dc02c88290f9e213409d884f0d160cba09dc53700021d040068823086232b41c98839019a016441485bb0fe204ec13885c10b8a15c442c86710ce61a1441b882b10a6093428085fd071e1f4c3128621089a0f8c4834271801a000429b8823086232b409d8059105216542ce882b03ee09c452c85010cde20941c784b5004e110c54888428277003400085370276208a066c0591052033441586730bba00340008537104620543f88735109a0a9409884310cee03642b984db106e170c32085950b3e18bc41c883f00f603a612680e8854b016441480cd105619cc3f88ba8819b000429b8059105203341388379109e0dec429868505490e3e219800d000214dc411852b0fa611f40c5810686fb009c41242a58a6e00044298741001a208c6568393107210cc2ee8059032a06642f88a590a0220941be85f30956215c3e982cd02f2183441687ff01761d5c152437d83ee152c2a180010a6e01642dd87f10cde19ac2ca86370b860d4c42c8837049a1ee21bdc4330a7a00340008537104629642fe8825198200946ae43798f9e14dc000868b04310cbe268852284e31f3c29b80010ce21aac42782198a4607b6268884c819b000429b805910521f3c2188677019a19c435581ef109d0336218867703ee1774000853700b220a410c884f019a07b40f842198ae620543f887cf0d16135428f86410b8613cc31685950cd907c600085370e6a003441180d9106e0fd41fb825d049a35740f8883883ef0034000853710461d0416a83ad107107b606686ab000214dc39a800d104610c433b80d9106e0164414854b0a861c44195835506c60da431b883b104e016c0f684e1008208645508105104a0f9c04f8a22819b1aac00085370e6a003441184310cee036441b854b0a860164066835506d20f8431b805b03da2a82066c00d000214dc4118059105210c433b857303b61aac282873501b220dc2a585430bba20540668185175a14cc266846508e221346b883ff0f3200dc0fe83d9193219b430a862d0ef6214a0edc05910521fc429b8001097e04960fb8852819b10c42a4853d0a96150c00680010a6e208c02d81fd04ba35746db839080b3000429b80cd108204940ed843300b2213c00680010a6e208c1388d71004e00a44128301106504ee26084bd020f20940138d7080b3076c33b8433001a000429b8823019a041c41588410f9e01642f4884d10a6133c09d8d4480b3076c21980010a6e0334420800d1046041c4158059027704f40b0814f104a20c4060807918ad01660008537019a041c41580590b1a21041b5869f0c9618cc32884cd03b610cc092813b04ba09341f58d5d107207741bc81fb1aba1f3c29b80011a8a0cbc429437988660034000853710461bbc01b805b010a042c012806100c62094418850b0f7d04ee00680010a6e208c0668107105601642c6884106d61a7c32586330ca2076c0928741027620e40ee82d503f20de41fc413b8b1a0dac34f8651086600341d685b107f22ff409d8bcd06f3045402d413b9aba144c29b8001065e214c348813a865f15342a0853700020c14412802b1086130c40141db800214dc0668841001a208c083882b0d3e049402c836b0b1a1f3c3a08431195a0e4c41c824d075a0fe409e81db109e087c32884cd089a33a40fe8d451aba150442983050bfa2094310802b0986210a10fc7cf0a6e00042a585e9179a213442980571b1235120edc13d086232b41b5858d001a000429b88230dde13940bc8651105a152c0328c851799041e09280010a6e0334420800d1046041c4298303060a076a083c65300b2000429b80cd10820dac2c687f1001a19e410f8839049a041c42786b70b8a167409884310592016c0fe81f90a96076431c864a85931adc27482c8820f000429b80cd1082016410f8839049a19e4092810706d6003441187f10f9e0cbc1bd883306020de441283f902c20eac555882c86f719e40ca8193038217142e387290b3a1b5c09886110862195c603867686f3000429b80cd108204941f683dd0f9e0cbc02c800d10461bbc6748301006e20940b0852115560214279883100c2033c09c421f8cf2000429b800d10461fc461a412580b2000429b80cd10820dac00688230fe21f3c09286710d6e1a7c427882b043e0cbc1f9824d186a20e2197c13d0a422aac29184f5106204c40b584311baa209a10fc00d000214dc41180cd1082049435b884f0d3e20ac3e7874105aa20e41d584ae824b01640008537019a21041b5858d001a208c3a0821f05aa20e4126839f075a0fec31c864d0c96152c5e6811502490b561bb8197032a080c10280630b3e20c41d7882a843f01640008537019a21041b5800d10461d041fa83f704ba09346ae8839072604c4218867703e30cbc0e4410780b2000429b80cd10820dac2c6800d10461d0415c8107043e214c2f486b10ca2192c14183f507ee))) (q (q (ReplayFast.packedGroup 6 0x4d441c837707420ebc075822d040a20fc4158655063106b6000853700ae21440f888430abe2a740d68433082e10920f8c00d000214dc411805903d700a46ae41ad8a6e000402b8851035a1afc42786a910561ad441487cf086232b40f68176835b14dc00080591aba015c428800d104606b40edca9d072106b629b800100b2357402b8851001a208c0d68431195a076c09441d98a6e064c0cc8001179a07f4414832b06c620ec16b81ea825301646ae80db000214dc02b8851001a208c3a085d10252176a0d6c5370002033402c8d5d01b6015c428800d10461d0439a8197032a064c219867703e217442ed85950b5e08841328839106e081c1028063066e010c1bb883110aa079c0d6832b0bde0fdc41d816b03b107c602c8d5d000214dc02b8851001a076c41141ad8a6e000402c8d5d00ae21440068823035a076e2af8390835b10cc06680591aba036c000853700ae214400688230e82065c0ca85d10bb6153c2ca85af044209940d6883906ce081c102806306ee20c41fb8171039104a62ca822104b2351c41c40db800214dc02b88510b0204a441440cd819a01646ae80010a6e015c428800d10460094014882510860bb42af8c730866105c23984250852036c2a2810304b217440de846d002d076604c88268253000429b805710a2003441187350b0a160c41b867704720cda066c0cd000214dc02c8d5d001a208c17b81c8824b13d429040cd800214dc02b88510d7e213c35a882907ca0f7433882b9001a208c066883d05da20940b080010a6e1f3c10c40f980ee20c2066c0010a6e015c42886b510521aec429883b0bc21aa441586350ce2064c0cc829f0bee0494140860d10722004524828b069e0ce441b8329107d0166000853700ae21440c9819904d6016441b80cd0ce21ad435d86a91052214c4158d8b107a17dc07c82b905ea20ec2f0834f17a503e629b800100ae214413580cd0d76214c6c5883d0ac207440d4883b16a620e41608124819b000429b805710a2016441b826b0ac204a441c81b714be000429b805710a20764066884f04d6158402c8837025220e4006882306060c04429882502c203e20ecc0010a6e016441b805710a209ac2b0800d10461cd40cb81930ae2151c2c0858303a220a433b82f500862cec41d4129800214dc02b8851001a208c39a822703b215c42c181290ced0766000853700ae214400688230e82174c08185951a8e32b202cc0010a6e015c428826b0ac216140d3812103a2214c15c82f505d620ec41e805910722a840928d1f0206111c2194125832a066433886b50d5220a441585e1072e17dc5fa860c80b3003400085371046015c4288561034e211c4128585019a213c0b0812110a609ac3e780f90ce21ad42918059105103e6000853700ae21443e785d3020616b465680f9105503361358bbf1929015e00680010a6e208c02b82490482091c420883710660334090c565024103360008537001a208c02b8241106e091c419823510720924420822110a6033442785370002069c07a8825036e072c4d582b905ea20ec6ce853d0a76003429b80010ce21a1442a8bcd05920dac697805a81eb0c0459740cd800214dc006882300ae091c41982351072090441b82491082088434880cd027a056c0b0814f104e20944188369060230da066c0010a6e00344118057048220dc1238833034e08d441c8249108208843e78523099a016442a858d06d607d40ec8119043e2134267867680b3135426c8677139e209a02bc0591052015c33b85730fe2000429b80cd10821a342e340cd819a19c407a40cd819a04f4000853700ae19dc02c88290ae610cc07a86730d161a14415884f10a607dc28281db0a6611942fe866e8243069c181825d03a103d63f8805910520a9402bc059105216ec00680010a6e208c3f887410e6a065c0c98431195a0e4c41c8121027a07c44208057107603d441b885903d20cac19e883f073e07e41fb82f9024907e629b80010e8200344118431195a0e4c41c81f1108201642dd812100ae20ec07a883710b21fc40a9c6710b8d03d6218858f049a054c0d583631949015e000853703e22104090813d0e8200344118431195a0e4c41c8059105216ec3b38277106e163c126815300ae0da40fc81d9107e0ce407a884f02c2053c412883116d20eac1fc83f3060a143c36040f5832e0664273811f01d603d418b83ab0c5e0fe4355882a82a7093409e800d000214dc411882702b6054c0a0884f104a20c42038077075603042d98cb704360764079427790521cd40cb819310b20e620f8c1210a6e00043a0800d104610c465683931072016441485bb0d1a07c40ac8165106e209c42784e700ae0dbc41d834504ee20cc125836084ef14dc00081210b7601640f88837001a208c0b2884f02b2209c273805706de20ec167827686df0034000853710460564413836f0a4909de000853700b2003441188290d1a1d042188cad072620e41a28276824314dc0008741001a208c2188cad072620e402c88290b760334420868d03e220dc1998121034e06ac6ae82cf1075048615c80010a6e1dcc1bd8853071e357416782c305b620ec41e88250bda06ec0638121163a0cac41f83d106ee0dfc15a85ff10550e3e2b2837886f70ae429b800105ba2cbc41943338b1e0034000853710461dcc1ea83570656) (ReplayFast.packedGroup 6 0x74210dc00d000214dc411833707a620dc1c48379107107e626181f883cf041c33884350866106c00680010a6e208c427884d02ca07dc11c87d1145e1cdc3a187790436079c4218a9d03f22cac253871d1072086455f846f00f220c210dc0010a6e0034411823d046220dc63d8838820f10d4219841b001a000429b8823109e21340b281070d2a08e43e88a2f0e6e1de40fb821b048620cc0fc8d7103ce088411e81030b0a20da0f3c53700020034411837d07a60ddc1ea84350866015c3ad8537032a066400080c903ce0bbc17d883d1076352c5c28343105620c4413850b00f2059c09c4243801a000429b882300ae285c121421b801a000429b8823020e10d4219841b00ae285c25384ab043609966ae8243848633da116c4c51049086e0fb800d000214dc411884f109a08e43e887430e6e181c21a84330436132c54e84251656151438e81030ba220e41108218843710d421980570eb61d3c29b81950326066400081e705de0bec41e883b1a96178c145882b06560d141a0832d0b56215441b883f0cd219bc2c08261034e0c8c0fa41e7801a000429b8823032e064c42e8837047a028c19b804303ce0d044138855065620ec0588d0883ef14dc00082b905ba0b4c16388331076338441e4107886a10cc29b8001001a208c42980db0986131c08340db80ae1d6c29b81950332000406d882b03da17cc300883d070a0a8c15c82bb04e107b602b874f0a6e064c0cc80010c52188415c85dd0bda17a441d8829068a0a2a06dc41b00ae1d6c29b8195033200042d5850b0bfa12ec314866f0172034c15c8377054220f202cc5af043220e202bc0010a6e1d0402b885100b2210406d843303da35c40068823005220cc2b0821b0e3a20e4118821903ee213c132882b004e209411686770f9e106c064850b109a12ec11c85fd10a50996000853700b22104006882302ca036c33b87cf0d06374210cc197032a16542d58b0f040907de000853700ae21445df80591082003441181ed1ae200a4419856104361c7441c82310432036c33b87350ba21754359826103ee20a2116c0db0cee00340008537104607b46b8805910821f3c426822d10a608e442784c106f9096613081028473059434a8dcc845b000429b822d1066086c06d81ed0816213410c867700b2210402b88510f9e12fc15b84c7109e20a441284cf0d1e36ca116c1ed085635c210dc0db0cee000429b80591082003441187350352069c41d8837047a010c371421981b619dc000853700b2210402b8851001a208c39a85850b0220dc414823d066d07b606d8677000214dc02c8841001a208c3e781ed109e059410c84c310a61a546e84219800214dc06d8433082e015c42881f9953a2a420f6c0db0866105c000853700ae214454e8c3a81b7000429b805710a2036c42781ed0842210a0f6c0010a6e015c42880591082003441181ed047a08c41218837107231f441941ed8a6e000402b885101b6213c0f686b910a61a9c4158671001a208c2188cad00b221043a081f1107207e46ae82dd04362c3410c883c83f314dc0008741001a208c2188cad00ae214406d884f0d4e20ac0f888390d6620a43388bbf00b221043b9825503f20d5c41384e7043604f40a6815f1062209410fc503098214b210dc53700021d040068823086232b402b885101b6213c353882b03e220e435988290ce20164420877307aa0ccc1a488368433034c09e814d106201dc1db8c4883f3000429b80591afe21020f8c5a91a8d06b612a81ac83db07b4000853700ae214406d884f177e160c02c8841001a208c1108243103e20ca0f6c00d000214dc411805710a2036c4278bbf0b0607b440f81ea83db14dc0008741001a208c02c8841086232b406d884f00ae21440f6883904aa07aa0f6c45d1a8e0e1c1bb838907021654418882b0a12215c33741ad8ba220e42ca8d4681b700340008537104610c46568059108205943e780db105604a6341812481b714dc0008431195a04a442a80db001a208c02c884102ca015c42885830f9e064c0cc884d035a214c34a8523099a1274269849b104e12cc41d82d3051a1d5436b8adc835b14dc0008431195a04a442a80db001a208c02b88510aba17f42f486211b1e130c0834177851620ea094c00d000214dc4118059108205943e7868f0431036e00680010a6e208c02c884102ca015c42887cf0ce2148429184f510561a6c0f6882880b3000429b805710a21f3c0d6853f00b210c42208cad109a04a435a86bf0d5220a4427882b019b13440bb4059800214dc02c81f1109d016633b8433035a14fc06680591aba036c000853700ae214400688230e821cd40cb819503262efc35f85d1020616542d585af044209944158839106e081402183770736079c418832b02f20fda0f8c677086606b429f8549019a01646ae80db000214dc02b8851001a208c3a08735032e06540c9851303e2215435a811b0442099412c88371072010c0f3832b0ca2102c2778a9d0ba216542d5820510560ddc1cd83f702d620c20f8c677086606b429f80591aba036c000853700ae214400688230f9e13540fc81030ce21aa428c8523105613e409e81611062209406081f083f3000429b805710a200344118735044209940fbc337106d07c603c80591aba0034000853710461d9c3a08197032a0664279807d0272)) (q (ReplayFast.packedGroup 6 0x2a746b881eb0116000429b805910820034411826b011204b40e888550a96151c0d481a70d6a046c41d88370ba610cc6568c2b0b2a33443288649104e0d6431c85ad1072089c6a3873d0131022e000853700b2210406d883304d6022c414812d8112015c3a785370326066400081d10352069c41d88370bc20d3c14582c11b19036e00680010a6e208c0148843039231cc2198417098a10a2045c581166d022602b874f0a6e000415c830105ea209441d80ef1099016602b8a170a6e00040448bbf00b220dc2c28107025a176c11082611aba022c67b885281170224083812d011610cc25f80da8117000429b8059106e16140838089177e04b42ed826101163572096c089001a000429b882300ae285c35c885304ca07c404486b31052041c0d68433025a209c1a5853700021a9c4158199032a1ae442980570eb607dc6a5883d00b220dc2c2874f032609840d381d10a9e0b942ee817683e302243598829020e06b4219812d104e0d2c29b80010d4e20ac0cc81950d72214c02b875b03ee352c41e8059106e1d3c0c9854d109a022c2ef88330516098441d82e503a106b629b800101121ae4429800d1046015c50b82650a6e000404486a7105606640ca86b910a6015c3ad81f71a9620f43388059106e16145df800d1046086413081a7107207442ea823107120bbc2ca882502be366a096c5370002022435c88530d4e20ac02c8837177e015c3ad81950332139c2c4854d0a7e07dc0458d4b106620f413081b903950166044800d000214dc41180570eb61d3c0ca8199047a041c02c80a3104e07c433b8583011620cc0d68037025a21342a682130d4e1ae4415885303ee09c46a5883b12e220f2109c00d000214dc4118089047a041c02c81f10cee028c4138583035a00dc09684091ae2139c5df87c702fe0df20d6c00d000214dc411823d020e01640518827011207c433b84e70b0606b20f8c23d00862bf20d6c6e3042620ec42a86b30965041e00680010a6e086c4114059820e1cdc3ba87310ec62b1400680010a6e208c11e8089177e01642198cad011607c4419821f035a207a02cc1070e6e1dd43988763158a00340008537104608f40448bbf01d6087c02c85d0843f00340008537104608f404486710d661ae44148853069207dc1ea42198b5e289a0f8c00d000214dc4118089177e04f40ac814d02be209c418882501d610cc273821e81d714dc000800d1046057c412814d106203040ac8827027a065c0cc850700f204e409a837701d603c460e883e820f1cc43b1800d000214dc411823d0112065c0cc85470a7615142c08583105210cc33b83490086041c09e8159029a057c4138831104a03042838079027204d41bb80eb01e20c4c41f41078e6e1dd43988ac50e722b8c0448bbf001a000429b8823010a01846db8d710052009c41988250e3a20e410c8063106205cc0608507027211bc1bb801507960ae40e6408f84aa023a044c0010a6e213c0068823109a041c33b84310b0632b40458833048635c40f88281088609dc1678825054a20e41188088854b158402b874f0a6e000412a81b70e3a26ac0d481a7060e20ec41b827110a509de2b08537000207dc4298c4710760b4418a82bb104a173c41e84c7182102262b0800d000214dc4118165059e2094044874505f229ec2a582db09ea11644158277060e0bbc429883d0d2a356a13bc5610a6e0004426827703a2214c2e784c70bfa07b2044c0c9001a000429b882300ce02220f8c0010a6e022c41982431ae215840068823086232b42c181650a92153422482a5059e2094064871d107208c403382f9011311740f88cbb06ee20ac41e885701110be60008537109a1d143a18a7b0eea0b6c27a882b05f219c434a8d8f10a50be600680010a6e208c0b2852307aa134419588550d36194216dc53700022134006882302ca146c29084d109a61a5442a88271a02214a167c00d000214dc164c02710450a962a68561001a000429b8823057207dc0e8885304aa20e4033837d0a6e00042b0854d03a2095441c8261106e08842a484c7039a33cc31581b90bfa19c4356883d105620a41c28d3d19750a060008537109e041c33b80010a6e022c41982431ae215842c1800d1046009c41282a5050208f4118883718fa20e2152c0c90a6e000415c81f710a6261426380e5188e02dc0888ca8850314dc000808b1066090c6b8800d1046009c41280c90ac2160c42680570e9e0a04429830712b6131c0728837013e0a7c623883a853f064c0cc834105110a062188cad0b06015c3a7853703260664000827705f620ec2f1828b068609c41a28827106e331442a42778d2a158400680010a6e208c0b280570e9e217441b8271107606a438e854f039a20e42f781b900ce20a441e84d119fe32ea138c1930332178c1a0828a848715842048a9d08321092045c00d000214dc41180290115041e29b8001001a208c083821b8abe15840f58d70820f10d4219841b001a000429b8823020e357401480251086209454e85ea83cf14dc00082b905ba0b0c16d82cf10a620f4412883b0c02131c5224107820e19c421a8433083614dc000884d109e133c006882302ca079c42986a10d5a20ac41481f90816148c3e88a2f0e6e1de41218337043620dc15c82611399090e00680010a6e208c110823d106e16140d3854f0c36) (q (ReplayFast.packedGroup 6 0x47e07c8101006e000429b805910a232b42d0808d097a213c26188530d220034411823507261d1c54b85c30ae21d0c3ba843310b200fc0f28827023e0b8c420411f89d6015c3a7853703260664000816b06da319c08f809f01e20a2408c85ef10750406656800d000214dc411805910a208d41c9874515c6019c04684bd109e021407fc161045903e607780010a6e023425e884f011620cc2b3805910a200344118431082e19dc07c8839046a03fc4208aed106e0364021873915c6041c4188079020206b2083c14f192d040629b8001086219dc07c883900b2214404588330ace03bc07f884115da20dc2bb808d097a213c26188530d220034411823501b21cec54b85c30b3e20ac3988ac505aa015c3ad8511020204f40b0813901822092080c577046a036439d8a970b861cc456282d50e722b8c02181950332286c0428827040205ac15080b9027103fe000853700b221440068823086219dc07c8839046a105c04684bd109e130c4298691011620cc0b2881b106201e4157883d07020f4c3bb8a7b0472213207cc0ef000214dc04684bd109e016442884c310a61a4404588330ace003441181b716a62d440e68841106e06a40b2804302660d0441d40ef800214dc04684bd109e016442884c310a61a440458833001a208c15c8089108209240b280ef10760b9441e884d01f210c433b82390fa228bc39b877901b20f4c41b83811072092c0c740f98a6e000404684c310a6022c41980ef10760b9441e82b9109a106425681a9097a213c0068823011221040b2805910a209243488567086632b42048d99084a005c222854f0bde20a426885230fa228bc3a1877907262a2c07c883881df0ae406dc53700020234261885300ae1d3c262884d01de2092046c0010a6e022c419856700b2214402b8a7701b620ec20c884d101a2a4421384330cee118c23883fd109e133c04688530bc61a443d6809f0152209461c80c901ca17cc15c860c811b14dc000884d011620cc2b38419101a19dc2198a9108e2213c26784270a9a0ff406d883b00ae1d6c0ca819901fe2104080831503a2072c1788013036e20f46a8883907020232080c0010a6e0034411805910a2213404588330ace1064406867708662a44238884f099e109c1fe854d01fe21041248101106e119c06d883b00ae1c141258839020e0ae418381c3104a02a40f18d48820f000429b805910a2022c4198567083220342198a9108e2213c33b842707fa153442684cf01fe210434b800d10460594124854901b620ec0e68627037217f441e882b05760e142cf8d9a81ff000429b808b10660164428800d1046048449288370442040206dc0010a6e022c419856701b610cc2048419084d036e08380010a6e022c419856700b2214400688230862105c401867715220ff42338471109a213c26780db1056040441b80ff1082059434b817710a607dc6a28a2f0ef20de41e98327107106b6157883c82ef17f45234107800214dc04588330352159c02c8851001a208c110824903a20bd442040db8a6e000404588330ace200c42684310cee105c5488471109e133c1fe805910a2003441180db106e040606c85770086344206dc0010a6e022c4198417152211c4427805910a219fc2b384310cee06a420e800d1046015c3ad8197032a066407f884102ca04045a881cd1072004c0dc859f0712354441e820514d6366c2f98745087a036c1548ae3010a00cc03186db0dee02f2080c0010a6e022c41980570eb606540cc82b905fa0b944298d4b107903fe17a8aec81b7000429b808b1066159c15c81cd15da06e442082c51079022e0008537001a208c0e480010a6e015c50b800d1046016442880291086022c42080ff10a6036c261856300ae1d6c29b81950332000406484191aa617cc2fe8601105620f41c282a281b7000429b8057142e0034411805910a200a4421808b108203fc429856303cd022e00085370116214c0bb84c301b60404063885b172d040629b800101b620ec04588530ac605dc2618b21105220f415e80570e9e14dc0c981990002213406485e501ca027c14640db8a6e000404588530ac60164428800d1046091c0bb84c3164220a468e85ed0ce21af4313884f0192308c3de884d17f219dc1fe84d1104e15cc020879a8117000429b805910a20034411824700ae285c0ca81930052070442182b905ae0b2c41d883d018e022c65c8419098a04f40c5817d101a2a44213884f01b610cc33b85450a921534348846717da2c6400b8855106e06ec1b88b1d182d022e29e85410a7614fc29b800103260164428800d1046091c02b8a17032a0704165883d018e0b5c41d82b90052210c3a7884d143a32e4262813d02e2062c0be80e5105a213c413809f0d22134c6a287d10f9a1cdc5678a150b8e022c06d8101106e07641b18b1d03f609340ee41018a7a14ec000853700b22144006882301b2216433b83670886194206dc44700b5022e09e853d0a8214ec29b800103260164428800d1046091c02b8a17032a0704165883d05ae20ec15c874f07e20fa414a827f107e03b40808037007e076441b4059820e000429b80591082022c42986bb01b620cc1358099860602640e840db800214dc006882303b6036a0bbc00d000214dc4118305039104b62fe8db48133152c665408b800214dc00688230116) (ReplayFast.packedGroup 6 0xdf40e6801301ce04f40bf83d10696209a075c0010a6e01fc420808b1066015c3a7819303320ae417e883b01d620a41a2828b0bca2132075c5370002022c41982f1107a0ae403f884100ee213c25f856500ae1d6c0ca81990d5e17a40f685f305460e1407a882a81b7000429b807f108201dc42784bf011620cc2b280570e9e064c0cc80db0d5e17a431582b905fa20ec1a0828b02560a7a06dc0010a6e0164428800d104601fc4208249011620cc41488590692083c39b877501b60ae4183821707a9036e000853700b2214442c800d104601fc42082491052083c39d8a970b86022c419856500ee213c096882b0b3e036c41c883b036e06a40e640db800214dc02c885110b2003441182491052083c39d8a970b861cdc3ba87310ec60d2403b884f0b3a167c424883900f603ac1e883d518660ddc1c582d1107a20c441280c70a0e2ec203fc0010a6e01dc42784bf011620cc2b2805910a2003441180570e9e065c0c981990606048408f8c690d7a21343158837105221642fe8d1d0bba0904415883b0ce60d3c0f4828f0e76127440b864480ef000429b808b10660164428800d104601dc429807f01b609241208841024220da03fc0010a6e022c419807710a6159403f805910a21a5c3458841023a215208fc565023b0c0c59040ff8bd203d62fe86990c41036e0008537011620cc03b88530aca036c046805910a2003441180f5107203e442484310cee2c645f6883710aa069c2c685e90816153a07ac0010a6e022c419807710a6159402c8851001a208c0db80f50cee2c6441b81a7065d03d60008537011620cc0db807710a6159403f80db011a35c402c800d1046065c0c98431195a009c412830716a62d440e68841106e152c0d4862b10760d0407a87ef159e28cc3ba80a303d20f5441383db10b103d6000853700b221442e38bab023a216203bc0010a6e0164428800d10461a4407a8677086232b408f80f900ee20e207cc3930b4229b203bc5370002015c505800d10460164428808d1ae2036c34880f50cee10c4656811f004e2094064884d011620cc289849300fe06dc07c801700c201dc41684f70a421f445158acf010a2a6c2e280370ae2115420f83fd15de113c15c80e701ca03fc088819081f3000429b808b106606dc02b8a0b001a208c02c8851011a35c406d8691023e009c41280c9109a01fc20684b5083e03e424c81a905f6148c59789ab01ca1f4441b825101621cdc42080a3104d047e000853700b221440458833001a208c1248241046a210441b88390112069c59740f5800214dc02c88510d22022c419800d10462c6441b81a7023e03d41248235108220e40448b2e823f000429b805910a21a4406d8dd081eb000429b808b10660034411805910a21a440468d71163220dc0d38513086a125421980db00ae282c3e88a2f14562b3c3bc8a9b0b8a10f421b8595010a107c0138061081a2094237811f107206dc07a824b165e210410e82b917cd047e0838c351062144441541018b4229a203fc0010a6e01fc41280ef800214dc0468d71001a0b2203fc4ab0952129c25685370002213406d808b10660164428800d1046131c429869101de20b407c82fb02022104124807f107206dc4d5801700f608446568a4109ee20f429082c714fa2a2a03fc0010a6e0164428800d1046213425684a90956131c4298691094e03bc045883301f20bec0808841049220b40cb819503fe206c03183871532080c03f8745086229ec11c8676820314dc000882d011620cc06d805910a200344118197032a040441e80ff036e20e411a8063166a1d143a38a7b152e148c29085c5099e116436640ff800214dc045883300b2214400688231356005c12e825101fd04060008537011620cc02c8851001a208c0dc8c6d164a09d407fc07f106e10c458c867681f3000429b808b1066015c53b883b0bc60364309883d05720b4c0dc82b516c62102077c0010a6e0164428869100ae29dc077884101f220ec1698a8c81f3000429b805910a200344118249011620cc06d808d0a2606a417d8c0b104e134c29187d10e6e2b3c05185c5106e1654597883913fe21242188079092a11ba077c0010a6e01644288691011620cc06d800d1046015c53b830116d22ecc0b88839107a08d406c883b1816209c26985230fa21d0c1c982d5026201e409c40d98bc6036206dc0010a6e022c419805910a20034411805714ee04f40b2815b029e058442088271062209418080c11816296c41d884d098e12ac4298bb30d22178c41e80d98582184a046c00d000214dc411808d097a213c07f80010a6e0164428800d1046022c419856701de0234261885301b607dc4208aed106e090425e884f0d2203e409884310cee036439c8a7b1ba103e6000853700b221440068823011620cc2b380ef011a130c42980db03ee2104576883704822d4c41c84bd109e1a4422883930b4204043a28747007e29ec54b88270a42170c27a84f710b220ac418836d075e1a7c0b583f681b7000429b808d097a213c02c88510986214c348800d104603e465680db107208d41c9811f0e8a20b453d814f1b01036e07780010a6e022c4198567036e07340d480db1075047e07c8cad01de000429b808d097a213c02c88510986214c348808b1066159c0068823046a047c41b81a715da073442081651b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143e06783bb0a1e1f4c3014803836e01bc00b47eb8aca290a3f4c4ff0fcb16bc03d8b328c07180c1dd82b48fc305bc09a47dd8d262ffa3eac79d0fd9161e5ec869b0b0d12560ba8269160d124e24a8431092514be1d0813881f30b5c11d819d01f113a635b84e90a5d1afe27f86be80ff106c03f408b8482022a3e9c00f02711ee61c081b504111ed656787b0855b106c03884ff002e0ab425d47b1845e27f218fc31f05091df60c48b6f0ea91dee2858b4a8ed710c443c4769940a30a2006c5e9060600323b2c0d318d919e633c87e08d7f1afc23b853282ab14340b881548ec712fc696475f8d260b1c308475d8ace07321d9c139026a026c07983a1076511d623a8a908eb3032465c80e105ee02da3aac4ff098214ca2ebcbd90bad1d4e27f84bf030611e4299475185be1f5224ec691094612743098aa51a891d3626185631005000600087b48e9700043d846c980021b22363c0010d8d000e00080028d9700043654539800214e20ebc00103ad1d16000894e8e8300044a6473f800223d239ec00111b51cee00088dc8e7300044ae47378002254239ac00111251cce00088948e6300044564723800226da38cc00113251c4600089588e1b000444f470b800226ea37bc00111491b9e000895e8dc700044de46e180022462366c00112611b0600089208d630004494467780022362339c001122d19b600088e28cd7000444d466980022672333c0011275198e00088d48caf00044694655800222d2326c00112c9191e00088aa8c8b00044f146438002276a320c001134518de00089c28c6b0004466463380022582317c001114d18a600089de8c4b00044d8461f800227b230dc00110c91866000886c8bff000443d45f18002218a2f5c00110ed1786000886e8bb3000443445d38002220a2e7c00111091726000887e8b87000443e427d800209f22d9c001117d167e000891c8b3b000444c458d800224322c4c00110cd15f600088b28af7000447b4569800223fa2a1c001122514fe000890a8a6f000447c453580022412293c0011119149600088fa8a23000446b4509800223f2283c0011201141600089108a07000448444eb8002243a270c001138912ce00089e4895f00044fb447d800227ca236c001131d1186000892e88bb00044fd444f80022642226c001110d112e00089dc889300044fc4443800227ba220c001134d10f60008966886f00044e3442b800222ba213c00113e9103600088ce880f00044c643f9800227c21fac00113c10fae000888087cb00044c143e1800227021eec00112f90f6e00088ba87b3000449b43c7800225a21e1c00112e50ede000897a876b00044bb43af800225ba1d6c00112f10eae00089428747000448a439f800222da1cec00111210e6e00089388733000449a4393800221aa1c8c00112950e3e000894686ff000449f437d800225221bdc00111d50dbe00088de86db00044764369800222c21b0c00111c10d6600088ee86af0004473433d8002222a19cc00111e50cde00088f08667000445e432f800222e2196c00111a10ca600088ca864f000446243238002230218cc00111110c5e0008962862b00044a942f980022552178c00111510b8e000889685b7000443042d5800224f2167c00113650b2600088c2857b00044d442af800226b2152c00112d90a8600089b4853f00044dc428f80022392146c00113010a2e00089028513000444e4281800221d213bc00112ad09d6000899484e300044d74265800225d2126c00113cd08b60008944843f00044c4421d8002276210dc0011191085e00089d4842700044c342118002228a107c0011349082e0008996840700044cd4201800225aa0ffc00110e507de000891e83e300044bf41ed800226820f5c001126507a6000892683cf000449141e58002246a0f1c001111d076e000892a83b3000449641c98002267a0d6c00113ad066600089ea832f00044df41958002262a0c9c00113d106460008870831f0004104820b044a075a0bcc5a309ea1e720b5c5df0d122aba09bc5690d4204ce2fe8307181d04b634084cf09f2054428f412b87121694104411f971e1ffc30740e38162059c07140f9947a0702077c6690cde0e8c31b40c382f21424629408d8162288a045c03f010902260b5813680ff01ec00b4077818201e400b405982ce030a02bc5e305a62b72006c565023e1ac419d400180ae29dc29b800100b22144045883300fe214c00682b90112210434980ef0c26209417d883b0bc62132006c08d1ae214dc000800d104601dc1be40a386ce199a03bc0010a6e028c4208077109e022c41980eb831603242608a5a8147000429b805910a201fc4298077109e022c419800d1046092434980ef104a04ac416814d01d620e40db89ab049620dc58c8677086232b403280c90982039c0bf8827007e28d405140eb801a000429b8823029a0164428807f10a61a4c12480f9109210c433b806301d61d143a38ae3152e33b4042412b82e6030457f40eb832e06540318af481b706dc12889aa80ff000429b8077109e022c419805910a2159425f807f108203ac096882b023a1a0406d8828823b1abc58f40db800214dc03b884f011620cc2b280eb025a20ac02c885101b620dc0d381d1049620e42cf800d104601fc4208249032e06541c482050e861dd425f808d1ae2) (ReplayFast.packedGroup 6 0x2860ab80a08b1f015412f858f0da91bce3798b8680971a5451786d70096148a44cc49d1a09187630e854e912f06bc5bc4895836607043948a97111d224e24d829091232b3c447c5990b89223624f8a6691171a3c2688a7f07a9123e260848f031234d21e6ca1f0799222611e814d0795221e2f18613100e20043c88a49083e128453344d9815e068c2f18bbb0c25028602284d9014228a45e8488594762e62441c2550b7122062b9887f982a1fbc2df487d8b361564103459186d6164243dc4f30a3921e61128bc090970bac52e426184c2212a37fc6950dfd03ee0a880fa8c1719f430544978bc6125a156c0d3055921de3438d028feb131c3fa4415882a354243ac22b168921ce1638c4e8133159404c4871858e352a41dc4ad19dd1f8e26087e28fb713043ed48238ac2208a301c55d1075034606886028fd311dc3f444e988321d920c2c18509d103060608cda90df12145b0486d83022cfa15bc581056d21ae2b28c4690d306146bb486384ba33a22b5c26f17791236246856a901f02c440744d58ae6135460a4853898a0382420c3d3149a0a8a214cbd701b1105e2af84c5153a10a420b8ca084b3158412c460d859a1832411c26b023507be34381ee8e071604516460d8cf617dc30646ff82ca08e41c08a88892f02a416c8702878710d421940018786000410d447f8832102457b4471883210242b640018002214c2ff43c388fe08742ff8001042200742ff8001078611c40648203055e131400d88e9060207a2238c211107a131424b843108e21c2a24bc419108210ca238c249007a10cc20d80c91522119c23184710976085c2f981650d2e125c37a8a970b8e10e45178522892f032420d8017035e125c37f80d5010a006c0f4881918da1ce41098063057602f441148419a16210222ac5c508aa300a41fc4190fa51aee1c082a2818701e4061447f8bfe00044318211107e11fc41e409984d61aec04c486784d60c044d548658602288a431c5ff000220fc385842d185211cc42a486183720bbc0e7485b8a1a315c42cc4bb02720e9c30248578036084242ac83d0421214e00c821090a3131c3f5c6010fd500462d586a900211afe26086be89931ae4264484f947e2e1a41fc83f000217fc219841b0422006400e884f04361314157484f803a2a4415747638d4e1d8a426c3d50ee61d3c0038290909328ac5c348458032086a421cc330bf60e145ba4841803607a241fc5ff0002084466b883d803a0aba41dc5810d5a176a3ebc26d0ba91eae5b786b910551e16112838907a22dcc5f747638b560042332c56515d5135e1338b6a897b13fc3b144018cca1812097c18919010006097841b00e2114421885ff0786125c3d5870b0dfe1e143eb81e90eca084c25e840109ae2f645b7821d042e20ec32182c10d22000440388090f222b3c53d841f0042104c2aa85590436154c40c80c90b7e1ce421c8577024e148c1d58203027a321c18080b7157500066518000907717fc25e87d703d220e441ac0c90b41135e0978431097a17fc38580710fae07a420d8765106a08742b0826d013606b426b8021043605ec66e44d784da026c20082130786190c16084d71073008410d44d7827a20540bd818904060dec10b84d70d2a20de6678522906b12f409785ff00e21f5c0f4841b0eca084c24b86ff0786008410d881901921ce42d080170c8606bc16081ad0bf2166c0938203030e2eda093c693070208cc2e287f10fda2b3c3ad8ac50eea0a9c10483d3024e02f2419c5550ab20a9a25ec12f00e21f5c0f4841b0eca084c3d5878508a20abc2088b710ace209c5488ad51656190c25384bd098a15140d68b031666085c10d87390b2a20cc10e8691152920ce136881f013607441f783088faf04bc2ff87a188361e845b887468f43008c1578a91098a063e00f821a825f17fc0978433031e086c3b4cce70e8f008c157472f8b32091434b85c4831f17fc00f812e818f0bcc0638b97031e0392097c769025e07a22d0c4c7130a2ca40c7c17b016d04be61484330bfe0f0c10d80c91062080c097822104da094c12f821d0e720eac2d08341031e140c0b789850c8606b441b8ce7055e1c6e2e287f70f2620b20c7cc290b421eac0648387031e085c260818914de371c32182b9106e2b641e6418f870e01a42d0815109ee1a5c1e887750e861e941048559000104be61484331062080c3d9872f0fae06bc0db8cab03721ce40d6813d02f606240b782130b4e339c1bd82170a060e0c15784f700d2103c3d287a10e361d1c09780ed031d1f5e6148433019220c410183c3106605ec0c4816f016e0dec10b85030fae190c2638b288faf1a5416984f713560bbc10983830fad20ce61487b30e5e1eac0648433160e2614030806d00de190c281873905a60e1c4d582ef042620cc41b88350eea1dcc00087430eb617e42d381b5031e09ec15148378d2a19f43498217089608742608b6f1a6920d616987dd079e08741a18a4b06f520ce219814302a20dec10b8b6f178920c61348187060220be65589aa8ed317fc3b481e913a220ba3f5c1b90fd520be01082ae905b103c601482b8b0620a6136881e87430d1434783ce81130e8404448278986365a412c1bd002d208e1c0823114e5206e1c2868314e52066064807f836e01fa40bc30104ba0fca40ac26f13a51f4e25e8b7d1521)) (q (ReplayFast.packedGroup 6 0x33f42fa88010c1103f64a58031129a03f4198c01903c503f63b1843103ce133c20281db014e106c5ec8071087607ac2fa867b000a0084360855f0f8611d459585450a9212b425380170fca11bc0de86730b2a03f446181f702c605ac1c486cd06620d0c11082670b960f4c1d1876f1146283c370865b06e61c3e316864a86870e2404d8097022604540b480510c9e15ec1d1862d09f2089432e4331816619dc387833106560d0c2cf8c790dc103f633d843103ce133c20280a704de046c57386cd01fa15ea4a6c01f0061252e018876312961954194841b0fa6220a4a5c0310ec6106c00f86b10fa600843604949865a007c23049478032006c32a44218cd2108413a476388661d8c32a8cd711051d8e01087630865251666b8ca7051d220e01182c890470084312478186920f323b1ccd70a53007c36044df99ae345c251c2710697008c3584031806217fa0f7c26b05ea074205fcb0315e22c243eb40318f020fac2e985c90be20d2c26f8431083600c40f785610d9217ac0ff86f9099e0b7c34a823911061f3c140870514ee2a7459586130e3a128c30c8d490dfe08c407d80be83df10c42b0826b104605842f585cf0d0e177c0f787cf14ee14a430940318be21d8c21881bf0d8e17ac0ff86db110600c24a0c7010e0a1d5c507877310e2196c1e7830d04f9220e26783ff11051d8e411826b086217ac16d85cf099e2f6434385df15ce362c0088589032211343068aa51b71137e098843309be0b6c12184768a530ae416c81d10352178226fc4330b06158466b8d3f15e20a040ff8671081e0b7c0b18aef1106107c24d8d3086970d2c26f841b0b861f4c23b44df8866170c2108477804e0a021a5c34b0b860b6c1c5c47709fe106c218856104da01c43b1809b012e1d940c1805f0c0a069c2c28259039614a400984ba869725042b084330b06170c16d81ff15e22efc13682df0ce21acc35387d716ce21bc2e7844d0b72162430d84df0f4e05241c580a5069600dc3874941927e170c57d82da927f10cc69285c28f031e042ff443b8b5610ea49cc13d01ad1e062e98939128224fc2ec83eb0262106c2e485f105c21b240ff89430f021a5416d8bd900e200ac14084110abe2ce425684a7002e11bc0d785950b561f7c2fa844c927f24fc2f849418b9217c44a081310bb20fac012841b05c21b242e181ff05b61e0427f87e908ee01c430c846f036216542d5844d0cfa17d43ef802b082125062f884510b8610cc1f585d9084224ea49cc5c90be224e449f81310bb20b841f58941128700942f848598a1a21624a0c4310bd60b6c267826f17b2004422685f50cf618444048a7b1b722b9c2c4493f87d6176421685eb19ae24ee0158280927324e421681310b860fac2ec893b127b009416d493b84de01c457c49398b8617ac1f584211a2e0a04246c02705b511a62b08bd908ea123423485450fad24de3488a70926b16645c88c2486df30941b749338ae221aa498cba700ad222e1a2888a925f17f43528d2a925b053c2c6492b85ae2a3a494c5e30e65249e35085b8924708a41cf40d181a20a2a490c68b0a45120e1838482923f0624618490d8b46243248ec5f9171d246e2ef85e307b91f1e3e385c48ab7156c5c788070f16307a48cc49f083d21f6562887c922f2bbc55a491582ca2bbc0428ccf0dde148c53b8aca8cbf283c32f44f18bfa1a8c310852b0bd213c2489c15709a63512488cab10b7d220e16f86951105243e26786971b66058c16f8aef199e236c018490d8bea2e3a485c3ff0d261e3a3fec5df0ff91ae627f84bf0d72180c484c52b0ea613c2483c4bf0d7a159431549038a1a01f2409c59b19f51d06409874088f313fc25f8479120524162bb839e85a30b4416282a519d60a32481c6bd031a14ca039c07318a9240633180ff0cad23fe0b088e091fb29ec47048fb82c61a5416f88fa82bf057c0b186f691f7148c6668a0c91db165c5b286788eab0ffc47646bf83161afa264c4c908ee1ae43aa44c988ee13fc0bf84f1099123e635c877c81d303a408c43a5898a0e9247bc3050602118247ac69f1b9123ce2f1860e91e3148c3e88791159e2aca477c24507fe1a4c16e878e8fe7154c2aa87f291db133c53848eb82a213f2473c05706b223961da88e385f60232470c4cf1a89237e17d82ef078d23760ae8bda91b71f443e78acf14ee236a3d7c5e501521eba46dc24505ba17142a88bf091b318442ab81c091af19ac119873491ab15cc2bb874091a715dc1cc48d18b3608bc5bd48cf81ae2a1c082478586921e12466c24504e9232e2b986568a371f4428d48c982ae2f6a462c5b1077a19ba239c4730abe1092461c8c306460b840fb48c385be0b7432a48c18d2a1a440f648ab8d621a540fb4883999e36ca241c565097e120c35c85831156174440f85fd110522fe0328b86811b05ec04646f3911e019c37948bd8fee29ec57188bb8a42116c5c340e3847a2faa062c0c501c522e60ad88a4916f158442348b584d206041fd436585320a541b280b28c4f158c261862691672bbc667841f174e2b32458c45b0a4122be3fb87f114f629dc56685fe915b22443e848ab9a5230fa454c17f09e1229e05d82a6914b02ac5a648a38682136244fc1a91b592276348861291371a4444787c795c2184a242c4e50d6e121236ac34f09b11216242818d0f8d) (ReplayFast.packedGroup 6 0x89405d881a8227004406e84310c0e044c234832681bb11ec20d8071087609b404b8765013610c40bd80dd00be256c3024113880a004423d826d00e2026c04b8259027a106c21d87650ac210c4303838b0c0a0374234832306660ca433185f7058e133c41b82c90f862cac2a4854516060744414832f06121b0c4a887d9022a05a4089839f0afa193c11284f90c5a21ca06ec47b04da01c404b809b0ac2106c21880c902f6017c26b885d08d6037208dc5610d5a17a42c082b70206071419d87c08217006431a40118216026413585610236106c21882190d4e0d3c0f781d10cea0bac36a873305c60a2418c86470e1a1cc42f18a9d0fa6101426d80110dee1b3c21588010c191b5621886d50df7006419346d581321b5436bc01906591b561358561023602641a781d1057207bc33a803d080a1b5426d85df0d9e1eb440086bb0ce2040c2b887988dab09ac2b0811b0032195a1a7c561083615340d381a90a8e040c338847305920a8439182d5054a0d3c16c84d88d77246c30946a784321a2600e8021063119d605380af07b50866085809904d6158408d8301082e22dc4308aed0352151c08186710cea007415082d5051a1c8c10c82a48ceb191c1ce82e30e621ccc10cc2c10da9042e0858417043218c6335801d04e9086608584170432174631783bf803a189210cc10b1032105c064856108620864263830710a2256c09b89850f8204f426483bf0806007437b870d073a10ac39884cf009219d43cf43bf88620a2415e827104ee0b54146829f0e46101401e84cf0702038e33a857901c61e5c3bc42198216105c2b082a704320efc00e85ab8572191c16982c70e66338417143cf858e087a1dfc2b905420b4c16382a519c20a32153c0c90ac2106c27f84c109760a9c30281b905de032c0e680e502fe31d2153c4c109fe2efc21886a70b5634d429587031151086608584170432100c40c80c901aa106c2288431003a191c37b870d0d2a133c66788dd0a32148c19e84f3027a0544293807700f204e409a81af03720ddc07882e3077e17e43298bf109fa1ffc3e287570df602f415342199032106c2188289057a09c41508277099e08c437f80fb051a0a2c0dc80768217042c0fc82190623252416442198abe07e620d81f8821715840858319065a0c8c10c82b905a60b1c1ed8ce1066508662188327007a101420d821906521f4c186c01d0591086621883270c6a158434a84cf02ca08e43e88ccf14561b4c1648571153a086419782310dfe0214199806109d1042e085827d8032191a085c10b05be057a085c10b02bf0064335410b8ac2106c344855f153a11cc2a2810b0ce21a5433e85d10b560932085c6890abe158420d8a9d16561c74239854502be042c2d5843b0baa1c0c03c822104fa1de41e980190e6a0e1c293427d945e1b5c309849b0bbe1aea085c5850d12157c2b0843108362a74595871d08e615142a483fd02be029c00c842b0dee1c3439a85f5099e0e240b5810b044229e2085c7310b0a16941c485f508362a4425384ad1656029c0e58c8b03a206bc0dc830905c60a1c18680d70176149c085865b103a283c3ad876f10e20f4c1e78279044a0cac14d839d03fa02cc084810d0269042e293828708a210c4316827d044a0e741b881fd0c9e016c08a810b026909f62d2838907a621043ba87430256081403583110dca1d2413e430d8e021c144a08757141e1dcc3a488710cb60f3c408830d0c611aee29184b28d13106c3e9855e8bef19c433e8689103e160422e4585803218ba234c0a70b0e106c218856104da2f64038838b0876026c04b8765027a09644a580210b0a11a42128b2b094e15142a48b0303a2072c5998829061206bc2ca86710d8625443ec8115021a044c327829b0c5a09e435d838f0392110c0ca86330bee255a35dc10d02260a6c13c8169027a1a1c4a989590d761f2c3ff86130936253c3b088210e8a36e432d83890a491d163a2843d089e0e044aa46bb8eae283c35d88710cb60e2418a4959849a087c373822d12af0e144aac2251081254e1058669088207c417c8507099e0e5c6dc8a110cb5254605984ef00be0dc432781f514260a6a4a7c169021a044c14d82790d7636e443885688d7710f435d844e8d0f17e42fa844e8b0b158420582bd04ea09c420284cf0d2a05ac3918cf5054a0c24451885d05a9096621885610302017c2c2825907de2bb22c3c1310866090c343832d0592161c4a4c01d0631161e2198d3f064625243c888070b0e0ae416386fd03720cca4a4c82d0c69161e5ec882b0ce209b431a87fd0c22195c2fa85870cc51a1e21982430d0e25244a6c0210541252621982430abe25244a5c2b905be0b3437e81b903e125264a48bd9086609b405385830ac2008413882750016252c631872309a205aa4a5cbd9105619c42b08b0318fa06a4442494997b210cc41586710b0615843eb8513017e1a9c0d481a70b72023c15c80210842221615288a305a91a1e2198d3f0abf00640108288868700c407e821b003e07a207ec0fd0062076400f840c81fb00c44a4894b00621d8c20d843101fa195431a8327080a001c011801b05920c6454e855f08ea01c425684a70876005c3f28663035e0cbc2fa867b0686230c1918611045622121a1c26f0685172e2fa867b0c110d0e31a811b0022195c33186870bbe))) (q (q (ReplayFast.packedGroup 6 0xadc3b1843319ae121c043813100a62f1465f87a7012a0884030802305420a2c13b82dd0b4e06c41c38b0b1731067e008843319ae067c19fc0230c49067e0088433056e335c043858309be067c01182a1051e1a5416e8c2500961f3c3948a7717e21ff42ab85f50e462e6414f822104561a6c2eb85ad04ed067e00882b70ec610cc66b8487010e014c5e2833f0f4e099c01182a104ee0b540cf887489bf00442198cd7010e05740a8833f00460a3a19fc011056e10cc66b848700a632fc011828a86270454360416d80360a220acc28b0bbe182a0a6c159029a0a3c0b6828a856305940b18318810f00442198087056207dc01184208563021c008843309be0ada137c02304e9088e07080e705fe02da043c01108660adc66b808701db09d401181f6810f00442198cd7090e04c46a0826f0ec6274c0648ce5030e0184007806d16ba2d6c01b8581128a0a84360862504ee0a2c16a84d30156169c0d884f7028a088c0438b9905720b2c16b800b01ce0a3415284ab05660ac42b582b504f21c643918377067e075407683130bbe1eb43b340878e4e1c7c38a8a7b158a041428e8087041116064088011026210cc243876304de274c036806119ca103c01186730af6169c27b8bcf1805151e00d81f68993078c011828888f717a457942f38aba293a15bc0110ec6328408dc1150bed02b627a8043900e1f442e5867b09361462008c011086217ac056841b0086209c23d801108620a0408d85c311f21ae42f8826d0056176208dc011099207fc056841b0086209c14083ff0862102c2ae82f301ba09b408d85f1185a173c2f085e501520ada179c0110086106c05688270502176417980e2899302b420d8043104e00441408099197a11de2ec80e3805617c2021c011086217ac056801108620b6c02185c301c607e42058281023613241fbc0270be1038e00882db0bb2250c00883f68087004405680430be207e423b40438022151c0ff8165099e02b4218841708160a041ff80290bb220644ad8137023618641c9844d0b9e0e2402180e28a8f02b400880990bb2250c00880ad013217641fbc417063f00a414040ad802210c42f580110b7600c405680c9083601c400b81af0b9203743a485c30bb211ec21d88150102114426786cb0ba607fc22686e505ba1a542fa84a50c2204f40a88807013601ac3a1822104b604ac30c40ad802210c42f580110b7600c420b85c905b60a042e983ff015a07fc01485d90ac20a9c2e184cf0d2a059441b829785720a0e16982c7020717846708190815b00442e4841705020ffc35f85c3099e02b414186cf005220042ec85cb0ac2211c135844d0a8e1aa408142838d7e004421885dd0bc6177c2f085cf05ee0d9c35a85810ca2192c277817d01620fdc14b8283063d02b600884170502027c01485d90ac22194423817d0352186c05685e0856f136c347816314e10aae2ee83648023004415b82ab0fd21894408c02303b51fa620d85bb082e209c1a147c3803e18d2155c2b70022106c2dd82ab0686209c3e187e58d821f8601086548f870adc20d80110b760aac1a1879f904e1d8601185af803e0b22155c2b700e2106c23d843b002210c40648417102a0bcc3a485af0d82079c23081f7115607ac35884030bea133c002800705561294291875510ee0ae416982c70fa21f343e585dd0d9a1b840f28791142a283c2c08bdf158e107c33b84ef0ce6154c08283890cb60cac316864e85571d24358847b00e220540fb80c90836005c09e815d02a2026c04a86770af6096c28687e1018206f408482ab144516be00882b70e920bcc20b8071083611ec21d8023053e0a8413885f50b5d1d2603880c90836005c3f482ad037916be15b847b00e2205420b8275083610ec14f801105e60a8433e82dd08620af40648017035e133c5f8880710121c9453d8b99044208ac04d8277027a21ec3f242f380e2032420d801708f610c4263855d0e9205ec06381bd0b5e1e9c26b805e818f131c1798601148a031a156c0c909820ab46e3474981362e5c12d81bc8e8b006c31746ad82c2059419142b780220adc356870383c61b5600f83188d5b00444a346a78032195233ac01d0c1b157c18c40c5898e032420d813d02ba054419e85270a1a01e409c813509760ddc07885f30c02167417181b305860a8c13d873305fe0312270c431099e134427042b7882e004415b85f78512006c36044a58bea19ec554446b80361c32234c50d18990e86064841b0af614341a7cbf700f204e41d3882486771ac4175c01b0ded0ade0088115803a045212cc64702ca190208ac02303c5044e00e866a8023044c00880dd0836045441388230c690456089801101ba18d423481988227004406e847b04da01c404d809704b200dc09e841b08761d942188113104e045415e821980420c9a08ac56104da30b4218840b08f6180c35c8405022a09d4164828d0e460a7c13880a7058a0e1426d82a5074217942528776822b11ec13684310d7204540e2c0210651045623d826d0c06008426784050646198c32b86830a461f443e780070da61eb42b885e510d60f6a089c1130022037423d826d00e2026c04b8259027a106c21d87650ac210c4320838b089211b4322832d0bf60b1401082a10f862cac2a48545160607440e588290c9a0c240d786c312a21f640b483910a0a) (ReplayFast.packedGroup 6 0x19140d482c704c3228c132414d985a168204ec011080600ec04384331496073c243882b0ce202740a682b905f609841da83590332178c0ae88a484c3100c130835d0672134c0ae80ab068e30940228a2886bb100c4518ccf06dd098639e8391199e30920e7c48700aa09820a6c09d080600440438561007609b443084331496121c41586710b0604c437e885d03a2023c0d7800f195606a46318097027a00dc0a683b506b2066430f80af0e2d05360e78403029a001c1ae864d076e12bc112888a86bb21dc45183dc839f057c23682bb076d057e16982c7078d05360e7873d0f96309204ec0110806021c2b0803b04da21842198a4b0b06121c3eb882b1a7e072433681f10c82027426980ab0bf20ae417d8cc90bc6080201dc0110866021c121803b066a021c008815f0077108401d80110866021c121835d051209c40a68483054105360088433010e090c5df845f05aa08f40a6856b05720bbc17d828d054a02bc2f181a30682213414886710e9e31ac3b9887904ed15ae00881310866021c1218bbf08be0b5411e84c10c4a03242b0808f01ce039413b817f02e6019c2d3828f016e0a2c1a381a9070e07340d781b904120a343a182c70eea22221aec03b010e0044219801d0dee0d74241864686bb004400e8433010e00ec37b8bbf08be0e74317842106ba0ae417782fb05c61ccc2fc80af0bc6068c1a08bbb0c1d0d76008801d0866021c01d86f7177e117c1ce84c108060324210858301ce039409e817f013e0cf405b80450e2e1cc427286b30bde14ac32486510a020d7431c445f8ac2160c56d44218076117c00e80110866021c12184211a4a09c222fc03b010e0044219866b1a4a1bda113c087002210cc3208d250c8900ee0088433010e090c01d8227066b0a2400c82c884b700743174227802200ec043815f8866090c33a40d182be0c8a01dc0110866021c12185d10076021c00884330486158409882270512059406882a1026e131c183885112b60a7c3e0808f051a0b5434184f50bf61c8c3c2827681a3021c008843304861584098869501a209dc047871d05720bec0d3888481a31a540b280670b4e08c45c386eb0dea2b1451787b902521484146829f09ee06e417780d0844f00ec0438011019215840988227026e131c183885112b626143e0808f027a007439a839d05c610ac398868309ea17ec3c242278076021c2b0825b044e023c38e82b905f6069c00e8647073a1ccc34a88a284b70044098840f080600ec04380c90ac2088400e86470d2a107c3c887750fa2201c6128057067a1ccc0d482fb1816073429381b902a22e141714227802204c4207803b010e1584430801d0c8e0b8c39a86950bf20b1c0da85a70fbd050e0a1839d04620e620a1c23d044a1cd201dc087002210cc12185d1010e0044219824300760264318403b810e0044064843304861584098814305120a8413a826b060222dc4338d8b15da2d4c0cd81a9035e003c14682d504ee0a94474803b00ce169c11380af0bc60b04253825b020e0214145813d18be14bc14f87190cf60ade19a84d884b71bac37686ef158a292453b82090522184c1bb832b1b4d050e043814304b60044098840f0806021c2b08861003a191c17187350bf206d42d387bb083d096e04381b710ce044a0e7c40f07220e641cd85a71239050e1358112813b165433880110262103c0438561011e073c2dc81af0d5219040f885f90ab5021e00884330b060adc2438cd70286027436080870d62247c3f04087802210cc15b8cd7013a1b040a180870fc200442198cd702621b040ed840f0aba121c06381e50ad6088412d86730b4e16040b7857b09ee01a422f458183b6169c26380c90446014c65f80950af6018427b845f88be13ea2b5c0110262157406381e50866076c2438583178a17542ed86770b2a19c43508c2503d61f2c27a85fb070a1b6204ec09d002210cc66b876089bf121c1338cc2813b00442198cd7067e00442198583056e121c0a1891f19ae02741e5c02304e1027600881430aba0adc063843319ae121c0438023051a06cc161809d027a05bc0bd828b051e0e0c26f86d1079513ee03487b88797004421984870b060f4c1e58671068e176c13382d489bf08dc115815985aa2e9413b409d802204c42ae80c70866335c14682c30366131c064848704462f0c04e855700a62f141528277197e025413385a707020a2c03082d5041205441a0874318c1050e0088433056e335c243808702621d8c064814303b61184360840302b21ac40c4848f0982371c699855703d631fc15c86cd0ce619f42fa83890af61ff427d87ff033f283c5f74159802204c40ed843319ae1b0420784870d2a107c3c887750fa2201c61280570cee1b840bd8053178a02342ab8cbf04420ae43398abf0af5050e00882b70ec603242198cd7090e021c098819f09be050c0cc86250c520b742018189091e13046998557088631fc070861f0c6619f41c4858d013e177c3fe85a909f62abc1e687ff0c7a197a0a1c0110866021c15b84870ec6067c26f8cd70286008c150827105ba062424784c11a660a7c63f81590e45137e11b822b013a06243738ba50459050e0cf8011056e1d8c2198cd7010e04f426f802304e20a3c260814318fe0a2a2abc06f04b6026a04ec221046e08ac04e809b00aa01bc1cc44df8022)) (q (ReplayFast.packedGroup 6 0x12b4253814388d22fdc412413780e2133c202813d0d22007c00282c906462dc404d822104c624143cd411f80361b5208cc6ad0cd503ee067890281d30b240b08288819b04f402581310836144c20e84cb004607dc32a81610296078c2bd8071019e01cc42c40a1865a05843234087827a053c35681610afa323c197404b8262012c0ed80230c4a02643a2404f925a18ba025c1310192106c21885130022012c027808703b2079c360846103ee1a4420284cf098a02646a28a9103c61f443e787cd08c600f453b8c390da613542f985710aee1b34308860907460dac15c85dd197223a40be81ab09de016c14a81190142193a043c1310096013c20d84310022021c04c82cf057a0a8434884cf1a8a1f443e78acf14ee204c13b8c9f051a0b2c5404087810e006c32340c7850a028619281fa810f04c420d804b009e05b421884c51522119423385130022006c0058005000e0bc4386866b10ee1a4447084cf0e6229c43e885dd0bc62b3c3698733102615c42bb880f06ce1cd41ce84ef01d1013e0648431002204f402781d903ce1b0423081f70d22101426788531972027c15c82f7155e178c370404f827a032420d84310022013c038801701320b3c15e827505421a4420284cf010e001c1458145051e203c15282d70bc62aba04cc41b098a11d2043c15508d206f2027c13d0192106c2188087009e1a440b684c510a632e4548809f0572118c2338c39002e06bc2f98611100e1c945cc82470e1a19ac20284cf05ee24a4557404f827a032420d86470c820a840a784c50a0a01e40274087827a032420d801103da0b3c17884c5029e2a442758467009f317c42c404b826210c4008841d080615bc20581150096008c0ec81e708c2133c47080070f9a0014022404b8862107420580110ade100c09e802303b2079c23081f7099e1a440028007008a1e343f78c030742154c0a285bf0cee15dc43683a2808b00440ec8c150d9e15c42bb85dd0bc60e8c2a781ab0dc100fe2da8b32807705e43e58128806306a417d81d0802300ec2dd8045006200fc008843305e60a02022c03f007600446508280807f00ec00884330b0601142e18bbf007e012c16d87ab123e11da025c03b07ee004401d8433008a170c01f80290906176201fc011007601142e18bbf086616ec01885d3019200fc16d8d170312123c6e381ff09be155c699844d05720e4c30c85cf0cfa0e2411285df0f0100fe0088131007617242e985bb006201142e18bbf081e10cc01485d90ac224fc22f81ff072608f414b803f05de0bec0c885e10bf2178c1a0860f100e20043a187911492107c250829103361c7430c80670b4e1ee201fc011026200ec2198bbf08be0e4c11e84c10192039c047813d02fe05cc30c861b0b12019c1a3803f070e294c0424045802210cc2c18131007617242dd8045006217c42ae804b05b6121c6a081ff02c6013c2ec882b04da1f5c0e786710d4230b42ca85b9072611342f08557068213d463788430321013e01d804501c5012e01d83f7008b00ec36386db01aa013c2ec80450ba6012c040802c808b0044098803b0b92026409b84c7060e21440ff844d008a064434184f50b460e142fd8a3080970044098803b05b6013c2ec85c9081e021c0ff81650d2a012c15c82fb15de1784498841e80970044098803b0b92103c02785d9010e07fc34a82db02ca1584064885d011e0e4c0a1861900ce0a0c48a804b007e1de430d83d5157e0d042c48c0b0bc1021e2b08011026200ec2e4826b0602211c4338d8b16a606a40d781910c3217842fc85a70bc60b0408f404f802204c401d85c9081e10cc01482db010e07fc02782b90142174c2ae80c705fe06442f081b3019a0e4c11b819d03821c9c39087931492107c250888c819b1574243858304ce2e9426b89270bb5028602782b9002204c401d85c9081e00a416d808703fe10cc243869501420e4c44385e105ce06440d985f90fbe2fc42d384591012186453d8557027a1482027c011026200ec2e4840f00520b6c04381ff01921b1c36f842d019a174c2ae84c7018e01143e080e701ca06443e68a2f0b9e04f40bd809f058628543bc868f0c36349c5f1804e819b0044098803b0b92103c01482db010e07fc06482dd0d2a02841c988870bc22f7c30d8c2502ba2bbc66740a185ba004421984870076099c26f8bb9174a05bc30d86190b12134c11580fa810f00442198487026200ec2e48ca719ca205430d861900c201b426985a70b1213dc0a287a50a3501162ae803b002204c43e085cf019a11343508b268077004409884330b06021c2b082430076121c69f882b04da1f5c3388595039e01142c387ab0c061a8461685b91aca155c029813d18de098413a82c9051e0b541388723053e0d1c27a80a084c3071404e82610693008431a426180420ccc1cf86570cc60f6c1a484f5108502760108322808b004421980870076073c243882b0ce234fc12180c91496027416a8275051e02ac1a38045044e09c43f180b7025d089e269815d1452309204ec011010e158401d826d019205342198a4b039e121c41586711a7e02741ae82b905f602dc113812f045a09843224227810e00442b0803b086634fc1368487105619c40e780c9029a02741ae82fb0572292c33682270cce08041a684d886bb03240a688611b8e0744334821f045a) (q (ReplayFast.packedGroup 6 0x26c336803708c6051428380c10f7e03cc18d832103ea15c443f41098092073a078c0a3103203e417c84310416133c202813d0d2203240a7815b007a08d4283866d039e1e6c687850d00f21efc3338571041e03c40d3837503ba00740fd82750212214a07cc13d1032032420d84310602219452d8cb1013e129c07c807104d231b453a80370286321c407819b057a09dc2028206833710c4201819b040e0f941bf83af04522722103c691099e073c1ec839b0bc60b0455741cf8aee08a43cd419b88621c441cc8737099e15dc2f18cae82870c0402f80b7034e2bb41b188170a7a14ec18e829481f3144c0088493015603e4144814f051503e63488431080600743868527099e051419e880f0e66178c367878d100233e460140ab80f2317c01f40a39032032420d8431002207b41f083170602101426780a3015601c41348187176e2aec6368a7508c6027c20380f910ee17e4275847d072a350c1fd86710d3e148c21387cb09f2067a055c0a3086200441f084050602144c178804b02fa13bc19b80ab10ee11f400e82cf19e20e941f383f10a921514328404b80220bc418080c90095028e218801107c2133c20283010192106c09e886514b6027c25380a305e201c41348c6d14ea101c07c84eb028a0cdc4078117075a0fec2f182c10ce22aba07cc7bf0a5e042407940a38022032409e804b9962007416740438146050c02580a3068611442198043033611840fb86550d22029c00c81e300421b0420c8409090203e45488425030205d425685410a7619dc2bd8913162a1f440f28acf158e223c339822104520e8c02a8aa081f31a4422884330022120407c8b5716aa15ec1d1867309ee08a445685208337010c02580a3068604dc2cc8691023e007c191819b0302008c228843305920da424084d30a461f4456787b10b8a0cbc11d8ba5073d066e2288691023e10cc0088023003e0b2407c8451086615f427b8b550a420cbc3da87d081f3033c20c848116ae2a44253822a8087012c05183430b321144219813d01f211840fb86550d2205840a581e30af6033c0368c5703d613d40218acf0336171207cc0a30096114421980f9065a02840ab814b067214140298021040e0a8207cc0a3009603e40e7801f0645081e2408cbe839f0d0c348813d0b32114421980110046007c0048b55039e0cbc20c8409090208bc0d887b1084a108c5ab87f10fda150429e84ad094e0e7c50b8a77158a08ac0e0892b0afa0ae416583db00d20ccc1b2820704fe07542d9422b80da025402983b2839f1a4409e843305920b840a5828b019e01b462b829f11da066e1108b0681f3047c051c04b0146076c3a284510866339c19f40a38096114406484330022066c051846103ee076434880f919ce061c67286c10b6e100c2078c03000e22cc3c8887705721f4405686cd01ce14840f584a7095613dc47a857a81f3114400881d90d22166421981e30016001c08a88770d821b3420c84c501f2162c4068a9102fa05c42a084470cee15ec02688b900ca1f442f18a2b0dc22e1c0458367044206760fe83a281f313140ce87588147114421981cf08a2032421980a319ce03e4348822b19ca008c13b822f03621ec43fb87f114f6285c53b8d45173224ac26982b9054a2f7c147422b88a210cc0518ce704dd03e622884330146339c00880cc81471144219822b0b321a4411b866b0016008c003887705121cc420c84c5100a162c4068a910a8214f422380f902fa0cf426988a50a46178c3e88733159e028c2e283f1047616441ce40f98b161314064885319721d6405882ed19a21ccc17183ed036617e42c880f9073908de12388bd0b8908ae008821580360bc20cdc04b08a210cc008813d033611840fb81d90d22166410a8ce70d82103c6018a0b0fe217141108b0700c201b43d184f70af50856228801103b21664348813d0866078c0ad86770626067600881d9019210642628409197220345fc8a1d0572150429d86e1088e178c3e3822104822b241d1419b88a210cc0cd819d039f006c3238ce70357008c150419d827a114406484330d220674673826f19ca008c13b822f03621ec43f88a1714ee2e6449582b905960a94073828d17be129c147814505160e9c060419d8d2204f422880c90866067400d800b0046002400382890832131465c880d0eb22fe454882b905da1504399844705c624ac0d985f9112a200407c822119fa0e742c88730833b1a442cc813d019219ac0ad82470cda171401187f104ea29dc429892b016208020cdc4510866004400d817985e2339c066c023059d012e02580cd02871f0c0ed40cd80960d0c09884310a2603340a181e708c207dc32a8405099e238434880a7155a29c443b87cd0dc217743668331000a30542b885770746098c0d5886d179a13bc4a8869f0145050e02581310862050c0b6c01f064d050e0258343019a04c408f813700e2133c202841b0862238434887d10f9e2b3c53b8813003e24ac191832f07b6095c01182c916e211d404d8097095a129c0c08037002e2ccc02f86d3042a06ac1b1857103e904de00f832c819b012c098841b027a050c06681f70caa05840a581e3026e15ea0a1c13d083610c4105832702c2052c3868535026f01c4067850d02850336066813d00960d0c098841b023e01c409b832d0c820a840a584750a0a) (ReplayFast.packedGroup 6 0xe7c1208b8683ab04c42198089039d056e098843301120044206801905e102261808089020b09a40c3882e81130c0406d8d0d01121a44082828904ee042611a86f2820b1a44180882d020a1e44505849b0fa2201c3f886090a42223c2fc84f70442362c4d586870ad2003c62f40899a1a03c2025c04b01120c8c0b0866b13a2008413a40898022012c0f68599118204f46868275081e20b400e878b141619ac3f8888f04422c1c030806d0f3a13dc283404b827a012c04489d104d22d545838d8b00da04242cc869102ae052c14585690a4a103c54a415786660cbc16485f9036a103c2ad4109802210340a584ea8113012c09e8207019e04242cc8691039e159c204847f0f7a129c5d98bf702b60c64171873502ae17e416681b5152a0cf43088457139e0224403839d0b3a1d0c114838d0411056e348859902b605841b48333065e273c04485f9046a06d4033839f0b66223c5bd81d510fa1fb2084c011081a0584178404b827a0c04025808384d220ba025c13d0192296c254804b0b321a44084840f105a04143c587911416126c28a88070fe218243ce888f0bf20184041876505c504260258691027a032452d84ab094e0c046588289029e056c145828f1766273c4078089051a0b54152871905820ada082c6910b320c04207882d0f22282c3e887f10a32223c27b82211b1626ac0d7800f0ab617e43438c5f0ad1012e09e804a81e30044051c2cf010f007417840478086144c218841b008e18dc32084cf010e028c19680a70032191c03882690eca11b401082a10ace2dc45958bb715aa025c0e8818102ea15242a2803705720fbc17a83e309de0ce428283b70ca202ec2578351119d028e00883f9086218dc2678405083606fc064881911ee1934078807104d2061c63680a3157503c600883f90c6e133c2028647007a08d4078817d02e2016c28281070dda305426a8577095e218c1c840f1837e23dc0648cb10143007415040878a2604f4043832d0142052c0388bb70a0a2dc426581dc810f04f400883f9086218dc2678405083606fc064881911ee219452d864d1962129c043807104d231b4051ca750286045c64388b5072219c408440878a2600443238493029e02ac28240478862010c05180f10d22021c023820b0646238401087cf04ea29dc00c866b00e213a40f885f917f5011e348841b086208ac038876504ae05d41318181016610c428984ef02ea106c038876504d21a4447087cf0f9a29dc50a80470ace2dc42128097165615242a2805f03a2069415c83ef07c6194435d404784c2133c20280b305920ccc1b480070eaa20dc6518047020a177415c83db0656295a12bc41b045601c43b286910862144c5db8b710996077412b8263864e0f9429a80a71629095e1348a75006e01c45db8b7108361d943488405099e23843e887cf0f9a1b4c53b84d50aee095c130c0a700420a3458a828a84af133c2028071176e2dc41348a7508361d9421882c90666195c1cf80070eaa20dc6518d43034e21b42ee82b9198e0f6a115c431039e159c11586fb0e1908ae3488405099e23843e887cf14ee08ac55680190e660bd45a98aed0e6a04241ce422b880a0c6401e86d30aee0e7c12e8aed1b160ae45408332839f157c188408781e21a4402180a3083610c409e808704160c8c08c8405099e055c0a580710cda141c64380cf0cce200c02481cf05f1021e09e841b0862144c043807104d22edc53a876508ca2dc401b84cb03ba08ac29a814b064d08ae09e8691080a133c1158157029614442b48c870bf20b3429b8611184e201a115c4cf027a09a42be814506d2321c1cf81cf065e06dc5034087827a1a442898207019e143403c846918ae14bc0ee8687050a132c2b3808708621c3418c82e3080a133c0538aad059a1ccc66482f503520aaa043c6910862058404383270cc608d420284cf11da042415c8aed073d081e10383190296149a103c14f02c215f20eec41b019e01e442d40f18086028c00881ed081a03c40ee82f104d201c4053843100220f84202841b0a2621dc23e8021059e159c5b88bb7012e109459581811a8615242a281d109de0fbc32841dd802203e600c840c81e30044206841b0a2604f40b0814b05e213ac0388bb7019e01cc5b884cb10b1028e20d84310a26032440c80a30d2203c407c820b05f2101426788e10b3604243e887cf0cce2b3c53b81a70b7e17142b88573044208d4107866b00e20264636827503e2001c3aa883701b2177415c820117be0dc427781f503370a545f4864e81f31a4440c80c9083610c418081dd00e209a404c8187157631b453a809f006e050c028880f01f2066c15e82d5080a133c0e741dd83ba05f434888190862081c11587110e1a0d5c2cd823517220132115c3010d22133c47087d1159e08ac2cd85c5044208d467882888457101439a8277007a344c46986d2840f001c10341dd903203241808cb110ca027c348843103ba203c10382bd051209dc47082350b362e42103c43100b61a4420188770456081c20184cf021200741ce88630e6108ae00e873483bb10c40ee82bd054a101426785e3126d0776348843103ba081e00e870c83bb1d542f1801d0e6503e6218871104ee1cdc2f1875481e3028c3488819086204f407c820b05f21014267859b01e219ac03881090cce069c12f8c8714ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3243868289067a133c4298aaf016224a2085c69308660b7412289170216030c19380990579030e34980c282171a4c38680c391b62382025c0c30102012c08f86548097011c021824901021a4c219841b0192007400d85f703ce1314548823908c6119c3e887cf1872005c5678a770be617143af859b03ca06ec33940478866004407e81d900360bc404c80cc8087010c02381c9009618a4075863502161fe4411410b81d610cc20d810a8097011c021862903b6006c317804b09160cfa025c047008618a40e481db003618bc21980890f85011e02180470c821914025811708c21fe407582a102af008419641178096006c323848b0355012e219841b030a012a084c01b08c1012e230843308361f4c0d540478086011c2188131009619a408487f904ea20b43c88807003a19ac04e81890192130406580e703e20ae417d85f911e60802084c1f70a8e19ac245826e8097012c08481170ff205d40ea8157014e069412e828904d22dbc2428b671b161c8c145828d0d0a2c5212ec02102ad069608481170032055e3fc81d5034a055c0c68318834b1fe418641758096042408b8175027a1fe40d2815704ba0a241348b6f10de2d9c147813f0515097609e81750042055e21881310b321fe418c8269090a2d546c586570d0a055a0d2c109022e1fe404081ce82eb1fe40ea411782120ca408b827113a2098a08bc1c5021303ac686883104b901f645f828a8097012c03e883f04c103b6040883f023501f6084804b8096326c68d811a80971ac400d86f719ce0f2a023c0430866106c025807d0cd2082c07687d304ea027420d87d304ea011c0c4811281db010c025807d0cd220fc076407d8866106c03e811702ea042e57d810a82eb01f408b84330dc60ca420280a704fe01c41348d8b043e17e41668283176e025c0c0817506da02cc02f853f09ba02ec66484970bba0694132428396e2099a13fc07d022e0ca4131c0190ded03c626d80f0822f10cc07588190dce045c0be81710a7e061c371836d09ba101400883f50dee00f411a88c70966016c4318063045a2e1c2bb8b9e822f004407583f504fa045a03ec07d0866106c08487d304c3041412bc5af0d8103c62ef8573195d01f6219807d01e202242fb8089022901f607884a2809710cc20d8043027a012c334820b00fa1f4c13a809d008f00440f6841b080a13fc0648819098212ec07080e701960be42f9809f05720bec0f8859b0402178c66484cd08720984023407d8086012c334883f01da012e09e84330836010c025825704c61f4c13e832900fa1bdc0a3c07116e22eda03ec13d028e14fc067850d00f211a403e8c57043e1b9c12682cd046a311213ec0c9098a296a131c257027a10cc08b826315f609ae1948267804209c2131c13d04ae073c08bc4330836032407588190602219437186e70b360974038826918da024c10f814300a2045c407822d116a09942bb82618ce210a212ec271003a1bda12bc433083600441fa818595f60506075810b8fa6073a025c4330836010c02580f10fa60426358801f065103c6219841b01321f4c19d40c380361ac2027c011107e0fd2025c4330086012c038804f01e21b0415e8271080a13fc5b7808916660b2405382e101861c8c26d8108818713fc09e80110d6e21a4299828f095a04fc061828a81e3010c02580f10209030e061807d0b6904262ef8685155d041601187e081e310cc1a58089883601c40648017055a29840de404f80e200441fa80fd09fe1df45b786ab166629842da404b827a10cc20d80f1022a1b0415e82710512091c202803d09fe231c391804b095a13041648147069e0a2a025c4ff027a07740c2828b02820a3a023c4c11759010e021804703320724025804f0866022406cc62513a21064685810b0c5d02260278433003a18bc4188348809f14e43c38011032610c4228841b032e104c2678d450fa21f3c3c8870518061894027862f00e202645b887650c6a2edc0ca80a7059a05d406b80bb0b19013e2028011032600f43698577071e344c085404b827a012c2168197009e09a45838cab00da26ac2c68301029618d2027c62f02c218d468683be809714e43c3801103261a4409e8131085e104c218841b080a133c025807104d21d940498bb7032a00dc5b8862518061e343c88c1509aa201c2bb861f01b20e3c1da886d05ea17bc54981430165012e09e8513002218bc0278161019e143403e81dd0c6a02ac2628492808f010c023843300961904044832d020a27444a641058866022413e832c815b069c12e8355154102261808d0d0542007408286468097011c21981310086012c04480ad021219ac4e8822b813a09d2084c043008e04c4219804b011202b400c8322815b00440f688c10096343413a840f105a22cc3c882b90fa2201c0568d450a42110424d84d309ee182433685070bf2059c28781f0811310cc0988089021227441348d8b03aa1a4411580a700420a3458a828b00da1252115c6910b32055c16480db081e078615c88b283ab0044206815b80420b3a084c131086602240ad85990d2207542b38419081210943de84b7088e1114084831904562264398889f10c61ccc1ce85e309b2227444d81e117ad08ae15c82cd16a6212c171410982b61a4409884330112042400c832f036e094406d81cb002e0ae40d380610de2) (ReplayFast.packedGroup 6 0x106c01a80450c8a011c19687d31299011e2198035008a191427f841b0192130425d80470096191a023c035008a191441f80a0808b00d431b840500220fe4219841b00861a5c2678d15072201140d38047065a00840b18db3054228bc2b3877906aa193411980190c8e01c412f876503a211b415c885e808f011401a80430c6e101400883f90d2e133c68a83910866206432680470c8e01c40ea87f714f6148c46e813d190e0ce2023c011006a0fe42198045103219342cd80430466032431b84050d2e133c68a8391034e106c0408165003a0a8426283a515221514233801718da06bc236838115be018c28285230fa228bc3a18779040a0f4c1e881d305720cac0fd8cb102ce016a022c03508c204dc01a80450c8e118421980990355011608480358866106c0218011008a011c01a84ff0fa603c438682bd16de01c4599806b043103c60b586930866106c3e984ff000e03c40e78b6f00e22ccc3b28595034a05d414682df0bf21d7c4038809159e1c240ea85c504ee0884401809b017224e20d2c7d3039e2dbc202802106660b1c2fc875f1216201c3ff822104661e443ab8b67065e107c2be88030ab20e0c5d040f182d61a4c21981a503aa1fc453b87f709fe032420d84c1097617cc40c8007000a10140fa86110c1203c415c82d30bba126c6e380e70e66345421f839d0e620b8c0bf81a906e215c458e805b182d07d62fc875e834b13fc00888190e6a2dbc038806b166505ae219841b0fa613fc00882f1059e2dbc0388b3300d601ee010840c80d713fc20d80c9103213043be8cd90b6900d60238045037e10cc20d845100860044035879507c21b8c38687830dba1a4c038876507ca0b1c03d82bd082200d42b38b7108ea2cac2538b0316661c442ca8a9480f700441f0800b0866008455a832704662064388406b808e0114219841b008601ec035869302d606940fa86f70652099413841f58d26002c2678d1503ea0b7c6d987d10f9e2b3c53b8d2283eb06fc20d8451006a0b2418c82610db611d4038859b0efe12b43b2801708220ccc0d785f916f50696349823f0466097413084cf05be23ec6d980b90f9e29dc30885f900fe09dc39a831500e213a20b5c043040208cc131406b808610cc022804700f6001c005841b08a20f0400883f505e20b3c46084cf00e2159c04c8b7108ea1d942128b2b081a12b425384070a92151458182df02c6005c59985f9062e05ac0d785950b6a0e0423e8653034a29cc1e980bb0eea1ddc3a18a7b0412147403584fd0dd21f220d2c01116060c5c219841b00e21d9402183c1044208940e8809706fa0c24028837109de02cc0fa864f17d20a6a03dc0070016106c010827f0d26069440c807b036e0ca43b28017099e0ccc06782c70afa054441b41a58016001c010827f0836069437b86e700e208cc3b283cf12150696349800b0836133c68a81a50466166c4858c210b8a0b1c56287f70f2629ec601852311ba156409e83c5041201843b282e30736321c1b041a5899e106c39a839900e21d9418a82c7199e20dc46e81a484ff106c1e0801107ea0bc420688c1099e01c43b28407058e333c55788dd0bc60cdc47183ac84cb01c45b8847505be1d9425684a70fe6087c00b8b330bf206bc2ca8b7a84c7010c34982010b3617143fb87f114f629dc13180c900861a4c20d8567013213142d58d530be61842131c693080a09c414484cf11c223740388d15027a0a3c64382d484bb1bdc11686e704ba09c2130c31905920cbc1cf825d8ace337a100c81904ee026439a41d58466202a0d2c13d190e1cea023c0450866106c02180110102011c27f87d3000a00740e782cf019220642608693049212ec13b85f30b3617143fb87f115c629dc08b875f0519045e0658765027a01840424047808a10cc2288043000a006400e81a50d2609240238795057a0c9c3c18411022d011e12481d50402011c194420184921a4c0b282390fa21f3c5158acf14ee02142e280610aa2166c274875f062a206419941d584921a4c13882c9047220643e88277159e202a0d2c433083600441fa83e1081a0b3c40c84c5062e2a4423384e9080e061616386fe822f159c219841b0192206426284150e222a442f9859b0217119c5e48b7a808f159c349841b019220642628a910dce354c233859b0be613a400b821f035e0b1c3f98b7a808b10cc20d804509fe042c08b804703ce078c20287d30d820014003810501e2032426082ad0efa1b3425d869d0c09011e08b8433008a13fc20d801f00461f4c0ba8289019213045b78071055a1df402384ba82eb1f4c1644117808a10cc20d801b003a1f4c360410b808a013e289801103b2013c066404b96de01c4156877d008f100459940458086011c022804b003e1ac2025c2df0d2610cc20d81630032008400f81e703c61b0426788e100e211d45b884a50fa2129c0f58acf166616542d885c5046619ca022c0470866010c02580450dc61ac419486f7013223bc138404580861a4c219801100160014003810b03ce19540f184cf013215bc360840b008a1e343e687ef1002300c6a285530aaa17141e48bf08217001c005869308660b74122810b004604f40ae8151022e0c9c08f83690592133c0388b711a2a0254028839e822f10cc20d80c9022e01c404c8017051623b428680c1053e304c1dd81bc822f)) (q (ReplayFast.packedGroup 6 0x16543ef85f5089a01cc2d885890c32052c457881280fb011c348841b01920264262804305b62a442f98467002e06bc468861902aa06ec2c48191029e0b2c55388e0809700d42ec8433009601f401482da80fb176404480e2809700d42f584330b86038c01a80470d220ffc20d80c900961e3c15c82cb05ae06442f0802905b601c40c38c9f08d2023430c85890c36204c0a288fd0fed012e06480470d22133c1ff841b048e08ec11782db072618644368155158e186c2c48191028a0b2c41b404780220faa021c41b098a30e42318a90806b00d40cc8043008e01f431487f90c4a0d2402581db00fa18a43fc8625008a100c21a85390f6e1a4c06484c1003a18bc0c487e318fe04bc06583b502be163404f80b7032a178c1c180f710de2abc11084e3068a0f3203ec04b03b603641a4804b03b601142188131003a18bc349807d022e1e445678454822f011434987d1100e3094473407d8096076c022801d0c5e1a4c110823f04660e3c31981a700aa163c0378b2f01260cac15c813d02f612741ac8005044d012e0118625003618bc67387c2808f00d429c8787008606640088433032e114420d8413008e012c31484ff0fa6189460187911416201c377807d0c5e2dbc0388b3300d60d2203ec045007a092400c86350192130408b84bb032a17cc3af404b8a721e1c21984510826106c0cb80450d26133c02586250ace01f4317807101322dc43b286351656065416f81631b662c0c51786330ef20e043ee407d8a721e1c228841300961894022841b010200f412482390b0a1f4431a8a2b1032131408b8633030a0652025c045099e1a4c60187910fa2201c11c88dd1b66015c317835911ca18d2023c03503b610cc00d862f008e189404c87c2808f00d440840458022064a01ac043002200d402283f9008e19143fc82a10096191c5b7807d0ce21a043468449095e1404272852b0982055a03ec07d008a00d4218813100220fe402386450ff205ac150407d808a012c32380470c8a2dbc00883f9006a010c11f823307222e943264047808a011c230801107f200d4218813100861a5c025864713a20a840b5882d044208fc1198791072219343e8805500de3094049833902f6055a025c035008a011c230801d0542106468586d6808f01140238645004620fc1504047802201141fc8035086204c42cc804307821a5c01182a1003e0cb4673864704b208da022c035086204c40218045008e1fe4025869300fa0694164801905122dbc0ac81ab1122201a0d5cb6f05be1fe40fa87510cf22af414685e3053e1c8c0dc80d3054a1404272869d05ca14c42958c711355056611f823302b106963fc807d086204c4025869302d6092411f82330c1a2dbc078c021073e2e94197407d8192012c34987f9086204c403e80f1051204bc3f18dc7016e0a9415c886f114603f612f82d481e31a4c416816b0f220884119880703ea03c44d582b905de0bec30985e3078d01f626085990d2609242e2816b0fee1fc45718a7703ea0a34065813d02e601f2025c7f900220b3c03d87f900220b3c064801d05e204bc3f18dc7075a02dc15c8a6510de19c412f88a306f9011e02280350086011c41f843102621a4c02580ed01fa05ac12b404b8d2610c409880c9098220fc02580fd02d61b0414482dd16de04bc0c48dc7034a201c3928b99036606c4146827705ce01bc5a380b6834b19e455e829f0e461a745c4416b8b321c6a07ec245047e08cc0f183a30ce6013e5b78ba48097020408d4047809e011601a8043008a03f42188131008e1664025816b034a1bdc19489d104cd069621881310b321a4c2e287f70fe21e4c53d8a77105a05e416489d1063105e616f8163159905ae2188131008e166407e804b047e08cc0d2826b086204c4023859901fa012c11f8233034a1a4c0b5826102c605e20d2c9d10ace0e741bc873482f30a2416a800b000a001c2c7887706561c8c1138375051d05ae2188131046608fc11086930042103c18c839f065e01540d3806f01262cbc09bc13d03c1012e34982490b8a1fdc53d8ae30096042600c832881fb10c409880470b321a4c68680a101fa17143fb87f10f2629ec53b882d03ea0a24138828d184a015c177828f011a0a9207ec693014208fc11980fd04e208b4373882d034e1e44597880705de07d410f40fd846608fc34980fd100e20243c88a7b105a309414482d504ee322414740fd846608840fa805701e2237c4d540f1837206dc18a40a18b3209242e287f70f2629ec5718249105a09c4025c1651175011e00883f5008e10340108019059e274417840478782004446084310262032468682cf081e300c3c887d1100e309402b8337075a02c417d80df181604f46c084ea808b00d402180470782012c4618431026216643498045020a028407886b10caa226c0b185c509362b42078c009003e0ca439787f1142e29dc07840a1848a08fc11981e30d820e8c3398b711749012e2188131008a16643498009014217143fb87f10f26285c53b882d009603c634982dd11b1028621881310442091411f82330d62078c1d1867319ce015403786c1012620b40bd87910cee1f44612404b83c6339c3604047808600d42188131008a004407e817903b1011602282490d26223c3fb8ae314f6001400d86b11836059445840458022006c0ec40358866) (ReplayFast.packedGroup 6 0x7c045408d8836022c001813d011a209c1388277029603ec145408d8dee015c39a408b80060b244138318811319fc3314057827a03ec1034035805e091c12284330836000c01a866b104e09ba028c09300a2088a01ac003098e0324017823b048e08842198cbd060a0e7401182890e9a32e4474854d0a8a05f41b1805b03f900be219841b002200d40f6802f00ae10343e9815a80fb0a641ad829c80af13fc00184bf0836004406484bd18a212ec2038427070a01cc178807d03b2206402b8985062e04f40b981b50b4a32d4275407d802220fc066407381921df430b8dc6805f0044219841b000600bc206801900e500be0018011086600bc0ec85650192131c183881901ce01f4178814d00e216840488a4702ee00fe258803e80fb004401a81ed086600bc0ec800310a2101c40c8317070206d406484c7060e039c09e8b29083601f42b28081003a0b3c2b680430a9a15242a285fd03a218ac21382730d8a169456f806309d602160b384ef00b602dc1b88295018e193a03ec0030836004402b840d00b201ce178882702b5016611080030aca0044118823d062e0df40db81a70395015e11080030aca00440648819029a0c5c11882f080930e141e94035802210cc20d8003006a11e4024814103b101362b283030c56152c0e84049802210cc001803508f2085201ac01107c2101400183f5099e00d40ec856506060034090847d06fa01242bc87970f321bd402681d1044209a412882f1062e041c27580f9009f033c263817114b5013600881a9075a02bc2f287ac806b10cc017c41b0022000c00d82f1104e0332016c493004b14340aa80aa800700d42e480350ba600d402380030d26009421881310b321b1c36d802f0b86015c2ec87f90502103c02785c5009a1fdc3f882b905be0b1c169879315c629dc2f8802d0322178414b841f0192130407381b9035214ec24f80e5027a05fc0b986090c3616242f985f500ca0ad4159844d010a022c1d88293077200dc60b8392809f011c124823f04660b6c1c9804f0c31015e0128431026200bc2e180470d260b74122804d107e0a02026c5990b8a1fdc3c9840f12321f1a017c025008e10c409885990d2600bc2ec804d0b8a1fdc3f88a7b14ee309402b817903ea186c2f085f1032202c406482fb01be016409e806b9b021622026c025086204c4023802f0bb21a4c1108249047e08cc16d83930c32274402a81b700de0a0404989ab081e04da017c6c70db61a4c16e82450e5e226c3fb849b093e29ec55a8db31a8a05940174025808e004421985eb083600942ec804d0b8613fc3e9828107fe01cc16d8b6f00e22ccc3b2806b032217c416385f903ea242c40387ff04421e443ab8b67083e16242ac8383114d01ce023841b0fa60a041ff869304921e3c15c82df058e17c40c880c910321db46368619027a05fc03081d50c361fdc0208ae4809b1b1c36d841b008e1a4c02682db121e01c42f88765103202640c8861905020b1c11983ff0f1d0136023869304721f443e78acf14ee07540fa861900fe034c0c840258d961f1421984510bd6011c477828100fa091416e8693099e030c46d88ed11d61462001c035008e000c0ff80250b8601342ec80eb0be201cc16d826916de12144378b670b9e362c30d85890d0a0644052813f162901ce01285c3009a17643fc828101d60fda026c04d0be200942e1807305b6122c49d40739286013601285c31936346c025c31f05b500963b580470d2200942ec804b0be201342aa8453081e0a044e8856705b602240b08ab6809b012c2f880250bb2011c348876b0b32013416d89d104d20a046c58191059a2a5403988b2809b012c2f880250bb2011c348876b0b3205840138281083210242b384250112111c22288af015a17141208392809700942ec80470d221dac6868301050220c406d840f05b61864080823509ee13d42c4844d02e2143c0c885f9036a2e32012c0470d221dac218804b0be20b8401282db009a15542298611100e20245678a7b0f621484039c619027a2d52026c047004a0b6c03982e10d221664015828108322dc454884ad094e12ac026801680e70b84023869100de01b430c85890f62052c457404d808e00440d787df0bea17e4226819103760ea430c85b70cde08bc34f87c70bbe173a025c0470d221dac2cc80c900960b6c0c38ce519ce1864140822f03621ec42078c210ab624343fb87f10bf211343c98a7b14ee064420f892b05da2b0c24c85e10a1e02c42918589028a186a025c0470d22091c44787f70fe229ec53b804d1256186c40785e0800700d402385eb03fe10cc20d800300960a043e985670b861a4403985f10112023447088ff027a051c16d408d808e1f443e78acf14ee18442a885f90b8a06441108d8a81130ae416682d9020501ce0df86c70db60354019404b800610cc01a804b01d62bec24685f0809700d402385eb07fe107400184330b86133c348804b0be2132c01382db04d2362c0c882cd106e04f40a581dd0b11012e02385c30bd606fc36386db0866035440c86190b3600b430c80470d22133c20e8011010208d424985c50fee29ec4708519029e13cc0558588800700d400187890bd610b42ec804b05021044039807d907e170a039c433083617ac023869100fa17c4170802505b601c45b88a91095a129c00b8b33035e))) (q (q (ReplayFast.packedGroup 6 0x143cd4079800615c42b985770e8100de01780030866106c06288270112102c038813d099e101404d809308c600dc03c843f00ba1fdc34580d90042031a03cc0030aca00bc219841b0ae215dc04681cb002601e2046c1a700420e7a03cc56503a2153c03c86150975022606582c880f3159430e81d080bb10fc60a87f70f1a2442028c1f702c6195201ac13d004a00bc00484330836000c0468035104e01c43f28565001a2edc1348c2d08c6119404980ab006e015c02880210111015e267840505921c8c15285730da61eba028c025005e133c202879b0042232a01ac13d0866106c0018011040e015c01a8051019e143403c852f18ae04d409c85b50aca003409080f307be0f5c23784ed00ba048c24980b509863472046c009005e10cc20d8003044201440408827014a0c0c09080db015a0084046822905a902b6491832e815717f435280ee814b10cc004822100a2000c042c41b104e1f92028c13d0836000c008820700ae033c286807918ae16d423784930ac600d4181856d0a9a074201ac1e302c21952012c02f099e101400484330836000c06484c70ef600d4012805101b201dc04288270d8209d40618d1501f902160178405006a009400184330836131c064877b0012014406c807700220214144866b03c610ac07b856300860c1c40c8851165208044c2856d04e617cc17183810a9a15242a2862b0d8a016c0588167021e044439985270c9e0aec27c862d0cb902160178405006a009400184330836131c064877b0012014406c8077002202942b180430e9a2a442f986010a9a15242a28467002e06bc04280ab060e206459489850cca18ac13986c500b604340588167021e044432781fb0c5a074c056859701be04b427c865881bf14242b4852505760e146af40ad889e10f42a1859b0911016e27780b700b60dc40cd40ab899e101401780030866106c26380c90ef6002401a802500a2036403b80a50ac6010c300874d0a9a15242a28a9108ce005c0d780851a2a00f400881eb037a0e8c2cb80ab01ce039431586c5015a083402d810d021e07ea02dc05b092202da056c0ad021a043c0fe40ad80b6282405b40ab800618040f283850be6101415c82ff0c2e0f4c42086e10ee21dbc13d84d5141e167c366865b06be1c3a042c0030866106c26380c90ef60024017801103ee11040f8830710322ca44c286650b2e18ac17c82730d8a0e5c56f8063010a141a052c0030866106c26380c90ef6002401780110d8209d414f8493103221442cb82770b6a0a340da838115be01840318b330a1a0a2a03bc4cf11e1014600184c7019200bc202860711ee32f402880770ac632e459088e91a3a0fc401881e30d9a00f42b984d50fde054a03bc003098e0324008840b0d820034090859310d623a2028c003197a10cc20d84c701921dec017801d015a0292012c0030866106c26380c90ef600bc2678405001204f44c281eb0cfe00940fb8d1502ca05441d181e30af601c403b8051172e093c0de4025827a000c3038024806b000c219841b098e03243bd8009005e088401a80ab01b2037c07180f7104e030c36040f7899e10143358d15015d038e124823503ee206417c40df805e000c219841b098e03243bd80ab01b2088426784050a46001400e87d10f9a1f2c60a8791141e15dc2de841f0aaa02bc03880c303ee07ac1d1823300a219cc0b78c9f0af607941c18660818715940a640af8006078c1ce8565189502ae11080030866106c26380c90ef600bc30388f7197a02ac05280af0ac632e4474880f0e9a00c468e805b0a9a15140f183e904820672057c0030d820a24090824105a9029620e840b014902ae00186710cfe01340f540a5800632f430388f7098e032426784050a461f44002801d0da623a449981e2806b002421980030c0e04f401a802591ee32e401240358006032409e8985044210cc20d84c70ef600bc267840501b207dc68a824902ba0e8c0f18a850ced009609e8003098e03240088a5b197a078c249814f004a15ea004c02f006a02ac004820b0dc61a5c0b6843308a21e543c1802f0836000c06484c70ef610dc2cb8023057a10440218a910be6042a004c0090866106c001802304e2209c1754009815600d4219841b0012008c0578081014902be08f8009805e10cc20d80030192131c3bd80d900460024413807104ea0a7c00b8597035e17143fb87f114f6285c0968b9905160ae40b780e6801300bc05780030866106c06484c70ef603640118009003619ac21580c30512165c03b80430b8a06bc30087f105c6285c16181c081b319fc34b8440815f10cc20d8003015e1ab40628023104e022c065c16304e9031e28580030bfa0c8c32b869702a2075434c857d118a0cba062c2b1023102be09e802f0866106c00180c9098e1dec057882700e2005c07381af05722e643948a97004609d414f8697171502be00184c7019204f4219841b004602bc65c8a910572119c00b81af17321c7c3ab801b0006031433540af84ea059414440ab815605b40018cbd08d502ae00180ab197a10cc20d879e81570bac08f80ab006a00bc00184c7060a24bc05781710036030e267842b0a4e19fc2cb8b92815f35bc00140ad8cfe10aa055c4330156000c65e841b0102008c05240ab823e000c064813d14a900d6219802f048e00d4011841b014b) (ReplayFast.packedGroup 6 0x15940b58221160e32ac030806f00da072c3d181a709ee14540568db30a0d01760018005003e11c402e8289007601e413a869708620284098405d8d1200142188131081e100c01d841f14161fc43c887d100f201740088003003e11c424985650192131c1838b2900ae020c338813301b1020e21881310b3205ac2df8523044215c426681d10062153465480b680f30014001801f08e2073c039c3030aca0324263805711d200c41f88d1c80bb007c001813d00ba015c062405d827a000c002801f08e235bc0748003003e04f46b7800d007601743458731004e195a02ec005086204c401d8003003e04f46b7812102d6008418c8241073d00ee0018005003e11c400883f5059e01ec008807903da01cc02e8003000a11c416784310262103c06484c70b422614061817702de094c21384eb062e01a401d407980ba0044001800508e20b3c418807a80e701740028003002204f402f81ed02c60574206833701922f0c2d0405f8606020a02ec0110006001423880a2803f001421881310006001c59e805d0b32007c35886c10806103c20f879114161f443f8805f03ee1a5c0b58c250b7e27fc110823f0cee15c433983a300de01cc2918125099a13440f586cd0d3211ea039c005027a2c1a02fc003167a1b0465e8104803f000c0038b3d0796007c02e805f0006001c59e807300f20014218813100062cf401182c904ea00bc06484c70e5e1fdc3f88a7b142e02045cb80e7051a0ae40d98b988103000c59e8005086204c40bd816f051e0a2c26984f70a3d01ce02f805d00e6001a03cc69704dd01ce09e8003167a0014218813100e60914397802302ba1fc4164828f142e03242638bc3172e039c152828d057206840d981c080e7000c59e826e80bf001c00f8003197a2cf4441405d8006001c59e8011019a0762028c00300222cf40664007800e1c0c003811f0d4d006619486970645001e00180051846046a002c0030866106c00384bf000a1f4c15e80190e1a00dc10c404f98a2200c2da403f8836034c25e4019800a10cc20d80070fa6007415e40058866001c27f8003097e106c008801900e22dbc23780050bd21abc3a9803f0aca13c431085b50972200a01fc4330836001c00c8003104e12fc01b81050a5205d2017c8cd0d810016219800709fe106c00c807116de11bc0018011009e1a8c2da800504a6200c6b28565176a2c0c0c181a700bd001601780030866106c00c8827000e2dbc027867109fe01c42378595080a0144002803e80a31b340118722809f13fc25f8908807f136c440403789fe106c0648073097500660018007097e10cc20d80190aca1f4c01f802f003200dc202873109b615cc02780510cd61a34049405781922612028c4330836001c0a08018809f00bc219841b000e1f4c00184bf0442012446b8819039d012635e804c806f10cc20d800700321f4c0018565097e00dc01fc11d060e073a01bc03d005e10cc20d800700321f4c0df8405003a073c39180eb01c600243468274806b09d4340829e8033001c41f84c901da001a004c4db0ae61e6a003c4330836000c004800703ce006441382bd04320096038841b0006004406484c7103216844c280c30ef6291c048803e8033001c38686fb000e10cc017870d000600240f385650836004406484c7060e20644288b29130a1dec38883e5027a10dc2da859b036a08d41cb8adf00c2018c29a850d009e0092003c00700320ca4219841b000600d437b882704cd00d600381090033000c00480070d62159401784330836004406484c7103221444c2877b0dce087c2da859b036a006403885a1029a291c04884b11665006621988190dce000c428821f08360324263877b049a0e5c00c8669046600442da8985027a2ca418385650dee2b7c03080630a7e1434012c16708de02dc24985ed006206a42b6862b04e6151402d86c48033000c0648985027a32f402786f70a7e08d465a4007805e10cc20d8003004a00644138037000e1a5c1154007803200bc0048025000610cc20d8827006e1f942b2840b010200d42678405000e09d40458d15014e0b545388523034e0d542ee87d10a9e09dc56785710466171a003c003005e002401284330836006441387e50aca102c01a84cf080a001c3aa80050bba01742b88577011a153a01bc019004a002400180370aca0c0c13489250a960124338862309560132024c00300121014267802f004a006401b856504d230b4006812111aa10cc20d8827000a017402b4037800602142194019804a00bc03c80190d2e034200cc003005e00240128079006e00d426784050866106c3448335098615b42a685491522119c27480a500a215cc2bb80030aca148c5178779016a0064335873105c603d41628049085502d62918a2f0ef21f2c50787d10e86000c2b2860706460ccc32b839f01ea0d540038663016a0cbc5388597070a17ec15d81b5040a0f4432d85e7061e1fec39581d6816b0c8c197885f0665029600185650442072c0db80a50032235a052c32304920c6203cc035004a00bc00484330836000c01b85650606003409081cf098615b42a68549124a18ac11088d50ce201462678ad2806f1a9c0f14035804a00bc2678405001210cc20d8003006a0314413840b00a2022401b822104be01e40498697013901e60018565005e15dc04680788127)) (q (ReplayFast.packedGroup 6 0x7e0028047000e005c1228003085a04c42f880c90836131c3bd844d0b2e1a042e287f714f6007c09685c3107e00dc025401f800a011c21681310006106c2f884c701921dec2268597000e005c12286810b8a1fc43ad86c90df2162405e850d097617cc300819103660b0c5d74007802e001c00cc005000600ac1408b3d1279005e00285d8800f001c001800503fe01d42f84007800a001c00c80170be1006600281fe802f000c00285eb197a308c0254007800a011c001842d026207fc2f885c3083603242638cbd099e1dec16d844d048e165c33f85c50fee29ec2918005000632f416d83050b86004409e814f197200b42c44005800e001402280030c4a158c20c84c3167a18bc00c81c90492005c0ed87d308e215b4314819707fa15342a4869702ca00f426780090f36187c2bb80f5071e110c1aa863315a230d200cc0050006001c3128b3d0c5e1064022801703b61f4c238800d024215b431481970866187c270838f11aa0ff401e868b04821e6a00bc0050006001c3128b3d0e89001e0028349000e001401181db002e1d2c3fd84030006181c00884c70fb6015c41a801902ee18a409e817b050e19c436283590c76179c4524017800a000c0038cbd0691001e12d8005800600440028017097e0134003801f059e00bc13a803500761f6c04282c918fe1fac053804905160a340a480bb07060f4c15f87768077000c0028017097e013400f82890076073a01ac003000a005c25f804d003e00bc13a8011059e001c2b28671006a1a342fe8c430e4501260018005002e12fc026801f005e09d416880068077000c0028017097e013400f802f04ea00441678249086204c4003856501920c1c5948057023a027c09e817f02e61c8c147828b0072349c03288490e2500be0018005002e12fc026800701d601240e7401f800e000c00b84bf000a10c4098840f003e00ec63f802f00b200842cc8003097e1fac3ed8b6f0aca0ccc2be805d00d21a34340805480d30e0c2cc85c50fda2b3c562877509f60f4c197813d00de094c04d405d800612fc3f587db0666159415c82bb023a020c1ed8657073e06a4523868d0aea07342f9889680b3000c00b84bf000e00ec02487db013900be0018017000e00bc01d404984d2012201dc01f000a10c4098840f0006001c00b84bf009a00ec2cc8053039d0156480800280a7159425f80c9060e2ca402b817f016e17b40d48a470c5607342f98671035e2dea01dc011010d007e0018007002e001400f8b6f0fb600ec0298233047e03c2029c003000e088400f80170fb612fc024809c8077000c003801f002e00be3ed801100f5007e002801f0006005c00384bf044206fc026802f049208fc05781ce805f000c00b8007097e08840248112803f000c00b8007097e0884024801103da016417840078006001400b84bf009a00ec36085af002e001c5b78003000a12fc026803b003e09d401786c101921fd40c480e118fe2e5c6e38a6501622e0c145828d057219c4152872303660e0c1a28a211731007e0018005002e12fc026803b08621b042d786bd060a062c00f402f8076000c0028017097e01343608011059e00bc123823b0512346416a404d8ac604ea01dc003002e12fc00284310262103c08a8b6f00761664026810500a310c409887f50312139c53280530a5a19c404a84f30b8a01843ea404d800a045400b8003044221bc3fa810480770454008805103b1007e25f8d36802f0014001801f08e2005c138804d0dee00ec3388019038900ee00b804d0dee001421881310076000c00f847104e20154334816b00061594119823f0dce337c1164055803e005c02686f700060014238827110620712026c0050006007c2388017003a09c200bc03b0006001400f847100ba005c02a86710cfe1a2c34b804d04e9015600f805d002e01b4002803b000611c42b280690592029c03c827501020ae417e82a5010a222c391805505aa068c1a083d50eee1dcc53d874f1126148a02ac58b034e01542c7825f1606353a042c0030aca08cc11f827719be0b52040c003000a007c238801700f209d421881310076017403482c900da16642b2808101060b5404287230bd2022414f8b91025102262fe86990c450216268857517ba36ca041c1a704be0742040c0030aca088411f81d1034e0b5203cc0170006001400f8471086204c401d805d00da1664181800d0242036c39182d504ee13442ba822917ba148a034c06d000600142388565086204c406484c7060e32f402b8835018609d40b78081035205dc110825305161f440e6829f04ee01a43a181af025501b6001800508e204f402b805f0111005e02e803b0006007c00b86710cfe1a2c34b8019013a0136002843100060044181800d04d2036c026845d0b6e129c05540198aca131c1838b491069005e00b803b080600142188131081e107c3c887d1003e0174001856502d6148c29081250442134426984f7185a20d400c8021064615f433183690466033c036816918260cba00cc0050006003402f81810e7d005e01d8403000a10c4098840f083e1e2c00f805d0b32000c2b2813d00ae017c03c86710d161a5c28b801901b2083c3ce814b0bfa17a403085070c42188c58380cf0952070c00b40798006001400f805d027a017c02b803b080610c4098840f083e1e443e88a0b0b32) (q (ReplayFast.packedGroup 6 0x9c14a875b158a166c1c087b9036a09e414282a305520814031830b058a02f40eb872d0df1001600182110012002c002843308e220f2002c00500060844004800b0aca00040d482fd03a208842f68ccb0ce200442dd8431083600340038165003a0094261856d003220ec313875d02ee151400b807f0be606bc362802704e60dc41c0807d00b60a54058827904360b14420400d8012002c00180731089002e00181ad0006190c0048001001a002c00287e3043620fc01080248017002400880030d22002c09883c3086616643d989d10fce0abc207882d02d61e4450582210fa2201c3f885bf0026086c00d8007047e1d446d9863f0afd006e004800300020bd406d8d8b0e722a5410940138022002c0988003001210cc4e882af105a1e44403869102d6088400081a905f620c40e38007037207d4109400b80221a440048003000206a4218841b00e21d9400b85f90026001c005821b03ea201c4048acf14f61c2c46481d51b660dec013843904a62c0c2e3853b047e1f6400d400b8012106c0388765002e00442fc8013000e0b1c04c8819004a009c119800b1569004e004841b00e21d940088691000600040d482f504d2071c0e881af0a7a004c10d8365059a09e4142861106a61ffc14e875701660a8c0c0837707e5004e1348003000206a417a81c70026106c03887650862061c55d880f028629d2006c0030422007c00684330ff220f2006c0030422007c20d87d30019007e00280030c86211400886910006000400481a905f6007c09884331a1a0abc0b58221046a071c0db8738803f000c000800905f60354008869103522064013859b046a17143fb8ae30046001c0b2801d170e00943d480610086159c3ae86f909d217cc00f81af024e005a011c0110012206401382350d22166c2e287f715c6000c000880f06f600e400e8107004a008c0b8827c805305ac157401b80060eaa004c00303d2000c004818f000610cc00d87690421002600187a10011008e00185028023000c008821d004600ac01481ac8057158400180010bda0bf445040298006000400881a9043a15840118bbf005208441c584330b0602fa014c003108a0044001821d000215840d481ef000e008c26080c905f60a9c0188971011e073407381310442084c39c81af027a0e0403385a715bd008e001821d002206b40028003000215840d481ef000e008c2f682fd03a2088412a826d0422059466586a10b9a21ac014813108661ce422582f300ce169c27a82af081e213a014c43103f2102a011c561000600040d481ef000e190c00f8023026210cc12182af081e300c3c8880717e217e44b882128047000c32180010ac206a40f780070d2a007c218841b0046086c0b1802904222f641368b0300e2072c04d809712e2009c21d81af0026005c30285f9070200ac01284730a92151441486c312a20dcc3ec810d053609e44208225075500ae0018bd9083601c421d8643000e1a5420e84cb17e212ec3ff844b09e6067a014c00300462112013c0030e71009600182ae8047000c20b80dd10a9007e001800103520ae416381cd0372005a008c00303d2004400d8211167a1d1a00cc003000217b430082e90c4d005e00182128023000c10e8343000607a420b8746801b000c41e40098006215a003c0030405001610b8003800a17240048003000e159400280470d9600442f5879508e21664140840f001a07fc01180170b8612fc00c85c5004e1fdc3f582db0e121e4c0c88c7f083e0b142c484a1029232ca00cc005008e000c34686810b9e03fc22640178d2e058c2e287f70f2629ec580841e801b001400184710502011c00681210032173c1c985750b821fdc3c98a7b083e126401382db00be04f40c689210b8500460028009000e000c00883c30836005c2e184bf0fa613fc01f828103220ffc00f81ff058a009c16d807116de11bc02780b90972033c52385890bc205241c180a901ae1c1c38087910eae20cc20f401f801200141e1841b002e170c3e98281000611e424640178012000c0038565000a011c267801f03fe1a5c0b18db30fa228bc56787790046171c00b857705020e4c26181a706aa1fac30c819107020b141e94023800615940028047049208cc11f82db0c32337c1c9401f800a011c26780090006001c2b2800d0b9e15cc34580190b8e1fdc5678a7b0a46058416d8b3d04d230b414085e107fe1eba00cc005000604841c98303008e08a406d86188013001c0028047000617c436580090bd61e5461185990502103c00c801f00a6170a00fc007003200140238599000601cc0ff8057027a1a5c49a85c50c361fdc0b38a7b00d50066002800300e607fc06480470442092406182da8013001400180070be201cc0ff8057060e131c0648565008e0f0c20d80250ef60b6c22682490d0200643e9811d02fe0a042e7861b07fe01040044019800a001c00185f10786106c26380c90ef6113403981ff008e1a0401282db04921b1c36d8057027a06fc2e18033002f0ffc03b4007802e006400f8005008e001c00b8245000617c42f584c70ed6308c2cc8281081e008c2e1802905b62dbc0284023800a011c20785990006131c0038017048a1a5c39789350fee1fb430d80290f2629ec56282db083e05ec24c8b970a4614640c8815109e613d422d8589018211343dc83bd0c31) (ReplayFast.packedGroup 3 0x2000c2ff4001800606b40018001001206a4005856505fa001459e81d1044217b466586710022004c0018001001206a4005856505fa00140e68015001e07440418b03167a17b466580110b7610c4205802510d6164c34c85b51072015c2638cf3012212c42374005800606b400182110012002c2b2800103520bf40e882210bda332c3388011000a12fc48386af148e001c2f984b50c021f4c0068431002700a4098400d8012002c2b28003000206a417e81d1044217b46658671002216ec00b840b10d615c42c985c703be092c0f987f10fda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35716 : (runProg 6 (evenMask 217) (s35716,get4 s35716 0) p35716).2 = 0 := by rfl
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z5070 := (m.outerC [13, 38, 41] (by decide))
  have Z5924 := (m.outerC [28, 38, 41] (by decide))
  have Z6136 := (m.outerC [38, 41, 47] (by decide))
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
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u68 := (R u4 Z141 4)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s35716 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1168,Z1744,(R u107 Z3035 107)⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2069,Z3273⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1456,(R u107 Z2414 107),Z3432⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1577,(R u114 Z2771 114),Z3644⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R u4 Z156 4),(R u4 Z156 4)⟩,Z1201,Z1884,Z3099⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z470,Z470⟩,Z1381,(R u41 Z2126 41),Z3295⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1506,(R (R Z2460 u40 40) u44 44),Z3509⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,Z1601,Z2797,Z3677⟩⟩,⟨⟨⟨Z262,(R (R Z4160 u66 66) u115 115),Z262,Z262⟩,Z1217,(R u101 Z1951 101),Z3179⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1417,(R u107 Z2256 107),Z3311⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1530,(R u114 (R u113 Z2552 113) 114),Z3539⟩,⟨⟨(R Z1011 u52 52),(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1625,(R (R Z2863 u40 40) u52 52),Z3715⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1240,(R u101 Z2004 101),Z3236⟩,⟨⟨(R Z613 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z613 u68 68),(R Z613 u68 68)⟩,Z1433,Z2349,Z3375⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z795,Z795⟩,Z1555,(R u114 Z2667 114),Z3579⟩,⟨⟨Z1110,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1110,Z1110⟩,Z1662,Z2959,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3863,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1173,(R u114 Z1769 114),(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1328,Z2073,Z3277⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z702,Z702⟩,Z1462,Z2418,Z3437⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1581,Z2776,Z3651⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4038 u66 66),(R u4 Z160 4),(R u4 Z160 4)⟩,Z1205,(R Z1888 u68 68),Z3103⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,Z1386,(R u107 (R u105 Z2198 105) 107),Z3299⟩,⟨⟨Z737,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z737,Z737⟩,Z1514,Z2480,Z3515⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1605,Z2807,Z3684⟩⟩,⟨⟨⟨Z266,(R (R Z4190 u66 66) u115 115),Z266,Z266⟩,Z1221,(R u101 Z1955 101),Z3205⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,Z1421,Z2268,Z3319⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1534,(R u114 (R u113 Z2556 113) 114),Z3557⟩,⟨⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1642,Z2873,Z3757⟩⟩,⟨⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z320,Z320⟩,Z1244,(R u101 Z2015 101),Z3258⟩,⟨⟨(R Z617 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z617 u68 68),(R Z617 u68 68)⟩,Z1443,Z2371,Z3390⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1559,Z2672,Z3594⟩,⟨⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1117,Z1117⟩,Z1667,(R u114 Z2983 114),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3869,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1182,(R (R (R Z1806 u3 3) u33 33) u43 43),(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1333,Z2077,Z3281⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1484,Z2428,Z3454⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z827,Z827⟩,Z1586,Z2780,Z3656⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4059 u66 66),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,Z1209,(R u101 Z1908 101),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,Z1408,(R u107 (R u105 Z2208 105) 107),Z3303⟩,⟨⟨Z758,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z758,Z758⟩,Z1522,Z2485,Z3527⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z943,Z943⟩,Z1611,Z2833,Z3699⟩⟩,⟨⟨⟨Z287,(R (R Z4221 u66 66) u115 115),Z287,Z287⟩,Z1232,Z1977,Z3210⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1425,Z2341,Z3333⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1538,(R u49 Z2586 49),Z3568⟩,⟨⟨(R Z1041 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z1649,Z2887,Z3761⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1249,Z2061,Z3264⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1448,(R (R Z2380 u106 106) u109 109),Z3395⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1563,Z2734,Z3615⟩,⟨⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1671,(R (R Z2995 u106 106) u121 121),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3880,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1197,(R u107 (R u67 Z1819 67) 107),Z3087⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1357,(R u41 Z2122 41),Z3291⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1492,(R (R Z2456 u40 40) u44 44),Z3460⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1591,Z2793,Z3668⟩⟩,⟨⟨⟨Z258,(R (R Z4106 u66 66) u115 115),Z258,Z258⟩,Z1213,(R u37 Z1932 37),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1413,(R u107 (R u105 Z2212 105) 107),Z3307⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1526,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3533⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1616,(R (R Z2839 u115 115) u117 117),Z3708⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4994,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1236,(R u37 Z1991 37),Z3232⟩,⟨⟨Z597,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z597,Z597⟩,Z1429,Z2345,Z3341⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1549,(R u49 Z2591 49),Z3574⟩,⟨⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1656,Z2891,Z3765⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1254,Z2065,Z3269⟩,⟨⟨Z679,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z679,Z679⟩,Z1452,Z2392,Z3424⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1573,Z2754,Z3619⟩,⟨⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1675,Z3008,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3860,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,Z1169,Z1746,(R u107 Z3044 107)⟩,⟨⟨Z361,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z361,Z361⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2070,Z3274⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1457,(R u107 Z2415 107),Z3433⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1578,(R u114 Z2772 114),Z3645⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3995 u66 66) u115 115),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1202,(R Z1885 u68 68),Z3100⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1382,(R u41 Z2127 41),Z3296⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1507,(R (R Z2461 u40 40) u44 44),Z3510⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1602,Z2804,Z3679⟩⟩,⟨⟨⟨Z263,(R (R Z4171 u66 66) u115 115),Z263,Z263⟩,Z1218,(R u101 Z1952 101),Z3182⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,Z1418,(R u107 Z2257 107),Z3313⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1531,(R u114 (R u113 Z2553 113) 114),Z3540⟩,⟨⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,Z1626,(R Z2864 u40 40),Z3747⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1241,(R u101 Z2005 101),Z3240⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1440,(R Z2353 u45 45),Z3380⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1556,(R u114 Z2668 114),Z3589⟩,⟨⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,Z1663,Z2962,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3864,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1174,(R (R (R Z1779 u66 66) u97 97) u106 106),(R Z3074 u52 52)⟩,⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z388,Z388⟩,Z1329,Z2074,Z3278⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z706,Z706⟩,Z1466,(R u107 Z2425 107),Z3439⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z822,Z822⟩,Z1582,(R u114 Z2777 114),Z3652⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4045 u66 66),(R u4 Z161 4),(R u4 Z161 4)⟩,Z1206,(R Z1889 u68 68),Z3104⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,Z1391,(R u107 (R u105 Z2199 105) 107),Z3300⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z742,Z742⟩,Z1519,Z2482,Z3517⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1606,Z2821,Z3686⟩⟩,⟨⟨⟨Z267,(R Z4191 u66 66),Z267,Z267⟩,Z1228,(R u101 Z1957 101),Z3206⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1422,(R Z2275 u106 106),Z3321⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1535,(R u114 (R u113 Z2557 113) 114),Z3563⟩,⟨⟨(R Z1038 u68 68),(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z1038 u68 68),(R Z1038 u68 68)⟩,Z1646,Z2875,Z3758⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1245,(R u101 Z2017 101),Z3260⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1444,Z2375,Z3392⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1560,Z2673,Z3595⟩,⟨⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1118,Z1118⟩,Z1668,Z2985,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3875,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1185,(R (R (R Z1810 u3 3) u33 33) u43 43),(R (R Z3078 u44 44) u52 52)⟩,⟨⟨(R Z400 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z400 u68 68),(R Z400 u68 68)⟩,Z1339,Z2081,Z3282⟩,⟨⟨Z711,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z711,Z711⟩,Z1487,Z2435,Z3455⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1588,(R Z2784 u117 117),Z3658⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R Z4073 u66 66) u115 115),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,Z1210,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z3135⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,Z1410,(R u107 (R u105 Z2209 105) 107),Z3304⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1523,Z2486,Z3528⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,Z1612,(R (R Z2834 u115 115) u117 117),Z3701⟩⟩,⟨⟨⟨Z288,(R (R Z4222 u66 66) u115 115),Z288,Z288⟩,Z1233,(R u37 Z1988 37),Z3211⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,Z1426,Z2342,Z3335⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1546,(R u49 Z2587 49),Z3569⟩,⟨⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1650,Z2888,Z3762⟩⟩,⟨⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,Z1251,Z2062,Z3266⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1449,Z2382,Z3397⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1564,Z2748,Z3616⟩,⟨⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1136,Z1136⟩,Z1672,Z2999,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3881,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1198,(R u107 (R u67 Z1828 67) 107),Z3091⟩,⟨⟨(R Z404 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z404 u68 68),(R Z404 u68 68)⟩,Z1358,(R u41 Z2123 41),Z3292⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1495,(R (R Z2457 u40 40) u44 44),Z3464⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1592,Z2794,Z3672⟩⟩,⟨⟨⟨Z259,(R (R Z4121 u66 66) u115 115),Z259,Z259⟩,Z1214,(R u37 Z1933 37),Z3158⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,Z1414,(R u107 Z2221 107),Z3308⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1527,(R u114 (R u113 Z2549 113) 114),Z3534⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6501 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1617,Z2840,Z3710⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5070 u106 106),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1237,(R u37 Z1992 37),Z3233⟩,⟨⟨Z601,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z601,Z601⟩,Z1430,Z2346,Z3351⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1550,(R Z2600 u52 52),Z3575⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1657,Z2892,Z3771⟩⟩,⟨⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1255,Z2066,Z3270⟩,⟨⟨Z680,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z680,Z680⟩,Z1453,Z2402,Z3425⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1574,(R (R Z2755 u50 50) u53 53),Z3620⟩,⟨⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1677,Z3017,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1170,Z1749,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨(R Z377 u40 40),(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z377 u40 40),(R Z377 u40 40)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2071,Z3275⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1458,Z2416,Z3434⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1579,(R u114 Z2773 114),Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4016 u66 66) u115 115),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1203,(R Z1886 u68 68),Z3101⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,Z1384,(R Z2143 u44 44),Z3297⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1510,Z2466,Z3512⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1603,Z2805,Z3680⟩⟩,⟨⟨⟨Z264,(R (R Z4181 u66 66) u115 115),Z264,Z264⟩,Z1219,(R u101 Z1953 101),Z3184⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1419,(R u107 Z2258 107),Z3314⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1532,(R u114 (R u113 Z2554 113) 114),Z3542⟩,⟨⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1026,Z1026⟩,Z1631,(R (R Z2865 u40 40) u52 52),Z3753⟩⟩,⟨⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,Z1242,(R u101 Z2006 101),Z3242⟩,⟨⟨(R Z615 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z615 u68 68),(R Z615 u68 68)⟩,Z1441,Z2369,Z3385⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1557,(R u114 Z2669 114),Z3591⟩,⟨⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,Z1664,Z2965,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3866,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1175,Z1784,(R Z3075 u44 44)⟩,⟨⟨Z389,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z389,Z389⟩,Z1331,Z2075,Z3279⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z708,Z708⟩,Z1473,(R u107 Z2426 107),Z3441⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1583,(R u114 Z2778 114),Z3653⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4055 u66 66) u115 115),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,Z1207,(R u37 Z1892 37),Z3105⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1395,(R u107 (R u105 Z2200 105) 107),Z3301⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1520,Z2483,Z3519⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1607,Z2822,Z3688⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R Z4198 u66 66) u106 106) u115 115),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1229,(R u101 Z1959 101),Z3208⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1423,Z2329,Z3327⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1536,(R u114 (R u113 Z2558 113) 114),Z3564⟩,⟨⟨(R Z1039 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1039 u68 68),(R Z1039 u68 68)⟩,Z1647,Z2881,Z3759⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1246,(R u101 Z2019 101),Z3261⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1445,(R (R Z2376 u106 106) u109 109),Z3393⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1561,Z2674,Z3613⟩,⟨⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1120,Z1120⟩,Z1669,(R u114 Z2987 114),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3876,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1187,(R u107 Z1815 107),Z3082⟩,⟨⟨(R Z401 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z401 u68 68),(R Z401 u68 68)⟩,Z1355,Z2082,Z3283⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1488,Z2439,Z3456⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1589,Z2787,Z3661⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4085 u66 66),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,Z1211,Z1924,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,Z1411,(R u107 (R u105 Z2210 105) 107),Z3305⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1524,Z2487,Z3530⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1613,(R (R Z2835 u115 115) u117 117),Z3703⟩⟩,⟨⟨⟨Z289,(R (R Z4223 u66 66) u115 115),Z289,Z289⟩,Z1234,(R u37 Z1989 37),Z3225⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1427,Z2343,Z3337⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1547,(R u49 Z2589 49),Z3570⟩,⟨⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1651,Z2889,Z3763⟩⟩,⟨⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,Z1252,Z2063,Z3267⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1450,Z2390,Z3399⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1565,Z2749,Z3617⟩,⟨⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1673,Z3004,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1199,Z1837,Z3094⟩,⟨⟨(R Z405 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z405 u68 68),(R Z405 u68 68)⟩,Z1359,(R u41 Z2124 41),Z3293⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1503,(R Z2458 u44 44),Z3465⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1599,Z2795,Z3674⟩⟩,⟨⟨⟨Z260,(R (R Z4135 u66 66) u115 115),Z260,Z260⟩,Z1215,(R u37 Z1934 37),Z3168⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,Z1415,(R u107 Z2254 107),Z3309⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1528,(R u114 (R u113 Z2550 113) 114),Z3536⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1618,Z2844,Z3712⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5924 u106 106),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1238,(R u37 Z1993 37),Z3234⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1431,Z2347,Z3353⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1552,(R u114 Z2665 114),Z3577⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1658,Z2946,Z3773⟩⟩,⟨⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,(R (R Z1279 u9 9) u57 57),Z2067,Z3271⟩,⟨⟨Z687,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z687,Z687⟩,Z1454,(R (R Z2408 u43 43) u45 45),Z3427⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1575,(R (R Z2757 u50 50) u53 53),Z3635⟩,⟨Z1147,Z1731,(R u107 Z3031 107),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1171,(R (R Z1756 u33 33) u50 50),Z3052⟩,⟨⟨Z382,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z382,Z382⟩,Z1307,Z2072,Z3276⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,Z1459,Z2417,Z3436⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1580,Z2774,Z3649⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z4036 u66 66) u115 115),(R u4 Z159 4),(R u4 Z159 4)⟩,Z1204,(R Z1887 u68 68),Z3102⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z474,Z474⟩,Z1385,(R u107 (R u105 Z2197 105) 107),Z3298⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z729,Z729⟩,Z1511,Z2471,Z3514⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1604,Z2806,Z3683⟩⟩,⟨⟨⟨Z265,(R Z4188 u66 66),Z265,Z265⟩,Z1220,(R u101 Z1954 101),Z3187⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1420,(R u107 Z2259 107),Z3317⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z782,Z782⟩,Z1533,(R u114 (R u113 Z2555 113) 114),Z3543⟩,⟨⟨(R Z1036 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z1637,(R (R Z2866 u40 40) u52 52),Z3756⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,Z1243,(R u101 Z2007 101),Z3245⟩,⟨⟨(R Z616 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z616 u68 68),(R Z616 u68 68)⟩,Z1442,Z2370,Z3386⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1558,(R u114 Z2670 114),Z3593⟩,⟨⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1665,(R (R Z2968 u50 50) u57 57),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3868,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1179,Z1790,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z394,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z394,Z394⟩,Z1332,Z2076,Z3280⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z709,Z709⟩,Z1475,(R u107 Z2427 107),Z3452⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1584,(R u114 Z2779 114),Z3654⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4058 u66 66),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,Z1208,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z3109⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,Z1407,(R u107 (R u105 Z2207 105) 107),Z3302⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1521,Z2484,Z3521⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1608,Z2823,Z3697⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4211 u66 66) u115 115),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1230,Z1976,Z3209⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,Z1424,Z2340,Z3331⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1537,(R u114 Z2574 114),Z3566⟩,⟨⟨(R Z1040 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z1648,Z2886,Z3760⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1247,Z2028,Z3262⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1447,(R (R Z2377 u106 106) u109 109),Z3394⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1562,(R Z2679 u115 115),Z3614⟩,⟨⟨Z1129,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1129,Z1129⟩,Z1670,(R u114 Z2990 114),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3879,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,Z1195,(R u67 Z1817 67),Z3085⟩,⟨⟨(R Z402 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z402 u68 68),(R Z402 u68 68)⟩,Z1356,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3284⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,Z1491,Z2445,Z3458⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1590,Z2792,Z3665⟩⟩,⟨⟨⟨Z247,(R (R Z4090 u66 66) u115 115),Z247,Z247⟩,Z1212,(R u37 Z1930 37),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,Z1412,(R u107 (R u105 Z2211 105) 107),Z3306⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1525,(R u49 Z2498 49),Z3531⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1615,(R (R Z2836 u115 115) u117 117),Z3706⟩⟩,⟨⟨⟨Z293,(R (R Z4224 u66 66) u115 115),Z293,Z293⟩,Z1235,(R u37 Z1990 37),Z3228⟩,⟨⟨(R Z588 u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1428,Z2344,Z3339⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1548,(R u49 Z2590 49),Z3572⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z1653,Z2890,Z3764⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6268 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1253,Z2064,Z3268⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1451,Z2391,Z3422⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z812,Z812⟩,Z1572,Z2750,Z3618⟩,⟨⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1674,Z3006,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3885,(R u4 Z155 4),(R u4 Z155 4)⟩,Z1200,(R (R (R Z1858 u40 40) u44 44) u52 52),Z3097⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1360,(R u41 Z2125 41),Z3294⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1505,(R Z2459 u40 40),Z3508⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z895,Z895⟩,Z1600,Z2796,Z3675⟩⟩,⟨⟨⟨Z261,(R (R Z4148 u66 66) u115 115),Z261,Z261⟩,Z1216,(R Z1950 u40 40),Z3175⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,Z1416,(R u107 Z2255 107),Z3310⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1529,(R u114 (R u113 Z2551 113) 114),Z3538⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z989,Z989⟩,Z1620,(R (R Z2861 u40 40) u52 52),Z3713⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6136 u106 106),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1239,(R Z2002 u40 40),Z3235⟩,⟨⟨(R Z612 u68 68),(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z612 u68 68),(R Z612 u68 68)⟩,Z1432,Z2348,Z3372⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1554,(R u114 Z2666 114),Z3578⟩,⟨⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1095,Z1095⟩,Z1660,Z2958,Z3784⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1281,Z2068,Z3272⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1455,(R u107 Z2413 107),Z3430⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1576,(R (R Z2759 u50 50) u53 53),Z3642⟩,⟨Z1148,Z1742,Z3032,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35716 ok35716)
