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
private def s45400 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 22012305476) (lf 140204444672183)) (node (node (lf 927837191354318991) (lf 810727101253828624) (lf 927837191354318991) (lf 927837191354318991)) (lf 132503030849705) (lf 2768980) (lf 70926621089857)) (node (node (lf 12483526811) (lf 1144001175226695710) (lf 12483526811) (lf 12483526811)) (lf 8120606745) (lf 1843297) (lf 3473693)) (node (node (lf 106113677910173) (lf 1135007169977434146) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148511) (lf 16980484269) (lf 3391821))) (node (node (node (lf 1630375) (lf 113256543404036) (lf 1630375) (lf 1630375)) (lf 8707709974640019669132) (lf 5167947789) (lf 69827377979451)) (node (node (lf 114910844690577) (lf 774702701744504856) (lf 114910844690577) (lf 114910844690577)) (lf 8855234388183685070992) (lf 2023575) (lf 141304224686305)) (node (node (lf 121506572181645) (lf 783720896249823266) (lf 121506572181645) (lf 121506572181645)) (lf 138001260109995) (lf 9445746397716005126304) (lf 3522857)) (node (node (lf 123708011454617) (lf 918844280247222306) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 140203907735727) (lf 3162463))) (node (node (node (lf 42333143965709) (lf 918834385179476022) (lf 42333143965709) (lf 42333143965709)) (lf 7010555477762724118670) (lf 5302181903) (lf 9445872510601273245884)) (node (node (lf 99516339658901) (lf 711654505313452060) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319574692) (lf 68725987057693) (lf 3416479)) (node (node (lf 86441664369572614550798358) (lf 864786790262095906) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33538661785629) (lf 7986864231) (lf 3162419)) (node (node (lf 11611218085) (lf 113255335444514) (lf 11611218085) (lf 11611218085)) (lf 106115691421873) (lf 141303419363561) (lf 3506535))) (node (node (node (lf 25840603766799) (lf 109955994894340) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 132506252353743) (lf 70927023841401)) (node (node (lf 1302679) (lf 1144000075715067932) (lf 1302679) (lf 1302679)) (lf 1107989974220062870) (lf 69825498701855) (lf 3408145)) (node (node (lf 53328528793625) (lf 98961684070434) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 1117024664621220008) (lf 3522881)) (node (node (lf 1384489) (lf 1135030259721961506) (lf 1384489) (lf 1384489)) (lf 13758963909) (lf 2007157) (lf 3375481)))) (node (node (node (node (lf 4630618117) (lf 86868263944196) (lf 4630618117) (lf 4630618117)) (lf 59926672416781) (lf 7969930299079227113608) (lf 2039929)) (node (node (lf 1224996691971784716) (lf 918813493921333264) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 106114751766697) (lf 7852433477) (lf 141304359002353)) (node (node (lf 85835946946058649289785356) (lf 819747494782369826) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8120508441) (lf 1585337444088922204) (lf 3490079)) (node (node (lf 123705863954585) (lf 102260219002914) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672815) (lf 1957999) (lf 3539277))) (node (node (node (lf 13490069641) (lf 131948912361476) (lf 13490069641) (lf 13490069641)) (lf 91277957943850287122169894) (lf 12249124504285601103884) (lf 17047707834)) (node (node (lf 7674638256168252850316) (lf 837753097467215896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 15101272217) (lf 141303956250817)) (node (node (lf 8117288054694580748428) (lf 900814488306286626) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026797) (lf 23757373474) (lf 3375405)) (node (node (lf 8265006124671624741008) (lf 109958008471586) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015642808479) (lf 139654084812974) (lf 3408225))) (node (node (node (lf 42334217674757) (lf 1144052852273938516) (lf 42334217674757) (lf 42334217674757)) (lf 8781505959233624260750) (lf 12322920488879339913230) (lf 115457138711704186097745982)) (node (node (lf 1237015) (lf 810733698323595292) (lf 1237015) (lf 1237015)) (lf 1098981675319459988) (lf 12839492374438441746460) (lf 3482023)) (node (node (lf 7010483411371519295630) (lf 95663149137954) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 95509714830349899516968988) (lf 7986798631) (lf 3391803)) (node (node (lf 1368103) (lf 1117005965339246626) (lf 1368103) (lf 1368103)) (lf 141300197630113) (lf 141303419363505) (lf 3342701))) (node (node (node (lf 1215997190170869775) (lf 123151745040388) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 62126769446957) (lf 132505178579145) (lf 70927023808625)) (node (node (lf 1261025489527685140) (lf 810734797835223070) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8120623157) (lf 1576329145188204574) (lf 3522833)) (node (node (lf 18143888220177) (lf 1116991671687872546) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971869) (lf 62129722466349) (lf 3342663)) (node (node (lf 1333091880732508196) (lf 138546787434530) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 179225630408775) (lf 68727329169461) (lf 3473785)))) (node (node (node (node (lf 1171593) (lf 95664357097476) (lf 1171593) (lf 1171593)) (lf 90673421184014633310388236) (lf 8560262142083443753096) (lf 141303956300009)) (node (node (lf 1225005489071464460) (lf 79171682582544) (lf 1225005489071464460) (lf 1225005489071464460)) (lf 132504104607917) (lf 1777863) (lf 141304358969569)) (node (node (lf 85837127663781805736230924) (lf 927833887449874466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178115550791936065562) (lf 1585337444088922144) (lf 3162407)) (node (node (lf 88521223381137) (lf 927847081589604386) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405487) (lf 69826572574799) (lf 3490127))) (node (node (node (lf 92919001391241) (lf 7600842263873569800208) (lf 92919001391241) (lf 92919001391241)) (lf 97318524510375) (lf 14027432077) (lf 114852675792889672121417788)) (node (node (lf 46731190542357) (lf 927825091356803096) (lf 46731190542357) (lf 46731190542357)) (lf 12483739827) (lf 136904298930329) (lf 9482770506747171569856)) (node (node (lf 8117414157133615890572) (lf 1008900880973791266) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860077) (lf 1908901) (lf 3506477)) (node (node (lf 417827) (lf 1144024264971190306) (lf 417827) (lf 417827)) (lf 9371810785588751548590) (lf 70926084186161) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 86863700541444) (lf 112710479126669) (lf 112710479126669)) (lf 26941189365777) (lf 14027448463) (lf 141304358887647)) (node (node (lf 152835740385303) (lf 918820090991099932) (lf 152835740385303) (lf 152835740385303)) (lf 7986405399) (lf 139103053652125) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 1116988373152940066) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472891) (lf 16175145161) (lf 3244349)) (node (node (lf 10846928735012546469922) (lf 6845792290) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9445602264933595480224) (lf 132506789224625) (lf 3457393))) (node (node (node (lf 13892722831) (lf 138546786877444) (lf 13892722831) (lf 13892722831)) (lf 62125695639569) (lf 132505178579089) (lf 70927023611969)) (node (node (lf 972865490711134356) (lf 918821190502727710) (lf 972865490711134356) (lf 972865490711134356)) (lf 3691323417) (lf 140202833862863) (lf 3293463)) (node (node (lf 53328528777233) (lf 900819985864507426) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956091) (lf 1639378441399271468) (lf 3457353)) (node (node (lf 8560081976655523119240) (lf 1144046255204073506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646791) (lf 16712114357) (lf 3244411)))) (node (node (node (node (lf 1237135) (lf 105559961894916) (lf 1237135) (lf 1237135)) (lf 6936768500368374268044) (lf 1687756) (lf 1121531563521933528)) (node (node (lf 114908697043081) (lf 1143993478645301264) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 2023647) (lf 141304358772929)) (node (node (lf 103914654638229) (lf 1080956277062172706) (lf 103914654638229) (lf 103914654638229)) (lf 105015911276699) (lf 141302345474257) (lf 3408169)) (node (node (lf 123705863938193) (lf 1080969471201902626) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 69826438291503) (lf 3424597))) (node (node (node (lf 15944059559941) (lf 927828391502659614) (lf 15944059559941) (lf 15944059559941)) (lf 105015105904807) (lf 8707854109071898083468) (lf 9445872513900345131196)) (node (node (lf 29139004465157) (lf 1080947480969101336) (lf 29139004465157) (lf 29139004465157)) (lf 7852236853) (lf 68725987057749) (lf 3227907)) (node (node (lf 52228882915343) (lf 1135001672419213346) (lf 52228882915343) (lf 52228882915343)) (lf 68723839311925) (lf 2007237) (lf 3440943)) (node (node (lf 29140078338053) (lf 1080976068271767586) (lf 29140078338053) (lf 29140078338053)) (lf 4362575921) (lf 13577380161132323242032) (lf 3309923))) (node (node (node (lf 112160656195725) (lf 98959536439300) (lf 112160656195725) (lf 112160656195725)) (lf 62125695688745) (lf 8781650092566125265038) (lf 9445881521099733975230)) (node (node (lf 12282175639) (lf 85768752349212) (lf 12282175639) (lf 12282175639)) (lf 855784546461073558) (lf 138553297830044) (lf 3162383)) (node (node (lf 35736342749213) (lf 864790088797028386) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138605) (lf 15638012073) (lf 3408193)) (node (node (lf 11745435815) (lf 139646433132578) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 8892402629997261095088) (lf 3178869))) (node (node (node (lf 11745353871) (lf 711647908243685392) (lf 11745353871) (lf 11745353871)) (lf 97318524526737) (lf 132506252353681) (lf 70926889525345)) (node (node (lf 1269787) (lf 86868263976990) (lf 1269787) (lf 1269787)) (lf 4362510361) (lf 14966972575) (lf 3522841)) (node (node (lf 53330676293657) (lf 1008906378532012066) (lf 53330676293657) (lf 53330676293657)) (lf 35738356146207) (lf 139104396091597) (lf 3195211)) (node (lf 1400875) (lf 180324806475844) (lf 69827109511223) (lf 3539325))))) (node (node (node (node (node (lf 17314365444) (lf 79171682435076) (lf 17314365444) (lf 17314365444)) (lf 12483657899) (lf 119311039013001) (lf 16712130743)) (node (node (lf 1187857) (lf 819734300642787344) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 6241820741) (lf 70926620958785)) (node (node (lf 12483543195) (lf 774711497837576226) (lf 12483543195) (lf 12483543195)) (lf 4362412057) (lf 53332690051105) (lf 3490077)) (node (node (lf 123705863954589) (lf 1144014369366392866) (lf 123705863954589) (lf 123705863954589)) (lf 34638576082975) (lf 15906480301) (lf 3440973))) (node (node (node (lf 891803995751956616) (lf 1080977167783411716) (lf 891803995751956616) (lf 891803995751956616)) (lf 8707709976289488437388) (lf 7315628109) (lf 207816020156474)) (node (node (lf 6493974569610265067656) (lf 783709901133463576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320592) (lf 1108007568620961942) (lf 141304224686273)) (node (node (lf 121508719730837) (lf 810742494416699426) (lf 121508719730837) (lf 121508719730837)) (lf 138001260109979) (lf 9445746397715736690848) (lf 3162411)) (node (node (lf 123708011454609) (lf 927851479636181026) (lf 123708011454609) (lf 123708011454609)) (lf 105015911243935) (lf 132507191861423) (lf 3211615))) (node (node (node (lf 42334217707533) (lf 927843783457488954) (lf 42334217707533) (lf 42334217707533)) (lf 8781442908838841073806) (lf 7449862223) (lf 69827243663455)) (node (node (lf 10470228117) (lf 756690501989842972) (lf 10470228117) (lf 10470228117)) (lf 1098981675319574676) (lf 68725718556749) (lf 3424517)) (node (node (lf 86441664369572614550798350) (lf 900815587817930786) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810925) (lf 7449927751) (lf 3424565)) (node (node (lf 12148088997) (lf 1008919572671741986) (lf 12148088997) (lf 12148088997)) (lf 141300197744817) (lf 132507192074449) (lf 3178861))) (node (node (node (lf 43432789811215) (lf 112155286585348) (lf 43432789811215) (lf 43432789811215)) (lf 26941055115281) (lf 123709085573265) (lf 70927023841393)) (node (node (lf 12282224791) (lf 756691601501470750) (lf 12282224791) (lf 12282224791)) (lf 4362526773) (lf 69825364353055) (lf 3440913)) (node (node (lf 35736342749201) (lf 1008905279020367906) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472861) (lf 1941613) (lf 3547567)) (node (node (lf 26940786663461) (lf 1144037459110920226) (lf 26940786663461) (lf 26940786663461)) (lf 13691846853) (lf 68727597867093) (lf 3408249)))) (node (node (node (node (lf 2483200005) (lf 92365822164996) (lf 2483200005) (lf 2483200005)) (lf 59927477723149) (lf 8560226109437932765320) (lf 8658034807)) (node (node (lf 1225005488064806924) (lf 927820693310291984) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 97318390276241) (lf 7852433429) (lf 141304359002337)) (node (node (lf 85837127537679366701088780) (lf 864783491727163426) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1531963) (lf 1585320401457348640) (lf 3178789)) (node (node (lf 106113677910161) (lf 1116994970222805026) (lf 106113677910161) (lf 106113677910161)) (lf 69823216672799) (lf 69826572574823) (lf 3359055))) (node (node (node (lf 11342651529) (lf 136347495743492) (lf 11342651529) (lf 11342651529)) (lf 91277957880799342247591950) (lf 14027432133) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 864774695634092056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1378131176279400482) (lf 16711885001) (lf 141303956119745)) (node (node (lf 8117414157133615939732) (lf 918828887084204066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 1941737) (lf 3391789)) (node (node (lf 303139) (lf 1080973869248479266) (lf 303139) (lf 303139)) (lf 140200551833775) (lf 131957436039342) (lf 3440993))) (node (node (node (lf 42334217805837) (lf 79167119032324) (lf 42334217805837) (lf 42334217805837)) (lf 1450033) (lf 14027448519) (lf 115457138711701987074490430)) (node (node (lf 30238650343447) (lf 819740897712554012) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 139103322218701) (lf 3490053)) (node (node (lf 8191075032088930599054) (lf 1008901980485435426) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187765) (lf 6912794663) (lf 3440955)) (node (node (lf 56628003282983) (lf 1135020364117164066) (lf 56628003282983) (lf 56628003282983)) (lf 869299194305052832) (lf 141303419347121) (lf 3375473))) (node (node (node (lf 1216014783430770703) (lf 6845382660) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 62125695672337) (lf 114912724066449) (lf 70927023808609)) (node (node (lf 119307280490633) (lf 819741997224181790) (lf 119307280490633) (lf 119307280490633)) (lf 4362526761) (lf 15101321423) (lf 3162391)) (node (node (lf 35736342732825) (lf 1135006070465789986) (lf 35736342732825) (lf 35736342732825)) (lf 139100905906333) (lf 68726792233005) (lf 3375433)) (node (node (lf 128104984289447) (lf 139646433280034) (lf 128104984289447) (lf 128104984289447)) (lf 179227241070663) (lf 1675407239156768820) (lf 3506553)))) (node (node (node (node (lf 1237129) (lf 98962892029956) (lf 1237129) (lf 1237129)) (lf 103915460059277) (lf 647245) (lf 9445854497302812360920)) (node (node (lf 97316511015053) (lf 1080943082922590224) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 2023641) (lf 141304358969537)) (node (node (lf 86322065875085) (lf 92364614205474) (lf 86322065875085) (lf 86322065875085)) (lf 94905178124557991190806554) (lf 1585337444088905760) (lf 3309863)) (node (node (lf 106113677893785) (lf 105558753935394) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 69826572574767) (lf 3227987))) (node (node (node (lf 110512261243017) (lf 927820694921265168) (lf 110512261243017) (lf 110512261243017)) (lf 131403519221927) (lf 14832738501) (lf 114852675792886373586534460)) (node (node (lf 29138736029701) (lf 83568521134104) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 1117015867454455960) (lf 9482770506746634698944)) (node (node (lf 1302559) (lf 94564845453346) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 2007277) (lf 3522861)) (node (node (lf 1351717) (lf 112155823800354) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 1657395039200723052) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 92361661366276) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 16040714439) (lf 140204578824383)) (node (node (lf 10671562903) (lf 927827290380058652) (lf 10671562903) (lf 10671562903)) (lf 93696104730988573316399126) (lf 138553499295948) (lf 3383707)) (node (node (lf 1318945) (lf 1135002771930857506) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 16175145129) (lf 3326269)) (node (node (lf 10847144912192706764834) (lf 131948912214050) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1153027620231053472) (lf 141303419117745) (lf 3482023))) (node (node (node (lf 96217938927759) (lf 139646432722948) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 132506252353737) (lf 70926889590897)) (node (node (lf 972861642219094152) (lf 927828389891686430) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120623145) (lf 123710025097375) (lf 3424537)) (node (node (lf 53330676293661) (lf 918834384642424866) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211759) (lf 16980517101) (lf 3490121)) (node (node (lf 1044928033423917192) (lf 1135043453861691426) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695943) (lf 16980549813) (lf 3391869)))) (node (node (node (node (lf 1368207) (lf 109958008471556) (lf 1368207) (lf 1368207)) (lf 8707709976289488486564) (lf 1679437) (lf 1153058410315186392)) (node (node (lf 97317584773261) (lf 702645107035439128) (lf 97317584773261) (lf 97317584773261)) (lf 132504104607889) (lf 1826967) (lf 141304224751857)) (node (node (lf 121506840682645) (lf 1116985074618007586) (lf 121506840682645) (lf 121506840682645)) (lf 138001528610995) (lf 9445746397716005191888) (lf 3424553)) (node (node (lf 123708011454621) (lf 1116998268757737506) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 61029808201775) (lf 3473749))) (node (node (node (lf 24740152582149) (lf 7600878305864728363048) (lf 24740152582149) (lf 24740152582149)) (lf 131403384971431) (lf 1695823) (lf 9445872513900345000124)) (node (node (lf 46731190509573) (lf 1116976278524936216) (lf 46731190509573) (lf 46731190509573)) (lf 64325524299813) (lf 53332555767837) (lf 3326211)) (node (node (lf 34636696838159) (lf 1144008871808172066) (lf 34636696838159) (lf 34636696838159)) (lf 35738221912093) (lf 2007205) (lf 3457327)) (node (node (lf 10773132750418941878306) (lf 1117004865827602466) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4362575905) (lf 1657395039200722992) (lf 3342691))) (node (node (node (lf 112161729937549) (lf 100059182284804) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622097) (lf 123709085573321) (lf 9445881521099197104318)) (node (node (lf 1253527) (lf 1080949679992356892) (lf 1253527) (lf 1253527)) (lf 1107989974220161190) (lf 1826911) (lf 3244303)) (node (node (lf 53328528793629) (lf 900818886352863266) (lf 53328528793629) (lf 53328528793629)) (lf 106115557138589) (lf 136905372803273) (lf 3440961)) (node (node (lf 12282306727) (lf 123152148201506) (lf 12282306727) (lf 12282306727)) (lf 42336097181701) (lf 9445818464107209818288) (lf 3228021))) (node (node (node (lf 13892837519) (lf 756683904920076304) (lf 13892837519) (lf 13892837519)) (lf 132503030849709) (lf 8855446076609906966728) (lf 70926889525313)) (node (node (lf 32437673631771) (lf 1080950779503984670) (lf 32437673631771) (lf 32437673631771)) (lf 8120705077) (lf 17114587295) (lf 3244315)) (node (node (lf 53330676293649) (lf 100062403674146) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956079) (lf 139104396091565) (lf 3244363)) (node (lf 32438747504683) (lf 180324806475844) (lf 66528440279095) (lf 3359103))))) (node (node (node (node (node (lf 1409392645) (lf 83569729011716) (lf 1409392645) (lf 1409392645)) (lf 12483674283) (lf 128107132035209) (lf 17114783927)) (node (node (lf 26940249612303) (lf 864770297587580944) (lf 26940249612303) (lf 26940249612303)) (lf 132504104607919) (lf 7852499029) (lf 70926084087873)) (node (node (lf 1286173) (lf 783718697226534946) (lf 1286173) (lf 1286173)) (lf 8120705065) (lf 70925010329633) (lf 3522845)) (node (node (lf 88521357598865) (lf 864793387331960866) (lf 88521357598865) (lf 88521357598865)) (lf 69823216705567) (lf 139104127393965) (lf 3457357))) (node (node (node (lf 10268844169) (lf 6845792260) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 6241755149) (lf 140204713140411)) (node (node (lf 7674566190327676371080) (lf 810731499300339736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497287824) (lf 15101272265) (lf 141304224555201)) (node (node (lf 121508719730829) (lf 819749693805658146) (lf 121508719730829) (lf 121508719730829)) (lf 1548349) (lf 9445746396616225063072) (lf 3195179)) (node (node (lf 7084274890716363292816) (lf 109956800512034) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866543) (lf 140203773255855) (lf 3318163))) (node (node (node (lf 24740957888517) (lf 1008919572671791182) (lf 24740957888517) (lf 24740957888517)) (lf 8781505959783715651726) (lf 6375989263) (lf 115457138711704186634747998)) (node (node (lf 12080840853) (lf 774704900767760412) (lf 12080840853) (lf 12080840853)) (lf 1098977826827436180) (lf 51132995575837) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 918829986595848226) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570745373) (lf 7449927719) (lf 3424567)) (node (node (lf 12148121765) (lf 113256543404066) (lf 12148121765) (lf 12148121765)) (lf 106115557105825) (lf 132507192074417) (lf 3244397))) (node (node (node (lf 43433863553039) (lf 113254932430852) (lf 43433863553039) (lf 43433863553039)) (lf 62125695672361) (lf 132505178595473) (lf 70927023841377)) (node (node (lf 1499287) (lf 774706000279388190) (lf 1499287) (lf 1499287)) (lf 3691421737) (lf 1576312652513787934) (lf 3457297)) (node (node (lf 53328528793617) (lf 98962892029986) (lf 53328528793617) (lf 53328528793617)) (lf 103915996946589) (lf 68727060930637) (lf 3227975)) (node (node (lf 3288670247) (lf 131948912361506) (lf 3288670247) (lf 3288670247)) (lf 1630279) (lf 68727597867061) (lf 3424633)))) (node (node (node (node (lf 4630814725) (lf 927836086473162756) (lf 4630814725) (lf 4630814725)) (lf 90671650296583557193433100) (lf 8560262138234951729288) (lf 8658034805)) (node (node (lf 10035244966473436872716) (lf 79170474622992) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 132503030833321) (lf 12544308438262509764628) (lf 141304359002305)) (node (node (lf 85837127663781805736280084) (lf 900812289282998306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94902964506261946789871642) (lf 12987084341976450695200) (lf 3227941)) (node (node (lf 123705863954577) (lf 900825483422728226) (lf 123705863954577) (lf 123705863954577)) (lf 69823216607263) (lf 62129856897103) (lf 3440975))) (node (node (node (lf 13490135177) (lf 138546787434500) (lf 13490135177) (lf 13490135177)) (lf 91277957943850287122169870) (lf 14832771277) (lf 68726792364093)) (node (node (lf 7674638256168252833928) (lf 900803493189926936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 14564270233) (lf 141303419248833)) (node (node (lf 8117414157133615939724) (lf 927836086473162786) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860085) (lf 2007273) (lf 3440941)) (node (node (lf 319523) (lf 1117002666804314146) (lf 319523) (lf 319523)) (lf 140200551833759) (lf 139654017433774) (lf 3473761))) (node (node (node (lf 9887797121270329483268) (lf 83565165608964) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189365801) (lf 14966989007) (lf 141304358953199)) (node (node (lf 152834129723415) (lf 864776894657347612) (lf 152834129723415) (lf 152834129723415)) (lf 4228309015) (lf 123709890863261) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 95664357097506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 13208400242012120989734) (lf 3473723)) (node (node (lf 56628540153895) (lf 1144027563506122786) (lf 56628540153895) (lf 56628540153895)) (lf 1153027620231151792) (lf 132507057660081) (lf 3408241))) (node (node (node (lf 10671497359) (lf 131948911804420) (lf 10671497359) (lf 10671497359)) (lf 35737416572945) (lf 132506252353741) (lf 70927023743073)) (node (node (lf 720660063086346376) (lf 864777994168975390) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362526745) (lf 17114603743) (lf 3211543)) (node (node (lf 53328528777241) (lf 1144013269854748706) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 1639378441600868396) (lf 3408201)) (node (node (lf 792726454291169416) (lf 1117024657037197346) (lf 792726454291169416) (lf 792726454291169416)) (lf 13893181639) (lf 16980582645) (lf 3187075)))) (node (node (node (node (lf 1368201) (lf 100062403674116) (lf 1368201) (lf 1368201)) (lf 103915728511141) (lf 22146564172) (lf 1153058410315284712)) (node (node (lf 97317584773263) (lf 1116971880478425104) (lf 97317584773263) (lf 97317584773263)) (lf 106114751733905) (lf 1777815) (lf 141304358904033)) (node (node (lf 121506572230805) (lf 1008898681950502946) (lf 121506572230805) (lf 121506572230805)) (lf 105016045559963) (lf 141302345490593) (lf 3326247)) (node (node (lf 123705863938201) (lf 1008911876090232866) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 62129856700463) (lf 3293523))) (node (node (node (lf 900812294652559497) (lf 927827290783072284) (lf 900812294652559497) (lf 900812294652559497)) (lf 105015240155279) (lf 13758931085) (lf 141304224768221)) (node (node (lf 46730922074117) (lf 1008889885857431576) (lf 46730922074117) (lf 46730922074117)) (lf 4094074917) (lf 1810525) (lf 3162371)) (node (node (lf 17044242358287) (lf 1080958476085461026) (lf 17044242358287) (lf 17044242358287)) (lf 35738221977645) (lf 1941701) (lf 3359023)) (node (node (lf 24741763391493) (lf 1008918473160097826) (lf 24741763391493) (lf 24741763391493)) (lf 4362592317) (lf 13577380161132323242032) (lf 3162467))) (node (node (node (lf 112711552966797) (lf 94560953057284) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 16040845519) (lf 140204310388927)) (node (node (lf 100615985504407) (lf 85767544389660) (lf 100615985504407) (lf 100615985504407)) (lf 135801968418983) (lf 123160135041180) (lf 3178765)) (node (node (lf 18144022470681) (lf 1144009971319816226) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021045) (lf 16712016073) (lf 3350935)) (node (node (lf 10847144912193109418018) (lf 136347495596066) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1153027620096835744) (lf 9445818464107210014928) (lf 3506545))) (node (node (node (lf 113810124972175) (lf 684626310479413264) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526761) (lf 123709085524113) (lf 70926889590881)) (node (node (lf 972865490711134344) (lf 86867056017438) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623129) (lf 140202833862815) (lf 3473689)) (node (node (lf 35736342700049) (lf 927841584031383586) (lf 35736342700049) (lf 35736342700049)) (lf 35738356211743) (lf 16175177933) (lf 3539273)) (node (node (lf 1044931881915957384) (lf 1144050653250650146) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1646665) (lf 2023543) (lf 3416479)))) (node (node (node (node (lf 1630351) (lf 112157031759876) (lf 1630351) (lf 1630351)) (lf 8707655931444491223180) (lf 6241755205) (lf 1153058410180968664)) (node (node (lf 97317584773257) (lf 711652306290196504) (lf 97317584773257) (lf 97317584773257)) (lf 7084346957107568115856) (lf 2023623) (lf 141304224751841)) (node (node (lf 121506840682637) (lf 1134999473395925026) (lf 121506840682637) (lf 121506840682637)) (lf 105015911211163) (lf 8302034753247350751392) (lf 3457321)) (node (node (lf 106113677861009) (lf 1135012667535654946) (lf 106113677861009) (lf 106113677861009)) (lf 106115691307167) (lf 69826438094895) (lf 3539285))) (node (node (node (lf 42332338626565) (lf 918829987132964910) (lf 42332338626565) (lf 42332338626565)) (lf 131404458746027) (lf 6375989319) (lf 9445872513899808129212)) (node (node (lf 46732801187861) (lf 1134990677302853656) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025196665124454420) (lf 68725987057741) (lf 3350935)) (node (node (lf 52228882882575) (lf 810743593928343586) (lf 52228882882575) (lf 52228882882575)) (lf 68723839311917) (lf 1613989) (lf 3506479)) (node (node (lf 10773132750418740527108) (lf 1135019264605519906) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8657575985) (lf 1657395039200706608) (lf 3359079))) (node (node (node (lf 112161730035853) (lf 102258473975812) (lf 112161730035853) (lf 112161730035853)) (lf 62126769446959) (lf 132505178595529) (lf 9445881518900173848766)) (node (node (lf 12282175639) (lf 1116978477548191772) (lf 12282175639) (lf 12282175639)) (lf 1107989974220161174) (lf 69825498701903) (lf 3326223)) (node (node (lf 18144022437905) (lf 918833285130780706) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472885) (lf 136905372803241) (lf 3473729)) (node (node (lf 12282355879) (lf 1080987063388209186) (lf 12282355879) (lf 12282355879)) (lf 46734143692805) (lf 9445818464106941382832) (lf 3342709))) (node (node (node (lf 13892968591) (lf 774698303697993744) (lf 13892968591) (lf 13892968591)) (lf 106114751783081) (lf 8855446076609906933904) (lf 70926889394241)) (node (node (lf 155035032059931) (lf 1116979577059819550) (lf 155035032059931) (lf 155035032059931)) (lf 3557105689) (lf 140202699514015) (lf 3391773)) (node (node (lf 88521357631641) (lf 1080963973643681826) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956063) (lf 132507057627309) (lf 3293515)) (node (lf 1342097980676988962) (lf 180324806475844) (lf 69826975162423) (lf 3383707))))) (node (node (node (node (node (lf 2483134469) (lf 85768752300036) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 8560262142083443769540) (lf 139654621749430)) (node (node (lf 26940249612301) (lf 900799095143415824) (lf 26940249612301) (lf 26940249612301)) (lf 132503030849681) (lf 6241820693) (lf 141304359002361)) (node (node (lf 51129237069837) (lf 810740295393411106) (lf 51129237069837) (lf 51129237069837)) (lf 8120705049) (lf 70925010313249) (lf 3359007)) (node (node (lf 106113677910169) (lf 900822184887795746) (lf 106113677910169) (lf 106113677910169)) (lf 34638307647519) (lf 1135039063399170220) (lf 3490125))) (node (node (node (lf 11342585993) (lf 123152148201476) (lf 11342585993) (lf 11342585993)) (lf 91276186993368266130636814) (lf 7315496973) (lf 16913490106)) (node (node (lf 7674638247921714299016) (lf 819738698689298456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 16711950553) (lf 141303956250849)) (node (node (lf 6936696433977169445004) (lf 864785690750451746) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 843811) (lf 3244331)) (node (node (lf 8265006124671624773776) (lf 1008916274136809506) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 139654084813006) (lf 3375457))) (node (node (node (lf 42333143932933) (lf 1144027563506319438) (lf 42333143932933) (lf 42333143932933)) (lf 8781505959783715618958) (lf 7449731087) (lf 115457138711704186634747966)) (node (node (lf 12080873621) (lf 783712100156719132) (lf 12080873621) (lf 12080873621)) (lf 9002857884217955877012) (lf 68725718556701) (lf 3457285)) (node (node (lf 105014166282383) (lf 927837185984806946) (lf 105014166282383) (lf 105014166282383)) (lf 95509714830349899919687724) (lf 7986798663) (lf 3359035)) (node (node (lf 98967590600869) (lf 1080977167783411746) (lf 98967590600869) (lf 98967590600869)) (lf 141300197728417) (lf 141303419363537) (lf 3309933))) (node (node (node (lf 43433863667727) (lf 5637423108) (lf 43433863667727) (lf 43433863667727)) (lf 35737416605713) (lf 123709085556937) (lf 70927023841345)) (node (node (lf 1253401) (lf 783713199668346910) (lf 1253401) (lf 1253401)) (lf 3691421721) (lf 1576329145255452702) (lf 3490065)) (node (node (lf 53330676293663) (lf 1080962874132037666) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 68727060930605) (lf 3293511)) (node (node (lf 3288670245) (lf 136347495743522) (lf 3288670245) (lf 3288670245)) (lf 56630151028807) (lf 66528305913909) (lf 3449251)))) (node (node (node (node (lf 9592613182896179609605) (lf 94564845453316) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 90673421238059478307651620) (lf 8560262142083443769480) (lf 1693423836756623476)) (node (node (lf 1225005489071464462) (lf 1008885487810920464) (lf 1225005489071464462) (lf 1225005489071464462)) (lf 106114751766673) (lf 1827033) (lf 141304358969585)) (node (node (lf 85837127663781805736280076) (lf 918826688060915746) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94905178124558541550665754) (lf 12987084341976450695200) (lf 3326245)) (node (node (lf 123708011454623) (lf 918839882200645666) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 62129856897071) (lf 3457359))) (node (node (node (lf 13490266249) (lf 139646433280004) (lf 13490266249) (lf 13490266249)) (lf 91277957943850287122137102) (lf 15906513101) (lf 114852675792889672658288700)) (node (node (lf 1220629) (lf 918817891967844376) (lf 1220629) (lf 1220629)) (lf 12483723443) (lf 16711884953) (lf 9482770506747171700960)) (node (node (lf 8117414155484147122316) (lf 94563637493794) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064438813) (lf 1908933) (lf 3457325)) (node (node (lf 352291) (lf 1135017065582231586) (lf 352291) (lf 352291)) (lf 140200551768223) (lf 1974385) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 85764188897284) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 16040730831) (lf 141304358953151)) (node (node (lf 152835740336151) (lf 900805692213182492) (lf 152835740336151) (lf 152835740336151)) (lf 3691307031) (lf 139103322218653) (lf 3522821)) (node (node (lf 8191210140627843072142) (lf 1080959575597105186) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187741) (lf 16712081641) (lf 3506491)) (node (node (lf 56628540203047) (lf 123151745450018) (lf 56628540203047) (lf 56628540203047)) (lf 1153027620231151776) (lf 141303419314385) (lf 3441009))) (node (node (node (lf 11745239183) (lf 136347495186436) (lf 11745239183) (lf 11745239183)) (lf 62126769446953) (lf 123709085556881) (lf 70927023743041)) (node (node (lf 7969714099905612644488) (lf 900806791724810270) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120705079) (lf 15101321375) (lf 3227927)) (node (node (lf 35736342732817) (lf 864791188308672546) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244527) (lf 1639371844329504812) (lf 3424585)) (node (node (lf 1044931881915957412) (lf 1135039055815114786) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 13893181639) (lf 139104933028021) (lf 3219847)))) (node (node (node (node (lf 1630345) (lf 102261426962436) (lf 1630345) (lf 1630345)) (lf 130304812916909) (lf 1695949) (lf 1153058410315284696)) (node (node (lf 114909770817679) (lf 1134986279256342544) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607913) (lf 1827015) (lf 141304358904001)) (node (node (lf 88521223348365) (lf 92365822165026) (lf 88521223348365) (lf 88521223348365)) (lf 105015911276715) (lf 123709890961617) (lf 3375401)) (node (node (lf 106113677893777) (lf 105559961894946) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372719) (lf 69826438291535) (lf 3391829))) (node (node (node (lf 1155085) (lf 927827291991031836) (lf 1155085) (lf 1155085)) (lf 131403519221903) (lf 14832738445) (lf 9445872513900345131228)) (node (node (lf 46732801155093) (lf 83569729093656) (lf 46732801155093) (lf 46732801155093)) (lf 4094074901) (lf 53332555767885) (lf 3195139)) (node (node (lf 52228882915351) (lf 1116987273641295906) (lf 52228882915351) (lf 52228882915351)) (lf 35738221977629) (lf 1941669) (lf 3408175)) (node (node (lf 29139809902597) (lf 112157031759906) (lf 29139809902597) (lf 29139809902597)) (lf 4362592289) (lf 1657386792662171696) (lf 3228003))) (node (node (node (lf 94568470151309) (lf 95660598902788) (lf 94568470151309) (lf 94568470151309)) (lf 26941189333009) (lf 16040714383) (lf 9445881521099734106334)) (node (node (lf 10671562903) (lf 1008892084880687132) (lf 10671562903) (lf 10671562903)) (lf 135802505322663) (lf 138553499295900) (lf 3326221)) (node (node (lf 18144022470673) (lf 819754091852234786) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021021) (lf 16712016041) (lf 3375425)) (node (node (lf 100617059377319) (lf 138546787287074) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 9445818464107210014896) (lf 3539313))) (node (node (node (lf 113811198713999) (lf 702640708988928016) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 132505178546321) (lf 70926889590849)) (node (node (lf 972865490711117960) (lf 1008893184392314910) (lf 972865490711117960) (lf 972865490711117960)) (lf 4362510377) (lf 17114587343) (lf 3490073)) (node (node (lf 53328528744465) (lf 100061195714594) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956087) (lf 16175177901) (lf 3162443)) (node (node (lf 1044931881915941000) (lf 1144052852273938466) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 180324806475844) (lf 69827109511271) (lf 3441021)))) (node (node (node (node (lf 1368215) (lf 1008919572671741956) (lf 1368215) (lf 1368215)) (lf 8707709976289488486540) (lf 7315497029) (lf 2056315)) (node (node (lf 114909770817673) (lf 756688302966587416) (lf 114909770817673) (lf 114909770817673)) (lf 8855301943827497320616) (lf 1630359) (lf 141304224751809)) (node (node (lf 103914386137229) (lf 1144006672784883746) (lf 103914386137229) (lf 103914386137229)) (lf 138001528610987) (lf 9445746397716005191840) (lf 3506473)) (node (node (lf 123705863905425) (lf 1144019866924613666) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117039) (lf 140203907735759) (lf 3178845))) (node (node (node (lf 24740957921293) (lf 927837187595681838) (lf 24740957921293) (lf 24740957921293)) (lf 131403384971407) (lf 7449731143) (lf 9335178535360133824700)) (node (node (lf 46732801122309) (lf 1143997876691812376) (lf 46732801122309) (lf 46732801122309)) (lf 846776247694688404) (lf 53332555702301) (lf 3391749)) (node (node (lf 52231030431767) (lf 819750793317302306) (lf 52231030431767) (lf 52231030431767)) (lf 68723839311901) (lf 1099008067021340836) (lf 3522863)) (node (node (lf 99517413531813) (lf 1144026463994478626) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228421268288176160) (lf 132507192107185) (lf 3457383))) (node (node (node (lf 1171471) (lf 105557411512324) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 114912858284177) (lf 2105473)) (node (node (lf 12282224791) (lf 1134992876326109212) (lf 12282224791) (lf 12282224791)) (lf 1107986125593821334) (lf 53332689936415) (lf 3375377)) (node (node (lf 35736342749209) (lf 927840484519739426) (lf 35736342749209) (lf 35736342749209)) (lf 106115557073053) (lf 136904835670185) (lf 3506497)) (node (node (lf 100067236446375) (lf 1117015860944044066) (lf 100067236446375) (lf 100067236446375)) (lf 46734412128261) (lf 9445818463007429755056) (lf 3252619))) (node (node (node (lf 113811198828687) (lf 783705503086952464) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 8855446076609772716176) (lf 70926621089889)) (node (node (lf 102815008792731) (lf 1134993975837736990) (lf 102815008792731) (lf 102815008792731)) (lf 8120606761) (lf 1144037465621381278) (lf 3440925)) (node (node (lf 88521357631633) (lf 1116992771199516706) (lf 88521357631633) (lf 88521357631633)) (lf 34638576148527) (lf 16980484301) (lf 3342667)) (node (lf 1342104577746755618) (lf 22012305478) (lf 17114800375) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p45400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3043eb8835882e2b544a347d7882e1f543eb87b10ec61ebc3b08bcd108a210c41a8173179f0cac1df4bcd882e2f1c4e18bcb897605cc2894bc9882e271a5e3c41711a52ede11a8417012a2eda59ec4bb0a2525d620b897492bf105c4af41a7967a0ffa0a3c0d9058a0b7c16c80c10926127407a8023028e02540d347e18f961dac3f085bb0a861504244c3f70912183a5e2c32906192b1e2388ac69787175c21785dc9783100451881e8977f06fc0f74a8195020efa5dec065177700ec0454bb9942a1002505c7f50f0210a2372ca0b0dc92ede0a3808094170cfc2638a0b02212ed6301861a9767180c5d8c4af0c352ebe14c80aa975b05f45c74bab943a02425d4c7b10f5e14425d3c1d900fa091a5a2c06504be11245a285ba974b034c5d1c39d00f2053a5d0c7e70f56144a5cfc5990c952e7633f85ba9737159425e8aae97332ab42894b978a8a07a25c0cb8108912e565ab83fe97270cf41df4b1180da2c425c8c0d501d92e3e06080ec971b11a422e841897172ab42dc4b89897e144a5c3c46508e210625c2c06d15b92e0e01f820c8fe71fcc3d44b818f161ff43b5477586c2088a368c6d10ee91e163d686c988521b243c24a35801e28d43b64b7f8392008a5bec5130dfb1bf40884b7b8f52144a5bcc46108da10625bbc35d07a92dd603f814e96e70a5405546c18f9e16da35fc6c10d7e003a5b8c019002602aa57cc10102951dc63e987708da71b4c57c4b6f81be299a37bc7b10ded2ce62368b3896db1494226851e96d719bc2c885ba96d3097c030808e96b710a45ad876c96cf183c51fca3f0ee12d960298b5896c707641214b61811e2d7e22385ba96bb10a43708b5b8fea1e025acc06f04f2029a5abca710b752d5602780a28e3b1f4c38e4b5381b203d25a8c4e1169f143c5a6caad0b751fee3fd864a8f7b1b4c3de854c967f153459f85b2969716345a04a738b1616ea3fdca730ff52d263568524968f1a7426785248fe71fd43f94b4594e61e2a5a1c46708b610625a0c54d0b762cfe53987bc967b28540484b3b88ce2ce626685248eaf28343ab4b3788be11ac20c4b3588c611bc20c4b33873a091a598c5770bb12cbe0c58b00965b06340554b2b81b22bba594c2df149e2c9e1c782ae964b01445204b238bb2177c590c6970b592aa6029829b08e202b227fcaa909fd2c7e029828f14812c760378283150610c40554b1b84fa2c660ec81f4962f10ac2064b158bfe128a589c5f10c392c4602880a4961f133421c4b0d866a0832585c59f08b11bce14c81f48d8b1b143794b098d46177a583c5bb0cbe0f3a582c387044d2c0e3d9851096030a6c23280aa95ff086c18b82b095fb07640f64afb8a7a102a57cc7fb0c952bde2f0860e95eb15f421c4af38bfe186a578c56308712bbe1cb82e095db1cac1084aeb8d3e2ba62f6861c8e0f1c1c3fe87a695cf0844572c5bd0e571cac571c7f50f991d663ac820c8e2b1ab429142db871e0ab416d46bd8d7a1c5256bc4830a2528ee51d808c8e130a0456b46cd8d9a1c22570c6950b592b7e25c87978d821e5c2464add815610c40514adb83b607ca56cc27f15af07640f84ad58b1e16ea569c4a901e92b462678640959f01c414a8acd8346118c0554acb86f2089a564c4ed0a351c0e3668702958f0a642ef4ac583462b0e14a80ac8dcf1b9c3d887d480ef118c0cf80768e8b1f9c3a24ac188c6068c03bc07701551d7e373875f077d2afe0468abd8d9a1b9a55dc2c9058a0d2c1584ab984562ade39a86de956b103422584109567155c0fb4ab18fa21d72557c5130b7a2ab63d687d18fa61f42555c06f03ba008a39dc6c90e751cd63fe873495530e6c1704aa7833a03d2552c19d14bd2a8e1ae8aa18d1a0f3254fc19d01d92a762dd8a7107ed2a6e2dd8a998a860fda54bc4e10a212a561a682049527080412245ef8bde0b22548c67f0b792a3e2de8a8d8da21f5a544ca8908112a2e1ac82c8951314bc207475f8d9a1d7a543c579150b13445374a2387e2288a541c06f0506028a540c75f14ff1ec43d747e58fce1f9253ec0a308a202b253dc0f7092a03b253cc19f01e929de2dd8a758e6a29ce3fe87ca94e31dbc3f387ce94df0da42f7864094db0664237852494d711a41f0840a94d30a5c0fa4a6787320b82532c69909da147a531c1c305912986098812906ae040a52fc4af01e929763fe870694b70fb452cc4ab080d295e0948131069e040a52ac55714a717c430c4a518c3214ec0f94a4f83b60b82526c08f08921b7c3fe878a94970f6c01e8401142a0222524c089142a0ffa523c19b026129162888a43943a023a520c0ad002202a251fc7d30fd128f621b863e94771b8451cc7f50e5528de048800f0dc228d63fa86be94670d74351863894631c7c3b9c7b10ee5283e507864a8f671b443d94a2f8d121752516c7d30dc91bf637e87f50f5128ae01c808894530a042ec47598e561fd43ac4a2786ba1a8c3204a25805e102a511c4ad081128860478a1f8a26287637287d30f59286e36687af0a2528660478a1787f628563b787e70dc5284e0f486e30e371f9c38d4a118fea1bf23a3c7fd0e8d283e3d38a0d8ffa1fea397c6c90e5d282e3e9870094131004503c7ab140b1f9c3b74a0386ce088a2c2c5850445280612182470722080a4ffc43b083127f613485bc93f709744fcc5950b75) (q (ReplayFast.packedGroup 6 0x1e4422447878f1e11223c1c78d08911dfe3c5844888531e1c214477d8f0610a23bcc789085110563bc84148ef71dfc20a47778efa1052367c77b08291b2e3bb8414801f1b3c00746c38d96003a35dc6c3001d000e35d80028d731ae400146b78d6e000a35ac6b5000532160d08ad2963309d458c4c0f8bfe303a536c19914d929e60188a7899030a246424c69804a320223cc1a308f12fe613b8c6897eb036c5fa40dd81ba2fe25d2c18717492cbe03a8b2e95830a0c5604a6b8aa229aa511c02d14452b660138ad8959f009c56741d5835a07520e8c1ad03a1074e0d681d2837b06ac0de41bb835606ea648c0db1791323e0fd822a990f0e740a44bc9895a03d25d5c4b716af2eac2894a758ab22c6c41983e1093e0fc4205840d08d6124c25684ab1062211c45848659066222a41bca750451127e24a849f081919562468429106e1e620f5c41903d6154c14b886513461aa458d81f717860f4c2d6853b0caa1852432c1eb0aa60a5c49681f703b6070c4324ab980c22f42432c83312ea0ba44af476f906621920f5c1eb083111ee3b78400862f0a240e081f683d72e840f58833116211ec18b4823904616ca423c84713450c5e41989c517ae2ae44d1855716360c5c41f881f1066270c32f866d0cf227344e58b4f8bfe2b8e2f6861495732f5c41f881f0cfe211c0ed892d049609f44e1c83310ca20d41ee8822934720cc4e4492d83da14c40fa484790660bd44ba483f9066268a23dc29515ba24b423d48399572023a0f5c1eb08311e0621485bd15c61e0241bc7e70f05135e5ab840083d7321c53d81eb01b62c6c52f80f509261244418883317920c5c26b483183b631245338080862f092c41881f7038220320f5c31703d609f41258a7b190e155c06d80f509261244011808116de135a411c7d50ee6100226bc81f1066135c060886517ae2f1c4d1883711150c5e4118c8708fa0c5a41bc3dd02e22eda18bc0db01ea12442ab8a7b125a3124011852f0a6214b429581d9062e030426bc4d710670004293882089af257c4ba82e913910c5e40f8317101a20c402b80c7087212d426b835d07aa0f2c160868d05620e4c419481f903e00044e148339066149c6474833906e20fc4198839169e211a647cbc7111623cc4a389cd169f05c42708b4e906309ac1298830862f0c5c0638c8d86be322e02a8222862f0d641e5821b05820c5c1024c87990e11ea5d0c4191047208c0008bc888f70a540fa8c8908f62e82644c01b15b9321e20c829515ba24b600d853103d920364068001125932160df8c8386b2088a593c2e1164e0b7a5d0c29516e6006c0fa476f97421dba626cc4d0831320606c8aaa98ff0db432f83d098fb0e840a64c7b80c2023263cc0b9022131362568c4c98ef0d6463ac397079531ce3568c3498e315942de4c6f8d52177223cc6ad08f21482636c7ad0a1d210e252884298d701040484c69869a080410c4c6786be0a240988223037e0312518ca31080131962778c6381c22e8a630c3910795317e1458b54942b28540454c5d80be022a1d1c3a3053d1b1e363800e98b7107c2de4c598aaa1032615c4ef1855315e2a981c10e1101ce039814e98ab13b44004c4d8aa23132629c055026131463538b38989f070c0634c4d88d23112625c1db01ca312c0fa8491012a3122625c60314a131260ed8022988f154c14087090a6e177a564c4cb159131161f8840e98870d8c2688130988311e405447f58bda14fa3a4c7f50e9129b62668a6d187f123c2904c3d81ae061c60d4a958962146a10ec21d152a088a55dc5f1157530ee1ac83cc987313bc0c780e3181530de1d482e0986b154c2ef41d783ae0b62619c4ef031e148a618c27706b20e5c1e647f98ec61fe2617c4cd03061482616c5f5094530460c18c10985713340c1851c985313bc0c1851e89ff180c2518a6709fd20062918bd90a3d1ebe3d788010c89309e35485de984b17fc611c5ed0c252fee3028bfa984313bc0c78c1115f3053c1c98af890031ec44004bf98c0a2fe260fc6eb0fda1f625dfc289177d3006354854f0c35299625481a10d3213b46008a64983b064c06080f0983713ec60a4c19850a091a59dc19b1675305e27d818b182b0e840a74c1387260402608c4a508ce1334277851c981f13b425384a2969f164c3368b4e981b154c14b81ee98170e640a74c0986b2301e0e28222980b17c429f4c03872e091a600c42d0a452ffe253861a97fb12ac30d4bf989522fe25fdc4a517f313b42514bf7875a053a3a1c7e70e852fd625683f109452fce258851e97e30d7c09649c1838227025f7c39d07952fb612f85930b752fae1cb838f04092fa65ae809097cf1a9c5f2c54f0bbd1dd62c0877497c71a140bd8be18b7a109c0484bdf8d1e16842eb4bdd804e07da5edc35d05912f66216841897af106420d8bd5882a1dec3c9c7df0f2612025e9c4fb075e053a5e8c08f156e08ba57ec27515f927062a9828d03ed210e017846707e22a223ebc0390215051e20b82ef05f60c14488895f12ea2f2420b89c503b600ac34080db0766105c0e1884303e607b407980f50ab214b412580c102a6270443289a3178e0f745db888b030a067c13f88f3028e251c41a82ad06f21f5a5dbc039108b2ee4048484383b600ac0e181ed0496036424984910952293c16f802306da08d45db82ad01da) (ReplayFast.packedGroup 6 0x272c4e684af0a9e309209cc76f17ae04cc68d883f07ba207c41d865f10662194200876d140a284437187ab1a3e272433a866b139627340d48187032623cc5e384bb017600e409c41a983d6244468588f30352251c1428d189a3f12bc2a78c0115d617fc4e58665139904e608580890272142a68cc5a1073e0f44122835106c2080a0d4c061196504ce41d8bd7103e106c3b78833116202d4698883f07ba346468f81a90266100436789910ee21bbc37a80e905da034268fcbd7106622c4698883f07ba02d432f857508021dc4695878b097612e446989cb158e17b42f98d1f139132ee65d878a9a6320cc1f883e108d215445128407122212ac6944d199066197c68c89910d0619f433889a313962734697c54f169d34b62ff86149a332f5c41988b107ba02d432f857508021db46958797097612e446989cb06c62b1c1ea85ed052e3462695c65f0bc218344d18d218a9e333268fc30112bd343e3638701022120ee2ba8bd7103e1dbc4198d0f1076346c41f83dd1a26064c4c88401140a1eac28984b50972272c68f89c905f60c144af891101820da42f98a62956f096c0308379156e023a68fc4af0a9e3482689cbd707ba20cc668cbc7097611ea41dc81f0ede20cc458883b1066344a41dcbd7106622c42ba8cd11a3e20ea694c3091391349e25c85e316f5347e2ba83dd080228143d585130a2212d425d84b911a6272c0c086a306c62b1c47983cd0c7a14b42708bc30ca62732687cbd7103e1dbc4198d0f1a3620fc66b8d1f049627144328cd50dd21c84048800700762034146827b1222251c692c1cb03d134862f6869b0c6e190430983570bfe18a268fcd0f1066347c4e48991060a0bec69089109a4720cc4e24d2192be00ac2a981c303ed347e5eb8d1b107e0f7441984af0a9e100450287ab0a2612e43e089ca9a3b0bdc07880c112bd335e3b78bd71a3620fc1ee881f01b620cc66b89a3095e153c35480f10c3a2bac05785e116f612e44e54d1b87e200b45354cd797ae15d41fa83dd03d624442008a050f56144c25d84b905fe257c46989cb0d46335a687c8331162343c6898cd1849620cc1488297101a334468cc9c91a2f0c244884cd18a9e33445eb8cd510ca1ba401d80909a1f20cc4588d0f1a27344c4e488331a2b0c1c4c84d139066153c6688bd70aea0f745048513096a12ec25c88d31396264434d8a6f1a230be44af4c278a9e309a687c833116215d4687883b907e0fc41f08a6b08d215440098015005e176420385df0956124c34b89c90b5a0c2417a8aef1075343e5eb88331a1a12ec25c88d313961a8c1b183d49a1b0f7423d4d0b81ae306a684c5ff0b59341e2c78d058ad216da67dc555094233ec24f4cfd8ab212b467e81f69a07070c2f985730a7d3406021856917d133fe51687d10f711f062f687c099fb14f40e180c7093e03ca67dc5390c3133e621385bc99ef12ac3094cf58c062952679c1c10ee933c6301861499df0f642004ced87c211ac5114ceb804a067458e4ce9832e32a2673c0270aae33960e18ada99c7070456c4ce18a622f6a66ac6d10f662b5c2004ac786c63352328c553004e0a6456385d9014e007403785ad0ca2193632684a299bf0a6c2ba8553004e2b1c2ec8697163616b266ec3f1005229aa66dc5ff0c25336614d8c2699af0d742f98cd589a21902669c18703d5334641f8a5987e20f842348a58999f070c6024ccd8c2a332e249861c99930a6c0cb80a8998f12343828110971f06445c74cc581860b22661c4a9185533060298a40997f036c0cf8cbd804a03d2658c197196132ee3b8840099730e6c1e74cb780da05fc0524cb581b600945524b3380f22cca0f5c02b03d52ade55b822c9967095c0474cb180a232be238829b148132b6355861a95eb015457a4cab80a23292536c46f14d932a601381ea943b28740444ca7895e03c2652c47105322902651c4bb16f71e5c5bd4c45832629ea58bcb17188910ce219842d14453286370808a993f12bc30b4c9d8092326e0da86be94f3036c53c45198c72146431f4c99945a024264bc02f0fb532561b98ab89927098c0f4447588e615442034409894a11d401483f1081130fe027836504452f8e61f852488ef154423b840a825304a4093836909a529ce0bd826d01211ff635d877c8fdf0d7c10f47ed80da306a3f3c6c70f151f7e08d84d48fb712ac2af840c8fa7054c28947c18d3618723dfc19d03d51eee062812e8f7309cc5f147b78cda29ca3dac6a307a91ec606b814a8f4b02bc53d47a189261274206479d89522d4a3cdc39b09da1d56302865c80071d5400147538eaa1d4a387c7550e1d1b763aa86dc8daf1d5436b44818f4a12023bbc7a50eed1bc63d286f08ecf1e943b3478f8fbe1e3a35cc7df0d711c363ef870c8f331f7c3ed46ef8fbe1bba3b2c7df0ec910563f784148d6f1fbc35b47258fde1c923c6c7ed0f191b2e3f686ca8d6b1fb435a47638fda1e82388c7ed0e211b663f686d88dd71fb437547418fda1d02391c7ed0e4512363b1848c8ef31d8c3bc44498f621122214c7b108511b0e3d886c28a9b1f4c2a647878fa61e1a363c7d30d8d1e263f387888d771f9c35d477f8ffa1dfa2a6c7bf0a991e563e0854c8a531eec29447918f7214a23c7c7b70a511e363da8528891b1e74246478b8f3612323c4c799091912063ca84808893))) (q (ReplayFast.packedGroup 6 0x88c5e389cb064a00e40b48d49898e04426a3c57518e535162c58a9c9a8715d41468c349a8313bc0a54b2583322c9269fc4ed0b5934f614b8c349a77150c2db4c8581b63212633c4cd00aa066c6334c85804a321269cc3e108ce288a69bc02b01e934d624c86169a6711bc0d18b1e9a6317dc307440987c21022695c6ad08da068c5f18437195d347e356846d099a066c5f14d1b809209a42b4878097e3013c5f84d198ab20c5a68bc7790e652f760e18bdc8fef1e243fb86329a2715a40da87fc826704cc20c4d09836a1c640f44cd58aaa2baa3c2c5130ad61e125e6c0f501e6064c0634a75852e2b7a4e1c3670441211e257854f184e1aa440fcc01050a34242ea47bb8d0a09cc5ab42b9836e1b1a0f5c3e1095a051e2ac840c82672f5c41982b9116204cc5d0881f0ede07ac4c886850f7621940128ced107e0f742008a050f562f340c881470f7f036c52f47bb97ae2e84342841b0d961f0c419817b04e61eec41f8c59028f051c4e447bb87ba100466a8a050dd21eac3e780910a2616f401d84b90ae10ae641981eb13221eec41981eb13220ae441f83f107c20c0c4888c970df30c1c4e442b997ae04cc5d08d2310661dbc0f5899110ca09cc40f8179016a1a1420d877b0dba0f742008cd51386281437486f9044a1eac04780e90a2204f403541eb97ae20cc15c88b101b6348c0998ba1103e1dbc0f5802519d633b45528947107e27242c783dd080219fc3df8a0512221f3c41ac2590b7507ae41982b91162036c69181331742207c3b78865108e272433f8a7502a6059447981eb107e00b45e441eb97ae036c1fa83dd080207ac50289110f9e09c42dd88350b1601e4674cc1b139929d65eb881f02662e84419876f10ca211c4e4867f057222c406d8a75107e0fc41f0802d095a10342ac891104e22f240c98bc7195312ec01c8b56951f2a3c3904a7597ae207c0998ba110661dbc6918865108e272433f82b911620fd41ee8401140a1dc43d587cf0fd2144c2428d130c1e064c2a081eb0b7609c4488484797ae207c0998ba110660ae445880db1a461dbc2578c591a3220fc1ee8401140a1eac3e788470a2614240a9816509b607ac4798911174609c441a48478cbe19b433c89cd13961e662ff85ed0c2d0ae641987991392345c15c883f005e29d23ccc2b9107e0f841f888330956155464b840d1222004c00a84ff09d30bc44ba42b9903e04cc5d0876f10660fd415c867f09d21e640a98ca91a2d1e661fa8bd70612343448884bb19d2234a274cbd710660f74200876d016a331c4e5857f0cfe18243b886f5140a1eac20d86cf0dde21944238177059603a42888d13060203444af84e10be627343468ac685732f5c0998ba1103e348c3b783dd08021dc437a8a050f9e1eac3b68a1107ea02d441989a31a321e5c15c815302ee058443288f3195203840368911183627342c5866d0b76142412c84db1746251a15cc5e1083610543d186cf0f3203a4289850b0cbe19b433c85eb09d2272c15c81370afe2b1c0868bc69a3312ec25c88d31396335e2bf8cd38bda1a7c5634c59895e0fc41f0802d18b133463738b68994b0c841024c2587e20f84235855914492c462008a710b6d2b7e0fb801503dd04ce40f876f106604cc0a98c251162346c41f8adf10ca11c40128ca5132205cc0b388d3162223ca652c47119620a6c09c8bc700da056c4794adf97ae0f7468d80db02a615d40b2817102f623cc469899119a61004488876d15be27246528cc713960d8c35184d10c8217cc17f895e998f12e4655c5e30f2d329606d80af017e257c60e8c45092600545b782f312e92b7e257854f0d522bac30e80f1139617840578ade984b20cc0bb817902da21944c88cb111a52df62f1833f198d2dde0ce86a316ed20ee3cb876d0fc60ff42a3860e8c630cf43184651830a01b40a7423f83222c920d4c191195504ce40f876f106604cc008801d14d620fc11f806f0ca2348c4a389910f7622c40d48bd710661eec458847116fa20ec6528a411222092c14981cb101a33540da872103d120ee5eb83dd032233423ddc833184919462388bd707ba15d44198cb10536309c4e48401140a1dc43d58bc7097602ec289860d0f1508fe3b78bd7026600740088a6b107e0f7400d805f106621942008a050dc6023c044824b0076203411f899104da24442a981c103e108fe5eb88330ede2194099805f003a0044535883f07ba100450286e3011200e4469803b101a00dc047824b0aea0d7c10f82230a6207040e2891104ae251c03c823f04022f0c2ec81030cbe10b432887ba8ca715d40c9836309a22b1c31e83d10a5a194c5e14651826600740088a6b107e207c3b78cd70326344a099c81f0ede20cc099883b1a3222c44c886510353197c0d44651907620cc4c88d1911620094238865113922df40538299060a24425bec83317ae01445be80bb178d19465eb883b1066264468c88b1004a036c66e883f07ba11c42ba84af1a3e2df405380a50ca20a4c0c88911101a2f1c0da804519aa003a5becbd7106600dc0288053178e203425d833b16f9347e25780af01e5346641d88331a172644612c30705f20bb418189a312be25d46738910907711c42ba88330536337c6138911139204e418488b0827300940ce80aa8267207c419883b0cbe04cc09c899103531a0c33e86711346) (q (ReplayFast.packedGroup 6 0x2012333c52700022f8c26684cb1afe201c0ac83bf0cce19dc41784ed0a46129c41548078a4e00044034d7f8a4e00044164d7d8a4e000430288149af7149c000882d0ace20a26bcc52700022022417c527000220ba292c4a70d3a14926bbc1af035615a41084249848e092413b82029aeb16541154ae784d606bc0d5856900862b9a6b9cb17083235c6251844d081d35be0148b17081e117c20c407f80fe0e740a7483980ca16540d681af107135b603281ad035e08aa6b5c67f0a2535a61b1836100b9359e3b987949acb1aac1ea4d6388e20a6c2ba8c269ac311c466f4d5f83b62dba6aec4671a112ab65568510951707145454d5386ba0f3a6a1c39f1a8535260e687bc9a8716841224d2986b60b220dfc1bf15151bce2a986f29a3b009c5b942b98a9e0ae2688c1170871342e1b4864086a3190431b83510c512d262368b489a13104400b840698a70d7c6294c57940e1422620c36b0c812b861468c571a862b842ec4ba1869e0d8c3134ac98b060a240e08c8c9563070c56f49cd82ee272e504850a938b1b8c04549a3898621924c8c6ad052215dc4bac55108e6177a4a3c40112231db4479c1e70d7d22c625382b98d4e1872099c4a71591007641982b9026600740cf84191162068c685480d804e154c0e080a7003607c237cc29b188116d60e584e9993a342200ec1330572272441984e9132222c46a9841902660ae441984e91322007421b86f9083211bc253851d09322954688401d8572009c20c8133106613a44c8891113462e842378a41014a0a2c13f801d003201b440686f911e6057c2ab8c0f138a23cc4e6894706f219bc2c589750d3a272c19e8567077e2ac42da4975894e25d420c491193462e8409982b9083211bc12582691482014c40644e9883204cc15c8833190a22c427489111a2b009c633c2951857322449644e99a52106467484e8934720cc09982b9134622c44e4c4a901b632f24d1c41902660ae4419846f0aea257c4e48d2b1a29257e25386a70a9e2f9c46985d5050e16b21d5c60507561972469c4ed0d2a148a23ac49708e921962b286730f01211e2b287fc907f12a436ec6ab108e148a15cc1330dba1dbc4198bd70832219469c883f07ba268c48882b902a606840ca899104da319a40fc33f1a910ae65eb88330ede10644d18911026634e441f83dd01b60ae45d08c2b132234740b788d3103e10646ad82f712bd347606d84a91a39356e0608ca69a3b09c45eb83dd08322edc68e88d2985709c420c8a651856272420089c5139a28142c58d578cd234fe3e785ba985712a43558bc79002211e24c8c2e85731064254846d108e264415c816302de23cc61588d2857310646238bd707ba272c15c881f860a272215cc46d18a2153c5e3881f017600e4263833f0be204444af82b90e01311e23684cb0d422f8a423c41908da15d45eb83dd14ca347c356884717c6272425a84cb138a2f1c4e689cb017619842f1883a93471dbc20c8bd7026634e441f83dd1066268c0a981a1032a26446238ba104e6319e5db8bc6988f2f5c419876f0266268c0d08991032a054c01584191a7220fc1ee80db095215d4236855318ce27245e380bb00722df44e584cb0d42146c2ea8c471a7d2df62638b7c98cf1a9c079861d0be2031a4d1c02b0266036c56946dd8dba106240fc6a70c26126429146dd906622c443286dd18ce26446a98bd7103e2e84419876f18ce264413981530266210c41f83dd176e100418388d3140a268c0c186e30aae23cc0488b690076251c4068d4d84ea348e0e08ade98cf207c5d08153026620cc0c7819b11e62f1c6338d231221319e3b7803908362f5c367870d016a04cc0f08843107e0f745db840104d61db4502877114221afc37186f5037602246a680e8903f20cc40f8d53026620cc6ab86f8903f04cc23685751066264463389111a521ab42538be70a9e207a6acc5e10f2d355e2a984a70d4e25d65da82ed12e93556320836100ad352e1b08640911711b463346dd90ca20cc45886dd1116352c6a9c303122135462538555080d352e0998833060e268c2538d4a9a9f0fc425283e108e9352e17c82ed12be33d44ba4d478c06128a445c8331162222c48889911a4704cc41982f112ea34a4674c4a70d56180c617c61b138f14b430b488b8ede2f5c41988b10266210c41f83dd1a4626444458c671742100450286e30f9e30bc04889c70076160c4064c2f82ba05a447988d309de03846178ba30cbe1a644a38bed1399319e14b8d4691172f5c0998843107e20cc3b7888b13920f74458846d085e10045d08a050dc61f3c4e3815d02d223cc46984ef01c2319c5d1880d128e00ec2c7808b0b76017c3348ce8938f2f5c4198133108620fc3b783dd176e0244469803b18ce2032445c4a70d56155c40084990c351b7643288330dba222c13689109117092c419888b04ce09cc40689c70ef707042a98ade8dbb092c41988b102661b74488888b04c609c440689c70b0611b45f38d288dbb092c3b78bd7106622c405a841b02660784421883f07ba222c367877b13221c3436e8d4b1a8e2e84135825f080220343b68a050ee2160c6338a110dc61bd45e3803902d2022435f80e900d606ec6a6c135056a04226a5c76f17ae04cc421883f07ba092c41988b1016a11b4218842f08022e843b6826b1422203463381c119e6) (ReplayFast.packedGroup 6 0x2f96182865f17ca20aa664c52700022e1c053806f1022203461a880f0cbe093c6644da18a4e000404b881901ce339a6ccc04d0002149c4138417006e2bc45c380971032092c1498287101e20446cc85c90b8a16b4673841700021dbc2938cc90d0619f4415882d19b717b42578cda9b33149c000828710220a643338293101e092c20b876f0aea2e1c18188051992197c34185d50a9e20aa664ccc90e761d7439e8a7f0a4e00046c780a500da20240b38d9189be14426c7c5270002054c0c281911012201c1bc833b077d33266c18d89014a06146bc4af18002149c04b8d90813b167c41740978002149c01b8097013a20a45c3829b1992029c09c8807004e20143338af1103a358c04f4af18a4e0004025880f029315dc613809f861220aa04ec097009a00042938827006e05240138029002a004c00b80250cce36544028af1013a02a46c7801d089e36641788259102a300c408409d813e02726c7c5270002302440881ad0356363c38f81e904ca0bc417e880f102a31dc4094d9b86b20f2a6c7c52700021dcc53f840107fe10f441284830a1614240b0866d1af2306c4174c09835a06ac12c81e90e3e1c5c3b98735084310841ff4af18002149c0d681ab04960a0c0f488110e3e1c5c3b987350f920ffc40e84170ede10862208d74813b009c33380291b2a01340008527104e054c0c5809d1012363c4088af1082e207421084251396136c27084590b4a20ba578c0370a4e000420c883309be2bc4132880f0b060bf4604881295e306b40d581e90e3e1c843b98a7f151a10041ff850b07ae10fc25a8af10b6d363e0d681ab000209640f4871f0e2e1dcc39a87c9103a105c3b78ac580ce35d20a4c097009a00042938827006e363c0a480a7014a0a3c14181530316065c40788111012201c025881d082e1dbc26f806715891126224873c829300042938097006e0524402819d01460a3c40782950cce2a0c4088d8f009a209c53d80db104a2a94415867f05fe204c0608807009612ec40e84170ede16542dd87d50f9629fc39a8509088a35d2583c1db1259052629380010292202c14a892d03b6205417a82e71056204c0e18ab2829301340008527104e363c04b8037035a06ac17882fd102a204c6cc8419106611ac6ca81e90e3e1c5c3b9873507fe052422088071aea065c5418810829306b40d581e90e422a344198527000204144af8d7903160e6406f8a8302922044080859506962c1a6ccc1ad0356105c22f881d1b2a10845e0495f82da149c0d681ab000220cc26f81e912be1c7a6c7c5af012e000429380370496029c051819d100a337c4088d810cce0994407830905e20bf44158815102607741cb8359048e0f3422786930b4d36060ec892c99bf092c2938001044a094c12c880f1016070410e852b03ed025e02680010a4e209c01b801100de006c4088019012a360404b882904b224b44054097806e01340008527104e00640ce8805012e01c466f84189b0300dc02680010a4e209c00c8197100e0674402809702a601b440480711066137c03788110832017c562882919bf358c66f882b0612199a562c527000235d439e895f94fe142c25d88248033149c0008071106601bc40884190032004402f8caf105216545628d7512be1cfc4028a8d0a4e000452f8b9d10552b16000852700e21064657882900de2044125825304b22904407880b085e070410e495f8a4e0004036880902c201c44198419195e20a4037881109be017c6ba873d0e7229fc38d895f148210bc288850b0cbe19e433f882d105620942f684bb158e201a4afc1ad03560a5436ec1e90ccd013601b852700022cd40268d8f1b32257c40c81a3158a199c642880506121b74415495f8a4e00040378811166a257c125825d04aa093c414880b101a203a4afcb3512be3604520495f9b061cfc5468527000201bc40880711066106459a80951b3620a44af82991b3f20ac6cec3050ccd366e2ca85b90daf149c00086810cf620ac36b882c9b33149c0008037166a363c05281a3033e365e6738818968f129c5a34d938d4a133c2904d8f9b1e068c6c94d958a4e000440d4d8f9b1e364a4afcb35082e15d44af4d938a4e00046c8c9c91031363e0148027009a2cd401b8527035a06ac00080111482199c40d86f904960a0c414881103d21c7c3908773151a363400e84170f9220726c6c5950b6d1f2621084008dbb129c59a86dc8daf132c29246d583461be2365c5890b261164278882e8adf105c40e404d809a109c40e803702bf2cd429380011032068c6578b1f101e35ec35284cb17c501362138b35006e020c293800102be013436a86d70f9215bc2b886cb04de097440588111b17009c6c546cb8cf61b2c6c3cb350a4e00044078d870e7e2a344e48b5913f620426bac1af035a35d20afc427103a00dc104815f0e76361a6c5c06f04fe029a6c4c1af035a36126c3c9c9166a360c6c080a49b0b0de403382269b07149c0d781ad0002017c037806d10222b2c6bc481d8a4e000440e415f8eba08241058037166a149c00089c902be3604052806f00da35e41bc881082bf27240af8d81833e339e2938001100a0c1c17c830305da20ac409880b19ce20520afcb3502be02940368d789393149c0008027004a199c18188048ccf149c000880a82bf2cd4333865f077e057c29380011392)))) (q (q (ReplayFast.packedGroup 6 0x1c45c3810f0a4e000404f8805004a2c0405580a510320a4c02e81490242036c6dc80ee829310642938001013e20146cb8d950292209c038810f170e009405280ab052601744078b011032012c318874e9b73149c00084af0d99365e0128b8707de257e2568a888e9f207420c852700020c14415895f1b2e1cc43a78d7f0ad63784214474f8a9e15cc2f685d50c821d3c31b435786ae18a26cbc527035e06ac00082110eb236fc2b1881314de20b2318c0010a4e0524413841900e2043c5c3809f100a00940558293101e2c0440c881d1022012c3188dbf105a1a6c3664631903a197c29381af035a000439887290e6629fc39a87f9060a20ac4af869b0d1e14246bf882f0ad618c41bd86430451052620c8071021e2e1c2938001013e201401280a501560a4c02e8b01103205245f18c6f8d4e1b36182882a8293048406d84a901dd027e20c881d170e149c00088110096027c41386cd1b2a05246dc880e829300042938b870606206414d81488e9b149c0d781ab0002084410687591b7e158c192833b102620b440385f30d422b42366c02907de1294544409f8832149c00086cd1af2027c5c3854f0a4e00043a68c6f19930c0c40c4c6f853631ba3a6c071170e043c2938001102206bc0d6858908aa0c0c40c829b0e9a2dc4394814f0e6a0db4114495f903a149c000895e8d9b20742938001061220ac366895f896e20923a7c3570b3e18a2366c0e7083201c45c3852700021b343d6872f0e9a365a366c1610a16136c2708cc8821f149c000810f1032067440286cd0cce068c413818b1012065c403895f0a4e00040878819033a20143668667061220ac20b881d0e9e379e2938001178237861ec88249ba700a425583ef151135be6e1822b071a162441786970bb533264178b0b87e62c2a3a7c81b0aaa12ac1f78d6e8e9b012c29381af035600045c3854f19b2158c2bb8211101d043e6f080010a4e332440786cd0cce054c408804b035e06c4673830505d60bdc0cf8185032220ac40a8813104e202440381c50be20de46f2881701f60c343a6874f0e761c0c6e1810f1ba620826f2c2ad06a60b026f0c0010a4e332440786cd0cce0c94673830505d60bdc0c8882b102a204c40381c50be20cac16082ad102d363e1bd882e9993363c19d8cc89b1f012c0d781ab041a1cbc3ae87290e6a1b343338527000220446738305033e06146c7882b104e202432f867d0ce21a146c4882d105e20a441085730b3e2e1c2a785d4961b076c013892c8eb306bc0d58b0c8de7009c37946cd8002149c6f088190d9a00042938de11032009c408804b035e06ac4038de51052339c6eb819f0516209c40786851b1e0cec3ac4de58a4e00046f08819004e0a646eb4de387e611626f0c5270002067440285270002009c14a8b07102a378417a882a9bc3149c0008ab31bbf070c17388129bbb375c40c4ddb904a376625b85129baf149c000892d03b6205417782e31056204c6eac5571561374e25f856e9ba30e8432e4dcf891e053a596c06d165937360cf8ad29b9713d45fb4dab827a142a6ccc68504ba27ec3ea87cb14fe1cd46d58d991b85372606b8a5e9b8f017c6ba4dc589d6148a6e1c1af035a089c22382289b83153c2ee4dbf835e06ac2b582109b7b13840b0850c9b77129c15c4db9835e06b40d5824d03d21c7c38c87731472084420f84009b6f129c348861a9b6b05e42894db38b2a06bc0d5856704221ccc54685b89b6317cc29f4a1b9aee12fc50d8730951f06b40d58a8f03d136be3b983fe882315542084bc1835a06ac5e04dad835a06ac01386dc906f06bc0d688370b7136ae0d781ad088611141154707888a142a0a0c4e1152e1c1c0a04da98cbe0f3254bc66d152d368e06c8b8e9b4301bc14380a69b0b13dc22c4097884a144a025c5270002025c40c804b19cd10462558410809b12ec403404b9b4201340008527104e012c414809710321a1401b80251752105c53e881d02a6109c21285130f5a1f442de8527000209741378da910212ea601286850a4e000420c88331752029c051842f02a606440c288071012137c28887ad0f661cec3b08d851022368c1ba826f1b53360440543758a4e00041df836d06ea205463480d903ba12741704da38a4e0004192833b066e203c60388129b0b06bc0d6825d1b092ea63428527035e06b4000805f00de01b4408880904ba0de4113816709be2ea439e4da1809a000429388270096025c40c8da1100a0094540841900e2368c1f98da78a4e000406d84af10560c14177880b189220526d1c04d0002149c41380971032012c4148da1100a2a0440e8425084e0094125868501b603d40a98aae9503009412580010a4e20a434284171066368c408827f04f2199c40782f705d6204c40a8c6901b207745c7880702e60cec6d281851012137c412849d09760b84287836d150136962488b529b47105c41980010a4e20a434289fb0b2a092c34281af035a1f543e58a7f0e6a35d411484451b330edc2884af18ade2082083c5551add012e0008527012e206401b8b8715e2041c20c881d00e2029c0528293101e012c664c8070d9b0644673410795e22e1c0008527012e20640268827006e105c3b785751b32029c056805f00de01b40a988111012137c1bc8da1100a08fc4038cc90cce09546c1873d14fe1b340a181070a1e) (q (ReplayFast.packedGroup 6 0x290214fc09300320ecc04f810f08361064038829f01bf0004293809f1052037c049866700522a3c6ca841f17811086049866700320004293810f166a10844168b470d99108606f80190002149c04f88291022012c210881d082e01444198db31b0d108606f80930cce0004293809f10521594547429f814a02ac027829e81bf00640008527013e20a408786850cf61a04413882d10562cd45a3409380320004293809f1052043c06f872101261a1433d8681104e20b45a3882a8127024c40e80010a4e027c414804b021e009c20c807101be317c4078d770e6229fc365882709fa1082365c721012620740008527013e20a4025810f004e106403880df18be203c6bb8733151a15a440885b907e61b2a27ec0010a4e027c4148093103a012c0878027083201c406f8c5f101e35dc3998a8d0ad21c8405280191022059c0bc85b91af220142c980d3105e13f40a5811301d91c86049881d0002149c04f88290096043c013841900e2037c62f880f1aee1ccc546873114fe15a400c8b35104e1a14548882b0842059c0bc8d791b922012210c5270002376a0a4c6250c75037e01380190002149c06f880f0516375a06fc80701261064038881d004e00640008527013e20a4087804b040e01740528b35104e1a140b98a1a8127009c00c810f0a4e0004408804b082e20cc0a4809315ba02b4036805300a220244078631100d024e20b88330032027c08785270002204402581af03560a2c40780df00da360c04988090e6e18c451c88070eb208444098d7b09a229840608ce681bf052420b8833004e00640008527021e204402581af0356029402888070c620cec6bc820d0e521cd46e1836d06e620540ed80df0046125c0a741498002149c59a88270292057e00c809f1502339a0a4c019004e375a00cc10f0a4e000440c8149084201440af880b004e0a545618add166a0064413415f8842105c41980010a4e027c4148811175e1c7c38b87730e6a35d4220815f00520ffc6ca415f8a4e00044088421082e20cc04f8829175e1c5c39a8d7500be2b146bc87191472057c415814900a22064087804b035e06ac65b80a3085e0a3c407821119a635ea0afc1490002149c0af8dad1b2d057e0008527013e20a44088421082e20cc2ca814900a21c8454685b70b76057c33f88268843207421080270052199c6f38d948843207420c81490002149c40c809f1052043c02584210cce36244078d771ade1cb26cbc2f306120bfc40a88051b46204a6c4c28f009e29f2210c41900e220740a480010a4e206404f8829021e20440258295159e317c413880f1aee15a43998a8d152220ac55985570a7610842dc8593105e1a4c66646dd89261852210c5270002197c33c83d506c620b20a4c0010a4e206404f8829021e2044025880702921cf439c87370e7e29fc38d8a39151a36b436e8419103a01c46bb880f051e2b340558827089a12fc6c4880b084220ac33f85bb0a26164c0b6815b105e20146bc80d3182936266c481488dbb0004293881902921cdc51c810f009606bc0d58d970dba0a3c049880f003208440af88269b2f052439c871b1b5a043c56e82950cce362639c8d6f8e362eba36ec1490e721c6c0d681ab0022006c49686dc82930004293809f1052043c40881491016009c14a8d6f082e2b746e388329adf149c000810f0292202c210882b052a009c04f8829083220740388acf14fa3474413805d089a19fc0e08527000220440d781ad062e24b4295801f1ade0f2c10d836d040a08a41ca8593105d35be403852700020d841a68d7f02022e6c0a5815b1011108614a80271566155c0e081f50036322402e80a28293149c00081491056108440d841180522cdc6e9841107c210622b7c56f003910865d7871f0ee60004293809f105220446f3881d082e10844194c0988820ffa5d7c1ad035607a20a4c0010a4e052400e8baf004a1d3a5d7c417103a0004293809f1052043c5428d9500e2201c408804b175e0a3c5668827097e19fc6048565105a0d846b785bb0b2620bc34683d49adf19fc29380010faa29fc289815b05e635e41e583991029302625f8527000237843c04baf903a0004293809f1052043c025880f00ba35dc2b480a50e662cd45468a91104d2a16038841700522cdc05580a5051e01720a4c0010a4e104c40e8149103633b43a7c30910090cbe2f9864082930004293809f10523024408409f821e149c0008811009606bc0d681ab170e027c20b88330292199c3a788190536358c6588b1f1056201c407832f03d2370c38c836d14720834192834507a21a8c416474f9392027c20b8833170e043c29380011022012c0d781ab0e9e2b74052829b0526014440c880f100e18c419d8d79041a1ca439a8dc306da0dcc1bd8815105e037c27d814e8e9f0524333809f082e20cc2ba85270002204402581af0356017c03688090e9e0a6c1498819101e36243188737100e28e4182820d0eb220ac19e8813105a1a6c542474f8292199c04f8417106615d45c3810f0a4e0004408804b035e06b4520805300a2203c40386311032358c4158d6f065f149c0d781ab00021cdc51c820d05e60c9419783cb102a0e3c40b4631835e06ac6c4833b0e6e28e41064149813e105c2938001004e0a646b08ddc813f2e1c087852700021064038809f1016009c5d7409f8832) (ReplayFast.packedGroup 6 0x15dc1114141808635da06fc1af03560cec5c1409f835e06ac01f8341041901de1928c7e809712ec0b88d6a8033027c00c804b0a4e0004414806f04c220140128077050609fc13c88190cce203c0a084190472209c59a819f014a1b5c21b80df1af6149436642398282000404f85270832006403b828310320984540880482830004293801900ee09fc33382831032098411c880480ef01dc0008527028220641308805004a0064037809f1052090c20c8add00a6067c5d4882684871c8433380010a4e050440c8261100a006411cc2eb102a0fcc63440778002149c0a0881904c22014012809f10520064025880f04d208e420b8077103a209c2b48d770d0a2b9211cc0010a4e050440c809f105209a41308805004a0064037804b035e06ac20c8add02a6067c0c88185104e201c404868506760834397875d06e90506293800104c22014012801900de027c414804b19d6067409c829f083220745418827089e0504407805d0ad208e4101824516c60e7c333882f04ca19b42de872b1aed08e61c8834f07950506293800104c2201400c806f027233ac20c844f0282205c109c39115250506293800104c2201400c8ceb083201bc09c8025089631a440a844f0282090c5b1801f0cce2a94179882a8283149c0008261100a067400c8ceb083200946c488071506084c0a0882f073e0f2a0a0c52700020984402801919d610640378139089a2e9440480fb089631a440a8381004a0a7c413815b033a027c41481410192008c11c83ca84c30064000852701ce339c40c82830e42199c1788309102a20ac0ee826100260b6e3018aee84c3006403785270002039c673881905061c8433382f1102a07741cb8247013e0c2441582fd1026090413085a7082e2074227882f014e02ac0a981970316114c02e8809070a18c2130c6010d260b6c13083cc88a70004293801900de039c6738819053e209c14187210cce0bc440a81dd072e0904123809f1052106c20c844f0b4a114c05380ab105e008c0cb818b0192201c02e88090282080407d88168e43006437cc0271b011b2e21f8dae88433784200429f80320a0c59a81a3015509861ac820281bf06bc0d5826915da27f204fc09f004e00641438d80813f199c14f81530002149c06f8827013e206400c806f050e2e1c02581af035610844028025030a06440538809100e1b2c20b857516ca20cc40784df04c20cec106873114fe2f9428846cb8a4e000420c805d0b4615dc2ec854f0d9918c6100881688430004293809f19910a7e0008527013e206400c806f050e2e1c4e480aa81bf0004293809f103200641438b8701be168c637809281bf0004293809f103200641438b87083215d45f386cc813f037c20c85270002358c4158019050e2e1c04f40df8002149c5c38019050e168c04986a91056027e03784208127176c29585dc8033149c00088110032092c04f8093082e037c32f829f104e2cd431888290d96199c12a824d1032203c0d185770df2177c2ed804f0a6214b422a847909b235a418fc21b07a218e418f82048d970004293863110520a7c4138b3501be197c0498019049620445678c35103215dc127880e8c630004293829f104e024c00c881104ba096440c8acf10150a7e06f80190496149c00088110c62202c013829f1052094c33f880f10560704559429f853e20bc00085270c62202c06f865f012600641258b870aa6167c2ee429f8002149c318880b01be19b43388829053e2062318c0df0cbe024c00c824b0a4e00044088255049a096440c880f105215dc5c385db184e167c415866b105d13f66de8cc70f51037e29380010032204406f8255103209644148b87049609344078577184e20ac04f842182721d3a06fc0190496149c000880b004e037c4148ddd053f027c00c824b004e2e1c05380ab0126057e20b8197021f270402e40df804e024c04f80190496149c000881104ba094c40c880f159a209c06f804f100e043c0a9816d02b634744028d79089a034c57c41599826053a087c093082e20740008527004e027c00c824b1022097440c8acd104e094c40780df009e201c25f81c1156620ac5838815021e2a146ca85130f5203dc18b81ed0a5614b400f80ed015e209426a80c707b2331c1ac882d0796086c160863f0636081207bc527000203da087c5270002067407bc2f51009037e00085270032204412e8cdf1031024e00c85270002204420c80931032037c40580271ac220a4129880f00a6337a06fc0010a4e106404988190032092c408824d04b2203c414857700a62e1c10e85311645027e00c85270002204403880110832024c40c809f0cce093412c880f10522aa46b1819d0e9e20aa04fc01b00220064125892c8127006412585270002204412e824f04aa20a4407880b170e014c40640198a4e0004408804b0032024c33380df100e027c07b807100da360c41988090e760de431881590eba0efc407833706560c141758813102e20ac40a85f1038a379204fc0190002149c04f8829021e197c3428681104e20ac59a86d7094e371420c40f78126199c00085270032043c4e48ce705d620545a98da51b4d037e00085271022006404f88290842209c049866702be36644108417103a037c2258071021e339c17b8da701ee0304409415f8002149c2108827021e0a7c40e805102be))) (q (ReplayFast.packedGroup 6 0x1046bc8181100d015e02b80010a4e082c40c83610b0200644018739042a0dbc41585ed0d3e190431c838f079a0f3c13b881114c2007420b881d0512199c324880505fa204c0e28a8b1bca0b2a324c1530032000429388030dc6064c0c388071012010463d438f871e0e6c314436f842a149c000836f10260bfc180880b100a18d614483b580562c1a1b7c21506c2160400c80010a4e200c3d581c50be62a2c6f2832b096a0b2c31c86a5104e35ac0b8817716be201a165c0e505960d8400c86350c5235f41cd82e1079e077408d8205044210dc02c432b8c8218fc3468628842b0d842c080190a4e000440a821510560ba417a82f31026201440581c50be62a2c1448c810582030410d805905620c8451e42158a4e000440a83610b0200642f6869f0c8218e410a881305ce0b94402880b0056155c18b4215838a2a2c16082b10642088421b812100b1082e02b87390a4e06bc0d680010416205417582ed05de0b8c40588051056204c0e18557005617b458c81f31022006c01083731b4e08a430e85930d0e20ba105c0570b5e0064000852710061d6c105882b0d020c1417d83071016204c40281c303b617cc0158de5150a2bf440b8807102205bc195836f077d082e10a83b30b02006429380010bda082c40981c51bca0ca40ed81dd054a081410d43298002149c1058813038a379440b82c90032200c3ad83290cce0c0c40280d90182201c0b7832b0c060b8464f836d0cbe0efa194c55715be07cc29f8275005600bc061820507c60154110420b8a4e000417b82f9101620140e0820a842b149c000836710262d1c17b82f905f60b8c10a880b100a20ac40a820b8056155c56d412f80562d4a02bc0190002149c40187ff0f9e1ce439686e3101e050440e84170afe20cc530881100ae2a3c40c80df100e1344587865f168e204c2f983690c7e187c0978329102e189441785910b72082c1da43bb83ba091a1dac3b507761924222808c825f1cb400c80010a4e200c06f88070eb606bc0d5820d006e2d8c1df836d17062ea440280c102fa04bc161832302052ea6293800106060c1c4058dd510552e0e30f874b0a4e06bc0d88001026204b406080f9100a0c4418182ed102e202c40a832303b2039416c4b6380320004293880302a605d40988b5f818220125a3c52700020bdc17c880b100a00ac6eb4b0f8e5a006400085271006203c0a0881d151e206406f880709a215fc5918813161e0bdc3334b238be6342a587c0010a4e2a3c40c80571bae0be457cc02b10092b160b18808951f015c29380010e720064401872d101e050440e8417106629844088a8f101607645628b0f10562be41cf8b23100e0d8c1e64b238032000429388030e5a06bc0d5803f041a0c941e64b0f8afe0064000852710061cb42f68557158e07bc40381c3013e204a57cc72d003200042938803101e050440e8417106620bc2c88d56959b19a42dd4ac58a4e000439c801910061cb44078141103a105c4198a6110222a3c40581d900ae16bc3d586a50d1a209c41785a7166620240b28a96951f0064000852710061cb44078141103a105c41987cf151e197c34685bb0b2220ba547c0570a4e000439c801910061cb44078141103a105c4198a61102215fc0d781ab151e209c2658a93100e00fc04f820d10260c941974a9386c6066c31e83d107220e7c3144a8f8a4e0004407872d0032200c0a0881d152620ac2bf867f159a201c57c8ac680af149c00087390032200c396880f0282207420b883314c220442bf87cf151e206413e8667158a015c4138acd100e13441b18a93105616ec2c8882f0d1a190457cc5f315db0bfc4094a938d3e2a4a566c0190002149c401872d0282207420b88330f9e1b8c01f817116be023202bcac50a4e000439c801910061cb44078141103a105c4198a6110222a3c40c827d0cce15fc3e784cb0d4a16ec2c88057105d2b1629380010e720064401872d101e050440e8417106629844088a8f103209f4333857f0cbe2a4c415867f0cd2209c41784cb00af2b1440d83e108ce129421c8b3b00ad2b1620b88330032000429388030dc606b40d58c930e3e1dcc5628c09011d2b161cf8153154a201c1b183ce954b006400085271006055c0b48d79100a13d45d24a938afe0064000852710061cb437181af035617b45638807007e083419286410996209c0b88090951f0064000852710061cb44078141103a105c41985af0dc60ecc1538a8f0026005c015880502ea023c2238d3f0d0219bc342882b105e303c4134a8f8a4e000439c801910061cb40a0881d082e20cc530881103b22a3c29d852d03e52a3e39680190002149c4018141103a1ce420b883314c2204439680190002149c40180df100e07642938001150a14c40e1881305f20b8c17d8805102a20ac30184af0c312a16293800103e6155c415830705f6201440980c106d20b22541c55915690d4e1a982b095030d0c1074a6180ca35d250dc6250cb527f607f814c939315ac1c04737835e06ac01f834504191cae2a787f48e4313141ec877c8daf06bc0d58267067a083a366c6730b7918c625e8512870306bc0d58380812f1eac3718177012e0242292c4dd0cca1422229c0d700fd112e2368b0e8703010c108437586f608a214fc35f026109e62b986a304c3177c22785d68487137433585108473) (q (ReplayFast.packedGroup 6 0x95c115822900c201641b68d790302107e1af83ca838f149c00083510cce1d6c02688290032200c39681c70a6215446ca8381101e0a441b0877507aa28f43204381903a06b40d582630702324c20f8a30838f207420c83510cce1d6c0008527009a20a400c88030e721b8c0d781ad0baa177c29f85890b46092c14881c71022203c1ae822900860db41e78153012129a61a886670eb60004293804d1052006440187390e5a153c3548a690baa309c2c4824b05220a1440788111ada007420b881d139220b42f686dd15d529a60008527009a20a4354854f06a2199c3ad801910061cb437181af03562de44138a6908322074130824b0522203c4e48043105a024410685ed02a6059419283cf1af218e41c983a10c5129a60008527009a20a45bc88270d52153c1a886670f56105c216883314d235fc54285f11026209425c8525105e17fc30d84af05fa2012542c0010a4e013441486a91a4129a60008527009a20a435483510cce1d6c2f6864114d20d844074a818b12092c1428d6d10211d6e0008527009a20a42b9875b1afd29a600c80010a4e200c1a8866704c6013441485730e5a289c5638813013f027c403475b8002149c02688290032200c39685770aea203c40e826313910e4626e851086a3149c000804d10520a5c5408057104e0d4432f86a31afe1a5c41786a910560e4458388150aa62b7c0e182e910250e4600c80010a4e200c3d5802b100a05dc2898511097a12e426e8bd486a30004293804d10522a0402b88270722203c14b85530032200c3d5875b102207642eb8d3d04c216845ec8833105e13746068a690a7600ac40281770a2219941a8882c95030004293804d10520a5c2a9877b8a6e2b7a3adc0010a4e0134414801910061cb412884f10ac615d41c0881c89e30004293804d1052006440187390bae09842c48d6d10650e460008527009a20a414b877a86530004293804d10521eac2eb82610b4220cc121882e80af0a5c5bc8c72809b006400085271006015c139826b04e22064407880b009a0c462ab8328809b000429380191006015c135880f04e2202c12f881104e62064125882b009a209c122c1c115be149c000882b038231bc402852b0a5a09141808812848b0d641608a8b0436030c100819b18ea0ac2026c0010a4e0064401805704be2044135880f04e62064125867f009a054c0b88165100e35e4105c35f17dd013600085270032200c02b826b101e09c440581c104be2044139881904961eac28984b5041620b42c0836104360804195804d104a12dc40e420b897a130440e8ac9100d015e02b8d7f048a20742b287cf0002149c10588190cf616f2105c20b0cbe0c42105c20b02a600042938245103a015c6bf856508320c4433186790ce620bc413882b151e13c45428523089e0dc62ff865c865307041448ade86231f3c02b8d7f1826091602b8d7f0b5e0064000852710061ce439681af0356105c4198a6110220ca40a9837110320c444098245101e35ec10783250662205c1c883cf0a4e000439c80191006105c4198a6110220dc440c80570b5e0ca41888813048a203c6bd87cf065b197c2de4245882e160c13b8245038a0d6464543118002149c1b888190652054c39c80191006105c4198a611022015c6bf85af0e961d6c407858304ee091402a835f043e080440b832d0622209c0b28bef1af10c460d781b1099a04b407c810306220e7431083d10d3220ba122c27702a6006400085271006201c0b8816902ae209c4028d79154a01e41ce80d30b4e321c122820102011d6e6bf872d035e06ac6bd8a8086e30ca429380010e72006440184171066298440880570b5e2d7c0b7817b101e201c41384cd00aa1d6c4098371101609d45a343718a4e000419485af00ae2d7c4078019100605ec413816f100e133402a83710eb700640008527100605bc403836516c50ca629380010e72006440184171066298440880571afe16bc10588190cf62d7c4078583065207040e2866706e30bdc40943298002149c3ad8c7f1056324433382f705d60c0c4098815100a17c40ee80d9065237941928817077e0db41b882e10c0220ba648c5571a9931fe2938001060a0c1c405880518df00ac57e4c1398e220725e0cb1310252d7e6bf80190002149c401872d1af61b5a1a6c3e11ab9082e02b8d7f0032000429388030f9e1cb45af8419103a05042b2880f1782209c609865f0cc620bc54784f10b6e162432d8627069a082a609c0571afe2d7c40e85650f9e16f25f2c02f15112f0602b8d7f16be20743d58b618cf218c25afc0010a4e015c6bf87ab104a2d84413867916bd2d8620b883300ae35fc3e78b6117ca16ec32f8663105e13b45e04be5803200042938803082e20cc3718be496c3015c6bf80190002149c40187cf0dc6129c415867316c12f96223808e842709dc1094bc190660064000852710061b8c400818f175320245c1c063011d2d7e25c8512961f144c549c4b91049082e00085270e5a00644018141101e1b8c1e683cf04ee082c4084a8f8032000429388030e7208541cf8810950b015c6bf87cf0a4e000425386cd105528f608e8058809b1eac29380010a7617b43ba8825105601540268d6a8fff0804324c6290c710dbe2678a92859700b4648421586da06bc0d68227045201842c98d79074220ba105c09116d2) (ReplayFast.packedGroup 6 0x200c39c81af035a12945448011005e199c275826d08b216242cf85a3105e0dd440841c78002149c0268829038e209c04f88190032200c1a886a710560e04125826d071a202a1c0c5270002013441481c7104e0d44353882b013e20646ce852700021ce400c8803082e20cc0268829038e209c34a882f07022044353882b05020e32225c4ef095214721c6c0010a4e027c40c8dd7060e2be21c0c59d1ad90d460008527009a20a40e3882716f2105c41985750032200c39c8381071a0d44405855306270a0418943518a4e00040e3882707020d44253882b013e0c1440c438d8a4e00040e3882707020d44253882b009a20a45bc8575013e206461a8d9c87030004293804d1052071c4138b790aea027c40c80191006092c1368c3510150d460008527009a20a40e3882716f215d404f881906a22f9c61a8d9e86a3149c00087390032200c04f8819082e20cc0e38827009a20a41a888110e5a1b8c13d880f01be201c59c815303062ea21a8cdc31ada0de41b6837b06e616246bc882f09ea35f432e43138baa20442c48d6c838f006400085271006105c419809f103205ec3d581c7105e08363388390838f149c00084171066083441681c70032200c04f881902f6013441485750f562094189882b0d06144c25a84bb100e2c8c194c2fb10250c4e2938001082e20cc106882d038e01346978828841b006400085271006027c40c817b0f5619f458741c7803200042938803013e20640bd804d10521eac32f85110a2613744178689152635fa04fc0010a4e013441487ab013e14bc1068417085620cc41281c70d461ab434b8d7f104e20bc108c4b90a4908360008527041a0844413420d903a106404f852f06a2199c3ad80010a4e0134414801910061ce439681af035a06ac5bc86ad0baa09842c4859f0b46092c148882f1022203c114804306da0e341068d79064a063c1e74211903a106404f852f0a720d44333875b0002149c02688290032200c39c872d035e06b40d58501042220b4351827904960a44142880f1022010c10683250c820f8c26a8b8d0baa16242cf8229105e0db41c683cf030235e2108c81d0832027c29783510cce1d6c0008527009a20a400c88030f5612f418982610cbe1a5c2848513105e13840a981771af22014069821086270004293804d10520064401872d04960a444e4880e842301ec1a886670032000429388030e961ce40d781ad0362136c03f814f029620441b68393074203e412b8229102e20bc3218312813f0004293804d1052006440187ab013e197c35186ad1afe209c108881b0aa22e341948419103a0fbc25e840b0a2600b40bb88048423149c000804d1052027c35688270d2e20bc3518d7f06a2199c3ad801910061eac39681af0356112c1c084171066149425a84c10872201c01b8055101e098c106862d04210e0622580190002149c401804d1052027c356882714d220ac1a886670d2e20bc3518d7f0cbe1eac39c872d035e06b420c881d070212f440785090a260a4451884db09c2054c1e58d7906da0e741f9807b1022116412b85890451112e00c80010a4e200c0268829013e1ab44138a6910560d443338697105e1a8c6bf865f0f561d2c39681af0362174c1948419103a0e042268451097a203c2848513146213840a98177079635e4402836d07261ec440b80f90c420c4a194c52700020134414809f0d5a209c34b882f0d4635fc3d5841710662a4c292409f8a4e0004534882b06a2199c02688290032200c39c872d035a06ac04f8b8d1b2a0ca41258291050a07a440788110e3e0e043b9841707fe20cc21f8d6c86530d4433380010a4e01344148b8d1b2a0064401872d0dc606b40d583290896203c1e9826319260e040a9871f082e023c3b98c091065112e1b683510cce0004293804d10522de4413801910061ce439686e3035a06ac194880f04c6324c1c0871f082e1dcc41983ff1b861104408808f073a0594404432986a2199c3ad80010a4e01344148b79104e00644018a3107aa054c11e82230a620ca4408825709e108f600c8527000210c402c81930e9d027e293800114d220ac1a886670eb6013441480191006027c20b8833038e14c42a88d950d96024c225826304ae203c4088a31079a08f410d4a318a4e0004518444b8002149c0268829013e105c41981c70aa2365436580930b12006440183510cce14c4534882b0eb61ce43718d6d1022112c4078a3d006e0244045815300c60f4c1ce8d78947b149c000822314630d64576444b8002149c0268829013e105c41981c70aa2365436580930e72006440185891ada20442d0882f06a2199c3ad872d0dc628c401b803f0872201c268844b1afd28c60d781ab012208340a9832507a9112e20b88330002149c02688290f5610e422584b50a4a209a365c0190002149c401841710660d44333804d10521ce40d681ab04960a140f488110e3e1b2c6b641c786a2199c3ad80010a4e0134414801910061ce42ea8a810bbd027e293800106a2199c3ad804d1052006440187390e5a06bc0d681ab0832207451885d50bbe16242d1824b05222044407822b045201844e4804306da35e4416820d038e0c942f983cf1026060404f4a3188320d44333875b0002149c02688290032200c39c872d035e06b429885511b2a0e044078291012616242d18811043a))))) (q (q (q (ReplayFast.packedGroup 6 0x202c01783ef1512116c4138057105219b42ac8417103a006440181af035a0c5c40c817b163220442c9837b045220dc39e8427047b2af4048409f8002149c02b88290032200c138809e813b10c402c4057803200042938803009a1f9404e881900ae14ac29885530a9e13c4333882b0496098c12b880f102228c418482f30436201440a8beb03ba0f34595865f0d4620942fa860f0bc635fa02bc0010a4e027440c805710561aa411e880b052e0cce1998ade8bcb05dc047459d8bfe36da1c0c19b09b108f62938001047a204c04e881900ae20ac35482fd100a12bc30d860305ca2052199c53b199908f60008527013a206402b882b0d522c4c2f886dc80af0004293809d10320064401804d0e36015c1998667175e092c1318257101e204417f82f30aee28c44098815038a0e5c51e823d07950cce0008527013a0ccc40c40578002149c04e881900ae202c199c2970627149c0008adf0386204c18082e9100a0ed440a405780ae027a0c1c5731611015e0008527013a206400c880304960c4c408805704c6202c293800115be2c6c0e1802b10260c0440240578496060c2ec85270002015c41385df062620442d18419013a206434b882f0d4635fc32f804d0fca203c1c0859d0c1e17944098359038a0cca2cec527000217d42fc881501ca10d60ee8aee866700640008527100628f410d843500aa080429f8807102e17840b884c10666188428987f30c5d0e060008527101e092c408880b03b207040f743138496000429380191006095c128859d1015060e12580010a4e006440185370aee203c1318adf1015015e0008527013a206400c88030d5a015c12585df012615dc2ba880f083209441c040578002149c04e8819009a1c6c02b8baf0ccd015e14b877b00ad027600085270306203c2bb8313013a2de439685df051a18b4333472d813a0c4c29380010e9d0c4e00c80010a4e200c2a984f104da199a0c1c09d00320004293880304ce13c43a780190002149c401809d04ce13c4189872d103a037c40385750c5a202c2668b79035e30d42ea8be3050216240a9818310222adc404472d84ce010c3a644f18aa6027c33343138e5a1ca439a80190002149c4018267013a2de427888330c5a202c3ac8313186913c639687290e6a006400085271006099c04e8b790eb213c42ea47598002149c04e874f8d4e1d2e0e3882a8e73168c51444f38a4e000400c880302ea20140b18d7901a605bc4038153035e06c4279807b029e052c1b680f901fe2f1440b472d8e521d1c00c80010a4e200c133809d035e06c42b985751afe106440e833d00861cb40a9816f02c605d44038d79100a034c279807b029e052c1b680f901fe0c3440b472d8e622af400c80010a4e024440145d38502360204ec0010a4e209c04e881d0aea18b440587390e5a154c2938001038e20ac667881305f22d1c17188050ba62ecc40a47398002149c316880b0d96365400c8803082e20cc0bd853d07ae154c00c80010a4e200c0268a0515be092c140881100ca0fe4047843f0dbe1cd46b6472d8002149c04e881d0c5a202c2a98575038e20ac667881305f2201401580db0a4e00040e3882b14be12bc0798ccf018e046c68846cb8aa60f845c683f1144918b600c80010a4e200c136809f9ade013204ec527000220940268a05013a154404f409d813a199c2938001060a0bac18182f71056205440288130c0612bc529409d813a197c2938001104a209c25b8019100605ec0e3882b0d3635fc28987ad0e5e18b44e4880f0c870a34691462d8032000429388030496099c2cecd23101d14962558524813b071c04e4525971a2f921a8c4ad1009071e2938001060a0c1c17d82ef1016201440988150056339204ec527000220940268a0510560274255809f99de365204ec5270002186c301881505c62f02026c0190a4e00043d58803009a20a404f8819038e207404e882506a2209c0bd8525096e0dd44178513105617fc32f867d0a9e184c2f6882c86a3071c20c83f30002149c04f8819009a20a400c88030dc62de427583510b3a116402f807b158a023a2cec1c708320004293809f10320134414873909e3168c278881086a30d440e384190002149c04f8819009a20a400c88030496096c13688111016168c2a985d88a4b0004293809f10320064401817b038e20743d586711bb513c60d781ad0b12167c6c78228871b0a3413043818b46204204ec0010a4e071c04e882b013e20643d58019100620744128375104e12a4183880486eb05ec3418dd8813b0004293838110160dd40e3809d07c620941a8881d013e206402688290f56129c39584af104e35fc40284b70cfa36d21c0c09d038e2074293800107c60d4400c8803013e206402688290dc60e0440983051056153c25385f10a7e209c0e28a730086203a1c0c0010a4e027c17b881886eb071c40e80010a4e027c40c801910061cb40e181c11026203c13380430eb10d460e3881d0002149c04f8819009a20a400c88030e5a15dc2b9880f1afe099c4e4409d838e20740008527013e206400c88030f560d44413817b013a12ac41586831bb502760008527038e20741a8882708320fbc0268829171a154404f88190f5634245448535005a209440284b71b6a197c338809d0ba90d460e3841907de0004293804d10522e3404f88190032) (q (ReplayFast.packedGroup 6 0x6ac10a881104fa09144078d7b0b7a1f3451c820f0e6e0c941988807102e066c6304215836214c429580010a4e015c41480f7105619cc0408827013e202c00c8803044a13c44108417103a2b9c2b2880f0b7a0a243e5821d0e6a016410a819b083d06c6000852700ae20a407b882b0ce6027c4058019100606c440c831304960a2413e880f10222b9c2788af083630004293874b01ef00042938081104e027c40580571052155c25380f71032167441781c70cde35fc00085270102209c04f880b0aae16744178057105206c440781c115be09d440885930032200c07b881904e606bc0d6837b04521cec3ae8837094e159440e841710660af4402817510710af601581f3003e03d40a98195077e0cfc40341b18002149c0408827094e027c40585570362071e34e8ae8836300042938057105235ec00c880301ee20641398d7f0dae1ccc54685b90e521d1c3988abd013e202c2ab8081104e167441785911042105c279881d0086024207bc0010a4e020441384a7013e202c2ab805710520064401804d0e8606bc0d581b10622188465686ab104a18744078d7f1af617fc58985e104d620bc40986630686083c15e8733090e1fe431940818002149c04f880b00ae20a400c880301ee20ac04081c704e609ac40c8311101d02060008527013e202c07b882b0aae020402b88290d0a19e440c8aeb105918862ab8aea8b2b17b42b7c5ff0d0e184a0e3c0010a4e027c40580f71056155c0e381411b2a015c414801910060134502856f103a2b9c5cd880f105a07042c085ed0a7e0f5c200456f8002149c0e381411b2a0064401804d140a105c2b7883289e329842ca8a7681ef0004293804d140a00644018057105205046ca81c70cfe13c440e8417106603dc2b7c3ff088210f452240f7882e000429380571052027c40580191006092c139826b04be20644078811038207646378afd01ee00440098815072e2bbc1238d7d0b4d13c6000852702823654210c04d140a10821a8c595168908d62bf8ac6810314040a080010a4e027c40580571052209424a848f0922124c04088050966155c11a865f0cf22b8c41642358002149c04f880b0aae05046ca80191006071c02b8829046a2064188880f04d60d4440e841710660ca441c8d791022357c13e88151bbe2b7a1a8c26b07b212dc68042358282006400085271006071c02b882904e608d440888391042105c1a8881d00be12dc51042358002149c04f880b03b208d46bc82ed186e20521a8c2730a0200641a842358002149c02b88290032200c13981c70282140411a832910420d4620b881d08fe12dc22c85130f7616243d684270fa216e2194c06309be291211ac1c70002149c00c880300be01f404788330dd2137c58140818926124424784950a4e0004412809f1016015c414802b095e20ac33f832906a22064040881103b224b40118235149e0bbc40a40818002149c02b88290032200c41284950922124c257882b0cfe123c194809f10160d4440c8273101200ac0d781ad044a01841bc8da7044e020439e841714fe0dd440e43518a4e0004404809f101600ac0e380571052006440181af035a13c440a835103b2204412f8061160a1cf439f8a7f151a144c28885bb096e110c2b743518002149c04f880b00ae20a400c8803125a008c144827d06a113c60008527013e202c01580571052006440181db18922bbc31a83518102203c20b8ae710390ca6000852700ae20a433f835110320ca4000852700ae20a400c880304e6027c405802b038e050428081c3175a201c25d85130f5a1cbc3e880df0b76203c2c48afd102227ec410841700f611fc22c43518002149c02b88290cfe027c405802b038e00644018ba51abe061c408881504be0ba44098bad100e12ec28987ad0e76298410a801d00f6053a0e3c0010a4e027c40580191006054c0bd817102ca05dc40c88071af2201401580d3175a34dc40984af092620ac6af82e91029050600c80010a4e200c27884a5104e0d44000852700ae20a400c8803013e202c017855909e212ac41581c710320c5c407826b094a209c33f8621003a105c40e81410e6229fc6ed46218002149c02b88290032200c04f880b005e156427884ab1056071c40c8317101e09ac58d8811094a209c33f843b14c21654310873d0e7e00fc53f8a8d100e14442dc84dd09be35ec4178d7906c60e843468181079d188641980190002149c40180571052097c530873d157a019427884a5104e02341a8c17706a117e60b28c7a89e30004293809f101600bc2ac804d09e2204c1f88825162e2a242068419103a116c1eb8827096e17e441585e70f1202bc05b880501b603ca2fcc0010a4e027c405802f0ab20fc458b84191512116c413881d081a0f5c29e8825096e17e440c84f1102607cc0ed82e3102917e60008527013e202c02b88290032200c1888ab3101e092c2fc44f18002149c04f880b005e1564278841907c20fc420644f18c420004293809f101600bc2ac805710520064401841707de2ad440e8a8907ae116c4128827096e13c441785f9101e0c5c40c874b0c5b17fc52a46218002149c04f880b038600bc2ac824b03ed13c62938001013e202c0178559156a209420b881d07de2a2422d8827096e0f5c02b88290032200c278880f0bf305042b480431a2d13c60008527013e) (ReplayFast.packedGroup 6 0x26d60298b35148126ce28c89b186360ac24d7c19f166a263a4d6c4f716291dbe20b876e803317b400c49ab81ca31224d4c11b079d269e0a881810201269635684610a45114e27c818708a5268630985330ba9267e2538d46933b18544cdc53304c126660138c48932f156401781f28747053c0a580ab02020e4c1d149958b222b324c9c68f0b422f0a22fc45f1511263e27584a90a4526360cb8ba107a1262e27584a70332118c29143818a460e0428d478d8956155455a400180021e32294c0010a511ade00086b68d6b000435a40038002000a3c7c0010f1d1ae600086b88f2300043c841fd800207f20ffc00103fd24ee000893a9273000449c48df8002237a462c0011189231e00088c6929300044a449538002254a49ec001127921fe000887e9103000444048978002225a4c4c001135d261e0008986928b00044a24889800222224c2c0011365223e000888e929700044a54983800226d2483c001120d2476000891c921b0004486491580022452461c001118524160008904919b00044664885800222124c0c0011329249e0008926917f000445f48bd800222f244fc001113d25460008950912b000444a497f8002277a4bec00113a925ee000899a92f300044dd48b7800222da4a6c00112992246000889092ef00044ed4973800226a24b8c00113d1213e000884e90af000442b48678002219a426c0011099218e000886290b3000442c48538002214a437c00110dd21c6000887090d700044354869800221a2155c001055525be000898892db00044c5496b80022612454c00111512176000885c91f3000447c48518002214244ec0011139238e00088e291d7000447549018002240247bc00111ed239600088e491e300044784879800221e2473c00111cd230600088c091d3000447448ed800223b247ec00111f923d600088f491ff000447f48fb800223ea4b4c0011379259e00089e092cb00044c04963800227ca4b0c00113ad257600089ee92b700044bf491b8002246a4acc00113ed255e000896c92ab00044c14873800221ca4a7c00113b1250e00089f4928300044f5493f8002267a49bc00112a924d600089be9133000444c4933800227c245cc001117124c6000897c925f00044f6492b80022772436c00110d924a60008972924b00044dc4923800225aa452c001114924860008922923f00044ab49198002258248bc00112d1244e0008964921f00044ae490b8002259a484c001125d240e000890291430004450487d800221f2477c00112492386000892090ab000442a48dd800224da46dc00112652366000892a91af000449a48d580022352464c0011191234600088e0919f000446b489b8002226a465c001119522ee00088d8916b00044684877800221da459c00111b922be00088da914f000445348a38002228a456c001117522ae00088b491270004457488d800222aa43ac00110e9221e000894e9107000449f487b80022502430c0011125217e000888290970004425485b800224a241cc001135520de00088ac906700044d0482f80022692416c00112b520ae00089ac905300044d848278002233a412c00112e1208600088ee903b0004443481b8002218240cc0011285205e000898c902b00044d348138002258a408c00113c5203e0008930901700044bc48098002274a403c0011165201600089ce900700044bb47f9800222323f9c00113391dee000898e8eb700044c94759800225623a7c00110bd1d36000890a8e9700044b74747800226623a1c001123d1cfe00089128e7b0004487473780022422399c00110f51cc600089168e5f000448c472d8002265a394c00113a11b5e00089e68ccf00044db4633800225ea317c00113c91676000885a8abb06642adc04f0151149e2cb84dd0efd13d601e8a7289e7157434785ff176113c633784b709c2059c287442186f61664117441f8d0a36d419fccff0f590cc62ad8a5a865f0e7c32e4313818205f407842bd8cf22e6a14fc35905220f5206ac0d514cd09160c9829e842b136c251420f86d218fa0d8c6570cba0e5431341af831e13d460a41ab818229ea0a0c18113f903de03e8022813f034c03d8022810305f45c8404d87f2110404740198aae188434f86dc800305046ca8527000203dc415804d140a027c402840103560204413801910321a9441283d90602207440981ad899615fc06fc35d065d027e0008527003220640408827013e202c02bc1a1007f036c2548d36803300042938057105203dc4158081104e027c4058019100609cc34081b1100a00ac0d7880902c606b440881d9125a09d44078ae7103a105c419806301b612a407a8195100e00fc51d80de835b006400085271006058c02b882901ee20ac340827309e2208420b881d00c206b439e873f157a2a3467c808c8363000429380f7060e20aa0d7c18901a62b4a0d6c1af035a018456541ab8002149c0d588190032200c02b882901ee20ac6bf867302823654139820f101e06c440884f11042105c210881c841f0004293805710520064401827301ee20ac6bf86731af62b9436b41b18002149c0d588191afe06c429880f718fe20aa0d5c0010a4e015c41480f70102209c04f880b0032200c0d5824b04d6097c4078245102106ae000852700ae20a407b882b1afe19cc0408827013e202c00c8803035e))) (q (ReplayFast.packedGroup 6 0x279c53dc97d095e297c69b80150e7e282615b82e51005279e20b80db05fe1cfc0158d370922124c174880303b62bbc418499b8b7610fc1ff495f91aa064c3f8c7270e7e036c6538a808ebf27e439f46fb87e2273a0f5c02b03d506be03d81ae8afb160434e8ad08af7180c0ed8b28890301941288bba86f70a442be40b386f6105c059846908da219c48c8a310ff220bc2bd875b100a2f5c0bd86fb140a1b8c2408aec8df72f5c51e87288af7246437d857b1232201c2a98333060225f2199c2970d520cca2bdc57b12311ce60db826d146d1c9e0158a7a86f7261448c87270e721d6c17b82fb05c60dea39cc919130a1c9c2bdc0db0af61cfc14b855300562ba45e68803095e2a82393c41317ae201c17c82fd05ce0c043ad873f100625f414b85530d52180c4ce4713933618721dac0650efd02ce48c80b3076a1d6c14b86fb8af61cfa35dc4f91836188e251814f0732181a2eec3db080115ee17f82fd05ca25f440380fd1005151617b873e8903092c0478ad300ca242413d8948883b00bc4e743b585f20bdc17d82e3100e0dee4be873f10060ce6257802b066f180c4f342b78c062c9a15ac54f176503f62a786a9176502ce518886701fa0adc48c87f90eb6104c5eb80b30aa20ad44be83ef0602201c193c02d12bd0ad635482b5066102ce01e841317ae20bc1ed8327100e02cc4028177060225f42a786a90bba177c2d189490aee21141288908816702cc35684010eda1afc0dc81b712121cfc2bb8d3c864f0c9c2098bd7100a1ab40d0898e864f104c5eb882f066e0c9c0a9816511ea036c27c807b029e0e641748802866f25f42a786a9095e177c299861c864f00f42098bd707b60c9c4f18949108a095c128873f12120cd601589c0864f136c5eb84f7129e19ac5048510856f0ed44c242b58a6a177a113c59f0d2e024a0e9c4a91349050e3538a9481fb0ed45188867123210644ff8bd50ff200f45818b05100a0ce415a894904b603f41138091028628b43ae82b682871e4c3938327066a07fc4b7833711aa2c0c240871303a612540a188f500f603fc0a5817d161d0ade12d8b030ebe0efc47a837b00f62c2c4a742278cbe19c4341894f12fa167c6e041d392c21e4c3f88727066e0c9c19a88d512de188c0ff89090af6074c32f86710bb6167c4a741d38dbe283458184810e260fcc0a188f501c201ec07f84a31bc605442fa85890b3e0db4323894e82871b7c39a825b06f2018455b822705ee0b8c2a281d281fb096c4ff8bd50f261bec01e841909b613dc27c894f11ea0244338837b00c21b7c3af8a5d066e0c9c07e8142856b27fc5ea8419160600f403e85a31bc6136c27b84f9129e23d4338837d0e72024437186e9145a1ecc3ae850f077e107415b82b50d751ce613682670e7e1ce4484433997aa2c0c19c867d097a2c244a4807d0b46378c26d84f709f2143c4a788f50f660df43b083bf04da0be439f89f9100d2c265ea867d06722c0c01e825b0ebe23d427c807b1bc6167c4a7837b077e32643ae475f84b617e41bc875e960b106458189ff17aa2794275894904b62c2446a82f9100e12a459884d9160a146a598c337017213ac01e86a10a3612d40888701007a3262584cb09161f0be44034b09832a263c582c6a714b52c0e0a9817502de058c0bd880711aa23d440280db15e312a427c807b0896052c08a80f0876b0ed4578875a95f328b40474af192322bb617c82f705c6201c39f88030aa62ba601581db03e90ed648c8575184e25f418082ff05d2201c39f83b510052b9e282877e8afb15f46464993850a264a572c1c709b12b8e2bb827b0bb12b4e01d826701212b362b9869b0bbd2b2e14c85d88eaf093c1bd83bf0eae2e7a562c29316612a96275899e95270e9c3284a69804e036c53b4a31946201c4534873f004e0fcc4d5880312322a4c40380db14ee2a86174897c952701c401383f313560e4a542c2f5100d29a648c8a9305fa2a144034a31923228c45348807150a2a4e17b875a951f163413786850b752a1665a8a8185fe25f2534ca3105fa2462528c05f0a4d036606c802514d22d4a518c9191462294439f4a77895e297c534c0f30322031a528ca51100d29862dd87d50ee628f2528c41901b629443ad8027123229840c880c705f625f425780f294c3036c0138a5f14b70bec4be4a51804e293e14a819d185528c651882f90eb5279e0ed89e6947b0f9c1ff4a3b8aea28e614c8c3494631cfc0138295160e0e4e173880283af0a3c2ae4141872e075a086c3930281042608484250219041e25581069453136c6164a21804a2a7a258c6a7096127f60ef802293eb06744fa49f981b600ac07bc1d901ed27de14483ca93eb00941478a7c93e709f449649f1895230a24f7c29b027127b60368c0a89632de40c484b10a45273e2528b4315110eb607083ad09f6273c4f049eb83b201bc013802293d3197c13049e78aae29424f2c4eb13c7168c03e8de293c318141d682e093bf1a8c29885de93bb06140a5447f8496024a23ec47f082e11f24edc02f135527661c9814e93af071429f49d58d4a133c28f49a589d626924e9ca1d0a1527460d084b101e103de1f980f6939f006c0a749c986e6073c11749bf8fa226e238acb790e2926f651687d117c126ee1b38277073e2a824dcc25913f11ce62a985770e7126de27780e10945) (q (ReplayFast.packedGroup 6 0x2a0e2568a829b3b1a346e84d9982ae238a6c7c6ab1b1d365e2f98bda9b2b0f642b286730bc6364e41185410c1d363e25789c70942274254dc5130f5a1dc43e88a9a9b1312dc5bd4d8785f622ec0d589129b0712dc6b54b7587522dd2635c16f18d52e260b98b889b030d140884d7f8bd202dc3c54af78faa1fac2de85bb0ac6150457b853e8eaf17843ab445d8b4611742a88ae2865f16941974d258be234926bec4db0a1135ee13189269af333e448d4c5b8dd2279c5468c5a9aef097c43d4d75910a097443f4d7184e61d321d2c3a50c4d35be2b28569127135762f08d5c9adb15a44704c718cf231c26a5c5811a9535962c78259168135760d9853e9aaf19a45f64d4d8aca24726a3c2950fe11d5e2b1853e867b0cf43ab4d0584d234126a2c26f102d350e2b288bc9a7b19fc13889bc8d5f0f541e586af072a0e7c1024d2f8b46024a693c7ad0a1517362d283af0cb916fe2e685bf08b134962a786009a4319d43f94d1981221b9c2de4d1788ba15442054d118afe15d44ae4d0f86d6249a685cd01111a0c243a64d01860e0c1444f4cfb8d0619fc3a34cf9922a1a0c3a64cf383721f9a673c6631045337e0ca8c5097ff129c265869d0a3612645ff4c3589c6018c3bf4b5f8aae129c23686a70aea271c2ea8c350bfe2d7a66cc039199f018c5244cc98fd2183a65fc53d087132b60d986be9947178c3c541ab832206aa5d8cb9100ca2ec25c9c7d514fe2af4594431384ce2e4a06bc0d7062531e625d803909be018c4e947f789721fda15dca11017e12ec01c8c790f2e0aec35f4c99837200ec35f4c658be63192648c039143932361388b94964f154c593461b82f62ca22afc4ab0abe186a5fec55517f930363d98c0d07f1321e01d8b5698ff0a540cb83d48f6b0a6c3da4c7b858a0b041ad80c298e7137c0684c6f8aaa12ac30c4c6586ba0b0a630c6a90a9e18520eac1d503d131361ae82c0948719b40bb806504be290c1c84c45888a14425cdcb9b0f59271e4e38bfe985b28d420047df8fbe0f3a614c19509b1305612f8c1380ca023a50ec4df00c62872606c43d0a21302605d8ca297e309bc5d04bef84e608f25f2c4b908f52f861ae8cb897b3018c3c14bc587360f4a300c6010d1e18525e0c4cb0d4a2eee23781a317c50d061a08b769767019412d808e97631b9c0474baf87ba2d8a5d4c03902de024259fc1c9167d2e862c683dd07ce2a725cdc7d1172316342dd44b189de12c25bbc0451a1d2d8e1f383fc96bf0a042d64b478cde35125a2c5651687282c3e685b29663153c66c454b908a120c5ab422b8b1e152c115412786be065c093458586c21612543c69b150d287650e851096571a141398b298a2211140474b27852e07da592c26301212036146880c94ef00b46264031806229da3ddc17b0f75194e3468652961f19d46934a93895e32fa4efc26b1a0115e62bc89de933b153c4ce43ed87da35c2199c5570665034e0698a9296170964692483f834220fa584c49519f529e62548a78959b153c56649e181c62782582c18f18c9279623089e493b70fc44ed49d583362752328c0d30ca12c0e2378b24866311741984aed832e3622225c18908951cae2b9872a95a3155c6674ab78336364a550c2851a852a560d08d6495030a246794a7b85362dda518c19717e100ce0198d188f371a643cd4a2f81823112515c1dd1655286e03281d4897b159425e8a0a8af707642bd4a098bee153248cc4ad005a03ba1f7c551095a2e34016840f07de31323f8c02703d90e362a9838c8f271a2450d46318cea18c23afc573145d15ee13a81f08727106c20c40b381660e4c403414787e20f8401781468a8b0fc41f08c96872724642a280e50725151648c82fd0e7e0be43ad830105ce25f42bd880285af200c302894e8173018c51540b38166202416b80db020a031c48c85450eb602e439f82ff12fa12bc5e68015141102e63f8886712320b5c05c8105018e28c43fc80390f2615143ad875f082e2f5c06d802b0e4e015c0a98187179a201447a84af065219fc4be47f194621fe412f826b04e22524484873f038231ba3afc4190fe2097c138875e8fe326141ed87f102a606840488a37100a29ec0dc81b70cfe242439f831112f9296e08087b08f27246416b8105018e151406d875b105e12b40168bcc8c6b00e4048454581b60bdc3c9873f005603ca16bc0b3123228c431a82d7082e1d6c46a87f91012296c41783f103d6151252dc0db0f26296c32f86850762201424b81951001296e5eb82730e52257e2c68a60847b16341f385bb153a1f54004823c8f2712bc52d42d78166219c51889190c6a036c20c88d507e626143fc88090eb600f413983b105ae12a42568805105e05ec1ed8a7b01210b5e3ad89ff08320b5c417802d12bd0b5e06d83f30eb60ec4139803d07b629ec16b802b0a890ec634086850cde25f44028c0f129d0b5e3c986db0eb60fcc06d80910116054c0bd816300be03bc40288f500d6008c27587b101fe053c4db8225022a0b5c5b6864f076129ee39489e78dd22a343718a051535257e139803d08320fcc544845b100a05ec34280910dd22a342de84230f66144a3afc75f129118d64338a311232257c063819301b6279c53d8193015e1fe44c2803d059620bc1ed84010eda1afc0dc81b705d2242439f86351005279e06d81931232) (ReplayFast.packedGroup 6 0x1b54092c31f09b204941ea4469803a10645b788ad123636e4456891b1c8a25fc729889502ee1b5c528882b07e20f84234855114d6101c00a801309260bc44ad82e115de0db4733895094a322b444a891b0dae0fd41ee83e7080200d4731876b05e225444ad81dd01ca2bbc24e8605004629444a14e539c8a25fc36b8cdd10560f9c1ff87710dea36e466e882b07ba02d465888b3097605b44e580e909be137406488fd12861fb60c587ec9c8b1b5c6a7882b07ba0f9c1fe8e45112a398c4a88db91a9e20ac36b83e71a3e2c1445988fd007205a46674e459a5636e6181897a96df00747228db916de227c7298b6f116e227c20c8e65106e0fc41f084690aa229ac203801500260044249848f1cae0bcc4538aef05c2228c1b68e678b3601940e5825717a1395e20c857502a6059472b889c9ccb22dc44f808307ea0f9c5d780350ed61dc43d68e6311460a14732870711360bfc17988a5114e0d6c07281dd072e2bbc1e686050cbe0e4445f4707807212ec3838a489ccb054c0b28e491139398e3b9871f140a1b8c03281cb1cc3095c0f48e4f800e022a724c0e1116e2e8c03c849709f6008c72788be96df2dbc7244e599cb2177c1258291012200ec46d4e598cbe1a5c1c889409c530f742004b6f9a1605dc20c85751cb20c2417a890d0e6e0fc41f084690aa229ac0728407002a124c57782e116de0e6c47187430b5a19ac71485d89cbf092c14880911cbb00ec4814e5b888a022272cc0b507ba2ebc587876d0ee20c24180891d0f5a241c35180df096a1e5c30685129b73391400e84191b7222ac44f88b71a9e20dc5d786d11a1639461ee8b79083215d43568d1f0186226c05d8039001e06dc0da88a511420a442ef852d151536e67248db91a15390e4c08d4f102d36e67228419003a36e47288d4f1c85395e60d814f174616b42ec83c30ba9395640a8d1f104d36e61f38e5506120bd448a87371a3e230c01c8a4900be018c6dc4e5582d20c2448a8d1f1185393e0e486cc9c97233c4608b05118d391620c8e451c96227c43a8cdd106e393c729c3051119393e00e88b7175e1db41ee8b87083232c414d80c3113602ec25d8cc7197622f42f085e70af22f6c4524e4b9c92342c20c8e451c96393c723841919ba3946184890c9c9f02d420c83dd06120c045878733123a241c5c38cb1053617cc1ae80c30af20b22725c4191c8a05b47258e471c9b337465888269c9705b40a980b5083215d400e83dd175e1db43688cc719361ccc43b889709a21a8c59180c51102310c0db8037001d326e5c38cb1195e2c7c461803719362312722ce45115621d46958d0a9c930c243984e459a163914723c3090e6539166958e438612245271fc1b5146911d623a886d10de38fc4264e41804e2c1c17a859c9c7f38fc2a9829706022b7c0e18858871b15dc1c64e3f860e1d3a6c2c419111621a24e7c59f1b0925d601489ce88eb21bc23a884c8c4713e4311431f8d5a15cc13c8ab71ad214c4296831f00b911d6184885288e71ab4252847312ea060c29a8475070101ce1d08d9d00e616aa71ec67f16f538ee2c68b4d179538e611985aa9c6f1bac3e14e358bae16844a84e3389be142a718cc3d128538be2ff8693185d38b60b288f89c5712ec285455f8bfe157a714c24b065101ce0c58072869f0d3c1574e2784a62282514ca290c1d38964f088209c470b944094e2185fa1d6267ac93119ea242a28ac515138d387e3a1866f0e9938761368a189c3717ec4984e1993c223b270bc85f05d2220270ac2f310bd1b362cb86cc9c2717ec3de4e118996037a707c3fb0ed61634138877f153a141450c4e0d8b1a19fc6464e0b8cea144a704c26b1271153613785ba891315343de87e90ed61222703c5a1012538162c68b9484571cd41154e0384e2022a700c4f70bfe1a4c1974dff8bfe1a44309851b0bda13626fec16d097635aa6fdc58f04be2e5254cca990b65377e27584611bbd15f62f6836b0af937e62bb89e89a63178c3308d309bbf1ab42a784a71bbd37de459891711ba0d9411c4db99872238a630c6a90a9e17c4589849318c11b362fb87bc8caf0a7c45043a59b7222821a5c5650d99063e2c586691729053627585ff0d22169430983710cae17b41d240e38732038c0c783cb029a0d2c1ad81009beb162c4a7453385362cc42a786a90a6537ce47e894302c213844e54df18be236ea6f7c7711afd37b627584a70d4e2b346f5c51b131613626f4c4a70d56155c30e4de789f201fa41ac58f106937862c588229bb70f6425b817908f51fd63fa8938999713ac25384631bb526762b488a08a6726742998cca9bbf1f041c04ddd85f20bb44168cf51049376e35581a30a451176131825711ba11744a84dd98cda19e46ebc7430b2a24726eac8990b2a225a60bc075182d370e17e8dc3122d374e33686791ba322fc2ca88bc9b9305544674dc794fe360a373c6e70b7537161ae84d89b870b241ad835d09b20e041e3851c9b83133c5914dbf82ea05e44474d2f850e34ba6c4c3d91b111c4e257854f0d521c4a6dec95108a623f26dcc57704c11d561cd875483a706840e94db785d61f044b24da79b4e36ca66dc65f0ce219f44148cdb131136ce23086a7131d36b633e847a9b4f1184275819509b2050a4d0c54f0bfe167c34789a09b4b1a9c4d74da382fa23da6cfc2711089)))) (q (q (ReplayFast.packedGroup 6 0x12bc19c833509e6297c07987c102a602bc6d3831307ba289c447888910fa226444b84b7009219943c24a2787ba26443dac417130624d44b4866517c90c4e20b881d1066205440c885b104a20a44c483df007a12dc1b986650ad60c4c3bc87608ebf0e941f7802b0aa61a544e0875f0f6a269644a82fb05de2204672885e8f6b0f744fc802b01b60fcc3da803d19de1dc450287ad0dc61bcc12d8845011605ec02f897f18922446177880a8f6b105c4bc8983128a2364341817b04b600ec2a5475f90560bec177882d19ca209234ac02b01b6154c1f984eb0952128c34a860703b62d4c0f980f3032a313a34ac4a909d62de420b86950b3e234c28d875f18511bce4a5837512a10e962a984170de614943da883710ea224c44683dd007a0e9445584a716f2279427586a71146148c12d87eb82a621121d2c417112605ec25b884508f6092c133865f07491ed629280b50aa6105c3f588850ef6205c1ef87b513211fae2a982f905da24443f589a5094e1a9c6dd8bb50be2247a4d2c3dd016a36fc4c8888f10be22046ed86030be2197c30a4991807a2114200824b0eda32b456f47eb882e14941f1855312521fac4874911882e14941f18553104a20b43f5c1db0c06070c2f88ad103de172c30a47b582a605dc4c08755894e2de427586a70a451c6620b898319de2052292c3f30a491bce2a984170e3221d44568893111a0f7c01e82fb05de229445381c303b607bc4cb828d106e0f8c45084011a061db437988bc8e33154c20b871912f225ec44a83df007a05d417c82ed122e256c0e181db03de265c125884510551c662a9841705ea0c04183874b0eb222143bd81db03860f7c01e899703de205c1f1828d0bba340c493876d0fe61bce2b584c314151546239802705322e1c03880ab014e057c2a846578bf617dc4aa44738aa6007420c86cb08e622b441b83dd0cae21d4200876d140a1b8c379888d05f622940e18adf04960a3414088a1177a228a379c5530de602fc45281c314e91bce44588ab052e154c66388bd030610ac2188d031502229464c88a08caf10646b0888d05de1bcc0ed88a688e71064365801d0aa611cc32b882b12f60f7438c889502ea100450286e315a6190c46e471985da1bcc0ed895a8caf10642a886570dab0c1c39646578d96154c1838301110a205c3ac8baf0386281456f86e304960a341408927177a21ea2a8c30705ea1bcc0ed874a88e702d420c801d0aa60a5c6b08473105622541ee8e290eda2b7c0d981c10d7e00ec46e447391160a5c05a855308e625dc4b9889107ba05dc5878971030610ac6818301122511ce14b80b50aa60c0456f81b303860704440882d12420f745d7803b14691176092897d100e0c2439f42278b0214fa092c1250e5e24bc18488b8824b11d41138469115a246c0928db9082e25e44bf84b7115a02d41ef8473112a05dc01e84771056154422e8b5717d228dc32f8563036a098414888dc88ef38a4488884488e7105c4bc897f096e22b41ef83f3170e01c414d89cf063e00a423b8b01014e14e40cb80c300ba2a2c17e8916863f01c44bf88ad07e620ac2598df3031603843114125915a246c2348db913ca254423084eb115a105c4bc86ad024a225412b82fd122e0c7c4158551094a2694684819b0a7a14e40618dc2863f00f405a83df080221143b68153193a0a7c46e41258d5a118420b8124844f0c7c23a846908e6227c6858417112612dc45b865710ea0bcc45380e5044e122c2da88bf0cd611e43f58a7f0a12144c26d84e102a61b5444e45b58b3e13dc34b875488f317dc335860e844f105c44983df116e11e441b8b8d0aa2089c12582850522228c2da88a0844f22dc13c8227117a22fc33a85e3198e17dc3f1860e88f3105c44984b707be32ec23c85e311791b5603d8c0a88f31a8c2b98417112600f425b83df0a0238a465d84790eda17842f388a3193a1afc4528285114206cc1ae8a270eea135409082c88caf22dc20b889307e62e1c03889cf117e17dc33582ff114a1b5441b86571c52122c5b346d5853601c42a8802908ee2bec58085350a72065c2ef80c3078e0b2232bc4b707be32ec23d85e302a622f41ae87b489fb135406f4473863e11d4234830908e61ccc6858177016a105c39e83df161e24742b9803d0a021a8c18082f5120e1cdc06f85f306ba1354519838f079a0f3c125811b146e06cc16444739a1611a41f98071170e273c3a1866b082e1cf425b83df016a0a6c17a873701ca11cc4868551005209e4597891d09fa238a239c4170e7a12dc1ef850107ea12cc23d815302c2188c471431f88ea11a418f889f1156342c20b88b713ca228c0e5889307be1ab4239887508f220dc2528991134a22840cd81b51136324c05d8c9d0e3111e612b803d116e072c1ef8401108a1dcc0a9871f05fe07a445281b50cad11ce356841713ca1184275812580e2068c23c86d50536049218fc31f1a15115e136825710f50c7e23a831f08d2105c18489150e7a11841ef8457121a15442528473134a34240cd83c50a7a14e406182c914a30c04483445793ca241420b873d007a1ab42308401140a1b8c17a873708ae30e4471815d08ff0184525445780be115c23f808a863f0c7c685455b8526156a163c2c7194a18e218fc47508d2105c1848733122a2e1c038829b09d6279435681a308f2) (q (ReplayFast.packedGroup 6 0xf322a4c4b707ba11ec33586751c522814371803d0eda282c2b187850a6215240c983dd08ee0bcc17f80af017619dc6cb88c88a9300f425b83dd16de095c23d86750496152233bc9650b6a25622a4c3dd01b611dc17982ff015e02ec07680f119760054249895315de2592230c15f013e054c33b85310a5a11843998895091a21e40ad887705fe22040608d28891b036c34444618a5614c40a980db013e05940b88e290ee61c7c246891b1b7a23f445982250396095c27c807b13b211840f48205036a23741af821a891b38a43b887e9007a12dc04f80eb091a115612b8e290ee21fa406d82f303ce0e94057848b01da03c423c8011002a123c2498455174a2bbc475448d9c521dcc38f8a050dc61dc43f487ad0eda0f7406d82ff0116017c1798c291976152433a848d08a623fa2a4c50909b6340c2f18cc70c1e002c2a481e89a07259460588fe99771a8c1ea836306ba2322614c3f3050a17142e8848d1afa116233bc15302be19dc44a83dd013e1ccc20087710f5a12dc06d868910f20bcc42f85b5113219ac27085088d6317242b18a0a8d1313e403d814f0732385233bc153096e0f7420b83ef07c6027c01e81651c521db43b98a0b0e3e158c33b891b1b7a072c12b81e90366002c6ac853e8cef00f41ee84b71c521db450585630ee21fa420b83ef07c6036c04f80eb0b920e94057848b08f219dc125825705e6098407880ed0d2e124c00a893715de255233bc41707de0f8c2e48e290ee61c7c50286e30ee21fa4045805f03d21524307865f091a0a1413045c987ba06cc005853f0bc232ea246c3dd0cd6183465d800b03d2072c22ac8e7187a24da075c0db07e6238c27c8ba300f630f40a789d90c461d0c1cc82b108f2077c2f385e30046241c48e80eb18c9057e04f815f091a340c0af848d08aa027c358815307e6058c2e4897f11fa2de4275807b08b217044c745c987ba10043b887e9013e0c1448a867716f23422246c5c902a62bc20afc4550a5a14c404f84b702be30a4344809f08aa14c4296815f1852092c25b852b07ba105c442897b0e9a2d9c131847b124e19d43f983670592088c060805882bf154424680db110a1d345b3816502e223b446684f901820b241b483651af6057a230c07b09f217142e88de288ab027c230845515e2340e3588cc987ba027c5b7826d04b624544f2890495e30f7404f888513021d345b789e508ad11562308455013e054c2e486b102a60f7406d816302de10043b887e9199225fc47e88b316f22bc2664c09f19920c1433bc3f3122a238c48e84a9136e19dc2f185f50c1d33262b982610d422f9618289148b930f7406d83f3130225ec5bc84eb095234244c7840109461fcc32f87710bea178c664446188aa027c25b846118521724344c6890d632eac39946898a020f741368d7908f517261ee809f110a1d34131847b1bf2249a230c09f0aa212342a88153096e140422a83dd082e0fbc1f180db013e22143a68b67007a059471488ed0eda13e403d814f1416158c130846102be1ac41d7845688c312dc1ee803d1c521db450585630ee21fa42f986890a7e24fc0d9847909160e9222ac3dd013e092c5f2845508c2036c0a98d0309d612a44c785c91bc6004407a4d03813e340a684c4eb09521a842914461813e1184681c915189f260451cc30512fd115612580db013e30a42a88455091a22140af816509f223b20afc4b707ba1fcc3a685e31c5232ec3b9800b0e3e057c0f481cb10f5115604f824b185212dc20b83ef07c6036c2b98a3909b6113422a85d50cbe14243d6877119dd30a61ee8be596de1ccc4428bab860a22525b7c03d108928e62a88a39091a2d9e442874d0eb202fc580c1b7074928e62f9853f038a057c14e4551912a05ec4bd415f82be12360bd83050e65057e0a988850e9a05944768b7505e61d2a04fc09f021e009c232829900e202ac053815f006e054c1f989ab0aa6105c246810717ba1544487877b05f2224a2a8c551102e20dc17688248aa3119414c84171bda15444c088ab0dbb0bb4405455187be119425b840108f61db432f8a0b0ac628e2246c48d013e043c0138465053201c405580a702be0fcc4d5897b12b60bb4456448d813e009c232829900e202ac053815f07e626ac304810f0aa2223417788a6821f1194013829900e2029c05584170322043a189c177161d09e62a9869b0bda1b743e0409f813e0ccc14b8553062609e456f83f30a7a070c246883710560c04416448d805e345a13cc313013e0ccc14b855304f2105c1ee8b0110ea22544448897016a130c2f18797091a1db43e48b2f94d62b7a580c333082e0a5c2a98b01112625e456f841703860c044874b01807a0f742a98cef0da229d4535c1b30386003c4f4c0b5017e2292189c09f06660a5c2a9802b07de2c9c57481b303860c4c4f48a27074a20ac51ac82505d220b2513ce17112927a620b89790d2b24a4174890e874b0f7401e800f0da233ba189c0af017602fc39381931191027e2a98417074a036c01583ef062622143bd881707be00f404f84af14be03cc0a980af1321027e1f78817082e1dec01580db0aa60fcc34a897b1302100425b876d140a282c37185630f0a05940b888ed119a027c0ed874b05d22eb43ac4785812211ec12589e88ebf1a0c0bd8baa86270e944fc83ef0056036c2a984170ebe) (ReplayFast.packedGroup 6 0x1c44f784170d120ef61ee814300e2036c1f98025004611944f789cf013e12dc20087730e3e0cc40a9847b0cbe34bc0ef82b5077a0c143388942877b25ec335893e8663050c03880db07e6009401181c908ca105c05580a504960a4c0f4805d036a06dc5c7892082bf17c44eb41438662057c04f87310e5a050c14ec303116d050e0af843b0f221d9c1f5878f0f8a224420b8667007a0f7c04f873106621cb413685af07de25cc18286d7077a25dc5bc89e509d636cc6d38acd0286054c315829d096a2fa4103856c877b0f7c50b84f48663057c04f85af0e622244198845d116e318417e8912866310ec3c8876707d6105c333803d07be027c39885af07de074c4b98977096e0fe43b68a0b0ac60cc436b854f0d5231841308913052202fc64c88da8663105c33383df08761e443b383eb07f2281437187710f5a00f425b876d14161e3c3e282b90c622c942b642b981b6054c0b288f900f6196c179863282bf027c0af8c05160230141de809f0b5e057c22e854f082e115c486873d0e9a227c2558b8d066200f44d085390a6a1d0c3c58d0905722452684c175096e19c45ab478b8496096c2ec85a31209115e04f85af02be11741de8c0508ae1f9c3c58d091a2e0cc429c82b89a2f0c0c40b4d09813e057c1de8c0508ae1e2c571c30313011f9e25584a710291e2e2d7845d0a9e0fcc4558837094e2de46a886a70f150b1e26c805901860d9c163822088af105c3f3809f0b5e11742a78457007a340c04886e1096e0f7c6848b57016a197c3cb82f106061784678874a88af115c13682630b46205c4938b8d15c53426681888d106e09b42558b8d16ae268433888be9a0705dc0bd888c980b0ef40af8c0499b70bf44094c05813e16bc22e86a90a9e336c602890c99b7027c2d7845d18c21aa42a78c05199320dc17e882c980b12ac198878b8a7218721dec09f02be1e2c1de8b018e6622143c2c30310e90ef63c5815f013e105c1de8b010e7a1d343c2889e9603105c3f383dd013e16bc22e8b01094e2de44f284eb0d4e115c291815316dd2c064c088ab0f0b05d466443bd8f160f7404f85af02be117420b87850e7a1d3444f81751bb60ef45b747858a9e105c3c287e791261ed6181877a8f0b38a450286e30eda0f7401e84b709ea282c446856302ee1e123c5c09f0b5e057c22e8c610f161ccc43a82fd11011e2e04f85af08ba31844f484171bbe1e2c4c189151602204a3c5c417013e16bc22e83dd0a9e38a43b68a050dc61e2c39e889f007a12dc0bb87b48f17105c71487730e3e2814371876d0d52153c3c5889305fa3184487478b87ba00f425b8a0b0ac609843c28285052205dc45188a1039606d46494713836630120afc3ef013e105c0af84af0a9e1c4c419881d121a00f43c5881704da1f9c60c88148fcf105c41984b702f6336c5ab478b87de105c41983df0a9e12bc0e986a916262bac30e8815105a2a842f080bf036e1f9a389c15f0a9e12bc20b809f07ba1c4c3c58733110a32ec60c888e9977105c44484af01b60fcc25b8cbb08f6272c33884db162a226265dc4af01b60fcc0b3887909f2128c614c60315e30bac42f478b8e26057c04f84170f162bc439e874d122a33240a98db295e31e2c0af854f095e105c57889831833071c6d34af18f161c4c0af8c1919922bc260cc4af01b60fcc0a98db31302058c47b84f90946180c605c2eb10151e2e38983dd02be153c04f84171c521db450286e30f161cf43a6803d096e05ec3daca0b0ac61e123c5c5010e260f740af854f095e105c3c5877b02f60bdc175890f0f8224a42f886010f691e2e7148a050dc61db438983dd02be153c257841707de0f8c04f803d096e13d45058b670ac617c429f87c1038a1fcc2b589268e270f740af854f095e0fbc06d809f082e074c3548b1315d61c4c30e824b052217843c587331112223c440887d096e02fc0db80490fcd1e2e1ee878b0e32204c407876d017e32623c5c3dd1c521dc4550878b015e00143f58ca69543105c25b84b912d1057e1f7809f02be20ac4868aa1060a205a550c3ef02be207404f890d1056074c40a8793082e20cc25b803d07be0bcc41285b5105219ac2898b570f5a1eac0f386c70fca122c23c479381b6054c0b2882100f6196c2cfc2f31049057e04f841702be1cf444489790b3e1a26182877a8b3f027c20b873d07ba036c0e9898308c2167a33bc03b164909261cb81dd0491167e20b898305e60bfc494890f0b6a1ed449a86a30ae6037c33584b508f5118620b815302ca23c403d865b05e624a20afc3dd07de027c20b815f03a6118448a888f12fe00f438c876d140a2844371859f02a6064c5b78b2500b2233c125880f098a02ec1d2811103660c9411c459f87de074c04f89150e32281437180db0b3e0bcc405459f8b3e022c02f865b11ee01844a585a3072e077460c465b89f2302a2cfc24b04ae252c2a4c5a300fa0eee1cb83ba88c3057c1ee809f096e11842a48733112a11ec33588990b6a38522a4c4b707ba027c01e8b6f1c5211ec1258771140a197c3d686e30a16022426d805f0a92246c12b826312a236f446e85a309c2084c4a1839f0cb60f343134549807a38a450286e30112017c25b87710f5a142c26d83dd08f6197c5b7824b013e19d43358549123a1d0c2cf8c3d11c601844828aa1073e1e4c10183cd86c2))) (q (ReplayFast.packedGroup 6 0xf9c0a98469017a17043998895021e1d5c049827911321ed626e85da8eaf0a14148887f10fa17160e581b503d117062988043003a0f742008a050dc61dc40a9846901b610640b281710b82246c47188c306f6240c01d808b00be111460d85db0e8517062968043003a0f7420087710f5a10642ba8e630eae17142e0878b0b5a1ed44d0c4dd0422176c45987e3958e258a2edc7e90f5a11e433585da8fa723741bd88b28f6b24041ce83d28f17168447383a107a51d5e021801d07ba100473187730e3e281437187710fd21eb42b6867d050a024c32f86a30eaa1374108850912c6121423c4755850a14c404f8901036a2ccc0e481e88cfb1fa43d68951126e19ac23c84dd0bb71214284456d808610642ba86970bb60a14232c291071b239c4708c3d0076317205ec5310ed6010c00e83e7083202f4399816502e2021447188c30a4e0dec3a18903187a094403c8904817b092c29887710f5a1dcc3b58043003a0f9c0a984190aea02f444a810f0bb609e444c81e50d9909e62c485a110fe072c3ca85fb178a217a087c043003a1a5c35188990422225a05ec24b008610642ba801d04c6095c0b880850a4e027c34b85db0b4202de470837b118d027e021841911a20dec49d4043813e105c43180bd0086119404f8417071a1d3c05b88691b4a37b414c87b510a502de04f838d0e9e02f41f98043020e206c1ec854f0ada043c14c8279109a2f7443888590bd202dc33e456d813e0e343a7804308ca0fcc03889cf10e619c405e8107103615b46ed884c871b02f41f98043020e027c40d83d908ca332c65a8c61053621a44268859159a12dc6778def10e1010e04f841710c602f404f884b0eae1d3c3c5886916f2279427584a70d4e1d5442b851b02a6096c25a87d30a4a0e3440d885504f20f6402188710ad62fa23e9c09f017a212c3c587570e9e214c3da80bd013e105c3c58869094e153c60c478b813e1d5c3a780bd096e05ec3c588530a4a206c13c83d91b5a21c23c5c09f0f1621343ab87c586061d3a3c5c09f0eae1d3c25b80bd07e6036c1f784af10360f640bd89cb08f6136c33884a30bfe21ca3abc0bd013e0ccc630885310b21d5c17e884c8eaf027c05e8c6110b20ccc42980fd05ca16722dac3050e9d02f604f841710c6027c2d7847510de02f43a7830510a615ce2a9802b05870bec177826190b233942ce40bd813e21ac1f7881b07b2074c43484b7017a0b0c3cb85b50fc6214c23c855314ea0a5c43985370d2e0982161c1d3013e105c2f085e70bc62164438835d0d4615cc320863909aa064c06083cf05860e3c4d840bd813e074c43483ef103602bc24585b510a6154c3938a750326070c42780bd10b116d604f886b07b210043b887e908f221cc2da872b85e6167233ec4c30cfa05e45bd468987be2dba2adc3a503660f7c200876d007a0ef4299c7570f2d0ef61ef833196b610020a1c0b502ee2dea04fc09f02860ef4299897306621cc2299c3f30b5e0fbc083845c86630cc41de8143013e105c2d7897708ae11746ef87b50e590cc61ee83bd0286119404f843b082e199c3c884b70ece0fac1fc876d0ee21eb4198854f0ada22dc05a8c9d11b60a4c2bb8c2704c21cb432f8db48663105c1de866707ba10ec3c8876707d60fe43b9871f0ee21eb425b814300e20fcc23289cf1282027c2d786d7024a19ac3e98330877b050c232809f07e6105c2d783bd08ba041c1f1855b121a227c1ee80b50a6624542758ddf1bda129c35387550e9a0a4c28d898b02a6240c25a88c309b20cec39581b316ed14ce04f814307e616bc1de845d020e156c486889f07ba01c423289cf0e86105c39e84b708021db4344847b0a6619c43a64689882e1cf425b846502a605e4344874c8ab7050c1f9809f0b5e0ef422e81070ab620dc68b855b02860fcc04f85af077a11740838c611991156e2ad809f0b5e0ef422e878b0f6b0c0c17b88ab1be222923c5c5330ab6027c2d783bd08ba153c0a18465082e260427584a70d4e146c4c58ae48ab70ef420b855b112614cc3da455b87ba0ef40a1807107e611944e784b708021dc43d6855b0f16144c3388303117d1e2e2ad83dd08021dcc38f841702860fcc04f85af077a117408383e30a9e11940bc8167113a13e44f188a3039609540f481b5036e2284452857702bd156e1ee84010ee21eb43b684b7082e050c1f9809f0b5e0ef422e810707c6153c0388465139e156c2898533111a24fc05a82fd0cca32743ac87f3124e15cc0af4533813e16bc1de845d02861194299455b87ba10043b684b7013e16bc1de845d028601c423281530d12223405a816d193a23342ad89268d130a6c59880a90ac600dc50543bd828601c4232809f01b60fbc01289ef0ada115c1de890d12361d3467c891507ba18c620b873d096e11ec0b988c305f62e3c48343bd877a050c232807113de0fbc40b809f0ada150e182882a877b027c0a1856d077a150a2b6c07101b60fcc012802308ca105c257854f0ada064406c81df0b463684562805c81b312bc3018a5301b1150e038846513de313c22bc02501b637321dec3dd028601c406d83f3004a008c23289ef139e027c20b83bd0ef624d4338845712f212bc2b681530322061445a88f1097613841be850d0f5a1e9c3b88a0d07fa150c2a3864a8adb00940558b53050e077a22bc14308ca) (q (ReplayFast.packedGroup 6 0x27c40e890d1056205c06a824310520e341228827097600e405d80890dc21ba450887b30216142c07c84db09be20840c38c7c848b010c00e8a7701aa090c414810f0832194c13c8989103212e433a8a1f04890e3602f8063187a208213cc04314ee090c414839f0d2e064c1e94243808600744b984190aea13742cb82430cd617dc3d587a70fca283423c86450bc2179c2f1861f105a28cc4c4410f808600744b9824b050a0a4440c885b039609140da8a1281ab05940b88821104e03544148c3d002202f651780bc81ab059441080b702e2209c4b984dd0b2e176c516871d1412110406a8e611031035606d8ba5091e307405ec2ff105902de4b981c9039a072c412881901aa12645d2409f808611a420c801d017a10b4218838d013e1ccc4428891112a38a43b887730f5a1ed438f810f0af2170204fc043003a0f7420c8575013e1cb43a6897b07ce10047318771140a21ec3d686e30e0e19dc466892704f602dc11181c505fe1d6205bc36b06ca1fcc3ac80bf161d027e021801d08d2027c39886d71c521dc450287ad0dc6090c33b894111b60a441228279016d09160328cb2813f010c00e83dd08d210641f384010ee228143d686e3013e246c72f82430e0e1d0c4618653123a12e4705409f808600741ee8401140a1b8c3b887ad07ce10642ba8e630e0e19dc23280b70cfa027c4a188b30fa60e44108853b0cbe1f8a04fc7710f5a1db402184190aea0074121809f11a224ec29d835f048a087c0578201198e0cac4ac4465850a0a4447040b78d2e1dc43d6876d07ba010c20c85750b4202dc23285311c69168634b8043083200740c98187118e231446085a109be2f0c28585310972161446f44658d2e010c20c8575016e14c42e885d7000a168466388c70ca6254a1c6c043083200741c688910e6214a439686d702e238a435e88bb140a1dcc371871f08ca236c1bd81c505fe244a1c6c153008602f400e83dd08021dc43b987ad0e3e0e343998885112a043c3da85c191321d5c1e9839b1c290e36021801d07ba10043b8815308d2036c0b2838d0e9a17044bd456d90f624fc215c07917a50e360b88165008600741ee8401140a1dc43b683e708d20e3448d88e311861ed43a18c3d00be004403c8a2f120a241c2cd80bf0bce1e0c2818796871b0594021801d07ba100450286e30ee2398c215824b050a0a441c6867c8857170c021801d07ba1004731817102ca1dcc38f87710fd21eb43b5876d07ce054c20c8431085a10ac2e787550cfa1e2c0f489a10392197c35185c70ada2ccc10888fe8f1706cc0da804308321e2c3e949a183d207341e9839d072e23aa3c5c043083215d429f809f0bc211e23aac043083215d434b878b0bad173e0b8815300860074042808704c6149c2e88a1b11a224ec0d985ce8ba3010c20c85750d2e175c05b85a10366231c47085cf8d7e02bc12245c3808600741ee84011cc605c40b287730e3e1dc43d6876b07ce054c20c85750a6214b42e885cf0b8626c433e8a1b13421d5250dc1710086007404282630a4e027a4d8c7730e3e281437180db016e081c0da803b04c6324c04581c900be280460d88e6816f02dc0c1c39f07a502f6021801d083215d405e818311221cc4294872d0dae38a435e8771140a1dcc3d686e30e3e3964232853111b60dec45d827980721c1c2208088830702f4021801d07ba11a41f384010ee21dcc3d6871f03061ccc4428895021e090c44c85790eae09e404945798326061c43b8879097638ca0c1c043003a0f742008a050dc61dc43d683e70832060c3a6897b1cc61c1c43d88cd0af226c429789e3049609ec04889e58076249a4f1c043003a10642ba85df0bb2197c2d08391127d26c602184190aea10e457a8037164a249a2bcc4b509a234842894183808600741ee8401140a1b8c3b887ad07ce11a420c85791236397c0c187070a62230c1bd89030076022402f8063088a238c2ed8c3d0e8515e6021801d07ba100450286e30ee21eb41f38e630e0e15e40c1824b050a0a44048803b11c1060e021801d083215d40c185df0cbe1a5c2898391097225622bcca050dc61dc43d68043003a10642ba85310a5e15e4048808f006e111421c84b50a1515e6021801d0832092c13187d3016e15e4121809e8af31a5c70340b7808602dc20c40bd808600741ee8419017a224439885290e5a1b5c0b88e290d7a22ec3b68a050ee61b8c38f846511b60dec14881c50af2244c4b880bf198d11960da803b04c607a404582f3143502f60a98043003a0f7423480db08021dc405e89b100860f7420087730e3e1dc43d684190aea1194399810f0bbe1d5e125875688cb010c00e83dd0802281437187710ed60f9c234816513ca246c4f184650f6a1d0a232c043083215d400e869708ca177c03282911cba022a4f1c043083215d412589e30bbe17641128b2093cb0594021801d07ba100450286e30ee21eb43b583e7083215d473189e308ca19f414281830bbe197c2b684dd0422176c4b1456d920225645d284b91af9119602184190aea1a5c2b685df0b4211924f1c165008610642ba801d049602142ef85d90a4e1a5c2c489371202273e3c184db174902f6021801d07ba10043b8815308d2036c05e89b1910a1d344bd81650b83398c476887b00f22f4c3da893e817b010c00e83dd08021dcc38f87710f5a) (ReplayFast.packedGroup 6 0x249c38f80bb036a0114361409f8086106400e80770126390c1ee872d1302021c234897b033e12a404f8a3f16c5024e03b80430832021c66e801d1962358c69588cf08d225dc40a89150176067401283e707ba2aa465783fd101e00dc71f4077808610640438cdd08e215d400e80770e5a1d3440b83e707fe1dc43b987ad0e3e024c2a780b9159a177c3f9868f042224fa05cc72d04960a1c149887b0b8a249a049c043003a10640438cdd00ee205c39683e707fe1dc43b583dd08d225ec3da893f0172024c46684bb1396136c26f88ed00da06140698a5a8127064404940b981b6054c04988cd02b623b403684fb13ba034c0804093804a010c00e841919ba205c39683e708e208fc0288287196e029443d88ed00be166c26f877e80ef010c20c8cdd08e200746b1829b08d204e4675819d004a017c0368aa9195e00dc0498e4d121a25cc40c882110b612ec05d859b0396137c0ad81b5049a07a438f87170e0629fc39a81110a1a01dc1174093808610642388d6308d20a6c09c806d196200741ee8093117623e425d84df02b6272a049c043003a10642388d6308d20a6c09c806d00be33ac1f38093120a238c2cd84df17020ffa049c04307ba10646b18469033a32bc01b8025155210043b687730e3e024c05d86bf036a06dc46e8921198e29ec49c4093808610646b18469004a06745548ceb1962326c46388c50016072c12681e8810f021c0498733110a223c05c8c6119d2043e44082e510bd02e6021801d0832353c40e83dd1a3e21dc05d889108d2225425481a116c6311c5a4876d112e12d46554093810e010c20c8575003a024c396874d1302390c1f38b7907ba0fec731876d140a21ec37180b9094e2f9c13d8927036a00ec59286bf02a602ec62888cc8173010c00e872d07ba0f9c1fd8a050dc61dc43f4846912f612a404f8153032a062446680b911d9027e5bc80430e5a106462388d30fe634c449f409380861064049824518c2027c0878cc91219043e049809f008610642ba83dd021e227c48a8d1f16f22f9c461824b02d22eda087cc6104f2010c00e83dd18c210642ba83e707f6281473186e3021e19dc2328c2708da060a087c3dd008600741f383fb1cc61b443b58c610832054c08781831a3e39440b482848307336c455410f8a9e010c20c89931296129c2768714813f010c20c824501fa25dc48a809f102903f65bc883e813f010c25780fd1c5e30042fa849907ba027c00e86a90a9e10642ba83e707f61dac5028e630dc619dc2328c27178611b42c48d491015027e021801d02a60dec38a83e71022202c1fd8597039a359a049c043083211a453b809f1056205448689731caa29945bc86ad0952068438a8c47007220a461984db093226242fb88210cc2055c021801d00c629dc4b988290b2e022408786df012628342d6864b14560e2c412409f808611a420c801d07ba0d5c04f8731123624545d78d1f16f21ab40d08c4717c61dc4461891d096a060a04fc04307ba106404f86d712ee347c5bc86ad0342311c5f18e29117625c425a8771030702ec651409f808600741ee83e707f61db43b58a051cc61b8c33b84650306027c14280390176022404886bf00c6078c0db82d908f20d3c0d0818711ed11e648b86cd12ad027e021801d07ce0f741fd876b1cc6060c20c8a65013e233c0c38039199e23da0c1c193013e060a1abc04308d210641bd8357122a347c5bc86ad0952230c6198d9886f7010c20c89771a3e2de435684a9117630cc0ab88f886af054c021801d07ba0f9c1fd876d0ed6398c04f8183050a055c01c80bb0d7e06d40db846505b20d3c409893d160a23a21a7c359053e0f2c356894b073a23da16cc80f11ca2c14470428591a2392c2cb8c348487138c3bf418381b6010c20c801d1a3e25fc408894b0d9a0a140e481cd101628ac1cb82d909260f2c60e834e813f010c20c869714ca252c1428182810f027c0438733110a3184354888105ca217c15a82fd10e9021e0218419013e09142a78575003a021c39688170e9a0f9c1ee83f90ee2281473187ad0dc621ec12187070cee2334493827b13c62f7c216893f04220e443f9865f057717b462042438086007420c857502a605dc0b28171111a23b446680db00f22f4c49f82110fe61a6c2f684d10c820d5c31b4087808610641228c61010e2434416824305fa20da121cc61105a03f412142458a9e2962121c2e51049021e3548c610a9e010c20c83dd010e09141218907113e38a405f876d05ce0aec64c87371186240c301837b0a761852121cc61048609e648982fd116d090e63080c507ba010c00e854f083215d41f38e291cc61db43b58771140a1eb437187070cee1194613842d086209e45ef838d09ba149c2858063090e121423c824311360bf446442438302090a23cc89d05fa23a2121cc531886090a1c6c95705fa22fa13cc8a305fa24f2122c08707ba1aa4021801d0a9e12bc1228e2f0c3a2bac0c985e104f222ec4a089710cca302213cc3e71c521dc43d6870711be084446840878d5231840a9817702ca09144528e29113e1dcc38f876d017e010c00e88b702a60f7473181b711461afc1428087134109161ee86a918c2010c2a7841901b612bc65380af018e187457585e10a760dec121876d1c51090e3cb84b912723264491409f8086007423480db14ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d603b8043003a112c0fa824b046507d62258043003a01dc015855315d2270414383dd08021dac1f381f703ea06cc0e4838b08ca225442f837b10fd1196200876d0076211435f81530f49112e03b802b0ba5112664c876c850f01dc2a98ae900560a1a1c5c3e711ba2384477837b8b36384a143c3dd00ee154c0fb89c10366070c5138e290da20a1c01d8251001e02fc49e428791ba08fe47782e9124108ce14b828d10f6221449380651c5200ec50a40938b12197c021801d07ce01dc2a985d303ea16b40e4869712f61d2c2fd8488810f221443d8251124d01de02184190aea021c23880930a9e08cc03b838b122901de0218419010e3374119890d07ba024c2a78077047e227c0bc81e305da247439b827b8d3617b4678423f8086106466e801d121a1cc41f3854f01b21cdc11f824b050e24142cd80d3030a238c26f8067089209ea11fc043003a153c06c873708321cc42388575047e17642ef88c30b12197c3478bcb0e861e9c26e85fd06ee1b4a119c07704660a741bd82330126153c0218419010e11c403b8575050a0e2e25386a717ce175414385ad06fb17fc4e3437b8466010c20c808719ba01dc13c82330126153c0218419010e11c403b801d07ba0f9c1fc87710ee61eb438f830306f6228c12a835705ee0bac56288a5114e34942d6437b8a9e010c20c84710aea00741438bdf159a22fc10888bc852711c41498cc086af22842e288a2849b0bac319423380ee021c12680930a9e0364119819f1815093602180930a9e021c06c841919ba01dc126834f85d6209213dc06713910936049854f010e0364257807707ba08cc0a981e30a9e36da119c093010e034e01287be8127010c20c808719ba01dc23480db004a024c48d890d07ba034c6e68914827328345cf40d380860074398841919ba24341f380250d060fdc3b887ad17960bec46181ab120d027e03782870155024e043804308d2009404980db00ee373451c409380ee024c02184690832021c66e8077003a04e404f854301b60f741f3830507f222cc3b884bb0f5a142c10684db09be250c47e80d300da04044ee409f8086021c2348025083233742388077003a0644028809f1b42029426f805f0a860f741f3830507f225443b5859b0efd04e603b817302ce093404fc043010e11a4012841908e201dc0288cb7060a23f2043c077008610642ba801d010e027c12281390e66243448a83dd16f22f9c1258233113e05d42008845140a00ec3718903011e09ec03289048467010c20c8575010e04e448a8b79013e2f9c12584a70e66091448683dd00ee337c1ab8bb7118504e60218419013e09140438077027200d414e878500861064122801d046609e413683dd07ce0fec50286e317520c0c44d423782de05d444d4233808610642a78575050a2de425386a717ce13342ea851b09da125c24d85ad046e08cc0114285860622aa09cc0430832027c122808700ee12bc09c889112e625dc1ee8cdf117605bc01c80bb0e7237c44894139813e021c03b8139111e1a9c15a8af0827312bc0218419048a153c1368139102a2de466f834f104e00e45d480bb0dc2284440f8bff131104e6136804301b600741ee83e707f628143718ba905ee0dec70e8063050a12bc021841919be368c09c437b82a6058c09c8285919e12c44604139895e010c20c8c511ab6204a04fc077013e010c2348a77010e01dc20c801d0272246c399890d122a0f745bc8baf0ed6281450686e306ae0a144618039017602245be8063123a238c0c48c46850b12a45bc8043083200740ca8b39099a234c32f844b0a3a1d0c47184db05090d5e0b781631186330c4714139808611a453b80770272150a1a7c16f02c6209c66188208273010c234808700ee04e45d542858b2e17dc1be864a8273010c00e83e707ba106413683fb140a1b8c5d481391c3a018c182897f11660d3c47e41398086007413683e707ba0fec50286e31752093409c8284869f2de46614285860a0bdc48b424d860a22ca09cc15301b6030418280f1095225fa043c077010e04e4448873104da05ec17b8913053a12bc021801d0a9e17c43e0861d12e2197c25c832916ae23e401c80d7117504e60218419010e091403b8139103a24341268279860620da126c4af02f6010c00e826d083209142a782f7105a17c4126861d104e197c654424d895e17c430e80d70cbe0ca44104139810e153c03b8043003a0f7420087710f5a04e4399817b03c6247434d85ed041a34b43a1413987ba010c00e84010ee21eb41f381390306078c3c28043003a1064383830305ee226c45e8a871149060e0bd817910e904e61ee854f01b612bc09c818303c61f0444b41e3897236b20c1c4af07ba010c00e84010ee21eb41f3854f1c3a1114175850b0a221f0425c865f056a259209cc15302f605cc43b82f71ab62202043c077008611a453b8087105602e6182890c810f01dc043809f8e62024e18286d6810f010c00e83dd0802281437187710f5a0f9c03b84190aea021c48d87330d060bec0bd8ad30e0e2ca448389031186092c1b281c51915021e021801d07ba100450286e30ee21eb41f38087060a22545398ad31cc61c1c01b88dd05ee254413d8917038a37da043c3b3060a154203bc043083215d4043847100ee024c3a689811c860f7404f86a717ce29b414980b9119a) (q (ReplayFast.packedGroup 6 0x149c3d3820c810f0f7423b4077807212ec4e940458c062ff2021c0450b5e021c23a807700861064122881a810f01dc022804314ee206a03bc043008a024c3a7841900ee21a404380fd109a0c0c04f40fd80860114049874f083201dc43480870d4e0ad42ce82eb013f2d7c429409380861064022807710d2021c44580fd18c2214c42682fd10b1021e022807710d216bc23a80db010e212c0128dcc810f010c022886f0b5e11d403b808710a6154c0158d8505861d3a043c043003a0114435886f00ee21a42d7847507ce0ffc50285b509522de4021801d008a21ac20c8a6503421ab4619871510e6214426d859717b101de02184190aea01142d7807708ea153c049884b08e2358c3a7808710a628ec14c8acb004e1a3c5ee85ad10b2027c62582e30b39024e02180450b5e01dc23a808710a60ccc3a7884d02ee153c20c857505f20bb442c859d0be22b4430183d70c2a078c34d8870810f011403b884d0b5e11d417e885918c21f1203bc04500ee214c043809310dd0366177859c810f010c00e804510d60ccc27984af06721d3c43980870b3a19c426e859706ee17f45074093808a01dc42980930ae61d3a049c02b0aa6011414b8a75160e070c2ce82e910b101de021801d008a21ac1f380771096024c3a7814510de153c06c81a985d616720a2c043003a011443583e700ee212c2da809380861064238801d008a21ac6588ceb13de213c42b805f00da12ec2cd885109be056c3c38d2680ef010c00e804510d60f9c1ff87710f5a01dc43784af010f153c0228043003a1f04438821110e61a3c579407780860074022886b07ce0ffc182874f05fe21643b887b510e61a5c3b5873500ee2154131872b01b621ac1cd860505ba28ac17082ad10ae072442e80650b36323a03bc29100860074022886b07ce0a7c1ac81c502a6061c11c8851006e333a022c043083215d403b8553010e11c451d8acb004e0114239868f0ba616b2022c043083201dc043814508e228ec32f8d610d9606a4049885b102e209c05d833b008a08cc53c8814846712ec0b986fd1795024e03b8553010e0a6406d809303eb2f74018414588e2014c4064093812601dc2a9808705322ba456f81c3028a256c1718916828b0bec177891e819f0f74243847a8127010c03b8553010e0a645748419004e15d42388acb14763584049872c810f010c20c80770d96021c0678473028a2d7c40a414580ee010c0678473010e10640a28b5f111d051602183dd00ee033c23981f5010e10645af83351156203c0ba82670465033e0fa80870086106403b86cb019e20540a28b5f10550516021841900ee1b2c01584a901b6154c07a80f3032a031c0e181f303b6039e1778824819f021c03b80430832033c44780e716be2252073c043019e106403b802b010e223c5bc838b10fa12a41ee80db03ea15d407a80f302a606540578877018e01145be889709961a842f9851b0c6e190427683550c51033e0fa8043003a0dec20c80770056021c4bb8b790716236c13384a90f221bc406d80e70ba6093c07a833d129a10fc220843d02a6062436f88f914ba0de40a28bd1059e033a1c5c5530aea2b821bdc043003a0f9c127c043003a0f7403b802b01b607d404383350ba6093c50b833d97520a1c01d8ad30116054c03280f50952252a143c80f118a12a413dc19501e907d60438077008610640fa847306662d7c4c040878086106403b86cb0aa600741438473010e060c13d881d106e0cf442d8ad305f20bb4374882d104a1ecc2f8820d0c0220a219ec33500ed09ee02183dd050e021c0c1807708e6154c19e887503c60bb444b827b10bd0cf6021801d050e021c0c1807708e6154c20c85751c521dc450287ad0dc60834569833d05022f7c19a893a867b010c00e8287010e060c7148a050dc62b4c03b8335049e304c47043358aa6190a043c04300ee00741438473066610643658553111a205c44280b502ee0f74714876d140a1b8c043828115be06cc0e089e50d7d021e442887b00ca023c1258d23010d0a1e021841900ee1b2c01581f5050e22444b9817b07ba2ee40218077003a154c56988db03821c245d9894c851b1b8c3748a0518190a1e0fa8077008600ac20c86cb0aa60074143881d02f60a3441584f3095e0ce419a88290f82174c412885b0ce213742fe8989067a2062146c077008600ac20c86cb003a0a342e98818851b1a0c0bd80650b36096c04786df0dd21cd43d989c9041a1444412882909be076c712428783ea01dc021802b01b6154c00e828709e612bc19c833514be1f042e98153049e0a3443f887d10be226444b867109ba17f419e428d87ba21140f1803b12710a1e03b802b051a174c143428d808600740fa80770056154c125828d134a0f740bd8e29108a1dc4502803b0f5a1b8c46e868316510a1e021801d03ea01dc2a98ae906f60a1c1c5889505de217a1c5c3dd02f638a4422876b00760e2c47081cf11dd0dee0fa8287049f093c43e825b11c1093e133824f10fd0a1e19a807683eb01dc021802b08321b2c2a9801d03ea22443968973164e0c5c58d83dd0386236c4a689130076019412880bf193232820fac077008600ac06d84190d9607d4199833514be205c44289270ba6021c0a983dd046700ec42241f580ee010c01584190d9607d44158817052e2c9c58381c31469) (ReplayFast.packedGroup 6 0x1f442dd85b303ce109c007423b816a12dc1ef804307ea11ec677856107c619e43b68963193a1e5c46e85e105fa16044eb8916814f01c425b83df07e6105c6c1867f0f5a1f4441a830905fe223445188a5050611ec41b8029166e117c05580a7092a123c0cb80370046378c02e86c9047607141ac856304350d5625b83df0a020d54456889512f600f413889df17d20af45ab88dd05fa0bc42b189630cbe19b41b0891712b617cc06f894315160e6c3ef43559b061eb41848d3d10e90b56002801d07e6054c16a844b06aa24343a6889f02ee0584399843d11c5112e0a983f3082e1dec419889302ee058444488f1087b01c401480e109f210fa1aac2d502a6001422e801d07e60d54038843d115a25ec41581610052117c47e8495091e10fe32d8ba313f910f61ef8d0b0cfe01c425b8153071600a459b80a5015600dc125828f0f0215a418488a087170c2441b435586420d541bdcd0311090d561aa80ea86f303846f3435582a605940bb889d01c201ec32d82f3114d0cf641b817710390b560a98005003a0fcc28083f509660b543a6889f02ee058439988e300e2038460b862285ab001400e841705aa0cd64bc831f8612224a16ac01d000a117416a83f507ba054c28084b7066a22b44bd8161063e23f40708c16866b0f742008a050f9e1dc43f4867f05fe365441a8d0b06670c2417988a5117a228c453835d050631d216ac41706420b54444817711250c86456817711290b5625b83dd080228143e787710f5a19fc284883509b6002c075c30910e9002e0a981651a0605dc44e8c631145001600e80050e62002c16a89730586105c021862f0cce1b5c075889085ab105c021862f0cce1b5c7148a071b05002e0a9800b05730b2c4b940bd9c5a2242005c73100860fd42b08153017a009420b86670e5a38a40058037009227d446d40bd8e5a1b5c15c8890800b007406d83f3082e14040218005017a0b54397873d121a246c3a6867f07be12dc256802d058635ac54487330f5a1eac3d4844d007a1f945fa86c9097a17d42b18569123a183c48183610bc20b2c5e68193038a135402c82c106560c8431f42d5803a001405e83f3082e010c16a82c3107220cc415867f096e35ac3d687d1106a2064634859e85ab007400280bd01b60fcc20b850100860ccc256802d151211342288bf50046072419a892f12f222544bd83df096e00f413889df17d2024446e85630aca1b8c4b1871b06c207a40d981b7122e28bc2f982c109aa016431f82d506770ac4190c32104410cd600e8005017a0ccc01680db07e6105c2568a8908a2008c0e4844d17ea17d40218335124a1b3c444867f0eca09c41f482f3168224a42c5860512690cd61f9802d095a2a242268bf501b61144011804305960cec3a3819306690cee33f8d830f5a1f4469e883510fe0bcc0ee885e866b12dc1ef804310c222bc01e80bb066a19ac499860505e624c219ac043161e25745ab8b7b028a098c2f381dd11ae242c4dd86068667105c0218839106620ac40e80eb8cfe12dc01e827116ad02f60a980bd0596243205ec0eb058602f441542c3804a0fcc256845e817b009406d83f300e2008c0a98817058620840ad80bd104d0b0e229865b03bd03ae0a980eb05960b0a075c15301b60fcc44a897b1056059425688fd00f603aa161c8170f262072075cc3d0c45001600e841700860fd41ee8561000a03ac161872f0e7a246c25b867f08f50b0e1ee841700860a9c200819d0ee21d1c3bd897b0f5a360a075c3f5008615840a982a701d61d3215ac0430e5e282c3cb85630ad217842f389030a7e071448340eb80860fd42b08153054e246c20b873d004a0f7420087710fd203ac0ad88c3145e2bb44838903017e06e40248c2c854f009406d83f300e2008c0e483dd08021dcc38f800b006e001c53e824b03d1002e3b6841707ea0f8c1ee809f0366002c1538979096e14cc50542a7836e002c0da81b3082e0fd41f183dd198e0a9c46c890f12d216046d842a787ba12dc35842338ac6172204fc6d10f4a003a002c3f50086140423e83dd003a105c00288610e66222444288950cfe33bc25b8771140a11ec3d687cf02a61424246883509b621e443f84e100fa22642d28de2800b0fd4021850108fa00747148a050ee61f3c0028233013e017c04280fd082e0fd41f180430ac21d1c153877b12f633ec5b381c515ed03f60b28043052e13dc61e8de311fa23ec2c48b9c800b38a450286e30ee21eb400e8417008603f402f80050e5e1cf46c1891a800b38a450286e30ee21eb400e8417008619dc0028271028a24bc49284b70a16144c26d866b1bc6169449940059c5228143e7876d07ba007420b804316de2114492877712f2001454887c7198e15c207ec4170086023c044803d124a09c439e409f9c5228143e787710fd21dcc1fa80430a0211f420b83e30ac2054c0b2823300be021404f87470ef625ec67d8b6715ee2a442b481c5124d027e07e809f052f010c11c84f908a6093e2d48de28473010c48087b711f5027e61e809f11fa0bcc47542339c5228143718417008608cc3a3877b0e9a00f4701423382ca054c7148a050dc61dc43f480db008603f4119803d1c06022c22a892e8467105c2308978828b010c1388257110d03f6075891a813f010c3028a2b07360eb41e988e311ce23ec32f88348127))) (q (ReplayFast.packedGroup 6 0xbf42f9891680f3163433f83d101d60c244468079032e0ccc21d8419106e226c23580290976144c3d687d1137216ec451826516ca2282199c67f07ba11ec25d82258612226a03cc67f0b1a0f440758079044a0c2421d8419106e227401484df163a144445189bf0f59089621d841900860e2c052c0e107e211ac0148b1f1512123c05240798cfe16341e880eb07ba115423d822509720bfc1994051800a029c22e858d087610640a9805112361d3444f867f02ee058439988e301c201b460d874309ba176c3b887d1147a16ec486824b00522b72028c153014e1174002843b0832010c03c88ad12f60c840b68161116623f402880e100da306c4a185a70cda0e8c4af844310550e8e036824b04b22b74232895080f3029c00280790746342a221c46b005232da216cbd3127d0e8e0a9845d08761064021842d07160fc42358029163e2a2458e8495091e0294221867f0876106402880ad04962e443e7871b06120d5a052c06d014a01441d14465802a2cca216c45d02a610ec20c804308aa08940378b1d0506004c00a82b9085a110e2218161088f056c44d4443913a05b4460442d9c520bfc3b683dd00a229042168a57015e331c19942b99666306c2d34079814e1174002837b01d619fc0a9816504e205dc44e8b9101c21f543e787d1157a1c6c06a88a300f22e8c60d84db0bb622fa06ac27100ca393c58540a7800a010c053862f0e621cb436b867f0572224406a827107a2111c2218a44857310ec021862f083233b46758973129a38a453889b881ab054c021862f0cfe224405e827101aa1f543b98e2905710356021862f137226544a6894100f230f2053c0050876036c20c804301aa029c48d874d0e5e19fc232802519da0674675890d0b560f741f383ff019e1dc458787ad0f6a247407a85110e86123c24984df1b3a238a234c2231205119639980430e5e19fc21e890d0596064c0c388c31922238a21ec43b0e66010c397858d083214041fa83dd047a11ec23e8823049609ac25a84b90976158c481891d1186015465f8774814f10ec20c8043014e24bc4bd858d087a22546768ceb105625441f383ff04b22e543b986790e3e258c585857f036606d446e845f80a60a3c10e443d808624bc2c6843b01b6106421e882b07e212b4219802d162e14ac1e8865f0cf2258c225c0df179910f6021892f07ba0f9c2328e0f0707018c47e40a7814e0e0c22f83830cfe10ec20c80a719da009440b846107ba11ec215c191097623321c1c43b0832029c676802501b6010c3a3883919d60f741f38e290b56221c3b887730b36072c3da8795126617d42fd8931153e2a9c1cd80af091e2c3c21540a7814e163433f83d1110a163433f83d1087610641c1881d07e212b41f0802d162e288c298852b086210f40c988770976144c3d687d10b760bfc12582651102320c43e443d8b1a19fc1e8838308950f461388b930b750e0e1f38e29087a38343b887ad0af1029e021874710c2029c41c82cb0326061c4578c7911f5029e06d804307ce38a43b88a051cc61eb43da86e3110e1c1c4998677115e0e7c46b819306be09dc05383d111f6197c6c840d5800a10ec20c804302a6035448d874d0e5e19fc2c68383004a33b448683e707fe28143e785bb04962b7402f806d0f06137c471438380861cbc33f81530e66059447182cb121a010c397858d07ce0ffc5ca8dfb140a02144e7890481ab10ec20c83830b1a03544bd8469112a33b4675882b12a20f9c1ff8259172a2814336850512861e0c02f8067187a23f2234c15302ca23f423282cb1055119613883dd07ce2e84707866d00be38c206ac1530876106433f80d5004a33b422f84618876106440b8ba10496096456e806f10f5117e21d841919da19fc6758455103226e417f87cf105a1c6c58581b3036a216c0298583051e320a22ac67f0b1a10ec20c83dd1742208c125826504b2158c47082ff00a624f40e2821c81ab035433f815301b622140b88271119a2e8440b891905fe03043ac40d582a610f406a844b8596207206ac1530596035221ec67f07ce38a45d08e0d0ee2092c13282590f6a21f443f82ff113222041cf8d9a870710ec06d841900861d1c497838310c233ac0128ced0b56221c41c859b03960f741f38e290eda1dac3de86cd0bea17ec499893107362a7c55380af091e331c215c65d0d1a25721c1c15301b6010c0b288fb014e0b2c41c40a7808638a43b88e630f6a221c2158932800b001405383358e621b5c16ac309116d029e002845d003a105c16a80a70e7a246c3a6889f07be02d419a8071082e1cf46c187ab0d8a1eb43e88b0f123a12dc33f8301120e0fcc021847b01d2243417a80c9166e00a422f8737091e2aac6f185a90b120e6c2dd835584962a8a19ac73d016a0f7c587891d096e19fc180890706ba2dec2f08d830f521eb4399803d137a282c36389df0496097c2b181b312061dd4482821b15160164100823b82420caa053c005003a105c19a800508ba0b5400e83f3082e0f7c25b835500e2029c456897b016a08ec4158029166e117c24a848f0926008c6f181c90b12003c32f866d0cf2250c4b18c170b4a23f44a881df04b20e6c32c862512da0e0c21e81971166011c07d810b0e021bfc382873b0d8a1ecc1178dab01d110f60388029166e105c0528d69079d003e28987ad0f66) (q (ReplayFast.packedGroup 6 0x140425981391066224c1ee847b08020bd4242877112521eb43f480e5028728a428841399b061ecc25b83df0cfe11ec41b881d016a0c040a1803d13be0bd4587882d0bc20604535885b104a26240df852b15020d646f2823b0185002e03c867f000a01441f9841702a6002c3bd888d06f60f7c25b816d02c201c401388cd11da317c070892713d6012409c887a8017054c1f984170a02002c0388027052a2dcc53e89ab089e2cdc01b84b302920e1c478816111250e1e33f83df070e0e560b082f511d50e1e25b802702a60a5444e815b1136317c450813911460764500400b82a6140419980e109f201ec32d814909661564017800b066b21d417a885e801719fc20b81770016224c1ef84b702a20c5c4504333866621d40b08878866705940bb889c82930fcc070807b0d7501e6002805100861d1c45c80790292218414a8027082e010c49284b707be0fcc18a88390653156459b8afb03ed0c5605a80f88293010c45c80b5082e249425b83df007a2c3c4ae80f9107215640c0865f0cd624cc180890b03860d742f982510592265c62680c30236076c0a482b084a3070c2f983cf189a0e6c1ca82b08303144c5ab87b304962cba07cc40108f61db4306879680f3010c45c83f30a02054c0bb816110c223ec038802716e6038460b8b370966188a028c3f3082e140406d802b13f2014433f807901f21dec43d83df096e360c2c781510f5a249c3e881c10b6616ec2b185650496097c3f9888500e20b0c4cc88170e96033c6c482e90bc21d645c7836709aa086c089c2c1194a18fa07cc67f13f200ac06d83f3082e0604038829505860674510899914fa02bc01b80a7009e28bc08980f91066216c1ef84b70271060612881930cfe27e420b8181062a251444488b50b1e097c5a6804a862b19fc01584b71b061eb43e883150b1e16ec125825f19fa207218ac3df10fe206401e80331ada1b22128c04313f2036c69b848f0a0200ac5e4847d00ee1c9c057867f082e094451781811066207440c8d8304be163c5a64181882e19fc1ee81810316222445a825f176d06061ee841703022512128c67f082e044c1288833105a0f7c25b85e71c79094633f841707ba062c44488f104be08fe4f38b6883170f740c0c4b708f5044e20b8945103224f42f38d8880f3014433f89f90056105c0a980790ef621ec1ef84b70b1e044c442807102a2249c0e0828b18be29f405588cd006e11340ad88ed0ca21ec40808315063a086c2b18b4282a3012409c411380a227e403c887b0b1e105c3bd84b707be054c33f80db02ca05c401e825f11da233409c878110ca16ec27c807b0f62249c2b187f30faa03fc0e0836b0ee608147148221102e044c48c407982a627e401580db07e6105c3938d37179202bc247807900e20a544cc8a7d006e029c62f8a2f01f220cc40c83df02a103e620b83dd01f21a540a8c67f096e08fc09cc56904a61e0207cc417128a238449e84b70ad2179c32a40a780ba031c0e0831706b227dc296852b15fe0b0203cc501008611f403b8079014b20740b2882080f319fc20b83dd00f2222443c84b702b621dc51788810bce20ea03cc1651c52239c502858f04be34fa03bc07b187a093a028c9f90056036c1f9841700861d1c492888707be12dc03b807900e20a540ce8b731442266453e844d015e24c40288b0f0bf623ec4ae83871ad20f5432f868d0a2624cc3d384e1027101e603b8417008624941ef89f9110e00ac280886100f2064c26a8059115e02ec587895d1502235c1288b6f107233f454183c5079214e429a864080f3010c43089f9110e105c492802b01b634dc5e4848f107211f4525805f00c2378c47d8c3d0b5101de20b8043124a12dc1ef802b01b60fcc0a987271a6e02bc247802910c201c414a899914fa24c402888fb02b622bc51782e9121501463d889d902260402014c04301b6054c5e4883902ca05c471488fb115e1db45d687970bce242a002c0a7066a0014053845d08761064028807912361d3444f867f00ee1ccc07c890d07e20f842358029014a2a242058197092a14c429588c31bfa0bd43d687370fa22aac5c889050496094c4818053043903e605a80f914a1029633f843b0832010c2358029014a2c7c58e88e31206241426f82531736144207cc67f0b1a0f741f383ff08f6208c5878771096a158c48e87b501be1a343a14077816a19fc17a83010e6e241c072807711c60e641998181118637f401c84bb0f5a1ea45ab8a2d1422097c04487d7120a017c07c81dd0316054203bc43b0832018c26f8329143a01dc125826b006e230c481835b0b06301a199c0e5075a1d0c5218905174607740c5c49914cd01e60288005014e117421d841900f222b44bd80b5066622541d181970316030c45988fd0976137c28587ad0f561c743b886c5147a0bf4074882b122e0bc406483f107c211ac014895b1556102c4a8852d16162a2c0da88dc87470e8c32f866d0cf2250c4b182fd05e2245c5f0895a87470ccc44a843b0832010c1d1882b0052029458e88fd12a2137c55689b887470ccc44a858d087610641ee8ba108f6208c125826509760bf42b188dd1166245c029835f180d0cce2c6843b00860f4432f866d0cf2250c4b1833311fa0e8427d82fd05e2245c4ad8aa30c0a278471c8d9c866710ec20c857f00c6137c03b88b3158e) (ReplayFast.packedGroup 6 0x7420c8029125e25ec2c6805101f222b405a82cd184a009c14a882b160e0f9c51e895b0ed61dc437a892d01d2072416887bc859b007420c80f9115a02d40288043125e163444a8315105615641f883e1005e28943d0849f086210bc19088dd007609ac0488b1b0dc6254441886c500ca256c07481cf059a2f42190c1c1051215ec10e4315808624bc1ee83e7147a1dc43d6870711662b2446e8143807609ac42240f980a2010c497802b04560ca44158951147a28143718c15149e2252028c15300a222b41908161004e0a545c288fc80a3054c021892f0b1a00ac1158329105625441f38a3d0ed628143e7805118ce2252028c25f00ca2b9c2dd40298016106400e8005008600a4028874719f603e44468143110a3094013881712be0bd41258b070e95050e002800b003a1064014805101f22234021874719f6140411d887b03b20bd4180874b0eb203940e189970966205c4af81430496005c49640f980861d1c67d80290456205c51e87710f5a1fa43da8d6b0a2224fc24284bb09be183c46688ed0bf605f41d6874a80a3106400e805101f230940138295160e0cd41ca8387052a0f7418a82f5097624b4465819719110e5633f858d0652060219ac04311720c4e17a893081f3007420c8051062615641f883e1005e1e8424f80f910ea0bd458d883110bd03e607c867f003a1064028823b066a0bd458d883111050cd619488a2862703e433f801d0832014428084b3062621d440e895f05ea092c42f80e5160e005c0a143138cfe007411d8313066a0ca440c43358cfe08ec1ee8a3d047a11ec3b8824b090a1fa458383290c1e17ec4414313803a106402880430022004c00a8017028620dc40c827d05ea20941cb8aef028f091c30285a6828719fc1ee8a3d028611ea07cc01d0832014402188b910c203e441c855907e20f8401787a1093e010c17a8b1b106224c207cc0b500860f7418980f905ea0c04688895d096a24c448581c30be60d7462682ad065501460158a4f00560ca411581470cfe014440e823b10310ca60ec89f28477097c5d840518cfe00ac51e80510ee2281424287ad0fd21f3c3078511172217ec26f824b160e24b432b88eb003630f20a3c22b0056010c430883907ba0f9c714876d0ee21eb438388af1592064c51788d70e4e242c0578c988053010c0a980290e8e33ec0a3888d02ee058444288ed184a009c036881715ba092c4af4147808600a43a3858d19f6054c06d802b0456205c1f38a3d028e1dac50288850f9e2e441258add00be01b43bf84df11d908ae1f881ea828f059447680430e8e16340a983e7147a2e543b58dfb010a149c2b6402982a600a40a38c25004e0a5458e8add160e01b40a8858d0cfe0e540c0c8a7114620dc2fd81cf07ce12220a8c0431172058447d41478052054c19980e100f205440c0855907c2051c3d0848f1abe2e8c19a867f0b1a05c40bb889b114e228c564810d0bf6097c0e78065114222a45c88b4103f608ac3e5418182a201e433f858d06660cf41f38a3d172a1dac1258b07066a0f9c33f815302ee37ec72488a282a30ccc0708153005e004419e8c1b147a1dc43da88bf02ee226203cc043117205dc430402982a600ac633802b02a6036c07a84910052163433f807907ce28f4028876b0ee2281424285030fd21f3c307877f172217ec02f80851356217a03cc02b02a6036c07a8493179220740b281711042209c6af8a2f1469014633f858d00560f9c51e8771140a1eb43e785091722137c1258b07125a072400d84890bf6195c61e88ea805300ac0a980db01ea124c39380af1792010c41c886107ba38a40b280290ee223ec24285070fd2357c70d860e8017001420b83f3001625e44bd805100f222b40a8889500e2009c14a89ab12b60604194882a830302d4021892f082e25e425b83df080211ec3b8866d0dea250c07480c90196305c47e4151808624bc25b83df13be237409c882b0ab200bc18b4139807a12dc1ef84010d1211ec3b685b1141501e60288043125e105c4bc84b707be0fcc06d802b13f2254409c8071052a06744cc8079144104e6021892f12f212dc1ef8895007a097c09c8193030e016447e85f90dc2282c25e856912c62a0446e413981b60f7c5e4811f96de20aa028c50102a60144456832102c201c40138b7311fa2cdc259814880a3054c021892f082e25e425b83df07e6036c01589f90e4e34dc4a88bc9091e01440388295133201e653e80a7023e317c63f88dd0cbe0542028c5010086225423e816500ee23f2005c417000a014403c867f001604e43bd888d07be12dc18a88170ab20604442807113b60bd43a5413987e6105c09c8071004e26ac11d83c5032e0fcc038802713560a5433f8d830f52284419484b707be0e8c25b80c3106e229c44d80cf1b120ba402381110bc222941928a6284770fcc09c8071004e26ac20b823b078b224c17a89288477009c14a8a7d006e01c45b98b3707e626ac33f83df096e360c3d687a90d9212f42b4823b07470c541c3c2f5104908ee013807116e62cdc14a8a7d07e626ac20b8837114e22f445080cf1b120ba46b481c115da178466288a4828712143b887ad0fd2050a09cc41702721564017823b11260bd4180892919ca243a11dc67f07be12dc0c08b1b062e21fc0a8887c830312dc1ef803d030104e633f83f3082e)))) (q (q (ReplayFast.packedGroup 6 0xfcc002804302a6002c4c087470ef613ac1ef8415083a205c01f888d080228143e780ff110a01c40138b350156378c125828b0b1216dc2b4892681ff010c3a383df08021dc43f48d950fe61db405a8153007a05740b488ed119a038403d8d4101fe133c1b4865f0d1601441808629077a1e5c3ac85630bc2083a1b4c4cf01c2350407f82f506021d2c3ac8dcb0be60da4314863a882b00140058981082a1bec0168d0a882b002c3bd8043083200140a9856107c6205c68582519302094427580430e8e12a428e82cd08c6197c014888484a3010c3a383df08021dc43f48d950fe6281425a84cf04662332005c15308320fcc002800b04a2107418988ab082a223c0388b371a3910560a9815d11ee038403d865b06310c4e06d84ad1a6d0946189815308320fcc205825100e22b3c01388ab13560c6617a880a84a3054c189840b083210ec21f84eb04a21054419888911261e8c1ee815d09ca1004478876b01c206bc03d865b00fe053c5068657126a25141b68669173d094620c84eb02a60f7c128881d106e00f40ae81691042209c070807f025a20644c4825f134509460a9841919de1dc450287e90f9e365422a846504a204b402c88771502011c390856910f904b63528363099e04b429d85370c81094620c8cef140a1f3c3b887e91b2a054c22a84650da20f7c275803d02ba05a45358251029227544604251883211ac28b849508a20bd409688c10cb6232a096c6a506c60f541e7828900b6291c09680c50be60b04128863b063218a2235c6a509d6010c55b8523118212540d7807b00fe093a232c4eb02a6225c0ae88ff01c206bc03f89591aae254a22ac7cf10ea22f401e86a508860d8c1ea824b04fa0a244518d071141110e02c889b15022674390443f82a622ac259888f0292057447b440b88320fcc06d8057005627e43938d371306123c2058071052a2664051880b014e28bc1748812881720544a58043111e11f401e825f00ee33bc47b8a0500c22712189c1530832010c4958acf00ae218445c815d11f6038403d865b0625002e0a9841907e6001400582cb081625d4190440b82a604941658419064213ac22d84a50292148c352842308162224449815d11e1108e399889f02ba238a205c309078b0f7c43a88bd007a09c44d14125808624ac0928315805a1bea005c00500160c54486881508ae0e2a18ac0050832002c18a83e3008615840a983c5063e089618a80430ac20c8459a83dd044a12d4028865f17c5089667787710fd236543b684eb07ba089448e889f156e02d446180470569089667787710fd2365450284eb08162adc112823387ba08ca205c30911790f1620c84571306027e1f9807101b6009401181c907ba2454677876d0ee21fa46ca8967013e121c2628c9d119e2bb4407409f8ee61c7c3b683dd013e07a400386b0813f00941ee824b04ca028c40780370b02172404f431580e2010c495812509d626bc59a80250d32378c56085a88017054c20c83f300160c544868833102a207413883df007a13ac4d18989078a12542548837006a0574410807b087d0f162758153029227541cac82102ae209a18ac00b07c6010c2b08315072a0e8e0758732872b10641ca831f863e1cf21cac3dd080228143e787710fd2365418b855b096a131421180510cbe19a41ca85b7049609c4135825f122a24744618905120616041b7439582a6163c19084eb0a3e12542498335061205743a181af11c50cd645f832f11450c8648a830911550c5e01e80b5090e02ec4f488ab117a0ef444d86a50ac6370218ac3dd00160f8c021856102a6106418a8889111e13ac25484010ee228143f48d95112e1a944ea8b6d10ee12d4119c04701761c841198c2c862b0f7400583e3008615840a98419080228143718315007a00a405e865f00be1144701898f12290c5606d815308321cf44c182ff0952243c0a48c1d11e2055c45a40bd805219a432f83dd08021dc43f48d95140a1f3c02180bd0ab612d421180f90b6e1624166847d102213dc6f142cd89522db207cc24b04e209ac1ea891d06c2240a05ec3dd08021dc43f48d95007a036c0578487017e03c41de84a90ad2259c409880f038a365a014c3dd00a200a42ad405188021dc43f484850846364a014c3dd08021dc43f480db015e122c078860f0952151c2a08c8d1229002e1f180430ac2054c20c892b024a2494430883909d6036c254814911f6055c45789d5183a257448584c3017e156a002c00500161b5c396802900a2106405e89730ab230941f883e103d600bc3d0849f116e0bd419488310c6502f60288419017a22440138295160e18cc52782f5116d02f6021862f07ba014400e84190cfe100414687710f5a012c59488bb04d62b2446d40518f221d9c021862f082e10ec1f9866707d612dc6b587ad0ee20ffc4b9802f00a2224403882c3135622dc17a863280a300bc2ac83df008618bc01e86c90ad20c5c46d402982a600a420986671a2a054c44880bd02e205dc07088bb116e34dc0158493145e357c48982e90c6500a63c88767008618bc0a9801d0eee0fac20b83f307be12dc0148071004e0a544d580a316e618cc01b8b3712e60ffc3b68a0b097a15a44b882e911b6244c57685f3014e2a2a014c1530a02010c44880bd02ee038427c807f029222dc03b84ad08f9002e00280430016) (q (ReplayFast.packedGroup 6 0x19cc2b18967026a2054256802d0866112a09ac3dd108902f609a845d03fa02f411983f112ea0e8a119c0bd082e00742c6815307462cd45e08b1f044b0894486891d12060f743398567104508961848837117a22843398265174102f605e8417003a020c1f884a50df60d3400880130a6214b46108423041f09c42c6830905e60bfc452889d114e31ec5fd82ad117e22a42fb8669132a138c1c287fa817b02f40418153082e010c07c869909da2004249820f08462c141d085ab0cb9083e20b801d147a28143e7858d04e22e842db82ff0ce6158c1848203914a384445e41fd864204d60a9809f1a7229946428417003a04242c68135037f1ccc44c881d0bee19a41f38ba103ca122209ac417003a32145328d39021212a406d815301f2243417982ff01ea20944168011187230741ca40f9882e007451e8a050f9e04d420b801d07ce06fc3a1891d031e1a9407c41bf882e00742c6827105fe2e844ca85b70cbe25644ab85631c2104d650287cf0ee21fa42f186731722183c13885f70e850426021872f10c224cc41c859707ce38a43b58e63110e2c1461a88fa813f105c00e8043125624542c6809f111e33b4675881512960f9c7148259039638143b5860b0f79027e20b801d013e02ae1658814813f010c495827107ce38a45d0818f1cc6197c33988111296259c1cf82ff1aa6204a005c005008610641f9800b013e26043a3877b0156107440b8109111a02d467787710dea1fa418080e91b2a032417a874b026a01c44cc41358eb21fcc2f9874b0386010c3a3877b19de1db43a481e107be22145258b6f074a2644125826b04be06ec29589270e161c341b38de50e461d043758751044625ac0fe82ab01a2016409a813b020a0d24186410987e6107440b89f9007e21ec0c4819f11da11fc44240ab800a002c04f8d0b000a002c04f80430ef6260420c83150ac20f8c40b82511c52065450288cd098a08ca04fc41907e610ec04f80ab041e06fc567841d02121b3c449888910661bbc05a83dd08021dc450286f50dc60c04074890f01920bd40e1892901a2076c5b4894500fa09f41cb814115be0904156852d0a56080c1ac8a8b19020f2c08b80c28213106456783f3083a0f7c084819b0186089443a881d10ee02d467784c5008e04943b686d10f2e0c0444b8a6b0bc22f6c440422580b20f7c01e8225016a04941b4831f13110da61ef80b5007a04940f086890bba292c1d2824b04d61db43b881b314221bd418080e903760bd438589910dd614ac068813506d22a0446284c50fad0da649c8c831245089601e83df106e226c20080bb024a281422188bc8213106456783f3083a0894084881d19de1dc43f483011b2a220444b81c306ba17cc0968cc48213089405a83df08322b3c1f9841d007a04940848989025a016418fc8271502131418cc9df10b504261ef8225016a00f40928419159e078434485dd14960e94125826b04be1db43b88a110dea0c0407481bb05ea1c2c37580d1026a0c5c352812d07aa0c941b0810911890c5e49c8953124631dc4b2422587be106456783f3083a20dc2008771140a1fa46ca8454837f027c05588ab037e009c14a8b07063106fe04f80ab115602d44c183df041e1064447803d024a259c1638815044a1a24135880f06022a044098059022e17cc0df42c785ea0c04405881303b6070c4cb412589860492112c8ab016a205425987190d1205243b8824b04d6097c47b86f5101e252c18080e91026032c1ac8c751015083e055841907e6010c495892511722b3c20e83df016a218441c84010d120e94525876b0ee2092c0d9805f141a1bd418080e91216032417a8991126214b40ed8c3918f623ec1568061027604f44438aef072e09242fa860504821624499820301ff192c1ac8da88157106402b89f9129602ac0c9818711ee06744c188cf098a0f7c021892b111e00f412f89a312ce01645408061101e023c2b48b5c8157010c02b892b0626102a04fc419013e117418f832101fe068c055845b094a0e8c0d1819b00b2106427583df044a0c2446184c50602277c107890712061a942f981c50b021dd428d8277058d089601e80c307be227c44d8271098a02ec0488a3713be1b840db88a10f2e22942f08a8a81ff027c20c83f3064203fc4ba83e3044a02f207fc419013e117419084eb0156116c252851d0a4612d435280ff1c8e083e05a83df007a0c2448e81258bc6159432a40ff878a227a055c09f08ba0c84021856107c602ac05ec38b121902ae67787710fd236541d183df007a0c5c5b78d9f0ab6092c135825f123a131448189050d4a16041b788c2813f010c04f819d0342064c447892b1306245426a8059119e00f41ef8271098a02ec4d189df17d228dc4b3880f0ac606cc0db877510260f2406f409f81b61064021809f08ae12a405582cb0ac20f8c05e873d1066222413883dd176e22d460e82ff121d02f6254845709d60f7c05e890d103a09c401e89a313121a944ea82cd104e12d405d8be9146e158c0d981b70a7e17cc41640bd8952115c27580bd19de1dc450287e91b2a225c35289d5059a21dc25a8232817b02f402f8a4a8157027c06d84a908ae010c3978925024a21841ef8839007a211405581e7074902ae05780f0813f1064021892b1306245416583df0ac20f8c40a809f111e00f46cf400b8832) (ReplayFast.packedGroup 6 0x210c40b83e701d604244428027166a29e4446830105ea1d643a581c303b61fc40f9824b0a5e14ac4af818f0cbe19cc49f87f309da132c290809b087104260218747147a1dc437a876b0eda0f9c1ee81e11302042444680b5060203a417a810d12be2edc0c08a18821b1d640e180430e8e28f450286e3182a21ec0ec83dd03c2092c13581ef124e14ac0868c2d011206ec031870b0dd60342086c0370072088c1b288cc82130f9c01f8189032a23b466c88cc81d7105c00e80bd1086205c021874702a600fc44680eb110a009c59a810d0496257c32f867302122f8a086cb3516062cb4466815511d903ae05e8843102e105c00e80430e8e28f40a9803f111a02d450287cf0eda0f742c68169119a1334075895f0b6e197c339856317c61fcc2188dc10eb2031464c8d0f026103ae0218747049609ac49381c10b060154111836506021d6205ec4170e9a03ac4428409102e0c2444684a9033e038c05e40eb8e9a03ac40b8d391a1503ae021874704e2105c00e80eb07ba0f9c5d08309176e286432f888d119a018c26689f111d903ae0218747082e00740a980e301d622142048b35102e02f45d0848f0cbe19cc290810989961fca075c0eb102e34e4446815d02d223b460888cc81d7054c07180430e8e105c00e80bd174212a432f8673111a1fcc17f81690afe132c3ac8b231199038e0218747049609c41328885136a249a05ec01d00861d1c1f38ba1031e197c62a893e813f027c05e80eb108604240a380e3021a20740138295160e0e1a086c147016a105c00e8843021a16341ee8a3d0eda281418087cf03a2257c2db865f0ce618342b18797096a2eec44080df112d074618082f5082e092c0fd81d104a6080c013820f834630aa101c85f110221f40ed81c315920d645df80c30a5a0b220fdc1fb03fb009c19441d190fe2c3444140e3817a03ac0a3841710860434071801d00860bd441280e501f216ac40c879b047619a441440e3817a03ac0a384171086043400e80b50b1a078420d83dd07ce28f43b6876b0ee2281417a83010dea1b8c0748c150192038c11e8bb7011e06060c7806303a1038e20b801d0086092c13580e3030203e4475891f11de018c2c18a49006e32020c0c01d008616ac47388830f36018c121893681c713bc582893d01c6220a0a3c4171086043400e883707ce28f450286e30302051c0d188748303105c00e8843106e0f7460a88a3160a22740318a19149209ac01c88a11592226a086c01d008622e441c83e7175e1dac17a83011262242c0ed80e5038603e42d588870f36166c499810d1a8e2182086c3dd0086019450c877f0496136c27180e311f5042604f80bd01d604240a98843021a051c0c0881d004e0a5459a8b03165a209c0aa88208303054c0848147082e00742c68a3d140a1f3c0c0895f0b6e197c339856303fa0a5459a8a41086e2eea0fec1530212051c44b84cb01be0c04440418182a6092c0c0802718550606125841702a6060443c815510ee2b2443e825310fe07ee0ec804305ea24b442f801301f1060612584ef160a21fc129887d0382160c10e8431086e147424982f51abe217a0a3c417003a16344218875004e0a545e08b1d160e22f43398180821b105c00e80bd01d604242c688430086051c0ae8169037e07f4410882701c213bc5828ac9021a16ac40c885b130e019401d81fb01161b7c3748735151a08b44ca837f10521e6c41241fd817a03ac084814702ba05a40df80b5082e00740f0841b07ba0f9c51e876d0ed6257c0c781d18ce6163417a860b0c1a1ef43cb84c90f3e1c443b181d109ce0ed20dfc26b04be0b645648e4a828f210c0848417003a16340a9883707ba0f9c51e876d140a1f3c0a38b950b6e197c3398563117a080c26580bf19322f8c450843103820a242c2414784d6097c45088a315922c1444d8157113904264218417003a010c45c883907ba0f9c1fe8a050dc604244308027052a2cd45818b2d115e055447d41098086105c00e815d02d223ec4578b051592221c24088d681d702f445580eb058e2052075c0bd115602d4021892b082e007451e8771140a1bd437180eb01d20c0417a80c91026202c0e181db01f2252c60a8d47111d03e60ed827d06522bbc1cb8011028d03ae0a980eb1a2a223a075c153082e007405e88ab008624ac51e8a050dc60f9c0ae816911ee233c0708ac9101e00ec135808b031e017c60d8810817b105c00e804301b6015c015822b1256293c1948815111e252c1f38a3d00ca097c6fd8a050ce61b8c4b3808b006e00e401d8a81050d027e05e809f08ba03e420b8109094a0d34298852d01d600741f889750e66227c37d80130022010c17a83010e6e241c5fd8c7b0b4e1d0c1568669049208ec48240eb87e225d407586fb0026004461084a5069a14b429883f1082e083c00e4109882e00740848b3503462f0458f858d044904262c681090e66243444f83e7147a281417a86e30e6e30540728905160a077457788e30c0a018c3a184e30f050426075838b04e20f741f38a3d06122864731806311462c1444e40f98642027e04f8c8514ca34e40d08417003a04242c681bf082e007407c8829121a19a4138823b172220643ea8b05157a04d65c18820813f036c20b801d008624ac48a809f0b1a06740c9888f119e09c401c80910dd22a342dd85b70cbe))) (q (ReplayFast.packedGroup 6 0xc1c43a88a10382049614581f681770014340802b0176163c2dd87d514fe049401580050ab20b0c4d241258d020f7c40a881d096e360c5c480711a36054c4138c5f10b5047e134825d01760c1c43a8837114622842ac8ce2817727e440c82c310fd014634083df00a233bc68d8771140a1eb43e780bb01d7097456a40bb87be02ec183887511562284013807108f62e240a98c5f113502ee01589f9129621fc470847b171201c40a98c5f118d023620c83f300862184013807113560bbc498408b96a626ac0a9805f011901ae014841907e602ec20e8005008601ac49288330d0209cc1ee83070802224c50289f90f9e2b544a2406b87e610740f0843b000a03ac340827300d6022c05ec307106d022e01e83f3083a036c01589f9095220642c785bb0faa2af405e406b84e61a0401e83df0802316c0288b6f0eda1dc4502808b1a360bec0b187e90f9e16ec2a0858f0c1e01ac24586db0d7e1c340dd40eb87be0fcc20e8005008620e42008a050dc603ac086c307117103ae021803d000a036c01589f90952221c12d80bd8122054c07a40bb8052106421d800501761a0413980bd01d61b3c419876507d204341838892821b00bc2ac841907e6036c4fc84ad07da251454485f50b1e04262288b7f168103ae139803d0ebe205407582c7115503ae1f9802b095a2a2422889db122102f60028029017609cc340841907ba0c1c20089e70ee228143d687e90f9e16ec2a0858f0c1e121405e898302f635aa05ec0050f721bcc4fc88aa81770ecc021892b124a33ec0bd83df096e00f45ab847b04ce096c41c88d7110e15640178b18805310641f98005008602f4275809b005203ac39e8733166a01c44ba8de30ac224341f18589166a0f7c340805119de208c68d876d140a109c48187cf056a16ec05d824b0aba230a07fc83712ea21d2014c0050766342c075873d007a026c1ef800504e61a0405e850100860c542b0890d07c61fac01440eb860a001205ec09b000a02f45f280050766342c340841901b60c1439e873307be00941618631121902f60028be50136001413983050e7a00f43af409b800a002e02183050e5d0016002800b0dae1cb404d8977017a03ac4488027052a083a075c0430c5e25dc05e884312e60f7402b88b7082e00742008a050dc61dc437a80b501d603a460a82f50192253407c863281d725dc02b88b7008618bc20b801d02ba05a447c88bb037e2c14564894d177a236a05ec057116e02d4294870f0f221d9c021862f03c21064333843b07e62b3c1ef83eb083a22444b9803d0bba04943b689710d7e02f40d3830104d606ea05ec419159e224402b88b702a605a409688ba8137002c00289770e62026c44886d708ae0b5204dc00b0dae0b54021800b0c5e09c436b800512ee1cb42548315034225cc7148a050f9e026c20b8a65003a26544a0409b8086002c31786d70f221d9c00289770e5a1064333843b09d6052401e834b07d623e40d3897102ae275445d400b800a002c4bd897f0136105c00e80bd1236210c02b882b115a0f741f380b507f61db43b88a0514221bd437180eb112a009c14a8b3503462f045618b03165a2c7c4b18037116623f446e84c7068a055408840eb92fe015c45680b5082e0074021892f01d603a460a80c912a203e4582895b019623f2075c97f00ae22b420b801d008624bc0ae816911fa22cc0df8b05159225445de88dc817b010c497809b082e00742c680bd112a102459a81a301fd02f60758043125e026c20b801d0b1a020c13880bd115a042441583f107c2129423386fb069a0044009852d0a56308447e8063011e1ba454682f10b76256c32f8bfb1676250c33189630996355421c4109817a22b4021892f04e2026c20b801d01d60f741f38a1905e2017c031895b187223f205ec09b034202f2075c043125e026c20b801d0b1a054c075889508122cd407fcbc110562c7c4b183dd080223742b38a0504ca1b02075c1530136105c00e80bd115a05740b488fd11662c1460889511056398c71440bd808624bc1388417003a163469c84a910560f741f38ba107f6197c3b5880109b613bc1c1877e8137010c497841912f20fcc1ef809b00ae107456788ad1056225405a84010ed61dc45028a0d0dea1f3c05e8689149603a4125826b04be017c06488dd12a2076458288fd027604f4065895b02820e5c5778ba7048217d430285890402250c07f82ae817b010c4978419159e225402b88ad09d6054c0ae816911fa22cc07081af00fe04b44a1895112c6198c5f6409b92f20f7c20c83f31236026c44a807112ea2cd422b882b115a02d4200876d193a237417e81d7122e22cc06184c51ab22a2a04dc09b008624bc48d897907be106427583f3007a09c404886e10dd22a3404f845b0df60c540088013115a116405a82f10b1228dc64e895b0b7606dc46e8bfb0cbe245c61885a8813f25e448d8043125e09c41ef811e8137246c4bc83df08320fcc0218153013622540388975166a115c2b083e3105622b420080b50eda281464e88dd051e075c52088b3006e13143908c2d0f2e158c6ae409b82a6106404d88ad02ba23f4070807b0cb60bc44ad409b92f200f4021892f02a60f7c20c84eb01b612a40a488fd02ae22cc60e89d5122e258c05f81b70986211a005c0050086002c20b841b003a027c4c08747017a) (q (ReplayFast.packedGroup 6 0x47c1748d050b6622dc0dd8427016a1afa045c029007a09cc18388b7095200ac04540558f221d9c20c843b07d6199c02a8973011a22441618095860e22da046c7910ece10ec1f5805512e600bc01483f3076600f413983750daa1eb445b8a2d095a022e04582ef0c65015601484b70d020ffc3b887ad06ea2e246da82fb112222ec45b8913004e06aa028c00b0dae001418287308053010c317400b800a010c0148417003a002c497858d00a2246c046897f108620ac02a8895166a009c04d80b90cbe19bc33d894312c613b4265851b17c6124424a818d147a27ac47e876b12a21cd403389c912b6076c4d58095125902e604d800b00a2246c0148417003a010c497808d12fe210c4af882a8137002c028891b00aa2254013808d12fe2cd4021892f00520014134825d11ba2d944a840558052105c00e8043001624bc028891b011a25fc421882b07ce0f742c6800504e62d1c54e83fb1286197c33d876d140a258c371857f09962ea44598b23122e02fc64c88dd038201541b5863d0446088431282750409023600580511236010c4978029082e00740028685011a225461280271056257c134825d11ba04544a8408d8052105c00e8043001624bc002868502f62fbc415800b00520fc4028891b03d622b40178559000a0be4176891719ca256a035ca7f157a186a028c00b00a225fc0028029011a20ac69c806a811b002c028897f008624bc002826f0052105c00e8a3d1742281432f866f0cf61b8c4a1896309da132c0468895166a14840cf806a811b00a42bf800b00a225fc021892f000a09bc17b8ba9122e370445940518086002c4978029082e00742c6800507661a145f8882b060622b467688950aa20f42005c029000a002c0288843013602f404d8417003a0234340895f049609cc12e82ef01ae02e2077c8a116ca228a05cc307125a009c43a409b8056036c0468843082e007404d80b91b9a2072073c28b10b502e6015868112be092c12e80e6813712a42c6868104e616ec4af87d5157a0bbc412812f02a6062409a408d8086043442180431072105c00e80db005602346e68860811b00ac25480db07ce010c07a81530312065447d8cd9115d01460058029000a026c1d98d0b0d02105c00e831500a202344af80b8811b09bc134825d0e66240c4828b35004a2d92005c029000a002c0778417003a02342c681250276105c00e858d0d0216ec3ea8773147a0c1c41b8c2510e904ee20b801d011a1634077812504ba09a418388751142228c0138114824b1a0413985bb0faa29fc55e861b028103be20b801d011a1634340822b0056027c07785bb0faa1dcc53f8a3d103a20545e582fb104e06ac416411583822bf2077c25d049600ac073c2ef125a035e0ed81d91105027e2c682730b761f543b98a7f157a09cc51e861b10290236021892b021a0ecc0218cfb082e007406d822b005620e41f383ff0ee21eb45e582fb115e242c06080ed175a054c6c888fa801700a4002809b1a02105c00e800b0d02023420b801d0b1a1a042dd87d50ee628f4182873319da2432046c24b04de09a412e89150e66240c4828ced004a014c037890d01460f740a9819108f612ec461400b8766342c00582730d022e44177808d005a036c1f887d5157a035c02f8023013e0c1439b40d7811e05ec5f2409f84e61a045c887d5157a07741828905122a05ec60a408d80160146139868117221f543b98baf017100a6002841907e600a404688ad00a22254038809f1236009c4d582ed12b5027e014808d115a0c0c002405180520234456805112fe25e4021892f08320fcc002827302ea1a24415841d0606246a046c02900a225fc0468457112902360218029125e01444bf8315105625e406d841909d60fcc0028273007a02344fc89510b1e027c04886df18b61cd432f866f0cf6250c4b180dd12b6272402f806111fa06246a0814f059a0e9c2678100813f00ac27580db07e612a4251800502a605bc0b18b5301de22cc47e860700f635040a7864f022a0b32046c02900a225fc18a84a9000a246c04f816f02c622cc04688fc81771dcc677408d800a0bdc06b891680a300a44bc83df008624bc0028685096e346c46e8051038202344568ddb10561564017841f024a2252046c051005200144bc83df008624bc34284b71a36237420c802b13f22544046889500e203ac3ea8a7f0a262e240a98c5f116502360218029125e106402889f912a2163c002825d0056036c4bc83df0d0a12dc68d88dd03820fcc041817b0d1220ac2568a83151214d42288023189207244ad837317a2018447e85130f5a1ecc39d876104520efc0fc832504422f240be805880a300a4002891b00a201ae18188ac80a300a402888951236010c4978979096e001434283df08320b0c2b0882b054e054c23d4051808600a44978005123609bc4bc84b70d0a00f40bd8b56805310641f98005005201ac02880bb011a10641f9841d0276207401380711356039a09dc68107e633bc50287cf01d604ec0a3802700e226ac1778307114d051e1838874827713ac02189f910fe2cd40388de3023f13ac1f980db13f212a44d7864d0b510146035802908320fcc002805101772224013807113560bbc494405180d600a420c8005011a014408f80bb00a202f42ac802f0276050618388aa82771a041ef84b71a36) (ReplayFast.packedGroup 6 0x10c001800519d224c40e68419008a249435584a707be0fcc06d8d8f0342303c0578b6d05ca242c04a84e911ad025641f81a10d56129c2f88d5b038a2c4c1ac84d90a560f3c28c82c1063618a2022c0430006001435584a704960234022872e811b155c30e853b15bd011612580430832000c0028ccb10c233a449884a704c6235c022808785e222e2022c6ab152a06841b0835f09b22db2002c043124a0f7c001892b096e0014397855700320c444ae88d7009215ac3bc877d0dd2011456f824b052a09f443088870bf223ec04080790121020607084af030e34da022c0430386242c05f85e90f11001620c83f30086249449584b707be000c002804510c2041c65a8071107222e467780b50eda32743cb88d70bc20bc41478931010e11ec32f8080810f03940a9865b02a10116021892b096e020c01e8087117201e4022865f16ad021e01e8043125612dc00184af1c5e24cc0438689012220e4374855505961ecc575818712ba23ec27086650a1d021e04180431256054c0b282cb11f601de23e803389f2114c03b40058496010c49284b707be10641f98003000a22e405a80330cbe01144308107107233bc3b68c9d0f2e235c2f08081808622e400182f105fa24c448586031516071430a80c30a5630fa022c0030086020441c804500a902060bb803d016a021a019c043117202d425b83df07e6000c0198861020e01c441c847b02a60544070865b00ab0bc44984033807a05dc28987ad03ce1b1a002c24b0086249420c8003196a12bc4308e2f028a098c499845311ae23ec0b284e1000a197c332895d15d616041b0853107aa088c0c98058800b010c0018cb510c200f425780db096e0f7c1f9850f08f61eb441c86c90aaa00b41658563156a103c5e681930a7a02746414003800a21ac002886f000a014400186810066105c00e858d00aa21a418288531086206c1f38b9500a209cc134825d1096215442b8027166a2d9202ac03300a2105c00e858d0d020c1442980550b761f5453f8bcb05f60c1c177884f10b221342ce80c101b600ac076808102a6022e6c8885080ab01441828853049609cc12e884b0df2215a019c41910c60fcc1828853006621a402a805107e61a04139830705de21342ce80db005627e43ce8c4910ae054c0ca805f01d6213c3ea8041157d00ce1f9803300ab212c038802713560362019c051067e0dd2001c00500061d3c019886900aa214c02b884d012a1dbc019886900aa214c421881b00ae213420b80510116197c33988710afe132c06f830110b1022e1f3809b00a10156045803310d21dbc0288c8514ca34e44258873103609c41f3818e80671dbc019885300aa213405c83e7011902e602a884d0066214c04a8055109a00cc42984170172023640d8559005e023205cc0510cfe026e0218dfb05ea215c2ce80e501f10156019885300a219fc3b7822b0056206c527832907ce212c42b835104be137c26e885110e6061c1d6859d0bf6073c5a540338066022a025c0e1183500ce028867f0ede163406d8033109606746758ced004a215c40d8259039626e41f387e109121b343ea85fb10e61dcc53f859d07ee0bfc54f848310b20eb4060851310a2056c427403381b6014433f827117221f5453f804b05fe213c42c81930182246440d83e71c19000e00288630e9e10641f9800300aa206c20e8559005e21a425b8033109a023617a830104c100ce40d802f00a20c4c1618a830066054c42583d7013501560018419000a218c02883d900aa015c567884d109610043b887e91b2a21c4046884f00b213140b48a810137277c42a408d833604b202ac00500a2218c1ec800310d212dc33f8055109a023404ac84b052a3902046c17708f5015602888690cfe218c1ec841901b600ac4fc88570b1e0154425829500e206745108823160e028c2b480a715da215202ac85700a219fc25b83f50086020c12f847d0b761f5453f8d830a12059426d807710a1000e00280030ed2218c209885300aa206c1f4808d10d20c54045408d8832022c028867f07e6036c256802d00162a242fa8451004607246b2885703ba1caa02ac00510a610641f9886300a2010c1fa83e30ac2015404a884b011a19a443982f30b3a0374045409590a6115c045408d87b209c42008a050ee61f3c38f8af70b7606cc5cb4055800a218c20c886900aa022e184884c80ab0014028867f07e6036c17982ff0b3a216402a884b00e206740128c690cb606ac42b8851109e20d40ad8dc70fa90156002805500a219fc25b83d907ea010c041840108fa11ec50281650f9e214403d80fc80ab036c02883f304e209644258857004a2aac3954051808621b2005c3f3095a00b45fa844d1511001600586d7000a014404a83050e6201544bb884312e600ac0458a791121022e25480db00520f741398401140a1b8c5d4827b11750156182873100aa25cc1f881eb0129015604a83050e6200a420b801d07ba015444880270d02022c04687710fa2266a046c0290d021eb45e58d8681170c143988029082e00741ee80551122009c134825d11b604544a640558d0209cc0bd828d0802281c30d4051801614a438787910ece001436b80290d02010c20c866708760fcc1ef83eb00a2078402a897709d610744b983ff0eda281437187cf0116224459a8071004e26ac6f186330b12))))) (q (q (q (ReplayFast.packedGroup 6 0x49620c808700e2000c65a83f3020e020c0a981250152058441080e10cb60bc44124125800a1064043807102a60f7c03f84010eda28143b987cf0e3e31c409280b502da05841788c9d025a03846f38126825b000c11c88c111ca23fc3498363051e0f52093c0050832038432d8c1b110625543368834824b000c65a8153117a1a7c052828307a60f541ce8363088e227208fc1cd114d0296001869f196a0d5c147836107a9021e0a98419010e029408f888f02ba23dc070807b0cb6043208fc15308320ccc0bb80e100f6196c08ac2f110bd0296043815307be01fc00281e108320fcc001804310ea22ac01e84b7066602f407084f900f6196c60d81df0b5222fc0118de30cda00d420184050f022bac6a1408782a601fc20c8043059611f40198115010e029208ac0db02a6000c52f8015111e23dc0ab81151ab6233a08ac00310260adc172880a810f001400180db02a6297c00884af1c5e0f7c20c8401140a1f3c14b81650f6e226203fc00508320fcc001826f04e2096403f877b130622244a28107196a20cc44983dd080202d43b886f5010e03a417880c91252040e3018434810f10640a9816106f223c203fc00504b209c4137841907e6000c1ef808700fe2604442887b111a12dc08380b5102e040c007847b139624fc32f84db05e216941d5874a82070014137841904b221ec0a9816111da038427c8b7505e21d2a03fc08707be001412c827108320fcc001807f015202d405f8103020e205440c84b7001e38044144103883200141388259010e01fc05f83f3015202d41ef8003111e21fc25b800f1c022262007c66d0b16003a05fc3f30152000c0a980bf020e205440c816106f2208205fc88f017a21fa054c003106e041c43a407f810e0f7c002825904ca092c20c84010eda02fc038807f015202d417e82f103ce1afc01b8047084a1e5c2f080fd032e2904051844f002a040c4a58c031015040e12c8265049611ec32f867907aa0d8c18b40fd8186231454588c88153106400283df000622ac25b847b1396197c33684db117e17fc19a407f883202fc038800507be021c200876d04ca092c0a9807f002603840518037015202d447940a99156228444e8aed088d01fe0a98419017e01c40028265049601fc07e8103101e045422684f9015223dc0278dc8822b0fcc00184a30c060436178880a820700141ef8419096e058408184db09ee13e4022866d1201040e0b08153000a096420c83f30006128c08686030bfe045417888ea81fb001404383df083222ac07e84b709b613dc022866d117d01fe0a9800504b2106424780fd020604344a588cf00fe055447b410d82a605b40b088c700fe2302081c48f01fa054c20c80bf00e2021c002825904ca092c001810d101e252c027807f1482113c1098103024e28c406284d304920ac42f881c51899043605a848f02a61064038800507be10043b6825904ca092c0b0810d022a2394480835f009e19b42c588230ac6109c6568222822b1064038800504b20994125807f13b2238449b820506be013c336858b043e158c411410d8926123c001869318360cbc47340fd82a6106405f8071000a021c1ef825904ca092c45588a1114612dc03f889d02b6226c576804f002a29042278247073e22fc33684e1008902fe20c8087000a0f7c12c82710006223c43f84b7017a11ec4e5865f0cda136c44c85ff065d02f60a983790665021e1ef800504e209bc20c83f30006036c25780871302221425b8107004a205c2008a0501ea054c0c8847b119a16c40238720810f000c25780db07be001412c826504e2092c20c8cb5111e21f443f8e2f096e114c44c88790cda1384022881d005a1e341658bcd0a7a14d40c9835900b2088a022cc570801001620c83f3008624940028747010e011445c80bf0e5e107441c80bd021a03660ba8688817b010c02288b90006155c12580bc817f010c20c80050e8e021c022809a813b0b141a982c8808b000c1f9804301b62a94607893112660ddc22b8861008a1cbc01589f9013a297c44381530312073c2cc8ab911f50116021800307e6036c5528044810f010c0028747124a10641f9892b010e1cbc05f80d9117203f4086c86100e2009c4d582ed126103f60bc84b70006010c01e8689107234245ab89330cbe157a06cc0030086106449280050e8e24ac043872f0aae036c257802b13f203d406c886103ea01c401880a114aa18b4076c499049d036602180050e8e1064492892b010e1cbc0018339126227e44438373039e036c257802b01ea054c07983f3017e155c041868910721f6c005853d0a7214d42ff8adf0c3a24cc15186b30b322f4403088fb01af05f426a8059018e0d9c160833b0c7d02fe00185570086092c04e88b9017b02f44308bdd05f2242a05ec24b0006155c02180b984ce348c46b409d8496000c2ab804301b627e40fa888704b62182043c04301360fcc25b83df0006010c06d84af010e2184083802510720bdc17580f5121624c40a985f10c0611ec32f8c9e810f021c001804302f61a2441c800b0c060112043c043010e026e18188b8810f010c1f9826d10c209544438c69008b0bac4984005808624941ef84190006001466584a70d56218401e80450e5e155c00c831100ae2c4c30e895d11ae242c4f485e1098633ca022c043000600146748931010e) (q (ReplayFast.packedGroup 6 0x945aa407f8056297a03ac153000612bc06d80431a6e32d4399847d02ca00cc471400f800a01fc03a800f0ef6260c34280bb0606224a05dc41908761b3c3b2800507e6000c06d84af135a24d42c5808710660fa4016800b151217d4084408787ba135a007c075001e2604142808700ea003c4c0807f000a10641f9800301b612bc4d688110b1619bc2dd87d5157a02ec40a8107111e00f404840bb800a003c001841907e6036c25789ad1022162c03f8075130219bc2dd80ab81761f52043c075001e26041428153001e02ac0028075001e2604001841907e6036c25789ad102219bc03f858b0b761f2c50683df168e151c17583b71016192c3018214801f01d403f841907e6000c0938105001e041c09d8816801f049c0438005001e04ee20c83f302760c0c054413b800a12dc01e87ba801f12dc1ef8003110a205c446803d095602d40078b57127e04de32f812f8bfe30ba082c07f00ea049c0438005096e0f7c001860908f6272c20082bd0cbe1a143b687710fe622343a486f50bda02d417e82f101d21e5c64e87590bd61d2c49381c51bca0d9c2f782c10fb21f742c0896b0c72030c15486eb0ea6187c08280d1069204dc09f830e824f021c00284b707be10641f9800301b612bc4d680eb08f6049c0838025102e20a42c585bb0faa29fc2788821030a03d2093c3df000a12dc043800308320fcc06d84af135a03ac23d810b024e2074614800a824f000c20c83f3135a001425b84f519fe1ba43d68a8d0a1e16ec26d82eb0b16128c30189548217221449f803d0b161b9c04840eb8cda1a1449f408788320fcc00180871a0603ec0758107015203f60bc881681d7021c00283df080228143e780eb01fa05e43db893e81fb223445f86850b161532075c00507be100450287cf18e2106404380fb00e2054c27b80eb02f2058417888ed0e9603845fb40eb89ee000c2ff888d117a1a140b380eb0d0e22742e688a281f7060c1bd408782a6000c06d84af197a054c20c80870596029640b817b1039021e1ef81e10006021c65d8884810f036c0a9800302f605c45b38d5b119901d603f800508320fcc21d8003010e1b3c3bb89830dde1f1c03a80a5112602d407d810710660f742008771140a1dcc17882fd0dea1eb43e7871f1252243c07480e50c06034454b893509ee1a4c197839b128a0b7432c858f16160ab431385b7036a18ac2b840fb814a224c001888901f620cc2aa84ab000a10640018aeb1c5e2a844b489350cf2162c5a6851281f7001400183dd1b3e1004003877305e21c7c4948b0b03d20394301894503922bba052c0050006036c2578cb51c5e222449a866d0b1616ec3ea87cf157a1c6c0488007007207a445a81c9039a307415b892880eb021c4c1841902a60294449816102ee23c444480e100ea196c1788928814b054c4c184190006010c65a88890596059423e803311e1021e20c83f300060f7c0938107196a021c40a88ab016a10043b682f105fa32744058813101e17c40e28359051e2a2c0618197009e0f2c5f58218810f000c20c83f3024e041c052800507be32d441b80b5096e021c00788290d2617fc27b832f103201fc15e89890bda04b430a84950a56305c41080fd01f6065c27e8cc881fb1c7c38b86f714fe1cd4074850b027a04fc09740fb8832000c34985ff09ee0cbc40c8837000a0bc45858825036a0e6c664885b06ce0f3a052c005096e021c1ef807f08f6272c15e865f0cda000c0938cb519de1db41ef80a5117e256405a82f105fa17b464e895512ae24ec1b381c51bca160432440a5800a10640018127196a33bc3b9871f0ee21bd43b68a1109b6021c1ef83b300fe18242ff832f014a065c26a813b016a0bc417e8c9d0f2e03a42f085eb01fa1f643ee804702221bac3a9810b068e03ec068413b800622f41ab85ed1a95029667787730e3e1dc437a876b0e6a1db41ef80030c12029405a82f105fa32743cb80e90bd61f6437580d1027a04fc09788e111060a3c5e2412f8396163c11740a5800632d405288bc824f021c1ef807f0006049c447803d025e22ac05a868905e228dc40a87e7101606dc2aa860314a6204a097c005024e223c043807f007a02443748a8d0006036c2578e2f1022162c2dd85b70cbe198c2b18569185e259c40786030bda0d84405864109aa30747114127810e0f7c03f800508320fcc00184b7024e04ec09780a9103a02d4007855509560af46ea412f800a12dc1ef8003007a277c5f480910ac6159437487b3025e12ac0a2885b1312332434981410bda2a2c06f811b0185051600184ab0a2619b4414414180061a4c2ff8bfd106e216c4c482f106c232e4412413b824e001425b808707be01fc00184010d1211ec09282bd0eda21d432f85ff112e02d42f682fd05e2327430a888110be21f429583671516037c1cd89a90185049e043807f000a106400184af1c5e04940938187025e12dc44c88790cda04d62c58b50825f12dc1ef803d17d202442b286e9151a1edc096c0031c5e20a466a8958824f000c2578e2f096e010c165847d0066207441488210cda13844de8c6c824b12dc1ef868908f619b444c408787be001420c83f30006054c0438107196a01c409288ab102a02d4200876d140a32743e7880f05e20a3c40580e50c06196c47b8155119e2bb41af801507aa2bbc32f88351295) (ReplayFast.packedGroup 6 0xc06d807f02a632d4040888f11ee097c55c4075801e001420c83f3000601d40518107017e032c2ab809901af197c33c8685015303ac5a787f28133028c002800f00ea000c20c83f3020e02fc06580270aae0f8c0418099096e0f7c06b88170152346c05a885b16f6144c0e0857b0bc21eb429f88190fa2158c12e85bc81af02640c540cb8e9a227c48686851bb502fe051809900ea12dc1ef800f0006032c2ab8027052a2acc29d80bf0cbe1854249808c817f000c00783df096e001403a80990146032c2ab829517ba00641888d6f08320fcc08380fd017e035a07ec4b707be012423d885a8197000c20c83f3020e001444f890d016a272c23d840109b6197c33686790ed61dc43a1891d0e6a1bd42ff80e9065e03244828c170b1e238c065813f027a1cdc1cd82e105ba19640e48625045e0d5415740a3813201d400780050006028c07e8557028e197c33c868501d622143f985ff027217b467b814a828f000c002800f00ea028c07e8099096e0f7c20c83f308f6052c2558c97005e14f4544845113b6053c0a38427030104761b58735141a08a432381f90c3e088408e863e830306045ab888505da217a0c0c88d0f7621d20a7c0030aae12dc12581f103b2053c6ba841f1aed053e446827310e9052e25b881d102e107c41b40fd896e1ccc3a6841f113d028e04c8005096e003c20c83f30006028c2ab8019062203f40a084ab192e00bc29e8539156618741258d6f0cbe051e25b8aae82830f7c18c881c81fb010c0018005001e01d404c80a3062200642c38557096e0f7c1fa83e315a211ec4f486791322225a051c4b700061ccc01e8139121a155425580a30a262d843368dd681470f7c00187a9097a2bac48e409980ea001425b83df001e10641f98003013203ec08383e3017a0314051824b051603f408c8685124e012419840fd8006155c1ef80050ac6109c07e8ad113d2040208cc7810b7a29c43e440fd8006158c2b285690fe9028e001841907e603ec08380c5004e155c038815317ba028c4f4803700060f7c07e8101836630b207ec55715bd031607e8836817f10a450587d50eda2a6205ec74d02f2227a04cc15300ea00141ef800f08320fcc0018099017a041c03880bf0aae0064013829515662f7405181b313d200dc06280d7896e0f7c41b8989105a15943648d7e818b0f7c61640bf82a60f7c486889f02c210044718a0501c2306c3e787b70e8502f60a9841907e6000c0218333017a02ec06b80e109f201ec4ec8c1b0296053c2d4855700320c4408083c307821164269805b026211f406284ab162502660a9800f000a10641f980030496035c041810700e202642ab8311004e2b7c5ee80a3036627a401b8c2d017e094c42d41059c4e228a073c5ff0d2606c204cc419001e092c06b807100060fcc0838153000a010c486889f02da058446188e301c213e44ec865b1836379c10287430b52077c482866d0b16116401182531046026448185630fdd035e0a983f30006010c19980bd01c213e403d8c1b0b52116423e85550176325c29e8ade81771ccc0bb889e80eb001425b83df001e10641f9800301b612bc4d680bb00ea0414075812501ae041c48688170276346c07340d7800a0f7c05d8075000610641f984af01b626b4007810501d6049402180d7103a221439981470aaa00b44fc833901e61f6c151885f0a7a14e429a861d0d66044c06082e31101035e00283df017601d4001841907e612bc06d89ad001e04140758125008605042aa802d00161e3454485f50c0614f429c853508a2008c0e480d7030227e4079807f1566187415186b3022603040be8119023618fc30f818d0b16063c27884e10f5d063e47482e311d506364aa89371202163c64a411389aa031c0c183670225060625b83df000a000c20c83f3095e036c4d6800f017601d408280eb024a05042aa802d0016180c3c6853d0a7214d454484510046072406b8d1b0086077c48180f501e6187435981810462060c08b81190441060e02c89c3018d06060b381170232088a0b3c0591406031a06bc00308320fcc25780db135a003c00280430e9a24fc3a589f901e601fc559858b0c3a21ec15186b307122f4403080d711d90506001841907e612bc06d89ad001e0014021890d102e20a423e89f90672162c40c85a9104a073c1b98bd100be01846f184f91041049625b8a9a820b000c25780db000a0f7c65a8105024a155401682cb15d62f3458983c915621ccc48e803d0aca12f43e6832c824b000c25780db00860f8c4868019062200ac2c38ad1179904160018cb508320fcc25780db135a049400240758006106425780db001e054c03f80750e9a05ec65e873280eb054c03a40bb800610641f984af01b626b40078005049602ec08280eb028205140a38107027624320a3c4b707be221468d8126828b09cc12f874d13f221ea0a0c005000610641f984af01b626b408280eb031504ee2ab81f4824f000c399887d0aae348a082c24b000610641f984af01b626b40028cb5020a062c0848555005a0b2c5e68a2f0f1a2ac458980590a7a14d439983c704d611a2084c003121a2074188826b10b50416001865f0cda02343a140bb801e10640a980bb00eb0b2c03a40bb8006036c0a9807f049610641f984af135a001425b83df01d61d3468d827302e6240c39988c300e2))) (q (ReplayFast.packedGroup 6 0xc25381530272148c26185650cf6116c06588168103025405f865f000a09c401e83df0832003c2758003094e33a40a3808113aa030c09189e9146e06dc45282f1123d0206007800319d2197c0028271083213ac2538381021e116c227819b01ce030c0918081098605120a3c00f000633a404a80bf0cbe106427584a702a6043c4ea80c30246051c0b482f11195051e45382e51149043e20c865f0006003c2538b6d096a13ac291844f08b633a4002827101ce043c0a2c03d07be159433180cb105102fe0028271007a0f7c001800f094e106407680bf027a02443748c5b151a16ec2c5813f0bda1a740e386170aaa17fc414413f917a0c0c3f9413d8006129c0a981390d3a2db42678237119a05a44464139917a05d43f940bf800a0f7c138803d01da000c00784a7017e02443748c5b151a16ec2c5812c817f003c00186ab000a0f7c138803d01da106427584a702a6148c22d80bf027220dc4c4816913aa209a09cc00f000633a40028271083213ac253810f13aa04e42c584d6827322fc0b488d082472c4c2988aba821f22f41788964817f003c00180ab894e38ba04ac00f000a10641f9800301b6303c04a80ab1c3e02fc442866f113102fe002800f062a000c20c83f301b6303c04a80ab01e200f41ef80bf1b3d042e3f9866f12b102fe0028271001e0c54001841907e6036c6078095015603c401e865f07be129c0a980bf16da12d406540f1902e19bc41440bf883202ac32f8003001e129c0a98b6d000a02541f980db154a159405f80f10101032e505876d0f9a34ec1fd40ab801e0254001841907e6036c55280ab110a2bc439940ab800a003c18a809507be1064001803d019624340a2874d18b602ac0768c6b0ad22474461857d1205032e01e8005001e0c5404a800308320fcc06d8c0f154a032c13880910216316c1a740cb812a003c001841907e6036c55280cb15e22212065c153000a003c20c83f30006129c06d8aa507be00f413880cb01da020434e8b6d01e3133c06380f081db130c2b28780819700f40a98095000a003c18a80db07be000c6ad80bf0f0202ac2628826817f036c0a98003194e356c2f8841907e6303c25380430ac615a405f869d038e14c4065816703060d9c3ff82a48197249c0b788c4817f000c06d8d5b062a0f8c20c84eb07e6129c25184d9017e18445f940ab815616f205fc0030ac6057c6b740958006003c20c83f301b6303c55283df09d6129c0028d8f034220fc3558b6d096a012454a83cf049603f426c8d5b012a02fc080803d17d203b46a640bf812a000c06d800f0342106425386ab16da13ac1f98aa51b1e20fc02483cf01fa13646ad8a95049612d40028315017e1ccc486803d18b6024205fc0bf007a043a05fc3df000a1e042b280be812b000c00784a7083213ac1f980db154a363c41f81a10d562db402483cf01fa001460780950202032c3a186631239040644c8663112d03f62f689d5038e031c298852b13663132065c03d001e000c6c784190342129c3558b6d096a02bc06d83df000a03b468980ca81db02bc001800f08320fcc6078aa507be001405f85650cc61ff40db8956812b003c0018d8f0832068425386ab16da012454a824b015e0fcc06d8c0f154a0f7c00280ed0e66217c44c858b0b760b943e68881193a025443e40ed801e000c6c784190342129c3558b6d00922a5412584b507e6036c55283df09d6001401e87810aca15a406580c7017e275448e40cb8006363c20c81a1094e1aac5b68049152a0fcc06d8c0f0086025460e82a1118a2c140ab88e4817f106400784eb0006129c06389d501032594172892280eb092c1ef8cef023228142b487cf0b76162c2c7893b04ee24da024c1231b8a031a007c41907e6003c024873d00ea01c401389ab125202043bd809901470bb44494099804e01c41f980030086036c25789f90062297c09d89ad14aa028407640818092260c001841907e601d40838833000a0f74007873d004e0064188832912d223644a286790ace163c41140758006003c024873d083210ec3bb87c7130600141f9888900ea224c0bb80810ef6026441984ab005e2a2422889db05da24a204cc2730d0a0f74714854b03c6281401d87cf0ae216f2040c1770832000c00c8311154225a446c8679007609ac5ab40758092106400288890006003c39e855707e6010c06d84af005627e419c80f300fe26b44a2892902a624d42d4858f039e097c1c48bd100be018447884f90102028a024c00f08320fcc03a8915013222ac0248981017e01c401389ab0db902fe03a804913020264455800f122a001420c83f30006223c13980d9102a1f9c0178a8908a2276c36e404980ea026445580b5001e24541ef841907e6000c188880f009202fc4478107004e0a5440a8101156502fe03a8003001e2454188880f009200644b384c3000a35bc04c88ab016a155c1ef826b0efa10a43fe8a050faa06e420085bd10261f9c32f8b128133000c0078075122a155c002841907e6010c06d84af13f20ce403f89ad1296202c2d4858f039e0264038803103ea295405084991bc5026620c89f91296000c19c880b07e6036c25789ad10220e2404c898104ba010c2d4807f02a600ac0798557111e2f4402f806111ee13e4051c17d08b2031c23e85f11562070c64b861d054614d408986b28133) (q (ReplayFast.packedGroup 6 0x19dc02ec0d11c6e15c202ac65f07ce000c45588a31c1e19b433c805f00c622fc45e889d0bfe0ebc27d865901c22e8c31289a6808f003c021872f10c222e402383030e8d011e00280030086011c41c855507e212ac1f0840d002a004c20b84ff00a9011e0028417003a000c02183031c521d1c1788e631262221c022c0e50205003e0238045001e000c0028c59082e0074447881d0e6622143428bf0808f000c0028c59008a105c00e858d001e011c40a80a5121a205c34283d0808f001420b801d07ba0f9c1fd876b0ee228143d686e3008e24543a6817b1655011e00184af000a105c00e82711742197c0978046808b003c0028417003a000c62c80db008624ac397886110721d1c1ee83e702f638a470e82eb1cc6018c498888711f6180c0ee8c36801f000c0028c59001e105c00e858d095e38bc02e888f103a22641ee866d09ba208c0228563097212ec44b8cd310ed0176001800518b2003c20b801d0b1a12bc71780db00ba2054486882904e219b41e885bb02a605940b887cf194e2084413871b018202dc41681b703d101760018005001e105c00e858d095e38bc1ee83e707f61dac50287cf008e24543a1866d0a4e10f404285ba808f001420b801d07ce163400182711742197c61785f50c061ef40e6880b0cda2552007c003095e38bc0028417003a3164021892b0e5e218441c893307ba0f9c200876b0ee2398c29387ad110e018c10888fb12ba2e942f6869f1a6900160018419001e011c02c8929000a2224665845700e9001602380030832003c02c892900ba001403ac0a30ef501661f980e515490016002804700ba1dec139841907e6003c02c841d10660f7400180db13f2303c03f8945126a054c0c4866f047e23c202ec04708320fcc0078059083a20cc1ee80030aae129c02b83110d562c4c46c890f13d211242004059808e1cf402c877b008e01d4072805c80eb003c023841907e6000c552805d85d624a202cc0470e7a003c0018ce912520164178889280b310640018ce912521aac27584a701b6363c0d0883f16da0b94024890f079e307407e84d8808f106400784eb0006129c1f9804300b201c459a845900ba17b434e898b008e155c6ff86130b5212844f5404788320fcc00780590106000c08384571996020420c83f3001e016400184a708ae011c00284eb166a017434e852302a6332c1ef8075016a10043b886f501d203640648c0f1c3d036600184a705e20c0c4e386030e9501d6001869d094e2234337837d117d011e0028419001e13ac1f9805900e22cd422c85890006041c02385bb0faa1dcc22b8ccb01060f7c06c40478006003c253841909d6016459a805d0d3a146c25a852302a6262c22b8ccb07e6041c1ef8005008e01d404acd45121901d603a874d113e230c05a84010eda28441dc811080eb09bc44680b5128d017620c800f09d60fcc02c8071166a11640018043012a1a442d4807504fe27ac6c5855716e22b640cc81c100b901d6002800308320fcc02c8107001e2cd404a865f08ae13ac03884590b12332c04183df00ea16ec3ea877301b31004040c0ff1a2e243203ac3df0102011c03a409589d6129c6f5404784962cd401b804714820664461826f1199020648e826f0fe501d62618b4480b30f7c001800f094e001420c83f300b2155c20e83e30102207403a85ed0c4215bc04a8885113221f42c5866f0ad2208a03ac00508320fcc0078059083a020440e83df112e130c2b280d900ea221433d811881e3036c03f40758102225c261841907e6003c02c841d103a001400184a71c5e032c080807481b3001420c83f3001e107440e80030aae129c12580cb110a35d433d814d1bc22262065c6ab0119020600780590006155c25381c7010102fe139826b124d02560e08226810300f4002841907e6003c02c841d07be020404a80bf01b2043c06580ec81b3003c20c813d0d12262205fc095010200f4002841907e6003c02c841d07be000c06d8c0f00fe054c08780910216279c4c44095810200f4002841907e6003c02c841d07be09cc3f98817098615941984081807a001420c83f3001e016420e83df0006129c18886ab1c5e35bc046824b01021f542de8095096a130c2628b6d0336237a04ac03d07be282c3b6814508022622040cabd0852024425a815316d9016604a805910ea1ccc04083031109020604a805910ea1ccc007800319d2045202cc09507be000c00784a7000a00f4040889f00b21d340ba827301b2043c486814b1239016604a8081113e001401e83df0832003c2758003094e1aac05f85ed13aa016446184c502d2277c481858106c218e4078868919aa2432078c003094e092c12f8223043e24142988201029a18a205fc00f00061aac1ef841909d6129c002891d0702130c2b2845b141624343b684008103001404a8419001e13ac00184a704e202fc32f8081024604fc09c80f1096a146c22d814681e31064315813d0cbe00f41ef8003094e0fcc5f48563028206940708c0f01e2052e2aa81c68283000c2f684eb094e133c28d864108b60dac0a04139800a00f420c800f024618ac09e8138827f001420c800f024618ac09e865f09d6000c253852308b604fc0a3c279102d04fe01e813987be367a091c00504e200f41ef80cb027e043e261856517d1032e32f8005007a0f7c20c800f09d6) (ReplayFast.packedGroup 6 0x12c0238003001e054c02e80d3010101760a980030822001420b801d00aa2fc4069883680ab000c2088005082e0074446802508c1012e0238003001e10440028417003a32d4025881511560f7405a84010ee228143b986f50f9e1c7c02a80e905e203244058603086a252c12c8d8d1616158c0d981b508be203a02ac00f000632d4023804b115600140a980550cbe0174408866312ce15fc2f68ac7119e055447b80e100da0bc440586030732373c617405d800632d44558005082e010c178880b01ca029202ac00f000632d40238411009622ac40a8005082e00741ee8401140a1f3c4dc894b163a004c00a82f105b6202a025c0030822001420b801d0086015405a804b00ba01cc32f866d0cf220a44c4857f0bda2b1c41384bb0146208426f850b0f561b1417880e9104a0324052c075091e38ba042c39f079901ce02e804b00aa001420b801d0b1a000c208804300e6169c41483910f5a1f442dd89b904ca2064178885b00de2094109824880e701740258055016a001420b801d0b1a000c20880430d2601cc2dd87d50dee29fc074851105e2032426d8075104901ce00186930822092c12c82651032216c1cf82fd187620b202ec04b00aa001420b801d0b1a000c208815302da0584413882101c201b460d88290cda01742dd87d514fe084466b898880bb01b407080030822001420b80430496096456e80a51031012e02a80b5000a000c65a83dd08021dc437a805d0cbe19b433c804b05fa03a417880c900e60e344ac89550be20d742bf86030c2a2b1c2988cc480e70f740028417003a000c02185ff1c5e123c03a8965123e15fc03980df11d612d426f89ca8097017433c866d0cbe015400283dd08021db405a816d0a0e1e5c2f0804b11a208d44ac404b800a105c00e858d07ce01541ee84010ed60174282877f00be02d43b685070f2e17840b0816d02a619e432f8a050f9e02142db8563009600144608ac711fd021612582590109017602a8005082e00741ee8401140a1f3c3b887ad0dea02d42c6841b010e208c4dc824b04ca02dc23d851101d20bc425c84df00b902de1ee84010ee21eb43b58005082e00741f380830836010c0a98161010a01a449b890100de2c7407080a5802a0ae2034c2110a4e15c403486d90f850216001869307a60e841cf88e680ab001420b801d000632d42c68411106e0f741f384010ed6015432f866d0cf222fc45e857f0bda2b1c44d84bb010a272c26f889d014703843f6408582a614140ad877f113a017c0254055800632d42088837000a105c00e83dd080228143e787710f5a163404388231372092c2b188a300aa0e4423d8511117e12ec26d85ff0d260e7c44d898d0cb101560378003196a105c00e804302a62c7400980150572227426f815b0a12226c25c8cd31179011e001800f0822001420b801d008624ac397883907ba011c3a383031172036c257802500aa22bc07a84bb02e606144e584df11f501560128003095e036c02181911ab62d4c48582e51261011e0218003082220e40028417003a0f7420087710f5a1bd465a8055008e22e432f82fd016a0bc448580e9126217c406486030c2a185c298852b091e31ec1568075126618a426e82110a16257425a863680eb180c1cd837105c207742d540558086000c65a88b9000a105c00e83dd08021dc43d68047072211ec17e8933096a12e425d890b0d2634444ae8b23115d011e0218003196a22e40028417003a054c0a8816d01c201b44578c1b126608446888cd312b9003e0028003001e011c02a888f0e6621d4181888500ea197c33686791132225c2ff857f0bda2b1c06180030bda0bf430a8ce1110101d6002841710ea223c1818885000601d440e855507e212ac1f0840d0026005427f811480eb001420b801d10ea0c0c442858d07ba021c200824b04b209943b8887f10fa1eb403a83910a220bc444c84df10be21e40ee89e080eb21d40a9816d0666082c43b4055808e003c0028417003a000c02a8915113e02ec03a874d0d0a09cc5f7806b121a1f542aa83e1010a16f43d68563145a2b4c48182f9014501d6007804700aa227c48a80bb000a105c0018075121a15541f884ab07c21034009801509fe1cdc6ec8005000615541f884ab07c2101c2178417003a163404287ad0fa216ec13582e71206028e0af8906810b000c2aa83f1095600141f0840d0026105c00e83910a221d0c26d8b1480eb001420b801d00060f9c21e8e290cbe19e43b8891d0f5a15fc2f68707158e230a02ac05500ea02145718005082e00742c68003060605dc40b83d10aaa12ac32f80eb0cf217fc61187f2810b001420b801d0b1a22ac446808102f60f4203ac05504e2001420b801d08360f745d08081016a01d4571408191561a14446405584e2001420b800300aa020404288150aaa0fc425583e1081a004c00a84ff021902160028417003a1634001817707a2197c3368679010a12ac0964085800a000c41489890bfe15fc2f68ac701860bf430a8ce11059020620b801d0b1a000c45588370aaa0fc425583e1081a101c0098015085e13fc45381cd1ba6000c2dd87cf05ca1c6c452871303d101561388005082e007420d800307ba0f9c5d083fb1cc6015405a82f100ea252c022880a80eb0f9c1fd82f10b1a09c450287cf0b6e1b8c3b886f51c1e19e40bb806301d2)))) (q (q (ReplayFast.packedGroup 6 0x129c0028417003a010c6178e2f0bea24cc2cb87bc801f001420b801d0006003c2ab854500621634023881507ba0174447802700e6100450287cf00ce260433d866f00dd019e001831100ce0ca440785b704a6252a039c04700ba223c0028417003a00c4001800f0a8a2054039898112be000c2ab825d04d2252c671880e80e7003c023805d111e009c0188003000a151440a8417003a0c44194880f1296094c4af405d800a105c00e80310006003c2a28047102a0f9c1ee858d0aae0fec50287cf00ba2a742db806713022d1c33d806f9022259c2f6808680cf000c00c831112ce159c407405d800609ac139880f06222602023c031000600140078545008e0174033865f0cda19e4342806f102d019e0018005001e151402e8073102e105c00e8031008e019c41b80790b1a155c03f808110b6020c4c485ed010e20a45a6820c810f17fc3438614810712e42b38b8b1b6902060e0828b15bd01fe0018557049609a456f81c110b501ce02e8003000a003c2a28417003a00c40238079004e163400c83110652262442d88190972159c1298b8b0a25019e03c8027000600142a28557082e007406d84af196a03c4534813b102e061403981c30c5a092c13f88210f5a07cc414881900ce1cec0e4842080f3009c00180050a8a054c0788c670189017602380310006003c2ab805d0cbe19b433c8685015201be0138005082e000c0218019052a0ca404689590b56123c07340698aae12bc5898a6880bb017401883dd000a105c00e83e707ee28143e787710f5a1bd43b5800f008e009c2c680030aae033c4af85b30a2614441c8824b097212ec26f8bdd14d201a403780e915be24b40d981c10392076c61687bd04120b44477406f911a227445f889b04ba0384036817f17a6228a034c027000a000c00c8c67032e237a02ec031000a003c02380270006155c0a98c6701ae000c002800f008e009c0a98c6701e200c41ee8417003a0f9c1fb87710f5a28142c6855712be092c56e8c8900be01bc03681f10f06070426f8503020a36d44764047800600140078545008e2074018805d102e1a1420b809f0039011e02e80310006003c2ab80d7000a105c00e83e707ba00c41fb8a050f9e011c0218003001e151423e858d0aae033c4af847b0b66092c25a856315be06cc29e8c2d006e10e202ec047000a00c4001800f0a8a078400c831100ba2074084898910b619e425c8c8680bb0f7402e8679112e050c49c405d800a105c00e83e707ba0fdc3b887ad12be144c25c8e09112d01562ab80db095e00ac0788bcd15620f245894047801e000c0a9804701e203ea023c15300060014007854501e20cf4001800f02a603c400c803107ba011c33c85070a0a225c4e688bc808f001420b801d07ce0f7401883f7140a1f3c001800f02a603c4188858d0aae257c2d9824b15be06cc02380b502ee30b4104887c808f21d413588a08063003c021892b008e009c02a87470062012e45c80030aae010c17682f9126233944854031808601543a3804b008e000c00285451072105c00e83e701b612bc018807f027618b40c2827f126623ec4438067012501560258047004e010c00180050a8a20e41ee855700320c44527829518ce257446b88b915be2f740cb84b9016a06cc4858341115d012e0238027000a000c021815318ce1d1c0bc8173117222bc06d8d5b0061011e0218003000a151441c8417003a0f742ab8861008e38a43b887ad0096197c02a8747041a078c4998b4f12b901560218003000a151441c88611c52281437187710f5a011c20b801d00320c444ae88d7097200ec72d850a809738a450286e30ee21eb40028417003a000c0218d0d0a220e4425a84b9097611144998d1112ba22bc04486870bda190401d836b11ad011e001815301e201e2007c005082e0074001800f0822011c2c6804b122a24341ee83e707ee1dc450287ad0f9e01543a6868512be2f2c2d989fb049609a44618563120a240c037805d0a260e4425a84b90e86247434382ba80bb00140a980bd004a2b7202ac003082224341ee8005082e00741f383f70ee21eb402e865f0cda19e43a1891d014615fc2f688e300aa2b1c26f8e2b118501760018411121a0f740028417003a0f9c1fb87710f5a1634411856300aa14441c884df0e86028c4714055800632d444f8005082e00740a9816d02c2230c47180e100da306c3a1821119a62472025c0470006003c2088005082e00740258055102a26045f882eb0cbe19ec40589670bda0a143018c9e80ab012c0238003001e10440028417003a182402a80b50606205c1ee8a3d0eda1dc450286f50f5a1f3c02e80e905fa0bc43ac874b0be2180c034865f0cf218543f9852b0102272c3cb84df0bd6307c0684081800612d425d8a6f119901a60028417003a26e4288839110f6137c49f81dd1c3101760018411000a0c0c40b808302a605b40b088cd11da01b402e865f0cf21fcc2bf84d11646388202ec8ed01c2001420b801d147a28143e787710f5a1dac1f383dd0b1a106c04388231372099443d806908590156023804b0006003c02e80550cbe020407584af025d01560028417003a000c2088055106e205c06d84af004a2a3c3ea8a7f01ea01ce0018411000a105c00e8191030a209c41084bb09be143a02ac005082e00741ee8bf108f62234215805480bb) (q (ReplayFast.packedGroup 6 0x11e00783dd08021db43b88a050dea1eb43e780050052000c65a88b7008e253412c84a712ee123c24a80b500021f643c886f10c12010c17882fd0c66012c07480d1152e25043498075082e199c25b8c710bd61e5a025c0050006129c4bb848f092a32d445b815302c227b447c40478926125400282f1086a18ca007c3dd000a00a40018891001e1cc42ab8019062201544b888db116e00ec1358567016a011c4bb84a70d56032c7178b1304fa2504489894d0cc632642c987cd0b71011e33c84b902ee2d5a007c0051122001c0078035800a000c67486330d560bc417289c7116e244c24c84a1107e363c0d08053183a2db420b801789b2012407e83ce801f00144488007005209c41ee83f50006010c4bb847d08021dc450287ad0f9e003c7178940801f00143c880290cda16ec5f685890b22253400e877700fa12dc6be8de2800f001401482710a521af43c886f107ba000c25384af080225dc45b8771140a1dcc05a81770dea1b8c38f80e9011e024417880d100c2001c0ea40058006001400784a70062005c01a804b14f2011a025c003000a003c2538031006a20740258047906e000c002800f094e00c401a8047102e377400b404b8006001400784a7006200d40238817008620e41398417003a005c2ab80db005603cc07881c7015e054c0ca81891312209c4108039103e018c57c8700808f000c002800f094e00c401a80170aae015c67486ab162620dc41282e7105900d600b8003001e129c0028417003a0f9c01a8047004e0cdc025805d00de257c33d807880df163400184a7004e0cdc53c88a70aae0b8c0e38081114a22f445081c314aa19ec2b381f30bea2cfa02ec005082e00740258003001e129c00b804700ba29e401a888d12be197c039404b8006003c2538017008e009c02e8a790095017614a80ca808f00d40028417003a0f9c1ee8003002e155c00784a700ba163402380671c0a2d1c32f867b176a01bc03cc003002e155c00784a705da071c4b2406f9ba2000a033c557094e036c01580f301e2065406385f10386295430e81f30bea197c0e48b40808f001420b801d00ba00d41f380170006003c25380671c0a01bc32f804700e7000c00b8557001e129c5da874b05ce18742f88758808f000c00784a7002e01740028417003a0f9c01a8e050cbe0f741fd8a050dc6006471780cb008e040413e8153033630545db88c680df000c44680191c5e22f433188be80cf001420b801d006a0f9c1ee8017001e000c02b80f1110a054c0c48a1900c623b202ec035002e000c00784a70086218402e874700ce22e417682f919e9019e00180170aae003c253804301b600ac07980f1038e02bc0a9819512ba22bc5d480390dc9017600180170aae003c253804300ae33a43558b13117224c4173890a806b000c00b8557001e00141258035166a29e40138bdd160e0174033825d04d203bc17682f9123d019e0018017049600d40138b07001e155c5ee8a79094e032c446875905ce1d2a02ec003002e092c01a8027001e29e425380cb0097010c0258746806b00d400b824b03c201741398269024d017601a8003001e005c253824b0196155c4428d23017d00d6001800f002e129c12580cb0aae010c3a380b910c1005e0018005001e129c0188017121a019c40b8279001e01740018005001e129c018801700ce205c4868279002e010c0018005001e129c0188839082e007440e8067102e00d42c6806f032a209c5d486e9151a2dac2dd8137105101be06d80170086000c002800f094e00c441c8417003a20740338817006a1634486806f0cbe16ec17b87d5105a2af46ad8ba9104d01be0018005001e105c02340678006001400784a70062005c6748825121a105c02982f1106d014e35581a1008d00d600b8003000a003c2538031121a010c41c809504e2099440e8d3310b500c62aa834c802f001420b801d00ce0f741f38003001e129c018858d002e2a4c1fd876b172a197c01a806e802f001420b801d00ce0f741f3800f000600c41258b0315260fec3b886f5006a2cd42538079113e1d3446180b504ba09a40b580e9120a240c17680c916ca014c39b80171482180c0394079800a105c00e83dd07ce0fec3b5800f00062a4c2c68b35094e099412c826f124e21ec44680e300a62d64009801703ca0bc43de874b0bea01ce28a899e80cf00d401880430e5e1d1c04d800f00bb2a4c0014035801e00c4002841700061aac0d180468063019c0028417003a00c42c683e707ba00d402e8a9d0cbe0fec3b58003001e129c037cc2f0bea180c2ff87bd1c3e036408f4067800a105c00e80310b1a0f9c1ee803500ba2a741fd8a050dc61dac32f805d000a105c00e858d0006003c2538c2f008e17d430185ff032a1ef470f81cd10be1d2c5d488ca80bb0174399826f110901761388d70808f129c5e340358006003c25386ab138e003c00186ab19d2001420b801d07ea0f7401883e707f61dc437a876b0b1a129c2fa8499093a12843de88010392054c0d080350046017c0238a190e66073442f4047808e02d407481e5059e1cda023c89f04e221d2018c005082e00741f383dd0006003c25380430e5e21841fd876b140a398c44380310e8e0bac49880e50c0607744e382e10d220ea449988fb0b2e138c5ec4031801e000c0218ce91262073400780030d56) (ReplayFast.packedGroup 6 0x4028827304ba09a4425885719c62152014c00100a212dc0078003000a155c00c88710aca19e400a85bd0faa1f4453f851302ee212c208829517ba206c42c83d91afd0056000800306222154028826b04a6212c0fe8856801f001400080510006213435c800f10c61b3c62c858d10360f9c00a802900ce21a2014c005002a0004028858d000601543a780f102a61a1471d85bb109e1f540be8a7f01150056000800300aa1d3c06d8051049609cc09d884a801f00040018005109a01543a780f1095e036c2ab805107260fcc04c89ad109621cc139866f001e10740e38195103621c442783d9008203b2007c001000a000c42683390b3a0e4c1f984af01b626b443985fd00aa1d3c028866f13f2215c1b981cf0b1e02644258273083603c40a9802b01e6155c0218869096e001c40d8c9707ae14f429c853513be187442a86b3022605f408e88510f4e13c2003c3d90249001600280070606003c0008051000a001c1378003109a218c3b78c5910360f9c7028001000612bc02880050cbe19ec33788710f3221ca007c00100a20014003826f0006104c00e884d01b60fcc25789ad10e6162c33785bb0faa29fc00784f110d201640d4400f8002104c00e800307e6213425780db000a001c42884f90946180c0d44005800e001400a800f0002000c01480010d6e1bb4431876f00a2000c01680350cbe19b433c887310e217fc2bf85ed158e213c0b680b10976011440d855519ed01161f383ff0ee21bd43d680e90a160bc46394035800201442c6800312be16ec40d87d5082229fc55e884b0bca05dc622402d80020144431876f0b1a000c125827104ca0964425885510ae104440d83e707fe1dc450287ad0f9e00b432f866d0cf221cc0428870805b0004431876f00a21ad43e185b30ae2084425c88730a26028c0b08850802b0004001874f002a00a64348ce905e2167200ac00100a2000c014802d006a000402884b70006005440d8411109605dc28989bd0f5900560008051096e104c00e83d9080211ec50280150f9e20d442b4029806a000402884b70826007435a870b000612ac40d83d908021dc43b987ad0e3e00a442b858f16162c4417e8569037900d60008051096e104c00e800304e2096442588570822206c1ec84010ee21eb401480150a2600b63368e2f10e500560008161002a038442840298002014424a848f09260054289865f0cda0cbc43940158002054c0b08de710a1001e0008852800b0014003800f0002000c4268863082e014a003c003094e000420d8413003a13ac3a7884d01b60164355883f1b1e06842ce8bf300920f3c07e84d9183a0b9442c40058002001400780071099003e000874e800f000c2578e2f00020144434886310e632d43b78c590b1619b4425881b04e22982002c00100a2000c209801d0e9e213443483f301b612bc65a84b7135a212c43982710b1619b42dd87d514fe144c0008003196a212c434804302a60594165807710a1000600080050052000c4b9855507e212ac2088891000e1cb4139800f0e6210742a28c97005e25dc33383d70a7a14e4342817b007a12dc076878112e215a42b788db128215ec4a68b9917d9003e00280070e5a0a740028003000225cc003872d09560fc42aa80db005a35cc301824c800f0014001800112e6104444883f10052001c398841d0a8a00641888c9712ee199c20c89711542236c6b783d7007a19e41358780800f0014001800112e6104444884ab0aaa00a41388007116e02d400786ab069a2c4c333841912260f7c01e845b09d606dc2918153146d003e0028977002a0f7c0074015800a000c0008973000e22dc25583f10aaa199c20b8b170026005427f82f10c65003e0028003000225cc2088891000e22dc0bb802904e212ac2aa803d021e2bac4b84007800a000c00089730822224401482710956155406d8c59005a199c57580f507be00f44b88153021d0006002800f0e5a001c3988035004e000445b80030aae001417682f90c6633944894001806a00140038731001e00043ec83dd0006182402184af14f203c453480690c5a25dc0a981910566197c35988bb0c5617ac6044035800a003c3968891006a22dc0ba802904e6000c3c880070e62155c3b3878f07ba0bb417c86331226180c2f88a550c2a129c32f8977008a0fe41f5828d009901163b88a050f5a1b8c04b861b0d9d00d6002800f0e5a001c39883dd00060ce431982e30006001439880f102a6036c01584af01e602bc3968029112209cc2ab85290e1e010c48981c3156203040f988bb03b200e41518a37040e06ea003c005001e1cb414e8005000e22440018035152625da01ac005000e2244012800f0e5a0f7420087710f5a00140148685000612bc06d82f701e603d448980c102a62cf445d4007800a00a43c8800f0e5a00d44bb800704de0f7400182eb0c66180c02c8c2f003a197c348894116d616443ea8a9d157a0f9422089b7011e058c47c403584de0f7434284010ee228143d686e30c3613d43bb400f87ba00140148003001e32d445b80b5006a1cc42ab801906220a5456f897111b62f7429d8567122637a42f4834312ee19e43fb40358096011c00280290006003c65a88b707ba00d40228e2f12ee25344a0866d0b26135a025c0050052000c0078cb5116e09644a68045800a000c17880450c65))) (q (q (ReplayFast.packedGroup 6 0x3c182897d094e00c4012c95f105d005e00080b3160a23d4031808f02ba055c40388d50952036c60e400980021cfc0018009002e332c22b8046802f00044be84570065003600089608017000448440098006000439f87f9001601640168009001a197c02c83f3000e000406d80170762003a00bc0010166129c2758417107e274460e81a1002e147a004c059005a0004004800d85e2201a004c00704e210ec0008315009200240068011812200f45ea400d800202cc06d84a709d6054c6ad80f511aa00440b78157001e01340ac8d408017000439f87f9000625f4019800112fa001c1f9800b0cd20bcc01680dd129d002e0038315009200044be8271001200a406d84a9000202cc60e81a102922354026803902ae0242004c2710dc61ba44f3871b151a00345cb85ba80070004394800500021cfc005897d0006007420c8009100e01140008009100e001c05985f1004a0144417895f0cbe19e466689610a6214ac563835d018617ba012c0070002092c138826504b2013c3fc4009800e163400080b3095e036c62c882f07ce00d4007826f151e1a1454e87d50f9e1f44004800d157a1c6c3ae81e914e607240e687f9100600943018b5303560b7c170815311aa0ab41b68bcf12dd00d600080b301b612bc0038cb51c5e30743fc894f11aa09c433681710479000e000800b12fa001420b843b006a201c0228001100e02cc2f880370ff210440248053000e000440380b30be226141ed8401140a1f3c63882f112c200b434f835d199a14c429585ef01be18e4061811b0005014e00380010496099412c804f8096242400080b306b2071454582c10186065c02783cb17f20e5c1584037806e0124028c04305e200b201bc177000e09c40008014806b0fcc20b8001001625f40038005016612bc06d89ad006a1fe40128cb501ea06ac0078153030a23541378685009a001c0008985129e12fc09a40358002002c4be84af07e6036c4d68417000e00141388051001e00d40248043006d00d6003868504e210ec20b8001004600d2028c007000a036c25780010166307446a84d502e200e404886e9151a01446fa85ba80a30004059865f0cf219b458988490a56037a011c0070002316c4c2400b800a00040058033000e007400084190cfe008c3fc8ced105e257c18282590eb633ac4a44023800e007433f800104e22e443ea8773157a28f44178029095a036c00080b3059630740a9863511a9002e00280010016008c019c309100d008e03883f3000e19fc06d82c3004a012401182f3039200b4634804b0b1e09642dd87d50f9e1dcc38d8401001a07a2005c0010612201c0148007000a00043fc82710cfe16bc05980db006611f400584ad059630740a988d5007202443748a8d0b760bcc2c582d680670fcc21d80070b5e0004019804d02ca00541938048809b000447a4007800201444048007009a154c00080530165013602880011012154c026405180021ca40008809000e02cc6f8805080a717c4458405180021cfc22e897d00a2007420c8029000220241f7882f07ce001c2548b79016629946958d1f0d5a06844a787f911aa30cc291829f0b2e23d426d890900c6055c1318a4c80a3000439f897d08ba001c40481d30051001e0008809000e1ca400280010166154c0e18a75001e01442f88adf04960a0414c87f902f6333434785cb15a2014c00e84191292253c12280650b36137441783e71499014e20b852507c501462a98001009b02cc0e18a75001e01044be404b80022522024c001105d010600080b303860c1c1778807005607cc0ed802c800f000439480011012001c00080410e7d011e0078303100d01060008041100e02cc63080458606003a021c001016617c43018c6e808300040598c610be2153c25786190c06003c01bc2eb005900d627a8bd4805b0004401400780021cfc404845d12fa0fbc003802d13fe20bc40283e707fe1db45088035060a1d6a01ac02500022e1c06d80b313de0a6c0ce8a7b145e01b40568a210526258446a88f5006e02bc48484c102b63602016c0010e7e001c5c38bd700e227bc014c305001d001e18280010ff20fbc003875b105e20141f383ff0ee2398c3d6894900520bcc401402981b600040598a2b0926181460e894f11aa19ac0b88390800f00041f7800f105e0bcc003400f80021d6a003c00117ae00143fc8007001e00565ea83db16dd003e20b80010496095c007883d0a922102007c0011496200c4a4805f0b460eea003c00101660fcc20b80db02a605c446a8a2f018230741ad8011091e001c14885bf00b604a409884d30d4631942f98a33079e0c8c1c782b0800f0004059835b07aa0f2c35184d3025604c402d8577038a086c15f831d17d60ac2002c0011009000e1c783ce80030004435800f000600142ab800100a21ae400388630d9e15142c6881b07ce00543a7802d005221a42538e0500020144001867b0cde21c42ca887280531a140bc85bb0faa1dcc53f8ad707ed005600080030a8a206c02880190622005443888550ace16dc6d787d4800f000400780030726001c43480590b3a00a4176874e805300041c983f3000a001c434841d103601441ec8003094e0064717887110e615942c58ce6800f003c001800500020144014874f0d0a05e40168007103612ac017833705da1672016c0030aae) (ReplayFast.packedGroup 5 0x2e00280010ff2000c00485570166070c56f85f1199a001c2d7841707e6002c007800d009212ac0178c9700862c243168535005a03dc35982a3013a044c060801185da201a006c4170016003c0bd843b000600242ab80010166070c56f824b0be2333432f80230021002e00380030012155c00080b303862b7c12585f1199a197c00c831100aa003400588070076159c0bb8d1880130004394800112fa000c0048013000a29e440380330002000c009800514f2201c0138295002d004e0018027000e000433f8013003a1064612882f12be092c00a8807002f000c0008b07006900560038013003a00040018419184a20bc33f895f0496009c05981c3149e1fc400781db05de200a009c003004e0fcc03889ab005a004c177800e8027000c0008a85052a000405981c30fe2007c01383f300e226ac20b819d144228bc0538a7c801300044be8003000e1fe40048013003a1064421882f002a003c340830717de201c0a9803e802b00040018843105e001c05981c300ae00a44af824b04d62b7c484852d1592030c545401380021fe4000897d0012004c00183f3083a01244038307001e005c21d8015000225f40048013100e0c1c007815d009a01ec61c8030802f000c00080b30386001c125826b04be2b7c005804b0a5a14ac1ac8a8b043631ec64080c30402045c1588beb0795004e0018007095200ac06d805713f203d4007804b02a6062434082730b1e013466885ba801300044be8007000a19fc004880702ee005c00e823b1292004c0078273172201ac3ea40138006001c00085af0652004c07c803585ea200a00bc005000225f40048807002e00ce183800e802f10ec002800112fa002440381770166000c0e18017002a01242ac802f15b600c617a802c802f000c00080b30386001c2d7824b04d6097c56f800b009614b429583591516086c64080c30402045c090832b0d5d0026003867f000202cc00181c30056002400e8419045620bc4af824b04be07b40ec8948801300040018007087627e4025825f0012003c0bd8015009215640204009800e000c4fc804b04be19fc2c785bb0faa2af421d8001005602cc51788d502e200e400a85f9009201340c38312800700043948003000e000439f8009003a106400b87f908de10244178031001e00cc32f86810cde19ec4be894f02662582019c26f12bd00c60008419002e1fe4204882f08de007400381a300522c7c484826512bd005e0008419003a001c00b865f0052003c340866f12fa253c253837c8053197c0038001016606b44b086730cc625f4055894e802f001c13880010b1a16ec3ea87cf157a1c6c06a8949002e)) (q (ReplayFast.packedGroup 3 0x7cc010801b15be0a540078adb01022b6420885f1199a001c2d7841707c600b456885870d0e16a400880f1095e1864050849908b10016000872900021fe400180090aae02cc0e18adf049617c4666865f000e00142538de90d3a295400785f5093a180c20e800b082e0036012801c8017000c0048557000202cc0e18adf049617c4666865f000e16bc01683e315a2158c2c385bd040e09d410b87cf0f96012c16087450e6a163c1b989c9039e0aa415882d30452018418582ed019a07fc39286ec800b00043fc80030012155c05981c315be092c2f88ccd0cbe001c002800b003a10642a2882f047a054c0bb80f1100d) (ReplayFast.packedGroup 1 0x60004433400380021ca400080b30006070c0048557000a104456f824b0be2333432f8007001a00040598003038600242ab8005004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45400 : (runProg 6 (evenMask 217) (s45400,get4 s45400 0) p45400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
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
  have Z4585 := (m.outerC [7, 22, 38] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z5070 := (m.outerC [13, 38, 41] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5245 := (m.outerC [14, 38, 50] (by decide))
  have Z5338 := (m.outerC [19, 26, 38] (by decide))
  have Z5641 := (m.outerC [22, 37, 41] (by decide))
  have Z5654 := (m.outerC [22, 38, 50] (by decide))
  have Z5837 := (m.outerC [26, 37, 41] (by decide))
  have Z5924 := (m.outerC [28, 38, 41] (by decide))
  have Z6136 := (m.outerC [38, 41, 47] (by decide))
  have Z6164 := (m.outerC [38, 50, 62] (by decide))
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
  have Z6265 := (m.outerC [1, 28] (by decide))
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
  have Z6382 := (m.outerC [14, 61] (by decide))
  have Z6383 := (m.outerC [14, 62] (by decide))
  have Z6384 := (m.outerC [19, 21] (by decide))
  have Z6385 := (m.outerC [19, 22] (by decide))
  have Z6386 := (m.outerC [19, 25] (by decide))
  have Z6387 := (m.outerC [19, 26] (by decide))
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
  have Z6449 := (m.outerC [25, 62] (by decide))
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
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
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
  have Z6510 := (m.outerC [38, 41] (by decide))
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
  intro h3 h4 h5 h9 h28 h40 h44 h45 h52 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1413 28)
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
  have good : Claims4 f s45400 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1070,(R (R (R (R Z1863 u4 4) u40 40) u44 44) u52 52),Z3032⟩,⟨⟨(R Z350 u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1234,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3282⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(R u28 Z1429 28),Z2435,Z3455⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1584,(R u114 Z2778 114),Z3672⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z4190 u66 66) u115 115),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1146,(R u37 Z1931 37),Z3109⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1250,(R u107 (R u105 Z2212 105) 107),Z3304⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1510,Z2485,Z3515⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1608,Z2822,Z3750⟩⟩,⟨⟨⟨Z262,(R Z5837 u106 106),Z262,Z262⟩,Z1195,(R u37 Z1990 37),Z3210⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,(R Z1355 u92 92),Z2345,Z3331⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1536,(R u49 Z2586 49),Z3553⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6510 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1653,Z2871,Z3791⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1212,Z2064,Z3265⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,(R Z1411 u92 92),Z2392,Z3393⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1560,(R Z2679 u115 115),Z3619⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,(R u114 Z1769 114),Z2946,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4055 u66 66) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1111,Z1885,Z3052⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,Z1238,(R u41 Z2125 41),Z3292⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,(R u28 Z1433 28),(R (R Z2456 u40 40) u44 44),Z3465⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1590,Z2787,Z3679⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R Z4221 u66 66) u115 115),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1170,(R Z1950 u40 40),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1254,(R u107 Z2256 107),Z3308⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1521,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3527⟩,⟨⟨Z828,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z828,Z828⟩,Z1615,(R (R Z2835 u115 115) u117 117),Z3759⟩⟩,⟨⟨⟨Z266,(R Z6198 u106 106),Z266,Z266⟩,Z1200,(R Z2002 u40 40),Z3235⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,(R Z1359 u92 92),(R Z2353 u45 45),Z3335⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1545,(R u49 Z2590 49),Z3591⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1671,Z2875,Z3817⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1216,Z2068,Z3269⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R u28 Z1417 28),(R (R Z2408 u43 43) u45 45),Z3399⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1564,Z2750,Z3651⟩,⟨⟨(R (R Z1012 u4 4) u52 52),(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,(R (R (R Z1806 u3 3) u33 33) u43 43),Z2965,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z4106 u66 66) u115 115),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1118,Z1889,Z3083⟩,⟨⟨(R (R Z379 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,Z1242,(R u107 (R u105 Z2198 105) 107),Z3296⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1491,(R (R Z2460 u40 40) u44 44),Z3498⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1600,Z2795,Z3686⟩⟩,⟨⟨⟨Z184,Z4585,Z184,Z184⟩,Z1175,(R u101 Z1954 101),Z3182⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2268,Z3313⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1528,(R u114 (R u113 Z2552 113) 114),Z3533⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1620,Z2855,Z3763⟩⟩,⟨⟨⟨Z288,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z288,Z288⟩,Z1204,(R u101 Z2007 101),Z3245⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,(R u28 Z1370 28),Z2375,Z3339⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1549,(R u114 Z2666 114),Z3601⟩,⟨⟨(R Z957 u3 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),(R Z957 u3 3),(R Z957 u3 3)⟩,Z1675,Z2885,Z3829⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1220,Z2072,Z3274⟩,⟨⟨(R Z614 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u28 Z1421 28),Z2416,Z3428⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1576,(R (R Z2759 u50 50) u53 53),Z3656⟩,⟨⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,(R u107 (R u67 Z1819 67) 107),(R u114 Z2987 114),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z4160 u66 66) u115 115),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1142,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),(R Z3102 u92 92)⟩,⟨⟨Z392,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z392,Z392⟩,Z1246,(R u107 (R u105 Z2208 105) 107),Z3300⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z709,Z709⟩,Z1504,Z2475,Z3509⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1604,Z2805,Z3710⟩⟩,⟨⟨⟨Z258,(R Z5245 u115 115),Z258,Z258⟩,Z1185,Z1976,Z3206⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z476,Z476⟩,(R u28 Z1320 28),Z2341,Z3321⟩,⟨⟨Z739,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z739,Z739⟩,Z1532,(R u114 (R u113 Z2556 113) 114),Z3539⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,(R u28 Z1636 28),(R Z2864 u40 40),Z3773⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1208,Z2028,Z3260⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,(R Z1407 u92 92),(R (R Z2380 u106 106) u109 109),Z3382⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1556,(R u114 Z2670 114),Z3615⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1742,Z2889,Z3842⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1230,Z2076,Z3278⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z618,Z618⟩,(R u28 Z1425 28),(R u107 Z2426 107),Z3439⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1580,Z2774,Z3663⟩,⟨Z1042,(R (R (R Z1859 u4 4) u40 40) u44 44),Z3006,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R Z3995 u66 66) u115 115),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1881,(R u107 Z3035 107)⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1235,(R u41 Z2122 41),Z3283⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(R u28 Z1430 28),Z2439,Z3456⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1586,(R u114 Z2779 114),Z3674⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z4191 u66 66),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1147,(R u37 Z1932 37),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,Z1251,(R u107 Z2221 107),Z3305⟩,⟨⟨Z716,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z716,Z716⟩,Z1511,Z2486,Z3517⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1612,Z2823,Z3752⟩⟩,⟨⟨⟨Z263,(R Z5924 u106 106),Z263,Z263⟩,Z1197,(R u37 Z1991 37),Z3225⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,(R Z1356 u92 92),Z2346,Z3332⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1537,(R u49 Z2587 49),Z3566⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1660,Z2872,Z3810⟩⟩,⟨⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R (R Z6268 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,Z1213,Z2065,Z3266⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u28 Z1414 28),Z2402,Z3394⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1561,Z2734,Z3620⟩,⟨⟨Z990,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z990,Z990⟩,(R (R (R Z1779 u66 66) u97 97) u106 106),Z2958,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4073 u66 66) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1115,Z1886,(R u28 Z3059 28)⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,Z1239,(R u41 Z2127 41),Z3293⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1466,(R (R Z2457 u40 40) u44 44),Z3488⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1591,Z2792,Z3680⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z4222 u66 66) u115 115),(R u67 Z175 67),(R u67 Z175 67)⟩,Z1171,(R u101 Z1951 101),Z3158⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,(R (R Z1278 u9 9) u57 57),(R u107 Z2257 107),Z3309⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1522,(R u114 (R u113 Z2549 113) 114),Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1616,(R (R Z2836 u115 115) u117 117),Z3760⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,Z1201,(R u101 Z2004 101),Z3236⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,Z1360,Z2369,Z3336⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1546,(R u49 Z2591 49),Z3593⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z943,Z943⟩,(R Z1672 u92 92),Z2881,Z3826⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1217,Z2069,Z3270⟩,⟨⟨Z606,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z606,Z606⟩,(R u28 Z1418 28),(R u107 Z2413 107),Z3422⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1565,Z2754,Z3652⟩,⟨⟨Z1022,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1022,Z1022⟩,(R (R (R Z1810 u3 3) u33 33) u43 43),(R (R Z2968 u50 50) u57 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z4121 u66 66) u115 115),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1129,(R u37 Z1892 37),Z3099⟩,⟨⟨Z382,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z382,Z382⟩,Z1243,(R u107 (R u105 Z2199 105) 107),Z3297⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z702,Z702⟩,Z1492,(R (R Z2461 u40 40) u44 44),Z3505⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1601,Z2796,Z3701⟩⟩,⟨⟨⟨Z187,(R Z4674 u115 115),Z187,Z187⟩,Z1181,(R u101 Z1955 101),Z3184⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z473,Z473⟩,Z1307,(R Z2275 u106 106),Z3314⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z724,Z724⟩,Z1529,(R u114 (R u113 Z2553 113) 114),Z3534⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (R Z6501 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1625,(R (R Z2861 u40 40) u52 52),Z3764⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,Z1205,(R u101 Z2015 101),Z3252⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1386,(R (R Z2376 u106 106) u109 109),Z3341⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1550,(R u114 Z2667 114),Z3604⟩,⟨⟨(R Z960 u3 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z960 u3 3),(R Z960 u3 3)⟩,(R Z1676 u92 92),Z2886,Z3830⟩⟩,⟨⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1221,Z2073,Z3275⟩,⟨⟨(R Z615 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u28 Z1422 28),Z2417,Z3434⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1577,(R u114 Z2771 114),Z3658⟩,⟨⟨(R Z1039 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u107 (R u67 Z1828 67) 107),(R u114 Z2990 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z4171 u66 66) u115 115),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1143,Z1924,(R Z3103 u92 92)⟩,⟨⟨Z393,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z393,Z393⟩,Z1247,(R u107 (R u105 Z2209 105) 107),Z3301⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1505,Z2482,Z3510⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1605,Z2806,Z3712⟩⟩,⟨⟨⟨Z259,Z5338,Z259,Z259⟩,Z1187,Z1977,Z3207⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,Z1325,Z2342,Z3327⟩,⟨⟨Z741,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z741,Z741⟩,Z1533,(R u114 (R u113 Z2557 113) 114),Z3540⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,(R u28 Z1637 28),(R (R Z2865 u40 40) u52 52),Z3774⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1209,Z2061,Z3261⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,(R Z1408 u92 92),Z2382,Z3385⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1557,Z2671,Z3616⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1744,Z2890,Z3845⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1231,Z2077,Z3279⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,(R u28 Z1426 28),(R u107 Z2427 107),Z3445⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z797,Z797⟩,Z1581,Z2775,Z3665⟩,⟨Z1044,(R (R (R Z1860 u4 4) u40 40) u52 52),Z3008,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4016 u66 66) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1882,(R u107 Z3044 107)⟩,⟨⟨Z361,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z361,Z361⟩,Z1236,(R u41 Z2123 41),Z3284⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,(R u28 Z1431 28),Z2445,Z3458⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1588,Z2780,Z3675⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R Z4198 u66 66) u106 106) u115 115),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1148,(R u37 Z1933 37),Z3135⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,Z1252,(R u107 Z2254 107),Z3306⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z717,Z717⟩,Z1519,Z2487,Z3519⟩,⟨⟨Z824,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z824,Z824⟩,Z1613,Z2833,Z3756⟩⟩,⟨⟨⟨Z264,(R Z6136 u106 106),Z264,Z264⟩,Z1198,(R u37 Z1992 37),Z3232⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(R Z1357 u92 92),Z2347,Z3333⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1539,(R u49 Z2588 49),Z3575⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1665,Z2873,Z3813⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,Z1214,Z2066,Z3267⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,(R u28 Z1415 28),(R (R Z2404 u43 43) u45 45),Z3395⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z786,Z786⟩,Z1562,Z2748,Z3645⟩,⟨⟨(R u28 Z994 28),(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u28 Z994 28),(R u28 Z994 28)⟩,Z1784,Z2959,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4085 u66 66),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1116,Z1887,(R u28 Z3065 28)⟩,⟨⟨(R Z377 u40 40),(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z377 u40 40),(R Z377 u40 40)⟩,Z1240,(R Z2143 u44 44),Z3294⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z694,Z694⟩,Z1487,(R Z2458 u44 44),Z3491⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1592,Z2793,Z3683⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R Z4223 u66 66) u115 115),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1172,(R u101 Z1952 101),Z3178⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,Z1281,(R u107 Z2258 107),Z3310⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1526,(R u114 (R u113 Z2550 113) 114),Z3530⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1617,(R (R Z2839 u115 115) u117 117),Z3761⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1202,(R u101 Z2005 101),Z3242⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,(R u28 Z1366 28),Z2370,Z3337⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z773,Z773⟩,Z1547,(R Z2600 u52 52),Z3594⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,(R Z1673 u92 92),Z2882,Z3827⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1218,Z2070,Z3272⟩,⟨⟨(R Z612 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 Z1419 28),(R u107 Z2414 107),Z3424⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1572,(R (R Z2756 u50 50) u53 53),Z3653⟩,⟨⟨(R Z1036 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u107 Z1815 107),(R u114 Z2983 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z4135 u66 66) u115 115),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1132,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R Z3100 u92 92)⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1244,(R u107 (R u105 Z2200 105) 107),Z3298⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1495,Z2471,Z3506⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1602,Z2797,Z3704⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5070 u106 106),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1182,(R u101 Z1957 101),Z3187⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,(R u28 Z1318 28),Z2329,Z3317⟩,⟨⟨Z735,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z735,Z735⟩,Z1530,(R u114 (R u113 Z2554 113) 114),Z3536⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,(R u28 Z1626 28),(R Z2862 u52 52),Z3765⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,Z1206,(R u101 Z2017 101),Z3255⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z544,Z544⟩,Z1401,(R (R Z2377 u106 106) u109 109),Z3372⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1552,(R u114 Z2668 114),Z3613⟩,⟨⟨(R Z962 u3 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z962 u3 3),(R Z962 u3 3)⟩,(R Z1677 u92 92),Z2887,Z3831⟩⟩,⟨⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,Z1228,Z2074,Z3276⟩,⟨⟨(R Z616 u92 92),(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u28 Z1423 28),Z2418,Z3436⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1578,(R u114 Z2772 114),Z3660⟩,⟨⟨(R Z1040 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1837,Z2999,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z4181 u66 66) u115 115),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1144,(R u37 Z1929 37),(R Z3104 u92 92)⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,Z1248,(R u107 (R u105 Z2210 105) 107),Z3302⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1506,Z2483,Z3512⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1606,Z2807,Z3715⟩⟩,⟨⟨⟨Z260,(R Z5641 u106 106),Z260,Z260⟩,Z1189,(R u37 Z1988 37),Z3208⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1332,Z2343,Z3328⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z742,Z742⟩,Z1534,(R u114 (R u113 Z2558 113) 114),Z3542⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u28 Z1643 28),(R (R Z2866 u40 40) u52 52),Z3784⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6265 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1210,Z2062,Z3262⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1409 u92 92),Z2390,Z3390⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1558,Z2672,Z3617⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1746,Z2891,Z3849⟩⟩,⟨⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1232,Z2081,Z3280⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,(R u28 Z1427 28),Z2428,Z3452⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1582,Z2776,Z3668⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R (R Z1861 u4 4) u44 44) u52 52),Z3017,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4036 u66 66) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1095,Z1884,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z367,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z367,Z367⟩,Z1237,(R u41 Z2124 41),Z3291⟩,⟨⟨Z680,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z680,Z680⟩,(R u28 Z1432 28),Z2451,Z3460⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1589,(R Z2784 u117 117),Z3677⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R Z4211 u66 66) u115 115),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1169,(R u37 Z1934 37),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1253,(R u107 Z2255 107),Z3307⟩,⟨⟨Z718,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z718,Z718⟩,Z1520,(R u49 Z2498 49),Z3521⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z827,Z827⟩,Z1614,(R (R Z2834 u115 115) u117 117),Z3758⟩⟩,⟨⟨⟨Z265,(R Z6164 u115 115),Z265,Z265⟩,Z1199,(R u37 Z1993 37),Z3233⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,Z1358,Z2348,Z3334⟩,⟨⟨Z758,(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z758,Z758⟩,Z1541,(R u49 Z2589 49),Z3589⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1667,Z2874,Z3816⟩⟩,⟨⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z320,Z320⟩,Z1215,Z2067,Z3268⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,(R u28 Z1416 28),(R (R Z2405 u43 43) u45 45),Z3397⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1563,Z2749,Z3649⟩,⟨⟨(R u28 Z1000 28),(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z1790,Z2962,Z3861⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R (R Z4090 u66 66) u115 115),(R Z61 u4 4),(R Z61 u4 4)⟩,Z1117,Z1888,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,Z1241,(R u107 (R u105 Z2197 105) 107),Z3295⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1489,(R Z2459 u40 40),Z3496⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1599,Z2794,Z3684⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R Z4224 u66 66) u115 115),(R u67 Z177 67),(R u67 Z177 67)⟩,Z1173,(R u101 Z1953 101),Z3181⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u107 Z2259 107),Z3311⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1527,(R u114 (R u113 Z2551 113) 114),Z3531⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1618,Z2840,Z3762⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1203,(R u101 Z2006 101),Z3244⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,(R u28 Z1368 28),Z2371,Z3338⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1548,(R u114 Z2665 114),Z3595⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z954,Z954⟩,(R Z1674 u92 92),Z2883,Z3828⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1219,Z2071,Z3273⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,(R u28 Z1420 28),(R u107 Z2415 107),Z3425⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1574,(R (R Z2757 u50 50) u53 53),Z3654⟩,⟨⟨(R Z1037 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u67 Z1817 67),Z2985,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z4148 u66 66) u115 115),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1136,(R u101 Z1908 101),(R Z3101 u92 92)⟩,⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z388,Z388⟩,Z1245,(R u107 (R u105 Z2207 105) 107),Z3299⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z708,Z708⟩,Z1503,Z2472,Z3508⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z817,Z817⟩,Z1603,Z2804,Z3708⟩⟩,⟨⟨⟨Z247,(R Z5074 u115 115),Z247,Z247⟩,Z1184,(R u101 Z1959 101),Z3205⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z475,Z475⟩,(R u28 Z1319 28),Z2340,Z3319⟩,⟨⟨Z737,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z737,Z737⟩,Z1531,(R u114 (R u113 Z2555 113) 114),Z3538⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z897,Z897⟩,(R u28 Z1631 28),(R (R Z2863 u40 40) u52 52),Z3769⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1207,(R u101 Z2019 101),Z3258⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1404,(R (R Z2378 u106 106) u109 109),Z3380⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1555,(R u114 Z2669 114),Z3614⟩,⟨⟨Z967,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1731,Z2888,Z3832⟩⟩,⟨⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,Z1229,Z2075,Z3277⟩,⟨⟨(R Z617 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u28 Z1424 28),(R u107 Z2425 107),Z3437⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1579,(R u114 Z2773 114),Z3661⟩,⟨⟨(R Z1041 u92 92),(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R (R (R Z1858 u40 40) u44 44) u52 52),Z3004,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4188 u66 66),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1145,(R u37 Z1930 37),Z3105⟩,⟨⟨Z397,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z397,Z397⟩,Z1249,(R u107 (R u105 Z2211 105) 107),Z3303⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,Z1507,Z2484,Z3514⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1607,Z2821,Z3742⟩⟩,⟨⟨⟨Z261,(R Z5654 u115 115),Z261,Z261⟩,Z1190,(R u37 Z1989 37),Z3209⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,(R Z1354 u92 92),Z2344,Z3330⟩,⟨⟨Z743,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z743,Z743⟩,Z1535,(R u114 Z2574 114),Z3543⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1649,Z2870,Z3789⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1211,Z2063,Z3264⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,(R Z1410 u92 92),Z2391,Z3392⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1559,Z2674,Z3618⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1749,Z2892,Z3854⟩⟩,⟨⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,Z1233,Z2082,Z3281⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,(R u28 Z1428 28),(R Z2432 u109 109),Z3454⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1583,(R u114 Z2777 114),Z3670⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R Z1862 u4 4) u40 40) u44 44) u52 52),(R u107 Z3031 107),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45400 ok45400)
