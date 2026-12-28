import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23824 : Store4 := (node (node (node (node (node (lf 7689) (lf 6767586187497616) (lf 16263713305) (lf 216337)) (node (lf 24334643861) (lf 16794286645) (lf 125673) (lf 218455)) (node (lf 4437324305) (lf 20746823) (lf 66707118) (lf 62971980)) (node (lf 24876765861) (lf 32405562001) (lf 34560400093) (lf 24876765861))) (node (node (lf 19149321) (lf 5588619561848556566) (lf 13043542605) (lf 218399)) (node (lf 9787172571328535) (lf 34006723245) (lf 29150759) (lf 215409)) (node (lf 21650815641) (lf 5912387943877871624) (lf 9023792654426288) (lf 21650815641)) (node (lf 5444221935647476750) (lf 30714437) (lf 17347441265) (lf 5444221935647476750))) (node (node (lf 10346576397) (lf 8739121705) (lf 114271) (lf 212277)) (node (lf 24870464137) (lf 25954184863) (lf 63296201) (lf 211867)) (node (lf 25946305169) (lf 20220429) (lf 126583) (lf 25946305169)) (node (lf 15183667759) (lf 31240791) (lf 34560932601) (lf 15183667759))) (node (node (lf 4902734447180520460) (lf 33468804777) (lf 115297) (lf 216393)) (node (lf 29577263764) (lf 25954187961) (lf 34020383405) (lf 45653038)) (node (lf 27021863) (lf 15192072783) (lf 6777925770117435448) (lf 27021863)) (node (lf 25950510761) (lf 111193) (lf 34557248193) (lf 25950510761)))) (node (node (node (lf 11791) (lf 47802547) (lf 33477209801) (lf 211225)) (node (lf 28501422229) (lf 16793233965) (lf 121541) (lf 215393)) (node (lf 13027786257) (lf 13847273031) (lf 6633282059200667696) (lf 55617614)) (node (lf 8175442375036068) (lf 32271082128) (lf 6886012573489609790) (lf 8175442375036068))) (node (node (lf 9808650761) (lf 8668436978551958) (lf 13043538461) (lf 214313)) (node (lf 28904865431) (lf 8740697655) (lf 119401) (lf 221553)) (node (lf 21650813585) (lf 7614145052117128) (lf 16808995413) (lf 21650813585)) (node (lf 31990046374) (lf 58045141) (lf 17347437121) (lf 31990046374))) (node (node (lf 6316368399) (lf 16255314473) (lf 17071128143) (lf 217399)) (node (lf 7612490269928596) (lf 34276212383) (lf 61182633) (lf 37788688)) (node (lf 84517) (lf 5984586550283110412) (lf 17076899415) (lf 84517)) (node (lf 15179471401) (lf 31239703) (lf 34560930497) (lf 15179471401))) (node (node (lf 28093784713) (lf 33470902965) (lf 6345578553394901024) (lf 221517)) (node (lf 5155429569598860302) (lf 9020487664496816) (lf 17075330663) (lf 47750198)) (node (lf 27029031) (lf 15187876425) (lf 6777925769845846072) (lf 27029031)) (node (lf 32397157039) (lf 16263720521) (lf 220075) (lf 32397157039)))) (node (node (node (lf 36375) (lf 5552520258781464596) (lf 33479307989) (lf 218393)) (node (lf 7390114327) (lf 25416264365) (lf 101029) (lf 221537)) (node (lf 13027785241) (lf 102599) (lf 32409246385) (lf 62971982)) (node (lf 8175442375035016) (lf 109141) (lf 34290392767) (lf 8175442375035016))) (node (node (lf 27022144137) (lf 7664855577) (lf 34016180949) (lf 215341)) (node (lf 7659074071) (lf 17062723127) (lf 16267923017) (lf 215971)) (node (lf 30241275537) (lf 8177645701662856) (lf 34022484693) (lf 30241275537)) (node (lf 90673) (lf 64338645) (lf 17346916929) (lf 90673))) (node (node (lf 20733455) (lf 16257413657) (lf 12773531167) (lf 215361)) (node (lf 7926987291) (lf 34275679903) (lf 33481396905) (lf 40934428)) (node (lf 45437605) (lf 29146703) (lf 34290921175) (lf 45437605)) (node (lf 8737018385) (lf 56995479) (lf 34560406257) (lf 8737018385))) (node (node (lf 27963499144) (lf 25952604825) (lf 34553051857) (lf 218447)) (node (lf 29846225055) (lf 9020487395008672) (lf 15195741743) (lf 50371648)) (node (lf 47799463) (lf 15187876369) (lf 8777846451450040) (lf 47799463)) (node (lf 32392960681) (lf 16265818709) (lf 213255) (lf 32392960681)))) (node (node (node (lf 6562313) (lf 8597930794895508) (lf 33477208729) (lf 218397)) (node (lf 11691373079) (lf 25953655453) (lf 27577927) (lf 219495)) (node (lf 8732815889) (lf 5911824443228325896) (lf 34557239985) (lf 19354131472)) (node (lf 31721609892) (lf 23374357) (lf 17347443321) (lf 31721609892))) (node (node (lf 26887663753) (lf 16257413687) (lf 33881701076) (lf 215343)) (node (lf 5047131659991002132) (lf 17062194719) (lf 16270021161) (lf 199555)) (node (lf 30241274521) (lf 28615245) (lf 66448085) (lf 30241274521)) (node (lf 8737021481) (lf 8600134121523348) (lf 17345864289) (lf 8737021481))) (node (node (lf 6585328143) (lf 25952612009) (lf 30257557151) (lf 222127)) (node (lf 29711743637) (lf 5769115597764849696) (lf 15195216429) (lf 44080168)) (node (lf 12341799) (lf 107089) (lf 34156162230) (lf 12341799)) (node (lf 23802501801) (lf 64859847) (lf 34560402113) (lf 23802501801))) (node (node (lf 76309) (lf 33604335282) (lf 9022690991124640) (lf 218453)) (node (lf 4437326361) (lf 55677125) (lf 17074789935) (lf 55617612)) (node (lf 5335924987307509768) (lf 15192072721) (lf 34291971771) (lf 5335924987307509768)) (node (lf 25950507665) (lf 16263719449) (lf 220423) (lf 25950507665))))) (node (node (node (node (lf 11785) (lf 8457467243090064) (lf 30255984329) (lf 218385)) (node (lf 28629611157) (lf 8740166173) (lf 119493) (lf 221527)) (node (lf 8732818969) (lf 13847269959) (lf 123505) (lf 65073228)) (node (lf 23800924809) (lf 32271082184) (lf 9024618093459644) (lf 23800924809))) (node (node (lf 19157513) (lf 33199842967) (lf 16802691669) (lf 198949)) (node (lf 24603603607) (lf 34006723229) (lf 31247943) (lf 216433)) (node (lf 21650815633) (lf 28104297097) (lf 9023792653377712) (lf 21650815633)) (node (lf 5444222897855679502) (lf 22317589) (lf 17347441249) (lf 5444222897855679502))) (node (node (lf 8135183) (lf 8739121689) (lf 13044067919) (lf 217397)) (node (lf 24872563337) (lf 34276212407) (lf 63296169) (lf 215423)) (node (lf 30241272465) (lf 28621389) (lf 17077431911) (lf 30241272465)) (node (lf 15179472401) (lf 23375383) (lf 34560932593) (lf 15179472401))) (node (node (lf 4902734447180520456) (lf 33468804761) (lf 17339563553) (lf 218441)) (node (lf 12759350807) (lf 34544647869) (lf 66443949) (lf 47224884)) (node (lf 14442023) (lf 13040393745) (lf 6777925770117427256) (lf 14442023)) (node (lf 23802499729) (lf 13042495049) (lf 213919) (lf 23802499729)))) (node (node (node (lf 19983) (lf 48852147) (lf 29181711001) (lf 213273)) (node (lf 28501424277) (lf 16793229853) (lf 121509) (lf 217441)) (node (lf 13036175903) (lf 22847047) (lf 6633810031209914416) (lf 56142926)) (node (lf 8174891678910600) (lf 44629) (lf 34560929503) (lf 8174891678910600))) (node (node (lf 22722978441) (lf 94777) (lf 16801638989) (lf 216361)) (node (lf 28770381975) (lf 8740697647) (lf 16270021223) (lf 211321)) (node (lf 25946308249) (lf 8177095005538440) (lf 16271059509) (lf 25946308249)) (node (lf 31993716911) (lf 56994501) (lf 17347428929) (lf 31993716911))) (node (node (lf 10615529999) (lf 16255314457) (lf 13044063775) (lf 219447)) (node (lf 7612489329617032) (lf 25683648159) (lf 33483510473) (lf 39884824)) (node (lf 7125357093) (lf 24945231) (lf 17076899383) (lf 7125357093)) (node (lf 8737020433) (lf 6165082517614136342) (lf 34560926433) (lf 8737020433))) (node (node (lf 28097987217) (lf 24877814425) (lf 6345578553394896928) (lf 210255)) (node (lf 25543392918) (lf 9020487664496800) (lf 15195754063) (lf 48797754)) (node (lf 24607806119) (lf 10891858449) (lf 9024343486091480) (lf 24607806119)) (node (lf 32392961681) (lf 11968221721) (lf 222127) (lf 32392961681)))) (node (node (node (lf 36391) (lf 24877812373) (lf 30255983257) (lf 220441)) (node (lf 11685081623) (lf 25953659565) (lf 16799288625316) (lf 210279)) (node (lf 8732817937) (lf 109767) (lf 34557255377) (lf 65073230)) (node (lf 7931189803) (lf 24425045) (lf 9024756338244798) (lf 7931189803))) (node (node (lf 22588498057) (lf 16255315509) (lf 30257031837) (lf 216365)) (node (lf 11960336921) (lf 8740691487) (lf 16267922985) (lf 217465)) (node (lf 30249665183) (lf 40525) (lf 65399509) (lf 30249665183)) (node (lf 8737021485) (lf 58043029) (lf 17346912865) (lf 8737021485))) (node (node (lf 10615537167) (lf 16255308313) (lf 17070599711) (lf 217409)) (node (lf 5119330266396242956) (lf 98881) (lf 121453) (lf 41457694)) (node (lf 47534757) (lf 24944143) (lf 34290921143) (lf 47534757)) (node (lf 15183667753) (lf 58568391) (lf 34560406241) (lf 15183667753))) (node (node (lf 27963506833) (lf 33470902953) (lf 30257029793) (lf 221519)) (node (lf 15281267228310) (lf 100933) (lf 17074802255) (lf 52467784)) (node (lf 86569) (lf 15192072777) (lf 9024343482937528) (lf 86569)) (node (lf 25950509713) (lf 13042493977) (lf 214279) (lf 25950509713)))) (node (node (node (lf 10756617) (lf 93751) (lf 33479307929) (lf 210207)) (node (lf 14433815) (lf 34007775917) (lf 27577895) (lf 221543)) (node (lf 13027783185) (lf 5912387393181747208) (lf 9023792654438608) (lf 20427873304)) (node (lf 31724757165) (lf 24422981) (lf 17347443313) (lf 31724757165))) (node (node (lf 6047408653) (lf 7664849433) (lf 30122813596) (lf 216367)) (node (lf 5047131659050690568) (lf 17062190623) (lf 15194165801) (lf 212349)) (node (lf 25946307217) (lf 21273101) (lf 66448053) (lf 25946307217)) (node (lf 6589010449) (lf 110167) (lf 17345864257) (lf 6589010449))) (node (node (lf 4901607445747996680) (lf 25952611993) (lf 34284617375) (lf 211273)) (node (lf 25274956436) (lf 5769115597764845600) (lf 16805829165) (lf 45127724)) (node (lf 13836767783) (lf 13040393801) (lf 17345867321) (lf 13836767783)) (node (lf 25950510765) (lf 56462999) (lf 34559353569) (lf 25950510765))) (node (node (lf 11416121877) (lf 96829) (lf 9022690990071968) (lf 210263)) (node (lf 4437326353) (lf 101959) (lf 34288819887) (lf 56142924)) (node (lf 5335924988247821320) (lf 32405562057) (lf 66713851) (lf 5335924988247821320)) (node (lf 32397157033) (lf 16265818697) (lf 211217) (lf 32397157033))))) (node (node (node (node (lf 19977) (lf 7933291059) (lf 33479307991) (lf 220433)) (node (lf 28635902613) (lf 16794286637) (lf 119461) (lf 211297)) (node (lf 13027786265) (lf 22843975) (lf 6633810031209926736) (lf 66123852)) (node (lf 24876765833) (lf 30119661712) (lf 130687) (lf 24876765833))) (node (node (lf 5509489161) (lf 33201942167) (lf 13043542557) (lf 211241)) (node (lf 28898570903) (lf 34006719133) (lf 31247911) (lf 218023)) (node (lf 25946308253) (lf 31327621769) (lf 9023792384942256) (lf 25946308253)) (node (lf 32128196263) (lf 30714389) (lf 17347441217) (lf 32128196263))) (node (node (lf 12329487) (lf 16257413685) (lf 17071128151) (lf 210231)) (node (lf 6484940155332744) (lf 25954180767) (lf 65393353) (lf 221567)) (node (lf 30249665177) (lf 24418829) (lf 16271593047) (lf 30249665177)) (node (lf 8737020457) (lf 31243863) (lf 34560930545) (lf 8737020457))) (node (node (lf 4902734447180519432) (lf 25952610985) (lf 6345578553394901072) (lf 212301)) (node (lf 12759350799) (lf 25954185889) (lf 33885903532) (lf 47225908)) (node (lf 13838868007) (lf 15187877393) (lf 6777679273082794040) (lf 13838868007)) (node (lf 32392961705) (lf 16265818711) (lf 215971) (lf 32392961705)))) (node (node (node (lf 36367) (lf 7664323093) (lf 33477209753) (lf 214297)) (node (lf 77335) (lf 25953662645) (lf 125637) (lf 218465)) (node (lf 4436800017) (lf 27041351) (lf 6633810031208865840) (lf 58769486)) (node (lf 8175441434724488) (lf 110293) (lf 34560929471) (lf 8175441434724488))) (node (node (lf 27017945737) (lf 8739122741) (lf 12504570397) (lf 219433)) (node (lf 78361) (lf 8740695599) (lf 15194181193) (lf 213369)) (node (lf 30241275545) (lf 8177644761352328) (lf 16807930421) (lf 30241275545)) (node (lf 16380783058598) (lf 64336597) (lf 17346916977) (lf 16380783058598))) (node (node (lf 12336655) (lf 8739115545) (lf 17071128095) (lf 211265)) (node (lf 7612490269928584) (lf 34275684015) (lf 33483510441) (lf 39885848)) (node (lf 39205230629) (lf 29139535) (lf 17076891191) (lf 39205230629)) (node (lf 15183667757) (lf 56995527) (lf 34560926401) (lf 15183667757))) (node (node (lf 23664337544) (lf 33468803753) (lf 6345578553393848352) (lf 215375)) (node (lf 29838360214) (lf 9020487664492704) (lf 15195754031) (lf 48798778)) (node (lf 45699239) (lf 15192072781) (lf 9024343486091448) (lf 45699239)) (node (lf 25950509737) (lf 16263720473) (lf 210183) (lf 25950509737)))) (node (node (node (lf 9223120956693512) (lf 8597930794902692) (lf 33477208777) (lf 212253)) (node (lf 14430743) (lf 25953659549) (lf 29151847) (lf 214375)) (node (lf 13027785233) (lf 102985) (lf 34557254353) (lf 66123854)) (node (lf 5408123594653059084) (lf 23374405) (lf 9024755801373886) (lf 5408123594653059084))) (node (node (lf 26883465353) (lf 8739122729) (lf 34016180893) (lf 210223)) (node (lf 5046004109876406280) (lf 17062723119) (lf 14119899689) (lf 219513)) (node (lf 21650289297) (lf 21273157) (lf 65399477) (lf 21650289297)) (node (lf 6589012497) (lf 55937685) (lf 17346912833) (lf 6589012497))) (node (node (lf 74257) (lf 25952612021) (lf 17070595615) (lf 219457)) (node (lf 5119330266396239884) (lf 5766898775895334944) (lf 16806894157) (lf 41458718)) (node (lf 47536805) (lf 29138447) (lf 33485074103) (lf 47536805)) (node (lf 15179469329) (lf 64863959) (lf 34560406209) (lf 15179469329))) (node (node (lf 14317315498632) (lf 33470902937) (lf 34553045665) (lf 211285)) (node (lf 29846224534) (lf 11428729413) (lf 17074802223) (lf 52468808)) (node (lf 5334235587691431944) (lf 13040390673) (lf 9024343214502072) (lf 5334235587691431944)) (node (lf 32397157037) (lf 16263719497) (lf 216327) (lf 32397157037)))) (node (node (node (lf 19145225) (lf 8470160919) (lf 33477202585) (lf 215327)) (node (lf 22822423) (lf 34007775901) (lf 31252071) (lf 211313)) (node (lf 13036175897) (lf 5912387942937561096) (lf 9023792654438576) (lf 26870324296)) (node (lf 31724755620) (lf 30718549) (lf 17347443297) (lf 31724755620))) (node (node (lf 10342375949) (lf 16255315497) (lf 33881701020) (lf 219439)) (node (lf 5047131659991002120) (lf 25954186911) (lf 16267907625) (lf 213919)) (node (lf 30241274513) (lf 24418885) (lf 34021419701) (lf 30241274513)) (node (lf 15179472425) (lf 24949335) (lf 17345856065) (lf 15179472425))) (node (node (lf 4902733345654839304) (lf 33470902967) (lf 34284088991) (lf 213321)) (node (lf 29569923732) (lf 5769115597763797024) (lf 66446061) (lf 45128748)) (node (lf 14438951) (lf 15187877449) (lf 16271069753) (lf 14438951)) (node (lf 23802501777) (lf 64859799) (lf 34559353537) (lf 23802501777))) (node (node (lf 11422413333) (lf 8740170285) (lf 9022690721636512) (lf 214359)) (node (lf 8732818973) (lf 11697689159) (lf 66707695) (lf 58769484)) (node (lf 5335924988247820296) (lf 30253879953) (lf 6849983639570143292) (lf 5335924988247820296)) (node (lf 32392958609) (lf 13042487833) (lf 213265) (lf 32392958609))))) (node (node (node (node (lf 36361) (lf 25146780339) (lf 30255984281) (lf 197911)) (node (lf 28635904661) (lf 16794286621) (lf 125677) (lf 213345)) (node (lf 8732818961) (lf 27038279) (lf 6633810031209926704) (lf 66649164)) (node (lf 6486041818646664) (lf 32267145360) (lf 17347427903) (lf 6486041818646664))) (node (node (lf 9804456457) (lf 8668436978558118) (lf 16802691661) (lf 213289)) (node (lf 28904862359) (lf 97855) (lf 6453313995429153830) (lf 219505)) (node (lf 30241275549) (lf 8177645701663940) (lf 125557) (lf 30241275549)) (node (lf 25547595430) (lf 6128983214411515924) (lf 17347437153) (lf 25547595430))) (node (node (lf 20718095) (lf 7664325145) (lf 13044067871) (lf 214327)) (node (lf 7610840062175368) (lf 34276212399) (lf 65393321) (lf 37787664)) (node (lf 30249665169) (lf 28613133) (lf 16271593015) (lf 30249665169)) (node (lf 6588486161) (lf 24948247) (lf 34560930529) (lf 6588486161))) (node (node (lf 23798817417) (lf 25952610969) (lf 6344487631432228896) (lf 215373)) (node (lf 12767216159) (lf 6803665794982048) (lf 122479) (lf 47749174)) (node (lf 27024935) (lf 13040392777) (lf 6777925770114281528) (lf 27024935)) (node (lf 25950510737) (lf 13042495001) (lf 218023) (lf 25950510737)))) (node (node (node (lf 19991) (lf 5552520258781471764) (lf 30255983305) (lf 217369)) (node (lf 8139287) (lf 25953662621) (lf 125605) (lf 220075)) (node (lf 8732817945) (lf 27045447) (lf 6633810030940430384) (lf 52302)) (node (lf 8175442375036040) (lf 109780) (lf 34560925375) (lf 8175442375036040))) (node (node (lf 27022140041) (lf 7664855593) (lf 16801634845) (lf 220457)) (node (lf 7656975893) (lf 8740695583) (lf 15194181161) (lf 214393)) (node (lf 25946308241) (lf 8177645701663880) (lf 66450165) (lf 25946308241)) (node (lf 31993716390) (lf 56994453) (lf 17346916961) (lf 31993716390))) (node (node (lf 20725263) (lf 16257413673) (lf 17070599759) (lf 213313)) (node (lf 7612490269927560) (lf 34275683999) (lf 32407655081) (lf 40933404)) (node (lf 24338846373) (lf 21274127) (lf 15998955063) (lf 24338846373)) (node (lf 15179471377) (lf 64860887) (lf 34560918209) (lf 15179471377))) (node (node (lf 27959304840) (lf 33468803737) (lf 6345578553125412896) (lf 216399)) (node (lf 15281267228310) (lf 9020487663444128) (lf 17075330639) (lf 50370624)) (node (lf 47796391) (lf 13040392721) (lf 9024343486083256) (lf 47796391)) (node (lf 23801975441) (lf 13042494025) (lf 211867) (lf 23801975441)))) (node (node (node (lf 70153) (lf 8597655513548948) (lf 29181186713) (lf 217373)) (node (lf 22819351) (lf 34007775925) (lf 31248999) (lf 216423)) (node (lf 13036175901) (lf 5912387943877872708) (lf 34557254321) (lf 66649166)) (node (lf 25279158948) (lf 30716501) (lf 131713) (lf 25279158948))) (node (node (lf 26887659657) (lf 8739122713) (lf 34015128221) (lf 213295)) (node (lf 5047130009783248904) (lf 17062723103) (lf 16270021193) (lf 221561)) (node (lf 25946307225) (lf 24420941) (lf 33484548789) (lf 25946307225)) (node (lf 15179472429) (lf 64334485) (lf 17346904641) (lf 15179472429))) (node (node (lf 4433649165) (lf 33468804789) (lf 34284617431) (lf 220481)) (node (lf 29704403605) (lf 5769115597764849712) (lf 16806894125) (lf 44079144)) (node (lf 85543) (lf 6020685853485730830) (lf 34290380471) (lf 85543)) (node (lf 15183667729) (lf 58568343) (lf 34560402145) (lf 15183667729))) (node (node (lf 14317315498632) (lf 33468797593) (lf 9022690991124688) (lf 212309)) (node (lf 82465) (lf 55939781) (lf 14925209135) (lf 40012)) (node (lf 5335924437551695880) (lf 15187874321) (lf 17078482491) (lf 5335924437551695880)) (node (lf 32392960657) (lf 11967697433) (lf 218375) (lf 32392960657)))) (node (node (node (lf 10760713) (lf 5588619561984085014) (lf 113245) (lf 217375)) (node (lf 22834711) (lf 25414687389) (lf 29150791) (lf 213361)) (node (lf 13036175889) (lf 5912387943877872648) (lf 8495820645179568) (lf 13036175889)) (node (lf 16243075668644) (lf 24422933) (lf 17347443265) (lf 16243075668644))) (node (node (lf 10346570253) (lf 16255315481) (lf 33880909980) (lf 220463)) (node (lf 5047131659991001096) (lf 25954184879) (lf 65397481) (lf 210303)) (node (lf 30249665181) (lf 28613189) (lf 64334517) (lf 30249665181)) (node (lf 8737021457) (lf 23375431) (lf 17343758913) (lf 8737021457))) (node (node (lf 4902734445166467080) (lf 24878338713) (lf 34150137558) (lf 214345)) (node (lf 29577265309) (lf 5769115597495361568) (lf 63298221) (lf 45652014)) (node (lf 13838864935) (lf 10892382737) (lf 6777925770117435480) (lf 13838864935)) (node (lf 32392961709) (lf 8670640305179798) (lf 34559345345) (lf 32392961709))) (node (node (lf 11422415381) (lf 8740170269) (lf 121577) (lf 217431)) (node (lf 13027786269) (lf 13845172807) (lf 63037102) (lf 52300)) (node (lf 24874667657) (lf 32401363601) (lf 6849983638762731580) (lf 24874667657)) (node (lf 32397157009) (lf 16265818649) (lf 215313) (lf 32397157009))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44dcbba29251332a88a5e2b547bf2ab87bd44bc4ea2ee897e2b9512b09b810206441e722e8592079512726183f60c4512316081e5447ca6a249511b3ba8ae5445c97e444c8122b947bf20388ae1ef510f16781e5077c58205181dd16cc56211685b1442c6ce08b90f5416d05a03251072ed897e292433f271833d440cb7e08f90ff287868e03250c725a90c53abcd823ab50fb2e289f628e50f7235877a23750f3190877e18d50ef26183e20c850130b0838e0bd4f273c988d518bc642003862d355d01218f4abf1fa8d3a32d8d56286893e24e862e1d08abd43acea20bb50e7381866638950e33748666373480b2aa8ae620288121c250df2aa8ae5427c60242750db2aa90d72068ae5434c7221c750cf2ee8ad933dc79633d88d1340cd021e54e9f2228e9e2364c8f323843d42cce7e0324fbb1e588da33dcfba33d503310f894e42c8c9130dc21630d88d940bc7962c4902e33e4f473428d3a2328686282409702583861ab90322864d272538ace3d18d25049c2060498ea5432cd6234488dd431c60618f50c339288cd3a9c17a1e58ea630450bf0bd8ea218f50bb2de8acd19ac66a18f50b71e5894e33f90b33528d2d42bc9ea2c44f7326a884e3dc50432a49041320cc8218f418b051818942ac38a14285bd429c3c60364f273c985b93a0ccaa16e4c8f3238e8216a4f6f3db8a15428c08a031509f023803a1ab863e3358d8232d433f14d833d398c0ca306ce623064c2b30a81a930dcc36074509b00081d1425c3f6178509314b85e13b5c60a18e44ff0a380eb0fc80e9108c4223b58c1507ec1fa13f85bd423cd42284508b3528cc1341d05e05f4bd71e58bd6341508702380c5420c23205e507f0dd8ec941ecd1e30849df2d489de286507716285dd41cc38602480c535ec69235e8cb93acceb2330506f2ed8ad5408c02a4088cb541acc1e05a50672ef84ba2b75063189864d417c5ba3a08c19416c6922fe8d7b35e8cc93c0c29613e8421314cf023144f5332a8c3206a4d6f35b8f5216f4f0718d8c833c18a19313cc8235e8c4d3adceb60bd50573528c55414c2920bb504f329893a3fd504b3db8a1935fca9635f4bdf2f78d262535027253902628250471b089d640a4f1319c8a1935fcb122868f1235f5043274902940fc55e11c85b940ecba621a88f940dc0ca2bf8bfa35dcd7a35d50333c48cd52f6cbda00a4ec702181d23b180c53b6ceda10f4f8f0b4855e10f8f8e074502f3588d8540ac94e28690273c48d252fbcbee0bd50233608bd9407c2f6406c94e3128d823494bef3168bd300a8bd22fb501700a8ec2031501339980c9326cb123938c9933bcc5233b8329403c18a1d78199402cace1e288d9401c756195500332885ad3ffc4da0a783213fecd663fdcd462864ff30a88db93fbc9563874feb3ec8ad13f9ca6a2ba4fe32528acd3f7c2a63724fdb2aa8ae13ebce4a18b4bcb2f28c193c3cfae3c34fd72ec8a493f4ce962364fcf0a98dc53f2c9221954fc729887713f0cbaa3efca5e2ba4c3730d8fbb3608d093edcb2e23d4c8b35e8d3d113cd82322440f103844d33bcd623184c432f48c412f1cbc633b874d3eccbd635b4faf20688321c74fab13b81992b0cac224e8a191e6c656198879a1894c332f48c313e9c3c60b583153b7cede16c4fa329587363e7cad23d688dd3e6cf7e2874f972b38f933088d1e35a4c073018d1e3534f8f30e8f8b3588c8d3e1cbd23014f833548a193dfcf1e3504f7b2de8ad13ddc98e0c84f732378a1e3dbcd16351cd4a3514c771f88b72237873a2b44bcf2f38c7531acd8231a4f6b1618451362cbd63624f670a08ef13d8cb7a15985b93d7c28a12d81993d6cf1e3444d5b35d8d7a3564f57201881e1c74f532f58cad3d3c81620b871d3d2c7ca2dc8ea9354cbd63544f473608d55241c9061944f431498431241c9061974f3f18986513cec43e2f48c953cdc55e2df85b93ccca8e2b34f2f20388261c74f2b1d28ad13c9ccaa3c8cd1e3464b072978b053c7cd623574edb16e8eda3224f1b06787a20624f0f0428f0d3c5cc6a3c4cd8234e4f0f137819d3c2c2ba04a82f205d8e3f38f8c553c1ccbe3c0cd623504eff0fd831d3bec53e0cb4ef729f82a610c4ef320684ea0664eef3608c353bac822202871d3b9c81220a871d3b8c02a02d8ec33b08bd93b7cc363b6cd823264ed735e8c813b4c98e3b3ca6a2b84ecb03186ae2fd8d823354ec730d8ec33608bf53afc8861b188da3aece7e0314eb73158eb33528d653abccf61e54eab2b387963558ea73608cf53a8cc5a331cd1e3314e9f3948b113a6cc5e2358e972f58d213a4ce5e0314e8f2e18a35300cd4a3004c2b30a8d7a3434e8b14b8bb22c14e8716e8c523a0cd623284e7f3008d4a3454e7b2f48d1a39dc8d21a588dd39cc22e12785bd39bc0c6399863539ac0c6399ccbe398cd622ff4e5f2ff8e5b3588c51395cd7a30a4e533428e4f3608d7d319cbce3194e4b3448e473588cbd390ccc238fcd4a3074df31998df1) (ReplayFast.packedGroup 6 0x1c58e1645c8aea3748a6a04a8cc23724f9f1f88f9d48ec3a60bd4877262887548dc8de392910148cc47634d517b25f83fa13b832245e819548bc3620f582f60ad8dc13e7c7361d08f9d44ccb2e2db8b5638a913238b522b2a88ad5489c0f2065818e137826a37280fe36852230ff9135487cb7a1f8873e1d288de3d68f79447c2a6447521b39782f5485c4ea37852133999101483c3fe09d80e547dc0f647d91e1482cdee1b88d91481cdee1b58d91480cdee1b78d9147fc28e2ef88f947eccae38e51f72f18c1547cc7f247851ef3ba91d947acbb638851e72ff80c5478c0f605f51df25c8b7228251db1398bbe2b951b72de88dd46ac49e3de4b632d88ad1466c4de2068add463c992018865945dc0be032808602281ee08c8daa3708de222c919941ccc020324f3b0e382ed070d0723ce81c144ec8b234a507321a854a0cb81be0ec81ee0938dc241c8da944ac6f6260864d070c86a15281c1442c3fa2618bae2925103190893218c50b300d81023e38d3207b82423788daa0e89159404c9821bf86553f6c07e36e4d633588db93ebc5320cb4fa33728f8f06e81b615188713dcc23e0e880c921dcee619641af06b88753becbca05f49a33b989a21964d832e88ae903ac28203a4d7313d81a9358c29e3be4d4b0eb9101060c1b606085e134dc2be0bd4d3309b8d2f14a81b534ac14a0764d1f21085ea1f7860e2568fae2374d031e787b21964cff00e8f8633180c6006863d2cac58622b8aae2ca4cf31838a8e4634c0f35c8c0d32cccb233c4cd332c8cd12fcccb22fc4cfb3478d01337cd1e33746af34786ad253cd4a2534cdb3528cd9339cd623394ce33588ce12f9cd622f94ccf3608ccd2f6cd822f6494f34b894d33ccd362534ceb34c894d339cd2a253479733f8795338ccfa1e5474f33a874d337ccf21d346af33886ad336ccde1ab4cd733686ad334cce61ab4ccf33586ad1a4ccce1a44bf3334869100acbf200a4be32f880292f9cbe600a4f6312b91753d1c21246a4f3704d8f8d315c03e3154f3300191392afc95a2af4f0b1b68f713c0c6da3d140971b280953bfc03e3c24ed3214910939cc0364044e3b0858f6138cc2163cd4d7b2de8e71357c4823c040ef01880ed356c4ce44a47bf05387bd077c2560774d1b1368ed12bec0ea384899238d871e2bd8dba3868afa0fd8efe0c8891e0a989222bb8c763668d1a4398ee60c34d1b34685c31f88dc23648dca02280320da823603e84961704d1b1f882d6438847e3228d9237b8daa04a803201f91b5322c58a0754c7720581992bece1a2648e3636e8af638787121e685e6248891a0c8831a0d883c20b88e222be90e63b98fd92becb722be4c1b42c88dd2bece223708d9237b89b2276895601f88421a48c8a2834af70fc80d92bbc7a21ed8659170c17e13ccc1a03144673e4817d03bc81646040eb03a80ee11984e6439446726183f60c8891643980da2ee870a292430f2ee8ae903bce1237a8e1e03a89860fd896203b84e212c84ca43880da1c28e1a0c38b2e2d78a4a104c9ba38a430f364846637240ef3848dea38789621fa80ea26183f638d830e0c882a624580da1c28a3e4518b2e2e68bb22bd8a020b5834a438841217384f213d8dca38b8e2a37b8dba3768a563cc89b62bb8d5a2be40eb38480ee388870603a8dea38683db387895a1f78e3a11584b21398d7a43890e63668cca2dc83da0a8832e0c5833217082e226983562738a0a3538d423478d623468d5e2b38c762a3823638c4e3b35e8cca38dc3da0a883210c7ca5e2b6430f0c3890a0c74cc303e816d119c03a1f78a561198ad23598d4a330864218f8fa2183823638d496f3458d4a330862d03bc0ee384871e38884e235e8e3a0c8831a0f083da0b8896e0538ef24394e3b138891e0a8896e439881a3bc87ba2b8496f332896e2558e3935ec95224288fe33283da0cc4ccb37a8e1a1f78d79322cc8a3324d7b37a8dee3868dba364803a17a884226c807e35e8641475cdba0e78d9103bc3f21c180ed474c3f62618bc2432c3222458a4932fd0ca32f4f331198f31473c322472c31a0f082e1471c2ba11782f5470c2ba11e82f546fcae22e48ab146ecf9a2b350c3430866946dc202021817a46ccc1a02e51af07881da1608155398ce6205e51ab1b7808622380ba1a288cd469c07a03251a32a1901d467c592078519b16281e13cec29e0444beb3528bea00a4edf3b781d1308cf3a308519722288d9464c002030518f18f918b3ac8acd461c95a18386e618f518305384be066517f0b5845145ec2a604551772aa8ed145cc4c2437516f0318012420516b21488cd459c702039466b1828669458c11e05e4ed7297892519ac66a3b540270bd802618f515f0528256079515b02180c5455cee64374ec33b08029454c266076512322c82660549121453c2f60058d23031867602d4c573458d223528cb23158c260bd801e05e514b031801205e51472618a49450c8b209988f544fc6ea18f513b008801239a863d)) (q (ReplayFast.packedGroup 6 0x36c80360e88e1e0b08dee30090563da80c601e807e0228da236e8dc242c89be0ef8dca0cc8482414c2920ba41df3848dee21081de43987e22de88de3458c022fc8f6a01f8dba174c9be0f885d12fcc3620e58dba2bec9be174c2a20cc41df38487162618e1637b884238784ee20691320778dea01885d22be8dba01f8f6a3028e96237872a2fc89b638a8ff32978d813dad1920324afb0a890ed174c3620e58ff20c841df21087de32f851106bc15e3648e123868dee2108e1e06b90e61f881de38889562dc8d1e2378dea3458c0235185d236c80360ea90fd174ce121c58e1637b84e201889922be8e360d88dba26c8a1d077ce1a384871638581ae43987e20578d9237b8842387905236c82c200d896649388de2338b2e2d78b462208e2a38b89ba077851237a898249185d211584ce12d82f63728dd23178a562a38fb22b245d336c9246387896600d82c217483d20b68dc202280c62ff8e5a4708dd20538aae3da45d3491803628e89ce27d8dc202280c62fd8bfe31a8e5a0d182f61538492174852e37252470d8837628e89f637041df387896600d8cba3918cc63958bfe316924647080c637480860778da9493ce1e259803638487163858d163438c024158e5649191c20318dd2021808a0538daa3708256322524738483620e38dba26f833613d85321498da2372807a45bc0fe06a50533868e121c58e1606b90e61f8815e3648dee2108e1e26183f62be8dea1c285123918d122378b2e2d784124514afb13888160188afa0c8826e40dc9220a98d3f0458aee065451300e923d06bc15e3648e1a3848dee210871638584ea20681ae36c85123888d3e2cb8b4e4558e2e2408f0b2a88add34fcd9206b8db2384871637b8e16386884205784ea206851238883aa387895e00d8d1e37a898a3f08e2a21c89aa3c28a1e1cb872a34f905a35d807a2bf8da213d826e06f451300d897e2ee91562ba8a4e247890e29a8a5e3728e2a33f8f6236e807e26d851240d4f630fa833133fc3620e385c30cc8db906bce121c58e16057881a13a8dee3868e1e263915606b8e221c48d1e37a806224186621ec83032468ae106bc98e20684ea2ee83f645c8aea247890e47391460188709057cd923848e1a37b88423878d9a1f980320578e220c08de22df88de34585c23008d4636c8d4a06b895643943033848dee0578e223648d9a00c8e1a1f98842387830243989562dc88de3458d123008d462f28d62129849636c8dca0a98cc243f4ccb1a38a1d330c36247585c7149832d0c0ce121c58e160578e223668d92386830236c83aa0f68b2e2d38b6638b8e2a2a88a5e171898a3b98ad5171ce1a384815e3888d9a0c08db236483aa0f68b6638a8e1e25782c200c87e637a8cca33f85362718c5a41483390f6ce1e2578e121f98dee2108d1e2378f0a37a8c5638a898a3b984563f043033848716385815e3888d9a386898e13983024558ee637a806a0f643031398e122638dee3888d9200c87e62108e1e34788de37a8d163448ee63518bca3308b922ea89fa38b8e2a27489aa285836247583860a8832e37085c60d5415f3848d92366803238687e637b8842387815e37883024398b7a1288e8b2378d122f28f1e491892e2ae430338487163858d9200c8e1a1f98dee2108e1e25f830236c82c20e8849a17088de44c8ee637a896a33f8b0f31682f5170c49a0e880323458d123008bca45b430325f8e1238687e63648dee210871638581ae2378b2e2db913238a8ee61e789ba29785f21c28ada249830245141af3848716385803237b8e1e3458d124228bca48f8dea3b985c2121846e06b45c300c8e121c58e16420817e04a80fa06bcdd23d88dc9057cd9236680323868e1e0578b2e2c390e62d78b4638a8e2e06b8db20b089661298d6230790560bc8e720bd829236e83620cf41af26e8e1238689860fd8a3a27d90ca36e85c213282a614b8a763a285e206b8431432c2a20cf4b0f3648e121c58e16366815e00c8e1a1f98dee2108e1e25f90ca3b9915611584ba1398d6237482de36c8c1e3048c260b4812a4158e962338b0e0bc8e720bd829236e8362492c9be0cc4b0f11382d224c892e2f6843e022854e2c38dc20d789f638b51572cb8ae62ba8aa22978e2e2ce8e29432c97e3648e121c58e16366815e2cb803238687e637b8e1e37a870a01a923e4228c1e35884563e38db212384763728dd229a8aaa2b64f8f0fd90c9057ce121c58e1600c8e1a1f98dee2108e1e2378d163448d0e300908a2f2923e37a815e2608db2358845611d8dd23ca84a64394f2b2ee9155358ce1238687e605f91e205e80f203e8da20478dca36a824a3e3415f3c78bca00c8e120fd9242439815e2ae8456125847e3728dd20a991260b58dc202280ba01e807e3588da12aecf2a05f415f3c78bca00c8e1e384893224d892e49184562ae849611f8dca37482a644982d6370808a2f980ba05786822f1524705f874a2b152432618bba1398ee6330523f17a9101330ce12) (ReplayFast.packedGroup 6 0x13d853614e852e36e8da2372808245b45cb2cb8e121c58e1620685ca25f89023888b7e2d38de238b84ea3c245cb2069132485915507ec1de2cb80ea36c815e3848dee3868e1e36687e600f81fa4398b722d78b7a1298e2238a8de235883fe26e8c1e422923e37a89821bf8a4907ec0ea36c8e121c58e16366803e077815e3868e1e07e8ee626291324558de211584ba3588dd20b78c1e41585ca0d883fe48c895e38845cb3848716385898a3b9913237891561348dca03e84ba37484561f98b2e38785ca388895e2d98efe38a82920a5833e36e45cb26286fe29180e648885ca243834e2b58aa228041fb03a8db23848d9a00f8e1a1f981de38782c20578dee37a807217a896a18b8e464228cc63508c1e31681fa0d882f61268de20ff83ce0f98e2225bcdc236e89da0f6c9b228441fb3848716385803e38687e62cb80e203687060c7897e115848e4558dca1e78a6a2b641df03a8db20578e123868dee2108e1e25b8dea07790e61f889662378d163448f223518bca3c78caa07e8d9a0f683621718e222878a1a26c89da36e83ba37045c70d8805a1bf83fe0f580de3788dc2094849e38e8da90f6c05a03880da1bf828238885c637841fb00f84a62ae41df38487163878e1a37b8e1603a8db225b8dea0b0815e21081de3b98e2225783da36681fa0d88f2a3788f5211584c63748d3e36a814a0948d2a07588821538f2534fcd3e38c4f53016830231d826a0358c561ec89050c0c98a0c04f2b016898a13a8f660c0c7ba0c08aed07ec05a387895e38487163858ee60b08842036828209a82523788da236a83a617188d62268e2e2a88c5611584de1318dca37481fa34fc136157904e3b64c572628ae22468a6a34f45c70e98e1e2578d163c88d4632a8a1e26989b243f8db90f6c0ea36c8e1e3848dee0778e222578e1a21087e62378c5637883da0d885c5315c49a0e98c55171ce1a3848dee21087e62378d122f280ea36c803e0778e2235883da12383923728dba0aa85c5077ce121c58e1e3868dee38580ea36c896e37a815e210897e0778d9a20686fe01680e219880de24183620ff83d60fb891a09a82521ed87b23788dc236e8da236a92262b8856602085061158d1f3d485a925bc8421f785ea25a896d077c0ea36c815e3848e1a37b884238787e600f88de3458d124228bca48f8dea07791e205f831e36880f203e8fa1077c45612681de378431f478817a368811e0918da9077ce121c58e1600f897e3588f2a11d8dd103ac15e38487163858e1a37b884238780ea388831e366805607790e61f889562dc88de3478d163448dea3518f1e46d80da09a8fde11584d62b48a563724fdf264881640d8321077c31e366805638487163858dee387881a13b898e4558d1e37a8d82077917a035831a0f180ee0b8431f3848dee2108e1e1f9831e43989562dc8d1e2378dea3458d1201789923518bca3c791b63f78ad22ae874a490c00605c4fdf11584963f783210c7ce121f987163858dee2108e1e263831e3788b7e34788de37a8d16344805e3b98d462f291b645e845613084da3748dca04a80fa05c51b70d883de0f18dba37089b22768a150c7ce121c5898e3858dee38784e646d8dea3478b2e2d9915638a879e0c751b713983f20178ee645ec322077c9222478d022b840eb0578e121c58e163868dee2108e1e0fe89863328dea17a81de1f78d9a01580da03a826a378917a4398b7a258896f25b88dd45ec0560fe881a13b917a0c887ba2478521077ce121c58e160578cca37a85f226183fa3868dee2108e1e1f9854248f8e464228d1230788de2cb81de3788b7a2db8b564398e2a38b89ba2978aa22498ada0a9845637280fa05f41df3868e1237b88421f98e1e05783fa1508cca37a923e3918d12237908a30785f226181de35890e61258b5e3728e2a352c2a629d89ba2494ccb0fe86fe01780e1077ce121f987162618dee2108e163878bba13981de23791563b9879e37a8ada17a923e2938a6a32e8bc603e8dc9150c02e01080e21bf8de9077cd122f28d164228e1237b8e1e49081af48f8de9057ce121c58e163868dee2108e1e364815e06b8de20778e221c48b7e0eb8d1e37a8cca4398d8236c82c200d895e3528d1623788d61ca888242c8dba1508f6a031807a0218da236a91930908d29150ce1e2578bfe3028e5a35491920bd8a1e12089a626a8dca0ce854238a50b301f89b24164d4b3008d463524d8326288160188662241891a1ec8521332c8421f889562378d163008d463328f69148c4ee2b841df06b8de20578d923848e1a37b88420778db242c8c863298d1614890e61f891b5148c03638488421c58e16206897e44c88de1cb87321ca852236e8d5e36084de372452300d83a238782c226f90fe0ef8dc202280c62ff8e5a464833a13d85be16d84821558dca1488dd9464c2920aa90ee0ba50ff0cd833213d82aa16f90ef1208dc9360c97e0e8807e357905a37289b629a8d8238a50b33648e1a05781ae37881de))) (q (q (ReplayFast.packedGroup 6 0x172855605b8c1e300881630585ce37a880626487ae1918e29205c26609f8daa368808601e80b91ebcd9236685ce37a8dee03a85d61eb8e21191ce1221586462f147af36480ea1928da201e8f6a0d890ca475464b21a81dd191ca4e03a8e122968a5237290e613285db2ef8ae9175c9922018bc21bd83f629288f624487a619345cf03a85ca155803237b8e1e38485ea18387ee1458cb64228c1e05b81ee0808daa22c81e2448858a3748dc20b4808a2f645cb047812a171cdaa4488dd1155c0ea38480f203d80fa3688dca09f8d2d150ca6a2aa8add145c7ee440442b287892a2854427138899238d44171f79235103c2a20f783310cfc19a065826e04541ff2068fa907ec2821338bb242441e738f82f5024c0920dd80c5060c2b60bb411325f913503ace1a37b80ea1ac920219d86da1b38e2237a811207b8182037805a3664113384871638581e63878cca36c82c237b88420448d9a016881603880de24183620ff83d60fb826a09487b63788dc236e8da236a8566026850616d8ca632a8ca22f38c323c7834606a892a1cc874a48991aa43941e738487162608e162cb81e637883fe29289ba38a8b3a2d78e2e07390e5079ce121c58e162de90e63b99131060c1ee08e80e60ff8de1044ccca36c803e38487e638782c21c5898238581120608de2126831e3078c262f290563a58ca223481e60d883d60fb922e0ba85ba37082da36e89660a5854e156856a15590e63728dd238b8dda2a884ae10341e738487e63328db200f849a0c78c263ec8c163958c1e4158e1e0b087162608e160728da20918daa2268e2e07390e625991aa0bd82f2294838a0a48e2a36e89ba0cc41cf3b98aa22e28ad62438a49072ce1203d81aa13d850e1418e2a36e89ba0cd418338487e648383fe0978da236a80f6047816e3058c263958e9606a88d22268e2e2e68a4a26e89be38a851636e411300f80e60d883fe0f58de2370849a0608daa0478566044418305788821eb88d20758f221538e81057c1da078811a1538113417817903ace121c58e1638680ea07b815e2cb811217290e62dc8b5e2d18b7a3888e2a38b8de20728daa08481fe3648da20ff853a06080d9072c14a07941130578b2e03a81ee3868d9a08d823a08282223648de236a8da2077887214e81b604484163888b722d390e638b84d216485d5057c0ea07b8e121c58e163868dee2108e1e05781fa43987e20cf8d921098586388836225581ca378821636a8d2a22088ba2328e2e34589d23fd41cb0d881ee0fc83ce36c8dc20b089da2868d4e34e8f2231a88ca2208d2a36a81ca0738345109ce121c58e163878dee21087e20cf8d9207b842a0fe83fe36c8de20858daa34a888223284263c88dea32a85c510ac1ee38487163858dee38780e6036842a1bf802e015888237a923e36c8d2a1838cb60b08daa07281c62f6433f07b821208f8daa378814a34a81e632281d62208e2e370854e2328a8639490ad07ec15e03a81ee38487163858e1a387881a07e8e220cf8d921508de20858daa0528d2a075888222e854e38b89d216183621738f5213b84c636c8dd22578d7d173ce121c58e1603a81ee0578e1a07e8e1e37b8e220cf8d9216183621508de20858daa34a88ba38b89d237a870617a860e25680de00b8f05161c0e6036805a1c1454338487163858e1e38680ea0578dee07e8e220cf8d9220681ee3ca8dea1c185ea183895a03780e600b83620f38f062768dc10cfc1ee084823e36a8de20528d2a0798c8a075888238b8dc2153858227482ce022838637483462a58c7e36290ad07ec1ee38487163858dee38781fa364833e378821636a8d2a220842a0fe8db21098dea1bf84ab01680dd109c8421f78046109442b384884203980da1bf802e37a87de109c8ca392923d0cfc97e3848716385881a37b8e1e13a8f2a0ff8bba44b8dea0368aea2a08aaa1f785ea183802e015890e374910236c8a3a0b48cb625a89ce2f741fb3848716385881a07b821208f8daa3788d2a1ea912d057c0ea07b8e123868dee2108e1e36687e608d823a08282223648de236a8da2077887214e81b6044815e4398416388895607e83620fc83ce0f98db23708dba0b0803e12989da26c82f631491dd07ece1e2558a7603c80e60368706191864a0178db212981fa10984aa0cf89263748dba2698a8e0e491b907ec5e21738b02160892607e8dd1105c53a0ff920e2ec80da17886fe1328071057c53a06d811203c8d9a387815e3888a5e2ea84d217885d60fc857a1608db21058dd2257842a11d81fb0a48efd077c1be06e852a044415f3848d9a37b8e1e0ff8bba483854203686fe37a807248f84e632e85e235d84f614e852a14c8e2a3728dba26d8a5a2bf40eb38487163858e1a37b8842387815e03a8db20b081de2cb81fa17290e61f889662dc8b5e2d18b7a3888e2a38b8de20ff828203986fe37a85ea18b8cba32d8e46395844e34488ce2208d2a36a8d3e17685e215385861158dd22a3813610f4d3f) (ReplayFast.packedGroup 6 0x268e2e15d834506cce1e366818e03a828e02f86b203983ce37082ce0fc8db20ff8e2225780de01c880600b836206c418f02f8d9a37b867603a85ca1ac8e1e3649206482803237a8e222018bc2260914236a8202021818e36c80660b0879a241892224485f633f8ee1063cbc220185d6063827e26e891221f912a1e988ed063c3f645140bf03a80be0a3818e0778db21558dea0118541155c6fa12a454338780be03a828e06381de36c82c244e8daa2038dee3848dea18885ea183896a18d8cb631a8542370809a2f6813637487be38b89ea15d8bde0d18a822a1837a439912e38845430a381de0f380e61c085260b787be15f89fa0d545270d4834e16389f9077c0562bd418f03a80be0a38d9a063802e00f8af636c418f36680ea02f828e37b8e1e0638dea20186fa03780e601783620ff83ce0f98db23888dc236e82c225789da26c8a123508e5a06cc2f648c84561298a15063c0ea36685ca1558dee3878e1217a87ee145908a3078176115818e36c84a611d848e4398dd23728eea2ef8541063ce1236687ee15580ea1728e1e37b85ea145908a3078176115816e32e80be0a383f2039818e36a81f236881de192883e2388e2a2f185e2296852a372418f15580ea02f828e38788b207685ce1e887ba439898e47640bf03a8d9215c828a02f803600e8db22158de902fcd9203a85720a2913a36a80862038dee38781b236c82c206385262108e2225783aa1a181f636888ba04681363568dd237284b624f90e612482f63168c5e3e18d5202f868e2878a122cb8b42273874d22ec0ea15c828a44e8daa3648dee387808606c8db206385262108e221a181f636883aa25782c220388ba02f868e01f8dba14c81b60408dca23482f647184561248a17374893e43948d33168c5e2f48d522344527384872a0b080ea0a28dea01b860e25a87ea18d90e632d8ef20468bd9063c1b236c8d9203a85720a2913a36a80862038dee38785262108e2225783aa063867e1a080be30288ba35481362878a123748b2e27389d21d3cb2a38b418f03a85720a2913a36a8d923848dee20381b21498842388868607d8da236c83aa387895e0b0818e021874e04681363568dd237284b624f90e61248a560bd8c5a3e18cde1a280bd24fc98a2ef90dd1d3c3aa387895e0b080ea0a28e1222e80be1a2868e01f8dba14c81b606f810221a8dca38a8a5a1d38cde2f68d4e234c93e28448bb25782c22fd8bfe3028bda3968d5224f82ee284829226989aa26c8e2a36e85360ce468706c8db236483aa387895e0b080ea15c828a44e8daa0218dee38480c62fd8bfa2ff8c0a3958e5a35482ee0a486862878a122cb89ce24f89d22f68e2e04d8b2a3744687269868626a89b238a8dba34f8339149ce1e36c82c2364808637b80ea3848dea01b85ea183910232d8bda04681363d78dd106cc0ea15c828a2038e12138885637a85261fa90e62ef898e3f08ae61ea87ba23d88f2064870e21f81b242545273878e1215c80ea0a2885637a860e37b85ea1888646138818e364913a36a8086203910232e8cb63918bda2ff81361068dd207d87be3688e2e1498e2225689d22f78a864398bbe2639171215c4e2018899203b8c761a4d1ce2488aed191c2ae0b482ce3748dc2171c3c215f834d149c0ea2f089860fd85e2191853a38a441b02e80c601e807e0d88da236e82a23eb418f36480ea15c828a44e8daa0218dee3878e1203c873e1cc87461718db206382c22108e22257841a07d8da206e8d3206d886a372853238a8dba26a807e0a586923968f39106c3aa387895e03c90b20318dba2ff8e5a0bd82ee115841a0a48dca149833a2438431210c28a20388172f086f626088f61e988ae44a891228d8a4a0f48a01063ce1e36c82c203a880e3648dea01b860e440818e32d811a0528bda0218da9171ce121d1873203c80ea15c828a2038d9238784e20648f1a046814a053806236a8dd237a80860b4860e408910115ccd9237b8e1e03a8e12366803215585ca15c90e61fc85c61a0881636a8266173481700c820202191b205b45cf17288b2078912215385923748e2e0b48a9611f885515cc0ea3648d9a1738dea20185ca155803237b8e1e2628bbe15c8db201982c21eb8dca12380ae38886f6210914224181ee2058daa17d8bf6226c0862f640af0b0803225783aa0bd8c5a3178f8641e8d5245d816a1a380ae284893e2f447af1348fe515cc0ea2ef85ca155803238784e645c91da2ba8dd22a08aa21ea87ba29a82d238b8dca11885724548da915cc20215c8c2205a45c73648d9a1738dea03a85ca155803238785c607b82020868daa36888b20789122077886a153858a1648dd238a8dc238b82d22a589ea1eb8db211d885730881751ebc08a03a880637b899217586463888c6e0e18345171cd9236685ce37a80ea172855600c8dee387816e3078c0241588161eb8db20198842388895e0ea80c648c808617148432018bc21bd88f61e989051ebc0ea37b8d923668032)) (q (ReplayFast.packedGroup 6 0x4818511072cd920c780be3788dee05780ea02b880e387913a0728daa19d92060218dea264806203b865e37485f60b481363b8431f02f8de237b815e02b8e1e03a8e121ac81ca096827223988ea36a8da20218d222ff8c023918ca61448dea1bd8e220c7854e157856e1598dd238b8dc212f814e2ab917d0c7c5ba16a8b762da84f614190e638a8dba2718b05072c0be3788dee05780ae38780ea384913a36a80863488bf62ff844e391851237a80ee37481af0b481361578be6251843d057c3ae2fc8e2102bc0be37880ea3848d9a37b85ca02b815e00b804200f8dea36c86fa03780e207b827a09883620f783c63688daa36e8dc221680f614180821598d1d057c0ae36685ca02f8de238780ea384815e07b820615c8daa22c81e2076854e1e887b61ee815237482d207281ae1fb87f237a90e61be85d623d8c922e3843e2a58e2d06bcd9a17280ae05781ee03a857202f8de20818daa22c81e215381da1e887b61ee815237481ca36c8e1e0b4821e3688dee06b80e617588f60d88c1e3298b2e05d85ae03c84f606d41af03a86fa1c081ae37a8e22331895a0e98b0d072c0ea38481ca1fb8dea1be805e24141cb37b8e1e38481ca06b80e603783fa017864a38841cb38782d23848cb6422844e307843e05d8a8e03e90e63468dc9057c0ae36685ca37b80be3788e1e03a8e120578db20b0831e1cc87261fb87f237a90e61be868609e82623688daa047816a3078c164158e5621090560478e1e0b080ea1d382f624c81c91d3c0ea0d8838a1d391051a1c0ea02b8d9a384831e1fb8dea1be873205785ca15c85d641a431f3878d9a0578db20b080ae1728dee02f8de203a8e120c78da24788c1e415908a06b85d60988daa1788dea1a1884338883a625782f51a1c11e38491e23058e5630790562168e1e0b080ea26086860bd896624c90e6072cbea0268dc20f581ca44180821d3c9be36e468738491e23058e5621680ea0d8838a0728dba1a089be47d910629290e62eb8a5238a45e317a860e25a8639175d0563878d9a36c82c202b85ca03a857203980de0d880720bd8806257896624c8e224398bea0f58bb637088f602688b236a431f3878d9a0578db20b080ae1728dee02f8de203a827a15c817a3078bca415908a32881ae03980de0d880720bd8806257896638890e60fb8bb640e8dba17890aa38a415f02b8d9a37b80be3788e1e03a8e1205787c21cc87261fb8dea1be805e038890603783de0f185f609e826236e8dc23688daa14180820b3809a04781aa3958be1057ce123668dee02f8de217280ae0578e2238780ea1a1827a0c78da23078c1621680f64228e5606b85d637a805e03883de36e850602081a91a1ce123668dee02f8de217280ae0578e2238780ea15c817a307908a06b80de017864b37a85d71b4923d06bc0ea38486b21be81ad15cc11a0478daa070c8b2076415f37b8e1e03a8e1233287020fe8dea03987ee09e831e3688c1e305885a4228e5648f867607240af36685ca37b80be3788e1e03a8e12364803208c815e1cc8572388920a0eb81c236c82c225780ae150c2f60048e91070cd9a37b8e1215c8e2236480be37883ae057872608c872a00c920a42c8dba1cc82a20708da201e8f6a4168bfa2698e5635c8339070ce12057873202f8de23668d9208c803217280ea070816a046811e15041c33668dee38485723888d9202f8de20eb815e1c982321ca803248290b236e85ca03a8c1e2f28c023288d22070808638a8daa2da88b209385ba173c54e07845733668e121738dea05787f2439898a1cc80ea2018d921bd8bb615c80661e6890624687b22b5457303a8bb602f8de208c80321728dee2fc9172374812a05a8c1e3008d22021808a36a8dc222c83ca23d88ee451824e26e887d057c0ea36685ce37a880602f8de2364823200c85ca37b85723078c02175864a388920a0eb9176031807a0218da236a824e22c815d192cd9a1758d921728572307905603a85ce37a880600c80be3788e1e260864a36c80660b083a20bd879a241896624687b241b90e5192c5d636485ca15c8c163958c1e30080ea38485ce37a880602f8de208c803237b8bf234880860228daa37088b20f2815e0938da2216807a072415f3ed815d178d03a23d8e2a22b8b3e38b45d736485ca15c8c1e30085ce37a80be378823200c8dee03a86b21bd8e220eb9176031807a021808a3688daa37088b2093815e07885a22d48e2d173cd9200c85ca37b8e1e384920617a87ee1458e4215c45cb02f8de203a8456121846e12684a23728dd236c90e629a8aaa3ba898e2b8457302f8de208c803203a8e1242091e2046811e368854336a88b209381d906cc74618e418f2f28f1e2ae40bf03a80be1ac818e0a28dee06c80e615583fe37a86d238841b306380be03a92064828dea2108e21063c0be1ac8e1e03a8dee19c818e0a380e603783620ff83ce0fc80723888dc236c880625782ce27681b23128c5e31a8d522838b2e45088f636a88ae) (ReplayFast.packedGroup 6 0x30949034828d9237b87c221680ae00e8e1e256866a4228c1e2398d9a209883238690e62dc88e102ec0ae3648dee1f0885a1c68e1e1878902207882e3b98e1a36690e6480803204b88e62a28c1e3048c023ab8882222888e38b8daa16491ae0928da201e8f6a02e83620228dc224cc9f60d5490338780ae3648dee1d4875e1f0885a37a920600e890243989622a2866a391908a2ff8d123078d662398ace36688263868f462d18daa38b825616481ba0788da22209169240c0ae3648dea00e8e1e37b87c22168eea20c8bba25f870a366806a2398c1e422866a25a8db21398f8d239c12e05e48e3391908a3448d6640244cb3a58fb2402429f132829e3d048d32598e1d22ec58a0d3486b042877117ac97e17a485b02b871a385485739288c9210c106067480b3ba8bbe1d3c4e61c9ca662ba46872b9875a2b640af02b871d198c4e63dd464b2f083ea26f85f726086f629245eb2ed8ae9178c95e0ad89da0bd8c52175cf1228345cb0ff916516ec0da03986fa01c45b73ba8bb625f910615c8a360f58a0116bcc02348457322b8b9623d45131e99129143c86a06f41ff20384ea2ef81fe23d433b14e81bd0c7c8ee1ea8ad507fc7aa03a41cb48480c906acaea29a8115057c8fe0cc40ff3ba8bbe12e8aaa03acae602fc9022b740af03a8e1e02f8de202b880e03f828606a802e37b815e11680da15580de36a80020028dea1ac87020118e2236c895a46083de0f18dd236e8dc215789b227683463c58a1106ac0ae03a80fe0a180be3788e1e3848dee1558dea18885ea183815e06a8db225a82c207282f6120849e11a8dca4398dd229a8aaa1ef919a38b8b2e2ed8e221b489d23c141cb38781aa36c82c238480ea03f80ae0a1855637a896a02f8de2057860e37b85ea1168daa2038c5a3128cc631a85e218d87ea1ac86d243980e638883d62ed8dc223d809a159834622b89ea38b41ab02f8de202b80fe0578e1e03a82861558dea183845a36a8dee203805646080da0378dd20f783c60fe86b20b4813636e8dc238889b202689da2568be6423415f03a82860d880e603687020158e220e98db103fc0ea02b880e02f8de23878e1236481ca00b851236c81fe1158dee0c7845a0578daa000800a00e8dea264850e09c833a36890e6216807a12284723728dd20a9814e0c680fe0b58dc215985ae1e6891215c81aa30b8e563008bce3278f6a0d185b648289ce2cb8a3638845af1ac86f63da8e2230289562dd89da3e04513072803636441ff072802e36480ae02f8de238780ea3848dee0c7815e0018002002803a37a81fe09c8da201e833a43985ae1ac86f61448f6a388872e2ff8c0a2558b763c78d522b045af37b8d9202b80ea072802e02f8de20c7815e00180020028e1200e8dea07f8272368807a21689921168daa20389061e687b6248891215c80fe06a8c2e3958c023278f6a16a85be48285662cb8e2237083ca29240ff03c80fe06584d637245131ac86f63da8e222ff8c0a2558b763c78d52286893a2b3433b09c89922038d8213b8c5623a8aea2468d0107fc0ea02b845a36a880e02f8de23879182374855e07f90e62a38f363b688822cb8b7623d86f638841ff13b830207f41cb36480ea02b880e02f8de238781ca36c83a237b831e1168daa021833a3488456120849e11a8c0a37290e63748d5229a8aaa4668ae22cb8b8e2ed895238b8e22274920a286445b09691390cece1e0b080ea02f8de202b831e37b83a220380863488bf62ff844e39681ae0bd8dd2254895e2598e224398bb613190dd072cd9202b80be37880ea3848dee057831e11687321c9833a384845a1ca81ca03a80be37880ae364831e37b815e2038e1e44e8daa0218d222ff850e37a920618387ea39b90e6254895a24d8e222f98bb604d9172374450f115850d116c1ca11580ea02f8de202b8d920c78dee057880e3878e1216b825a09c8daa3688086216807a3488bfa2ff8c0a3958e46354851237a8992018845a19786621ed8922244819615c80f206a445b02b80622648dee36480ea09c8da201e8e12216845602f8de20c7815e2038e1e1ac88ea1bd8e221168dd2053880a06590e603c81162558b7606a82a628789a615c445b115847211690e63f98dc916bc1ca11580ea02f8de202b8d920c78dee057880e3878e1244e8daa0218d222ff8e461448dea143c06203b819a374830211c90e5072c0ea02f8de202b8d920c78dee0578e1207287321c985ae0cec25a09c8daa368808601e8d222fe8e5606a84f6141850e36e8e2a0a889c60ce45af38480ea02f8de202b8d920c781ca1ca8dee057880e387913a36a80863488bf62ff844e06b8dd203b8dea481860e1fa8e6e439895225691ea45c431f07b820e44e8da9072c0be3788d9237b815e03a80ae2038e1e384831e072825a09c8daa3688086216807a3488bfa2ff8c023958e46329851237a8992018865e19887b6248891215c85aa06a855e03c8dd212f819515cc4f6141833a36e451337b8d92)))) (q (q (ReplayFast.packedGroup 6 0x13888261028e22110829e147c5ee463429f02b8826191885a1878dee3648dea1c3803a14b829e4398a8a1f4851b2f78cb619a444327389d22768e2e37085920f08355102c9860fd8bc2177858a164858228082e228e891644941a302b8d9238781a63868646216861e1c6862607b886611e81ba06f8d9a1d7876a14e85320808e2a36a91ae22088b638b8a920688dea264912a418880a38886b243991d62cd895641041a300c885a04b8dee1f58eae3048cb6068866a2548519069c646216861e37b81ee02b8236084822a0698d9a36a8da237a84e2041803a1f18d3206e81b637287521478192376811a0518dd22a7840a14b866a32d844e3ab844222085cd14bc0ae258895a389830e388452b05181d5146c45607b80ae0868da221981ba1db810e37284961768e25069c1ee069447b041886606e429f209898e28341a300e885a1f581a1069c23608a80ae3668da220b84e20188841068c1ee21680ae08d821a04b8e1a368817621980f206e4183257818102ec0ba37880ae1c68d9206886b206985ee0a790622608e2210cc6e237b429f0a780ad106c85e02b429f2078e1a1b78ded069c1a24818de9068c0ae10685ee364829e1d684561c68e1e36c862637b80360b088d2439874e11e84922598d9a3748dca29f810a1dc852a34c883e36e8da201f838e3da8bfa2ff8e5639682ee0a4843213d851a14b81a6376887a068828a36a89030518191234c5ee2628a661938aea2ee8bbe1c4441b364829e1d680ae115885a3878dea36c860625a806e10687d61f487c63668e26386830e2ef828a14dc70e14d441b37b8db211580ae1068dba23490e61d384923668dca29f810a14a48d3014863e4228c1e37b841a36e845621680ae29988d2366848e04b816e37280f214a48d337b841a36e805202b830e38883aa355807a3688532041826e06d475b02b875a217c82e3b9874e366475b37b80ae1d6875e1f084562168e1e37a8db2187896a1068dba14a8dca12384923668832389441b014807e106452b0aa8f41106c38e355429f364885e115841a02b89921c6862617b865a0188d9a00b864e37b885a387861e191812e14a8e221c4880a38987da1258dca29f82a60a78cc203c810e05b8da2307807a41c452b26480ae17b865a0188d9a216812e00b8dee115912a0ed89023868dba38987ce125847e3728dd20a9852a44980f20b5816e3708c1e0228be9106cd9202b885a37a88d210687d21f18e2624f8e19234cdea21680ae26183f62408e261f48931217cd9202b84561f087561d7875a234881e20b8ee62648e1a4398d9a125847e374885e372829f0a98ef60a7892614b89c9217cdee0ed8dba14ac07e02b8dca00c82a63bd912614b852a0b58e2a3688dc22178b5e0da8c19234c7c23648456234841b3888dee2168e1e37a861e256803a19a8cb63918bfe106808a37083c21498aae0b58a9e37448d302b87c236483f623490e624ccdee2168e1e37a861e2a2896200e866a32d8e462ff8aad234c9863ba88322ee870a01a8f8d1d9d0f61a28f691d3cdb21298e251a3c0ca2ff8e4643c453723e8766067441316389310edc9be0a88f610cdc9c214d833502eca1637b80ba3788d921048e22482874e36c80360ea8e1e0b0895e0bd88d23168d523e18d220328086022868e01f8daa3708a1236e858a27383b60d548d300d8c0a317914d1d3c0ae1048e224828d9237b885a1c68992387862617b861e191865a193802e0188712366880a04b90e63fb8a8a1f688e63078c123008bea2ab808a0f08dc1104c0ae3648dee1c689821d390e62bb8db200d88d2387862617b82c244a864e38686b210483624868a75104c85a1f28a8a0b0861e23480362c082f64078c5e27384ca2cb8b5e1048a392c0c85a1f288d200d838e36e89be33f83360a485360bc8e2a3178b5e1324aef02b8982216871a0fd8aee387862617b861e1918a8a196912a00b80623868d9a04b88e63078c122fa8eae021808a2228daa3708e2e16289312bbc85a1f287da3868d9a1bd84e201891d11d3c0ae260871a1d3862617b8ac30c38066196474f2ee80ae260874d285c0ae02e885a3788dea28587d61f487c636690e6386830e13a8a662ef828a1c38aea23e898e1d9806e0674a1738780ae2168dea1828d9200e920637b8a164398a8a258866a32d8e464228cc62ff8c1e3598c5a2398ace3668b2e2b08e221c38b722d68e1a38a828a21888f92b0ca762ab8db20b08e720bc8dba0a489be3d84aaf191841a2f7808602289ce36a8dc21628355285c03a21680ae2998aae388895a19a8e462858d1236c898e139880a3f08aea3868e2a2cb884e43d4aaf02b8a66216830e25f8bba3668aea23984e63078db2422896a19a4a770d883ea3f68f69285ccc63168e462ff83aa4534a0f13a8bbe0a28aea1d888f924fc98e202430f299897e13a830d240c4e62ee872502ecde202b87c22168d9202e8e22482890237a881e20b8ee63868d9a4398b7200c88e63fb84ca) (ReplayFast.packedGroup 5 0x1f3803e05741fb1028e22124885a18780ae17b871a189805a20b85261968d42064c98a3398a8a439415f0578db20b0885a18780ae36681922338d16344894e2f28a822a28a922398e2638b841a299898a2e48ad5057cdee20f884e0ce40b337b8e1e2168dea02c8db225a8046057828e09d825e3868da236a87c61b3885222390c1057cdea02c8db20118e1e25a82c2216861e37b80ae07e85ca38886d2124853a3398cea3508cc619a86361f087d61f4867e3668e2628484ea2998bbe0d883922ba8dba242815d14ec85a02b8a822a28a9e3898dd22998eea419449327389d22768e2e370858e0f3835507ecdea02c8db20118e1e25a82c237b80ae2168e1a0a787c61b3807219a8e463318d123508c5a14983fe0c390e61108e2a07e83363728dba12482960bc430f20c830d149cdee38885860d883ce0f9896d02cce1e216861e37a8dee07787d604b804202c828e09d825e3868da236a86ce214888e14e88ce24b8d16422866902ccdea38781de010885a04b87d619181a20fc861e37b80ae03985ce1728e22256866a32d908a3318c1e239845602c90e62a2847e33a8dd22768dc20b58525173c6b2216861e37a8dee02b8e1a1c18986064853a2a08a8a3898a6613990cd14ecce23ab8d1232d88ce19e9101064c85a02b871a06445371c6898a3b9906114cc9da0ad901d14bc86229e886902cceea2ef898e4768aea2a0876202c8ead110c84e2d790f50cec85238a833a368440b1bf83fe039429f03780da0ff8705077cd9a068c2820774193220888e46b8da9043c05e2bd40bb3898fee38840b322088f101bc0ba3788d9202b81ee216871a387862637b861e0688db200d82c20648e1a0438d9a11e882636881f636a806e17b912a388920a0ea895e08a8e2e2a489d202c901e3898456234422b22d919d02ccb42410406f36c82c20648e1a02b8dee0438d9a209885a18781ee01b8dea25a80b2389830e13a8bbe14d40b302b81ee0648e1a37b810e366847a36881f636a803621687d219a8cb63318c5a02c82f64708456374814640340b300d81ee02c83762f68dc20468c89043c03607b80ae0868da221981ba06f810e13d853a14c8dca38a8dba12389b601f838e0a581a733b82e9064c03637b81ee02b8236084822a3668daa368810634c81ba06d8dca1d4886e13d853238a8dba26d807e0e382960ca8c6239682ea115845e064814637441a302b871a1898e1e36481ee0698e1a0688da208681f63668daa)) (q (ReplayFast.packedGroup 4 0x2c81ee05785ca3888dee2168dea18281fa36c804625d866a3878cb60b0849214e8bdd07ec85a37a860a02c81ee05785ca3888dee07780423878646124895a14e8519057c0ae37b80b207b885a1c68e1a106815e043840a36c8e221b68e1e18782c2257849207e8d9a0828daa46b88be16481d6055829e4398b722a28bde3c0429f3b98b922a9898a12e8ae5057c0b207b80ae2168e1a106833a37b8dea0a7815e18286ce00b8db201c8e1e25a866a32d8e463ab8d422a285260c38e25106c85a220888e2228daa4678e2d0cec85a046813a04f8daa02e8dd1057c0ae38680b207b871a0fc81de06880e6082870636a91ae22f8b9a16481d617784b205540d302b85ee21687c21f287ce4398d9a262805a19640bb16081d502cc0ae38780b217b871a189885a057828e0a0825e3868d9a36a812e1f3888e02e833a2628ee614d80d2196433b36c803e216812e18790e61d38a8a3a940bb216861e02b871a189805e33289a21918e2243980ba1248a8a42d415f387885a18780ae02c85ee043840a36c8e220b0895e124815e1be855614e85360378d9a25390e61d3802e04b8c1e1f68179057ce1e02c840a38884920438db225782c237b885a38686da07e8d9a) (ReplayFast.packedGroup 3 0x43cb762b340d31f88b7223740b302c81ee21680ae37b815e1f080d238685ca38881de04385561be8db236685ba059803e1f683620f38e263708bbe47f88f621988623688e2a07c8daa22d8e2e2cd85e238741df02b80b207b80d238685ca388885a05787821df87c237b8dea1f587d21b481de3668e2636c8bbe13a804625d8a663878aea0b0849224288fe2f78d3a32d863619f8a120d8839217040d305780ae216871a1f18dea18980d1057c0ae02c81ee216815e1728e2207e810e15586fa36c8d9a16e803e0d883ce3708e1e17b8536187895e14e874e14c41fb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(9,794454118964904829139309064),(10,15134095467617288),(27,37788736),(36,2510200002392547402248),(37,605507136096960169664017),(43,108622),(44,50668110),(46,13287462878870),(47,9024343483199672),(52,3248810681704734040096),(58,17625670856888),(59,7578477220151449),(63,17141405156023),(67,3470171787612232122936),(68,8777501774021296),(73,285751209104901525762486792),(96,2732157377235764135944),(98,3321099082334021768),(99,1018521120929941057527886344),(100,1990268959744249806228518),(104,25948402321),(105,261411836400843392124196872),(106,2365677004309917677717),(107,1990977392393431958690824),(108,3027142627609068186120),(112,15490781101718),(114,249455026278316018478880776),(115,2356453950032332296880),(121,5065709010605591560),(127,4493516515236462745),(138,17553716232351),(167,17556939571895),(192,4493199854945775240),(195,17143552115353),(199,1211226842943308118994640),(205,17418424770733),(207,1996074215697037995144),(237,32397154985),(246,3396240414032641941549),(259,31720821393),(260,17555863724207),(261,309972309896489058968813576),(264,5066131499025451028),(265,7085344912913032),(266,6633810030940168240),(268,15187876881),(272,3248883020773076277792),(275,211767),(278,30255431321),(281,6794528315410753544),(286,15490512665241),(298,14320670945937),(306,1042699637322550510702587936),(316,5064864033765858312),(319,7930803319546504),(323,17416275968157),(324,4349401877995950788),(325,3027124507313844531720),(327,7614488649487001),(328,4494257383142412953),(330,13081304448665),(331,4565574178665753241),(333,17139792712388),(336,251834877173442807175324168),(341,15488902050449),(348,4602166544521076896),(363,7658831866014997512),(364,2953789367692830730784),(365,2300969426220230983825),(366,7928600938492049),(369,13287466816166),(370,16591643558033),(372,63265449),(373,6633810031208864304),(378,8777708608008376),(381,9023792383103664),(395,11547632702886468),(402,16591645672109),(408,8774195175835784),(410,5912387944818446856),(417,9024343482935992),(419,251868155551062407183079432),(420,1097575676711034541125256),(427,7732053711886519310),(457,9024341599693496),(473,852369443034123403599560721),(485,7642263195391659030),(486,15970888681608),(491,9024341599683253),(495,8987505673727641),(517,4349401396821721760),(533,5931247387676815440),(534,44110),(541,17138179475592),(550,7442412105968919048),(558,13286527290527),(568,796078770121166159062528032),(569,5047133793517842952),(576,3897596599693292180),(577,14871377054856),(591,17141404631721),(595,7660278695564446758),(616,8774747891520136),(631,3396492721164891488816),(686,466143058811101598992331452936),(687,1946797766288154468323888),(688,308830869612230478004534726800),(701,13285583823496),(702,32392698537),(714,4620674418800951991),(728,3470243950965544747576),(754,215833),(756,15098911095528456),(757,7768363984958032918),(758,14535961142107144),(759,7444105913450662950),(761,14817436118817800),(762,14958173607173128),(763,491772760759011932380168),(768,217873),(769,189201),(771,199447),(774,309943929508495936385718280),(778,6362323763550496780),(781,309943947955241182356581390),(784,219935),(787,158505),(793,217901),(794,211759),(797,3880180404227222664),(800,310019653681432569763618824),(802,13286389137046),(803,285614020182343318595190806),(806,5787134264411208766),(812,7768365086621338662),(815,5931247387407327264),(817,219977),(818,32399250065),(819,7443823335734807566),(820,7768082508905483278),(821,7569924125301181454),(822,7659996117848591374),(824,7588219999863213078),(825,7588221101526518822),(826,7714321891092892710),(828,310057377255048907283525128),(829,310043145430007742905991190),(830,7732335187939068950),(833,309901178709886328325285896),(838,17144223984297),(840,4902628894064253960),(841,310057506508922745335083046),(845,2731995248200010191368),(849,217969),(850,8918238722353833),(852,221041),(853,251872877917615645572470792),(855,5552520601974100500),(859,6795936312535834656),(861,213885),(862,2953662211372099850781),(864,8775711307682457),(866,221055),(892,55617615),(912,168729),(913,215881),(914,181065),(915,211839),(918,215849),(919,152337),(920,213149250945457119538976776),(921,168721),(922,5929555162220993544),(925,6345578553125412384),(926,7732687238355525152),(927,181009),(929,5354784432045711392),(930,81279678656998740651653558448648),(931,4602589859456078032),(933,221025),(934,5354786635373387808),(935,310085840707572641677999136),(936,168745),(938,310057506400483479630934038),(939,7444104811787357206),(940,193353),(941,6795091267515862024),(942,6361900726448561160),(943,309943892596958206085045256),(944,9610149049670664),(945,444641437736455670080008),(946,266408322059974804597120008),(947,8777844836626613),(948,3248936218855135805981),(949,8918789024483492),(950,310042849704372900868931606),(951,309929512908924833442311182),(952,331009061333201575221256),(953,65385161),(954,65389273),(955,211743),(956,4493163153234144392),(957,7507215260144276),(958,7587161849827960840),(961,310019653681150613347393544),(963,8775570234094216),(967,215929),(968,220001),(971,59093657),(972,960818778674470858257),(973,558190947942713935281678),(975,7614558309288072),(978,293118331709675843408654358),(979,56988313),(981,59093705),(982,193377),(984,16593119959716),(986,9575653217149452),(987,6363594053567684656),(988,2510507409901959256072),(990,3470171716624073130552),(991,193393),(992,7768717137306230832),(993,219921),(994,215863),(996,193305),(997,5066557911713493048),(998,6795939617525768240),(999,605580814739955005026336),(1001,4185791242926367368),(1004,221049),(1005,7931768489459841),(1006,310043145429866935758635030),(1007,9024618763497656),(1008,8918788483416760),(1009,4566418878880909460),(1010,8177095005522568),(1011,22726088756),(1012,7768716035642925088),(1013,4566138505561998000),(1015,1017267776068929155314312),(1016,3470297993336305250343),(1018,7768717687867355192),(1020,8918789695582392),(1021,7660630746249338928),(1022,6795939617794203696),(1023,4493760465078669960),(1024,7570555448713048112),(1025,4186990128161721480),(1027,7506937153662088),(1028,8493272914797192),(1029,378435820702488026422280),(1030,5354435686350752806),(1031,285826914830809786367626248),(1033,310043293292754760349289510),(1034,310043293292613951051816998),(1035,310085840707467088559111190),(1036,285826914830810199761898518),(1039,2953789156585925263391),(1040,310085794482837102918131750),(1041,310043293184491963171758118),(1042,6363594053566636080),(1044,5338071234945240072),(1045,217897),(1048,8177646508806852),(1053,4618489270292529311),(1054,219929),(1055,136401060894707065389842701320),(1056,2584131728224009331208),(1057,4902736579635716616),(1058,217929),(1062,5155429569598860297),(1063,1016447734888059933201),(1064,4902734449197720072),(1065,12048633242248),(1066,2953789297323547054624),(1070,3470171786992817308216),(1071,251872877917616197482073096),(1073,3027124613348937978376),(1076,109653),(1077,4620463863263752345),(1078,4620462898901249689),(1080,93238),(1081,127096),(1082,5930399588364601352),(1083,12379991863849),(1084,5912387875158394888),(1085,6345578553125150752),(1086,4602449121698209967),(1088,5912352759505782792),(1090,4566138504622461585),(1091,8987295210356374),(1092,4620463863263761080),(1093,4620463864471720632),(1094,9024343482942136),(1095,8777157636614825),(1096,15490789764767),(1097,8492721272868004),(1098,8494924599495876),(1099,8777846044590745),(1103,3027142944474575413768),(1105,9023792378634409),(1106,678283755767397632985801224),(1110,4902734447184192008),(1111,17552374054553),(1112,5047131659992576520),(1116,4620462899043593897),(1120,3898687316436267656),(1121,5912705636304458248),(1122,5931249040168628280),(1124,15284622408345),(1125,3248937275074973311008),(1128,157511465458991792473604639752),(1129,2510201058404745880072),(1130,3470171716624073130537),(1131,7825662517788312),(1135,1215949209425558477566134),(1136,5336526422049575432),(1138,2143305577917848045704),(1144,2584132431912392471048),(1145,7568865426583854088),(1147,8777844838990505),(1148,2584726907063205376520),(1150,3968233135425588321823),(1158,4921593822529735688),(1159,572367325511893311832085),(1162,4620675177269801175),(1164,2731995248130349347336),(1166,2732157413589575289864),(1168,5047131659991001097),(1170,32392698532)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s23824,get4 s23824 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s23824 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35a8c263c88d0205c840a36480f220f88523a38da13dec23a216812e1748cca36e8d920e5803201f86de3984e7b35a873e39e499748c82be2a59019251c99625191153c1cf061ca8c810c4c99a0fe8311267c99e01883192e9ca622e94f771a9879506ec24206e442f29b842d251c7b219747ff2629111063c7fe05f818e309873a3fa48130fd899e0c4469326288122b845cb2ee897e2b6434b3458d124228f1e25190b902fc0be44641ff203828a068819a26385ca45c81fe247890e1c391260fd82e2177834a28e419b018899203b86920664123048843d3d9c2d6171415316081510e4c3920bd4f5f015826a0374c9b08e86b63264f5b0ff8f2913fc05e1be84fd3d4c0560a190a51c9c8321c948fb1c088f920ac82a2628ae9321caa62e28ad91cbcb721f88e3616acf7e280443b0a386fa039441f1bf80e505acc1e3218ca605a817e16a843a1cb841d054c152075453b1f88b7a3a58fb214e8e753d1c05e1be87993d0c0560a180d9326cc9a05f4aef25886be2bb4f3f03980da1bf80713cec3ee3cac05a1bf80e13a9cf4e3a94f271be85353c6c5ee01789a138dc9d62558a1918dce36316872a33186353c5c80e1c0828615c4f131c080560fe80e1195c99e1954f032608f01313cc4e0be4f0b1c083fa09e80e53c0c71a1bd8f563b34eff26085ee24948fb0a18f2e23e4ef31378ae93b5cb7e43d4ecf17b90613afc626147c82e1474ba72e98ae93adc6fa09e80dd3acc6fe14d4ea701685ee1964e9308e88da1e381793a3c24606e4e4b392863d3a0c2820674423108817d39ccf922804d6f35b8a0139bcb8e2a984c22b94e571f186e6236415f218815d394c81e3cf4e3725a8e35385ce1602b4e131c68fdd2aec7f22ae4cf32588cf135fc4c635f4b5b0978b59284c7e22844b5f0548b5d2abc0322ab4bc704e8bc506bcf8a06b44cb1f284c9238c7ca23841a70a581a5347c6c2347474f206874d358c6be4274bf32668e1121bc61a2fc45fb17e886d14dc5ee14d41830de818107fc28a07f43031e8830115ec97e358424b15e8249178c9ba17843eb263911d0cdc3ea0cd44130f4841108ac26608a44270188425155c2861554b2b2e78b2938fc71a2c34ad305481e906fc24606f480320086be2a185fe258918a2bb462f1fa8ad23ac862d38ec0422c14e3717f82be42f4e331f38cfa41e88c605e4b870b0803e2fb4a032808ad1191cb8619141fb0b581f9063c8de0638d11389c9ba3a34db31998db1385c1ee089823e368847a3864e1313b8ba22988ae937cc23e2354d3f1848d39326cd3e30744b712d8c99374cc7a0d14d87123817d35fc97e4364c9b25f8bba43645b316c8a961588c9935cc6ae33a42fb12082ea24d82f928fc9be0ef8a3d358c9ba2e88a490cac4fa0ca4d5b359908a18e4d3f422910134cc54e0d54d2f26384ee0c841a712084fa0e281a534acea218d4d1f27583a62df8a19341ccb618f4d0300c82361f388e533fc6162218ead251c94618f4cf7238863d33bc8861b18fb9337c55a0df8ed9330c5622d58ed932ec23e1f28b7a3af4cab2aa8ecd328c0520bd4c9f0ae846a10f4ac72578ac531bca922228ead318cea219a4c572f68c11314c3fa26e9145291c9822914c331398b921774acf2d28acd30bc4a20878179308c2520764c171288bfb1f688e52fcc0a227b8cd92f8ca0e3424bcf32c80292f1c09e2288b392ecc25e322465701786552eaccf619b8fb92d7c59e07a4b5b16481d52cecbea1e5409301480910b2c55a0b283452c9ceb62b341f308f81f1072c8de07c867a07248cb1b38d0a32d88ca19e86312c3cdf23844b07183863d1dfca5e139877d2c0c2b20de82f520ec83a44b4af31af805218f4aef013880218f4ac70b092392abd07a3e1914928dc97e2ed8ad62438a35184c6122758ccd29ecb7611c8acd29dcce63614a432d284a215a8d0509fc8f609f88ed285cbe63354a132dc874a1cf8ad23d680d1283c9e62248ccd280c92e2b149cb1f290b9270cb561b7823e3a7496f2668b8a2a8893313b90d523fcbe630e473305e873205a48f30019099234c56a27a834521ec61e04b8bd921bc8861ad8cd121ac61a0b380a22f648671d08ad1173c6de173485f1398685092c24a07848431fd88d9209ca561228f791dfc98e1df8baa1e78ad9202cba63ef477f26384e63f04773297876f2a88b822b5409727880951dacaa2346404b08d804909fc27e21f404b01280c51d8c9ba3f5475f2d587511d6c846170475322488d91d3c4ee14887ba065435b0a28359191caf22c945e325f8ed5176cb5a28745cf21388dd172cbbe13a8eea2ba45c32248b3a232435b20384ea2ef835a3bc4587272892514ec73a3de453309790a5149ca4223f8a45146c0a622881d112cc8b644344932db849a08e90a9106ceea17a440b08e88dd0e4cf82317435b1ee80e90c5c3160c884c20b8433b07b80dd062c4be06241fb0f1835907cc6761a288dd077c81a48a41670a385c9057ceea2e988f9) (ReplayFast.packedGroup 6 0x31583421c74f3f1f686a10d0c66638f90e61f88e0236b8dfe3658d8e129861a0b0803e0d08d5e3778da60ff825e3cf4c573158b0d1a8c61e1a84c571c5885a1998df21c786664398dde3808dae37e8dfe3658d8e128861a0b087f200f8faa09e82623678da603d809e3154fab1c0866636b8d9600f82c218680e6037836201c84f2201857238340233658dae01c8de603883620084df33808dfa0598d8d1ccc23e0e8849e1cc4c472248a0e3114cbf27586c21f7895a4128f35311cd0a37c4c0f13990bd2abc4a20634a0308588d91ccc97a1cc486726983e91cfc7de32f8f8d119c4661ce8e89119c7e61288e8a280873e11946a708e8b7a258863918bc95e34745bf1b190850a6c9622c141431f889662de849e18682c21ad862e3e888662ab8cf20858cb642282f20e28d6620991aa0a6873a3118faa30386a60508bd9140cb6e14085bd39ed05217843432598b7a08e853a309817e39e834142fcaa22e480e942ec8922798a8635c4be308d90a5233c4e626391ca19848c70288209170c08e18686ca27587de461906a3588e4623191e5082cbe2170416f1f98896047820a05b873e23350b7225809e33350b311f8ac942bc09e2f64e5f4158fd1357c09e047820a33f47471fb86be0318bfe2f28e4605f87464404ac73978ac5313c2963138d5d42ac95e3f44e5f1b28e5d429c2d204a8cfd425c232006422325682c20e9822116dc28616d4c5704781773158175424c9e62f34fd30b08fd1324c9e6324460318090953e4c7f24248f922d844f325989e6468421b08684f247c45ab25585aa28641633e18bd205880c50aec6ca2dd83ae08c82ba38d421f424821e490509f1b280360e44cd333487861e38d613ddca8a1f48cea33190c51a8cf761a886aa2ce4f77187894e3dd8bcd3f0c0461ad8fc1426c95a1ae89d61878d4e34e8cc63e387821de8bde00586ad425c6be0e88fdd145c7ee010811e080889a3048cb605b8746145506b00e8f0518ec4a218e4f9f27d85253cdc22e2128e75397ce5e3be464325986412aec9d63c14aaf12788660bd43432598ab9009c08a2ab80c631e8bfe0d08bca00947331ba8019190d06a0bd42bb2ab8d4d008c03e00841b3126803e04a82ba3de40230bd8c5a41e802206c404b1268e8e01240270078731006c0460098bfe031801a0058fdd009c0463918e5a009462f1f780462de897a3e7862e190873a32f4d5b2a88b8e2b588ee297887d34aca8e3cd472b08c8042183896a12681b2316906d06cc7ee41e8cc606c817d088cd2a1ca8fdd034c22221280d118ec7f23568c1e309908a18e4d5b1fc817e2ae87463564e6704782021cc4b272598b25219c7ea3168c5e331863b3ec886618e47af00e8b0639990351e7cbba25f8a6a1eb879e1724c932a18bdd26acbea324843d176c9aa1764acb04a8a8e05d874a2b24b632948b61424c21e478508f3ba8bbe2638ae9008c0221cc4ab72ad8a1934ac04634a4fef00f8fee0bd507300f808a0dd921a0124e8b1fc8e8941bc2c20e882f541acc5a317907a3ec8ab9419cce631c505b127901d072c7f62588b7a0e881c93dac03a3008f6a416505f1598345416cc024228d220068631413c60e25a82c24074f6b1a08f6934ac9761838d2a2b1503b08991a540dc20e4564d8703e8d85226c0320478899150c23200c82c22598f7a0e88541408c03225582c212983aa2c9cb2624e8391402c49a2b14fab1fd88572158b050d2c0463ea41cb12786de08f80520d281c93fdc20a4584fef2ab8c59334c61600a8cb21e28cd13aac9d61f68a8a1288b760438eaa35986963fd4feb2558a8a2dd90293f9c6e61f18c81318c97a3184c072da82263014fd70898fd53f7c04642f4f7f08b8f7d318c0461f48c620bd45d72f78d3a1754fdb2d49041020c08206943db0e683d93f5c07a3da410f2a2810d398c2323984ea33a88ca13f4c3aa0bd4fc31f18fa13efc60a44f4faf1f586693e5cf962394fab0b0896a43a8fa325a8b05079c1e62394f8f2568b053e0c97e3214b832e08aa62b64f7f1b688523b54c070328c0610a4f7b0e881e64204efb02383ae0314e8f1f9823a2ff8c0a2f28e9605f873e1024d6b1f9873233f8c261a98fd133fcc561cc48e32a48b562228fb921ec7d6010812e1858c1e304908a38e892e24d8eae1a988791cdc7c61ad888618588da3458d0a422873618f892e24a8cfe0048cd91cdc8862368d1618580060008fba24e8cd9132c04223942f30b0896a0bc4417105873e1cd8c99105c6b61f98e761058d121d18ef9063c23a1f88b7a1b08956487853a0638c26490417305c84ca1998dde1288d95132cde21288d9905cc1721998df63778dfe37e8d9618584ca2de8a8a1f2888604b823a36b8cee3aa8d8e25889563798cca380417337b8e1a3878de2366885a1f28b7a08e817238884ca36c8f7a37a86ce25880422388669132c23a2a287ca00f89662398f922724173216823a1878b7a04b87ca2a28baa2238daa25586da27284ca)) (q (ReplayFast.packedGroup 6 0x27b907d008c72202b8666024897e0448dde05b8d96008806a0fe821a37e87022ed8eea3c2824e451887e243831d086c72202b86661748db61fb804225f8dfe183862a17c86b608e821a1058b6e3828d4a1788dc60a484fa03e84221d08c99086c97e1c880ae1998dfe115848611b8dc643882a629a8d4a0c48c8638282d638388462318dbd01ac72202b86660448dde05b80221748db63658042024897e18a85f237f8d8e01a808e0e582321d18456121846e37190e20a98a6a0fa8aaa0868321008c72202b86663658dfe18a8dae01c82c21ca896a1268d8e0da8dfa1c0833a008416f024897e1c880ae199816e36b83b636383fa01580da34b826a0a9891e045874d0edc72202b86660448dde024816e36b896e383881a25f84ee3fc8e0a2cf85d236d850a37f89e618386be023814237e845a2ed841a3698d7e29a820e22a8dce16c8dc5050cb3e050416f024881a1c880ae1998112377897e05b8d8e05d836a37e87022ed828623d85b603987aa2888a350dac72202b866637f896a01182c218387de1ad8fa23318c5a3f782f20d8838a0a4924a36d4177115848211a8dc632a90e105bc72202b86660448dde0248dfe18386be02383a213790e235f8b2e2e88b8a2ed8e0a3838dfa050c8463114113024872202b866637f860e18a8a060928bba371814236580421fb81760fd84e61df8e0a04480aa37c86b6211816e4228b0624d836a373812a1188bea35780a23698dbe09790750daca0619980aa37c877e3828bba25f8dfe3d9917236f87a2028886e08288963838b5a369416f1998c1e345816e1d68da6383825e1648c31044c4e60fd806a198891e245908e1c2811105dc6663658042183862a2818dae01c82c212381763638df20ff8d5e036833f0978da505dc48e25a82c203e87ee010860e19986be0238af21458fde05d908a36983760468c1e36f8d8607b8c89050c0ae199824a3718bba25f8dfe18a881a12d84ea44b8dce2ba90be2a087ba247890e383833e3d889e600b8db60508dae0fd81a207f870a45141430b4860e25a845e0a58bde31282f1024c72202b866637f860e281802643987ea2588092377814236b85d236d836a3638f120fe805637e80da1ad8b7a07b825209a8da6367809e225884a3cd88563458d0a001886e3368eee0748dbe2738d310dac60e199803a1af808e0e5863e1eb8e463698bfe11680c608f8df9050c72202b8666281802643987ea0248dde37f8962056860e1c582c2011849e050860237e8d8e1c082863c580e6383836213c40931998dfe258860e281809202a81a237c8dae1ad82c20118fa232d8c92383915e1048541024c66637f8962183862a363803a1af808e18f8cb631a809236b83f60ed84e236d846637e828a2f085de15385f636f82ce27b836a0d145f71998f661048dce38382d232444671998d8e0238dfe2308a0e1c28e0e119915e150cdbe36989ee42d4093258803a18386be18f8e462ff8cb602386660b08bda3248e0e45784123698dbe27b80920718d61137c6be17f896a01482be11a863632842cb1f8884a08b8c2a3cd40a731a80a60b244d329a84971378419119cb9a3e743371318ab10c9c036127896641b42eb31282e9093c9ba442424b134879d086ca2e2b641b32718925009c0ae06c8336093871e1b1866638f90e63808dfe365803208d80263778b7a1288465009c6661748db6365823600c8dfe186898638f86c602380aa0fd8026115849611f85423718dce01a82a63d9881236f82ae27b836a0588eca31e88822258346369854e2b4402708d803218687e21b1808e19990a63738f6636f89ee0b3836a0098eca357821a0c988823698d9e0928dd5093c71e0cd808e19981b238f90e63808dfe3658dfa174861a00c87f236d85f637784a208c83964298dce093908233f8c260ab82ce2528fb236f83ca0d489f638389362b3424f38f87f2046811e36988b207a81da165859e0938dbe3838d9e03d8a4117dc66637f861a2618d9602a83f61448de601a8aee42285422588341150c4561258fce0c845132f088061bd85f61d88912144827d0d0ce3e1fc80323078d663998aca3699122373433706c8342150833518ec17243943372c386660cd45431998e3e43987e23638e0237f8d96332861a37986b6010896218f86a64228dde3078d16359816e369825e05490b2373434306c871e1998e3e4398df23638e0237f8d9637e8dde1c083fa0398cca3c2861a12880e207b8de6367802e2588f9218e8e0a2cb8c5106cc0ae0d0866606c88021b1808e1998e3e43987e23808dae37f8d96129861a0b0896615090ba41c8dde383841236f41b3199834206c88032c383371c58df506cc66638f90e637e8e0236b8dfe3658036129861a0b089661fc833637783a23de81b213c811e3738e0e36988ae2d743371998dfe25982c218684a600d808e0cd84f22e18e0e047864b08a8da50cdc4a61998dfe0e3837636d8dbe19283361048de63828e0e2cc88010d0c0ae) (ReplayFast.packedGroup 6 0x25c6663d9912227f8dbe3698b2a02588aa383406b1fc872202b89d6199861a2558dfa1b0806a36383f20588de60178af609d825e3678da603490b634241631998dfa186862a38e870632d80e642d833d01acb721c880ae1b0895600c82360588a1201a416300c808e2dc86c2199861a11f90e23d98dbe0b383860588d4e38d419b1c880ae199802213881a236381c637e845a203828a369819a379870e1fa8d6222088aa23d8b9e38341c71b2808e13886661f88b7206b8d623368de63458f4e23681bf07b819906bc666225889206f417f05b872202b89d6199861a255802236b82c205f8d9600f84a606b8dfa0718d8e0a385ba0d883ce13c901e27f8e0e2a38b2a43841c7129803e2558e5e0d041af12987f200f82c21c880ae275866618689561b08b7235790223498da63638a8e0978152438417f0b0816e1c880ae2758666186895605f8de606b8dfa155845a3638da61b283aa00d81c63168d4e33a8ab63f441c70238f861ab8bd207180c506bc2c2275866618689561b08b7206b8d8e0a0805a036836238d902a34e8a8642d81bf383915e36941af2dc86c20b089d6199861a255808e0ea90ba38d8e0e34e915e42d8da505fc2c205b872202b89d6199861a255862a1fa86ba0118fa21888cb63248bde3838a8e45790e236987be42d8df905bc02205ace221998e01050c3a62558b763fe89562dd849e3f880c103ec9562a38a79030cb761278b2501ac7e23a2817e1ce8e71012ca0e342875d009c03a0a64023434872202b8666281802201a802625f8dfe3798d961868ee60308dde0128cca3638032023823203e8dfa2ed9172373846e42940fb01a872202b866636580c23778022379804a3328d8e08c808e00c85d236d839628180263b98dfe186897e1b185be2fd8c022838e0e2e28aa21da91722b98dc6373845603e84fa05a404b1c880ae19980c23778a0601a80260088de63b98dfe1868d9636b803e126804a1bf816e37e8bb60508dce06b90a602780a23698dbe09883d616e41af07b820623d88b2369416f008872202b8666379804a1bf80c2377806a3658dae126803e37f82c21868a06009897e08e8d5e369816e0508dce04a90a61a780a235a8dbe2d583d60738e0d05bc7e608e88c212686661c88b2e2e88e0a21c884639d8d123a58bca32b8d8647884923718d9e36d853e06f41431c88a0601a80262aa802202b8666379804a1bf8d9636b803e0308dde3b98dfe25f8ae62b584ae293890e3718a4a03e83620fb8c4e36d404b1c880ae19980c2377806a3658dae126803e28180260088de63b98dfe186897e3638066023823242990e22aa804a37e8bb61bd8ad62468799012c3a219986c60128b2e2db80f32b58a5e38240c31c880ae1998dfe186806a36580223798a06009897e0928bba371809237380c21188dae33283f6363851200c808e2f88df9030c72202b8666281806a009824a3718dfe1868d960088de60b0803e12380c23638df20ff86fe357833e03940c301a872202b86663658a06009824a371848e00f80223798bba0248dce3b98dfe186808e42981ee08d881637e409312e8aaa1ff406b008872202b866637f8de618689823d3806a439809237780c236b896e13b8cca0188e0e3fc8d8e382808e03c8dfa2ed86f625140f31b18141030cf4e260866605d80c23638f3a1bf805a3ca855636d80de197879a0f58dfa07b825209a87b22468dbe3698d9e2b88ad6028856622585061318b2e3b7813637340c31998dfe02380360e880c237e845a2ed8da635f820e37381ae04d855e2ff8c3a074869640d40c3023866637f861a1b1823e16f8bf63008a0e3298e0e2e281de29a8a5e371850238240933d389821998dfe186824a2ee84b613a883a3d680923718dce42f8aea1ec8d8e36b82d21178e0e247890e246808e00d8f6244a864e36d8dfa1ac838e0a58a0e0ba406b008872202b86663798f4e2608dfe01a8dae1748cca0188db63638092377839603c8dfa11686f6369865e1e6820e1ed8922030845612f84d63738dc60b48a8e04d855e13e8c8d030c20e0e5808e018866631d832226782720f282ae3678dbe01d89ee159834631e8f8631080b6030869623c40f31c880ae1998022379806a36b8cca36385d236d809237783960188f4e2608dfe1f8823e2de816e0848dc60a984d626783220f280f20b8421329584fa35b416f2de8666115847212290e237180f3053819603c8102367807614182c9024c0623d383f6138819a09b8e1101ac0221c880ae1998de637f896601a8dde127809236386fe0168f2a15580de0d883d637e81ee0948dbe14e91fa36940931c880ae1998022379806a377849e37f89660b08f4e260861a0c9808e0e880363168c4a31784f23e18c6a383809237e845a1bd8b9622b8da615c88ee40d82721a6887e38989f6044d05e36f409308f853901ac66637f82c23d3861a3d68d8e023803601a8dfa0a2881501ac96619986c642e8e0e45784123698dbe0848896))) (q (q (ReplayFast.packedGroup 6 0x42391ee03f8bbe303891e29a890e2a087aa1ee90e209f8e0e2338dc60b486b22cd802e118811240a895a37984fe363808e42981ee08081c236941130d8833236d89ae0e79026363895a13f8de503cc72202b866601a80921df8e0a186816e27580a60088dfa1f986c22118b660448de6010895a03c83623204113199877e382861a3b98c0e383820a023809e0288d8e3698dbe017853103cc72202b866637e86c21f989d6010895a058873e08d8d8d029c06a024898e05b872202b8666365881a13b80a6116880a3698e0a03c8dde2da81120458de6018830231d8d82065827223a81a9045c09e18689d6199895a1ae8aba286800a353902a1ab8a8222a89322e38e0d044c3620eb8f4236340f32ef81fd029c06a024872202b866636584ee05b802237e80a603c8dde0448de6018830231d8d821c480d609a8e11044c72202b866637e8b7e1b0861a275862a2568cbe1c1906a3678f5e36340f31c880ae05b86c201a84ee206861a199877e30381a206b8e0a3838d8e2118b660238a0e0828d0a1f788d606f8de5029c72202b8666365809205b806a0d880a637783ae0e68d8e36d80560a88d2d029c72202b816e1b0806a206861a199877e30381a23828e0e3638846023839e0828db61f78426379409305b8722048895e02483a6029849a02b82c200f8666275861a0bd901e3178a823548d1e37e80f21b2869e3638b86046811e369826207040f301a8eea1c880ae199816e257811605f8de62cb8b6a26280f1029c092048816e01a87220298d9602b881a0448dfa0508de61ae8115050c45a369881a262855605d8d8e00d820e2b141171c880ae186816e27583a6257806a01182223c1845611a8b2e02f8aaa43841131c880ae186816e275806a20682c20e9895e2df86c218b8d4e34e8cc642d8da60528112379898a05d8392427800236386ae2208c21044c0461f78fa1024c16e048895e01a8722045815a0298dde02b82c200f89d6186809203f90e211d812a04489962fb8e0e0278649044c3620ea8d8e0a385b9024c72202b861a05b89d600f82c2056806a0088dfa1f986c202481122628ee60508b4e2d9814f38387723824143257839240a84561238a821a48a6a37141131c880ae37e86c218689d62578de601c87063e885c232d8d8e42d833e037409337e86c2275895e0d883aa0de81123638dbe27e81622e4858e379834e02482dd048cdb236b411705b806a1c8895e0458eea0298dde03f8bbe43882be36580ae0d684ea11689d6186802e02f8da62a0809e04d8bcd045c0a63778d9601a881a05b895e008872213a90be37e8e0e02b89fa18682c227488922d386c20448a1a4118d4e34e8a961ab90b6438808e3698d8e0978151044c3620de8dbe040c3520d5857e0b740a71c880a503ec7e621189ae3db840903dc2a206c406b1c8806a03bcdfe029c66602b406b43980a601a40c30e9814225080c1029c16e2dd872202b86660488dae03e80a636587f212882ba36380ee1ac86ba379805e3ad80e20378d9e0d883de0f1826203d821e36d8dbe3698bca141856640040ef1c880ae19984a21fc82ba36389d62dd895603b8db60e68e3616a8d4e1d28a56294907a3718e0a0878d9e09e854614340ef1c880ae1998b7610389a62718a0a3828d423c78b61029c0fa1c880ae199816e02986ba1b28de61558d8d029c72202b866603e845a369880e05b812236b89d62dd80ee3638056155828637980da46083620f18dce2af80a636f40ef1c880ae19980fa1168da6027880e05b812236b89d61868b7625583ae083906a38d8de63538d3a35189920188f8631a8ca6031903e00290e205384be03b819609c81160a9831a0b5811103ec72202b866605b812236b89d61868b76255802237e87e21b08aae365818e36380560668e363538d4234e8f223c790b63cd882603e8da63678dc643882520408189066c0561998dfa0d8839a0e080e20368db636f870607b826a09482a22648e123698fa6115809e2258d2a373418f1c880ae1998aae36586c21f889d61868b7602383ae38d8d4e34e8f221ab90b63cd8882369919236741231c880ae27586661868b7625582c212783a64278d8e0488dfa05f869e1ae8de61558d9600f8b8619084f2034811a04781ee38390e212c8da505fc72202b86660e982c2275909e363861a0e4822200f8de61558d95048c3a612782c21c880ae27586661868b7625587e21b0818e18b872e41180c23658d4e34e873a2a380023c886ae42d8e76438888236981ee05381d9025c55e048406b05b8956008872202b861a19989d6377817e0668d961fc806a0258d8e0fc828e13f8af60398de600b86b238e8cb60718b42383822a369809e04780d221a90e23d98dbd071c7f225583f2008806a0a380e61ac872202b866613f8de638e8e463508af600b89d61868aba28289a61038db60db8dbe3d98dce11f8cf1025c9d6199861a255808e00c80d24388f6602589fe2d08b2a38340d304a82d22a38bcd) (ReplayFast.packedGroup 6 0xd4834e27e8b222c78ad509ac9920ae87761c7881e0718f0205a83220e783920688ebe05f803204b87da25583de0ed90e20b486a20298de20eb82690edc2d60ed43df0ae87761c78f0205a8322255899220781c63af817e04b861e0d883c209a8eaa05843b70d4834e16689f90e6c2ba26487760c8839e0e481a21c78ebe05f80320e681ae3c0816a0ed90e61f689563e584a211f81623d990e10edc9920ae8776189871e17b881e1968f0205a83220e78ebe05f812e0e481a224f81620eb8306115830a0bf84c20d390e215382d23b64307299881e3c085ee20a8ae206f8b8e27e8ab20b583520ec8306161439f1dd871e2a08a8a2a790e64388ee629984c22b8439b0ae87761c78ebe05f87ce230812e0c8861e0e481a22648fba33b8882223888a029819605d817216890e607a853629981561c484c232143930ae87761c783c601780da03881ee1ac86fa1bf81ae05a83221898ebe0e4861e3c6817e02990e604b87ce2218b722a28fb90e4c2ba1dd871e18985ee05c89a2439436b1f687ca05f855606b40ff13b80fd09ac16a1ac80a6378826a3508f1e0ae87761c78322189851e05f810f1f684a2043426b0298de22dd899237b82ba1dd871e1768a1e06789b205b85ee09a43130c882ba182862a1ac80a63788dee1dd871e0c481a21c2870e00e836a385811e43987d22588d5601e847a06343130ae860a18a86b20298de237b87761c780da0d883fa0f183de05a8706066816e25689da0b383da3fa8d424398ce6299898e2a083110e3c2ba1dd871e12784824398f0e06241430ae87761c7849e120846a439818a438883204281410adc7020ad436f027813a2288a150dac3620e883960d6c1220d0cafa05b41b30ae812e1dd8322187871e3c081ae1f381b20688d023048c6e05d89f60d5835216882ae226819506cc2ba1dd871e3c081ae1f385ee04b815a18983223ac81b240490e6048802e2a2896605c82c21a880a50cfc2ba1dd871e05685a60e883a6068816a1bf8f0214d86390cec2c20c842bb21686660ae8df50cbc60a3ab88c90c8cdfe1998e1d0b8c0460b8431f00f82b208e8372079431b0e8849a1f5909507cc6d63dc87c607c41ff07f8e42239431320d85210c0c4a62c042f32de86ea3ae88410bac4a63fd42e30ac8bd90b2c20615b81d10aec02238f42b709880e50a9c08e00e80c50a8ce0e2d28e050a6d006197428b29b897e20c8ef109fca6e125427b29b84da10642771588e9d09bc4ea20c8a6646f872509aca7203d424f1f38e91043c956043424b011904d088c03641b421f1b28ef9086c7c63ef42131b58f69082c71a394411f266811d025c46e02542031fd873107fc0423eb41df00f9009073c0460bc41c71c68ecd03cc05a03c41c32618d4906fc8222e941b31bf865506bcdfa1998e1906acde61998de9068cd8e1998d91067ce0a1998e29066cdbe1998dc1065cda61998da9063cd9e1998da1062cdc61998dc9054c152375417f365866636641630588ddd05dce0e1998e2d05bcdb61998db9058c66637841531998dd9053c8322fc414b2eb886223e40ef13180ed050c4c6240412b2ed88222b5411f13b8bb61c941172d59195044c1063f140ff041826a06740fb2dd89ca1b68f9903cc10a20b84ce3a040ef2a98add02bc6d61a340a716980b201b40930ad809101aca7e01a409327b901d01ac9be0aa8efd012c8a20494023434872203b816e01a8722024898e02980ae19980f2377802237e8eea03f804a1ac86ba1b2869e1a58de6363805e3d180de3ad80e2241891a07b826236783de0f187b23698db636f8692047850615984563b7404b01a816e024898e1c880ae19980f2377802237e8eea03f80a601280fa37940ff2da8b5205340fb02b866603e8eea26380fe363805e3d186fa3ad891a24480e20378906367840e0f181ee09887a61ec8db636f8da6356869214180a2159811e383845622a8edd03fc61a2758666023823200c8eca03188822fd8c0a31a8d5228689362f6889a046812a36981ea438854e165834636f40fb0d883ae363805e1be80e1012c06a1c880ae199802237e8eea03c8dde186816e27580a6024898e010895a1fb8f8e3918d4201281122778b6a053404b0eb839a3638db610389a62718a0a2da8e09008c72202b866603c8dde186816e27580a601a809226380221f986c22df823a03f81123798ee60128d8e0458d163428d46393842a28689a624b840e36d80fa3828a5e1db8e0e27e88922c4886e153856236f81fa4384117199806a2378752211814d012c06a1c880ae199816e02989d618686c203c8dde2df80fe0448de63b9823a1f9809202380323be804a3a38e0e121876a3714113010895a3c140ff05b872202b866603c8dde2df86c202987e6275806a024898e0d883ae0e68d8e36d840e0a8832e26989c613d8e0a211840a3458d0e3518d762828afe2568a5a3798dc60178ffd03cc72202b861a05b89d619980a601a809226384e61df8e0a03c8eea)) (q (ReplayFast.packedGroup 6 0xf3859a17742030ae87c61dd83220b0896a073816202986b61878fde1158fc23318c5a422871e080817e0fd812e43986a22a08a66172420318787761c7830e4398a8a11791c20e690e1073c2ba1dd832225a87c618782c21c788c208081a20858fc21ad908a3918cc63458d42316862e05a81ce0d28fde13e8292115849e120846a05f90e606290e220c8a6625f810a10b828a3218ae22cb88be111849213741cf0d8838a05b89be0cc82920aa81ce1208189085c2ba0c8896a1f18dee19a8cc631682160d883a60e28e2236e89be0cc82920aa90ee07342170ae87c61dd832225a8dee19a8cc6316908a34586ce18782c21c78fde13e849e11a817e43990e2299821a07b8216050421b0ae87761c7883237b86ce1f1811606e81760f78e21080c2ba1dd832225a87c6187871e08d821a0c1823e0e8820232d8e4605f8f3200690e631b8bfe06e845611a8a6605d82a638885333e090e1147c2660ae88861dd866602386161b1851e0c880ba18981620d6823e37985be3b287c62ff892a3918b05147c2ba1dd8666200803200e84cf05f839f3af81a90bcc23e09982ba221877602386161b1832218982f20d681220b0803616f8eca2fd89ce27989ee2f68176066813a12d83550d6c2ba1dd86662008886185899206c851e0e7819a05f886e1f3812e1e542f30ae832208f8266221866602388c202a8de61c2873600e82f22db8b7e439819e15e8169099c36209981620eb83a20e5835a05a426714c819a0d882ba221877602386161b1832202e810204889ce0b080360ea8cd60db816a2f984ce104811a09945330dd837e048852b02e8161099c1d607a826622f451734e862d144c61a424445f1f2845d143c11a04e8252403450b1e48bed04dc13607d9015140c9ea41988d113ec49a0bd44f700d837613a44f315984eb2f48dd107fc04207f44e71598ec5138c7ce08e88e509bc562327419709b8195050c142065439b0e681950adc2b606544df3088195136cbb206544b312c819508ac22a06544d73228195133c58a06542470918195099c26606544bb1678195076c1da06541eb07a8195078c1e206541d70758195090c24206544b7168819512bc596065425f0978195116c49e11644a73f58e7e3df449708f8765051c14606544932238a0111ed1ae065427309c847907fc2061f581fd098c262065420f04e80860838ee10c0c97200f8301123c4a61f68bfa3fb8c1e00585ad11fc23e2db85cd11dcb921a144732e38685119c03a42844631f48cf5117c13a2238795096c25a065445b0dc82b2318442704f855a0b189a9108c08a0df80c5094c25206544171f4897a3f7440f22d8195102c616275895e0c58cd5095c25606543f725982c22a2812e00f8f3d0fac95e27582c200d86ca023831634f8a190f7cb8a03b4393023803a33443171de878e1e286a10c2c87a1f584c90c1c23e0e8849a1fe80190bfc66e1a28e6109ac83203f41bb2df86e60088b0e0c8895a0ae87c6181863e4228d163b58e5620f8886223819637b8ed2063810606e411320c883e2138852067811206342371b586be37b40bb0ae80a618587761c783220c1826a06582fe02e90e6263823624f830a06681ae028826e05f812e1f383160e48b3909bc26e0e6c5820e643170ae87760c8819a27b80a22638626185812e1f38b3a338802e0108cd60c581aa1ac8fc90e6c25614a43070ab82ce0b4819a17190e109ac2ba02988a202787760c886161c7826a439823624f819a06b89ee0c2830605f830e3af816a06a86ba2568d710c1c2ba02988a204e809e18587ce2ce83060e4c0320fc81a10c2c98e0ae87761c78a822a4885e2e481750c1c2ba228813a02786163388b3a335802e00c86b203881a109ac2ba02988a204e809e0c886162a2826a05f87da1e58b3a00b803201081a206a83920fc819a03886b221b426b0ae87760c88a8a02988a204e809e185871e3af81aa1f489621e58b3a253802e00e89ee068819a0f1828203640bb0ae83220bf830609a811a04b813e05f90e209580b90c1c2ae0b3819a0f088b90bfc0a60ae888622781ae08a817509ac2ba1dd83222a2862602986161c7826a06a899206c8ebe066817e02889ee1f68b3a338802e33586b20a6426b0ae8a8a02986161f4896233e8cea1a889ee00b803a0668532068423702982ba06c81aa18287761c7898e08d82ae0b583224388a9e09b893e04f817e05581ae1f580422218bc62ce81960238bb206842370f080a60ae81b206a860a1dd83520d389ce153857e162858e438819605d813e2a688a22ac898e1dd871e47b885e06b8b2e1f1902d06cc39206889920ae87761c783223af826a187839e05f81ae08d82fe0c190e63b9853629986b20e68b2e0f281b21158ae90c1c17e06b82360ae87ce04b877605c80a61048cee2d181750bfc39206882ba1dd871e3af817e09a81ae08d816a1c486f214d839a2dc90e509ac2ba1dd871e17b86262648f02207865a09a90e629983060c282fe) (ReplayFast.packedGroup 6 0x5281420268125052c96a0b080461828fde1e0901d020c3ee052827e05b819e06289b6020409307381ae04882ba0c882c2011862a1ac823606880d203980de01c809202c8dee05886d219d867205a83ee0f5816e06681a6116818a13490e5024c62a08d81a21ac81ce06b80d20378072039836204882ba0c8896a0b08046182869e1a686ba05a81660f581620668126050850a024412704e84f103fc16606b40d30a38286012816100ac2ba06b87c6012860a18a8322073805600a90e62de8a8a03481ee094873604e888e2ea8ded034c0da03783fa1c1404b0ae8776169804a06b81ce00a8639012c2ba05f87d6010860a1dd871e012817603f812612684a21218122439818a034827a005815d049c8a60498a920c840ff012817e09880fe048849a05540ff09882ba18280fe03480da00583fa057c16a0578321055c2ba05f87d6182862a048807203680de0d886b21c0816a25d833a3f7404b05f82ba1dd8096012826210383060a8409712684a211b812243981fa438404b05f82060ae87d6010812e2398c12113804a438809615781223278a9e0c8404b0c880420ae87d608188e6307812e182804a252892e2fa81fe0278ded012c2ba1f58042182804a37b81fe25a89360918121025c17e0ae877610d846e05582a208188e6304844e0c882d207580950a8c26210381d9091c2ba1f5804204b81fa439896212886a237b81fe098840e12e81e107ec98e3ba8e6d075c7761c78a822a78a8a43890e6130898e11c40ff0ae804204b860a034801603f81760ae87d61dd83222a4815e05a89860758f0a07a8bd606390e63098c2d057c2ba05d8a921f58b5227481fa25690e61288d2503fc0d205d82ba1f5804218287761c783620f180ce0fe819a057816a028822e37b86d20918321034c1760ae87d6010812e18287761c780fe05780d20a883c6066856a08b84ea0adc2ce0c842a303986b21c0816a0c8826b27482472568c81034c3620ae860a01087d605d80fe039870205a838206683220ed89d207e895a43880d243940ff0ae812e09888a60b28c3e30e8bea338894a0c840f7000802e05d80120ae856a03d81a203f83620e080da038816a1ac86fe1c081d606a81ae0108b561f1817e30d825103fc2ba1dd822e15a800a000802e1c785a60d18c7239680fe37b83221898a92140895209181aa17b8ea6070901205f81220778169091c2ba2a489620a890e5070c6261c785ee3a98f1a3d1863903fcc7a3108c7e000802e0ae889e1ab86b203781ee23c826209481ae05f85fa1b0803e06a816a332812103dc1760ae877608b856a0028002004871e13d803a00c84ce048402b14a80fe2cb860a1f1898e1dd871e2df8b562db816a05d819e0fe8a62053817e04b804215e89ba0c886b243e8a3a06689ce0b3802a37b821a1388c1e319908a18c85e61a0867e07080f6178818a05b82920d98329086c45611b8b82438402b18280a217e802903fc52a18287c61dd871e08683221cd80fe37b8d9a1b3812e238817609a888222382b63b4818e09181da0c1c1e212e81550adc0421dd871e29987c63458d124228bca46184ca05a845611b853109ac7761c7821a0c8873603f8d9a010812e37b86ce18287c609a88da24b8e4903fc0561dd871e20c80fe06384ee143821a18287c6263873637b8a661c986ce3b485222388d122a081763388b162c6888e09481e1086c23a086805605f42ab1dd871e299813e04b90e205f84c63e0426b1f1877609a871d0a8c96a04880ba058895a05a83fa25482ba18787761c78b0a00481d607a81ae2d587c609acbaa0cb802e08641eb1c78a6604a841a1308ab1075c2ba22288a60ad81ad057cb4a2cf8b52439819e05a870205740130ae877605d811a04e813e04b90e205f81d615384ae004822e06641d707581ea09688bd08bc9ea0c840130ae813a04b817e0e681621e1879205d822e068801206b823e2d589c23a786c637b401308b81a20ae813a04b817e0e681621e4878e001801e004811a1dd871e05d8272096818e075822612b819a0df834631e8c7e3e18d8a34880c62c482a21ac8b3e099c15e067422f0ae813a04b817e0e681621e4878e007801204687761c7817609484de07588be12b819a08b834631f8d8a2c48b3e2d4819e052816908bc3620e082b605a41fb05d8b520ae860a3ba87761c78a0626389d22a4895a27e8a6608b90e21308ae209981fa40b8b120078a7507ec54e15a81fa066426722088a609881e211281d908bca921dd843604f82d21588ab240c84562b8421b08e822e05f826a06342170ac8be5073c12201182ba1f1860a18a832207382020b081620d880a62218fc20998cb642281a2085821a04e90ad086c7761c7825e03680720c3839a43990e22a2813e1e542171ad82ba182862a230816a1c189d603990b609742030ae832207381620298fc232d86b6221896a1f1861e0b08fde115820205a89d61848fe642d83922f780a22cb8b4e0688a9e066817609790e2)))) (q (q (q (ReplayFast.packedGroup 6 0x4840f700380f600281ea06881fa0d8802e0ae83fa05a81fe06a804a00a80d203786b20c4832227881d6256902907fc1ea06885a6070c2ba1dd899207041fb0ae87761c781be048804600f81aa05f855606b8b7e2de816a07cceb243941bf16982ba1dd871e0fe816a2dd8b6a2df90e606781ae26381be13b804a07081a907ac036048803a06a803205f82ba1dd8ebe1c741271858126103825a0df808e07681e2046854e2f684ea2fd869a10841270df808e185813a22881261a684e506ec3620ae812206e85560a181aa039860a01180921c0816a0c883a60de82c2058819a02c810227589fa072c36e08a41bb04881a20e880360dd83aa058806e066816a02384120ce8322069c01205d82ba2a48152144414f0d880ba0588f4205381a1057c2ba1dd871e1558ebe068815b00d8121054c2ba1dd871e04c81aa3c08ebe05a895e04840bf0ae861e05d8a9200487761c780be068815206a8f0205a89d20258bce023806d054c0be068801205d82ba08d815205a89d2025839201b415302f81a208d82ba05d8a9200487761c78152048815a439897e2998129056c61e1f484161a8849e01b415308d82ba1dd871e09c818e18780ba047816243982261f486a2355807a37b4133254895a258896a05a90e607a812102fc55606a8f2e0ae861e05d8a92004877604c816202e80b2059812202486a2279836e05a824a41087d20e684562cb90e62ac80bd04cc55606a828600481760ae809605a870203980820fe8121044c2ba1dd871e25f8a6604481a23ac81aa012812a00a41130ae87761c78a6625f81762a48012006817e04a81ae2d5888a08f81321c9804e06a85ee14d8ebe1ac8a3228a81220bc892637b82920448e9a0bb404f08d804d04cc4561318cc2438412b20c85ea0cd8129025c61e2a489d22d485d62f390421a78ded008c0222c388322998aa60508ae206b898a07381a9014c2ba06a860625d80521bb809618f878204c82c20e441330ae860625d81320b09019025c1aa3318c5a02581330ae860625d80521bb83aa02a820201b82c242a815606b409739181aa01486ee0ae808e0b08409006c2ba00681aa04c819a022812e00c87761c782320c8861e0b38bea2f68c1e2fd84221ac853630590e5006c01a04880960d8814f0eb83960d08169025c01a048823601381ae0ae860a1f580321dd871e0c8814e11584a202590e605d8eea299898e17a8aea05a8b2e09a414f08d87d604b803208c90820c28c1e0848ded006c2360ae87d608c849a0e8801a25a832104cc2ba04b80321dd871e08c815a16981b2048849a0e8813206b87ce1388c1e3098c024158e9616f8dee1b782fe348847e05c85ee3b5801606790e639e816904cc1b204883a202a815a01982ba1dd871e08c813205386b217b8209053c08e0ae86160e8812e00c82320318bf60ce8bd904cc2ba1dd871e207803237b8f0217b8322189816a257865a1b8848e26290e5045c08a18282363b08465042ca6620c872603b845634d90e1013c10a2cb8b7a2df8b562db90e60ae816a05d819e1dd87c6013871e05f828a0538a6220c818a04880ee12080520e890e20c8896a43182be3a8410b0ae803a1dd804e0c8860605f81161c787c608f81324398962072863e118812242284561228d1606284423b4810a3bd819e151818d045c23e0458ded04cc7c608f8322013817e06e816a04c90c6440812219e868230683620e5834104cc23e06e816a1dd871e1f1908a3918d162ff81f211f8122053819d045c3221cd82b9013c23e0138116439815e0c84117013823e1f187761c781162df8b562db816a05d819e25f8a62086832218181a643881322a7817a38c8c1e3048c964228eae18f888224d843e1538552156815206689f619141a72988f8213081cd045c322013823e02a87c618a88c21818116431863e048895224a895a24d892e05a81fa06990e204c827633781760668b8a27d83ca1c28525069c7c6181804e045863e256816a43181221dd871e299823e1308f8206941fb1dd871e299845611b90e232181a705d812e23841171dd871e299823e4228e463078d1635081160938176115849a11b848604890e2062898e3218aa605a8d1a0eb842a1d58865057c6062de84a22588461026c9da05a40830b9836201182ba02481ce18281ae0c882c225a81563f782f60268786312819a21a8081055c7760c8871e126849e11a848205f90e6438818a3cb8a66134816a0508fda05d41432e380ed026c2ba1dd82e60c8896a0b0871e01181ce06b860a02483623f782f605287c21e187d63168c5e2fb817e3318f8635486aa09c90f237b818e179868219f903a06883d60ee816a05b842a0698b6a062852e06740830d8804608081ae0ae87760c8896a0b980a60588dee1c7860a066845a4398eea299808206884060c6808a25f812a17a817e2a084561318426438408337b80a605882ba11690e60d8804608081ae1dd83220b0871e18280d20128272063808205a89da) (ReplayFast.packedGroup 6 0xe817e01281aa06c812201c816a0f5841d01cc49a0ae87760c8871e0778c5a317907a3ec84e204380ca06b403b00d81a20ae87760c88626001871e014803a06a81b217b8ea6155805a048901226281ae05a90e61f280c100ec036068832200a80561c0816a2568f5200e8322001800e04882c202080be019c3560d4859a0b7405703780e6015808204840531ac80de015805a02481a900dc2ba1dd871e006817e00d882e01486b2071898205a86ca10c405300d81b204883a2006817e00182ba1dd871e0148bfe344806606b8f0209c816a06382263f5821e37b40670e8801a05f82ba1dd871e08f8f7216f8dee01e849601f818e2db816e04181b6152819d014c2ba1dd832200d81b204882c21c7801a05f882e02a861e0018e5a3e2832643985362628a6603a80521c4806605d801222f826e2f990e2021814607640670ae87761c78a660c881220b0861e001800e2e282aa03b8be60b7808612d835d014c3a20ae87760c882c2187871e3c0816a257815642a4037006817e0ae87760c880061c781aa08d804e06b82720638226005816a00e803637b82a62ff8e4639680264398a66047841a048845625a8221009c7d2009403b05381b900dc01a05f82ba1dd871e06a804e06b8272063807a0018322005816a0898236187903a2ff8e5a00d893604c820e10384b6078403708d82ba1dd8322187871e35587d24398a66047897e2ed81220428129005c01a05f82ba1dd871e06a804e06b827206382263cb823602a861e281895a0eb870e0058dee01e80ae355867e1f48c0609990e5005c95a18789d6023909a3b28a1a2208fb5001c02e00280f606b801606a81b2048803600f8006068817e0d883ce0f583ba058816a05b803a0e382ba1dd871e18983223a980d2257898a24e89d64398dee26c80f900ec2ba1dd871e00581aa06c812200f817e20b8036068800600b80d61898905005c02e010803a011817e06881220f18051003c01600b800e001812206c81aa010803a05f81a2014c0da054828205840170148362005812227382ba1dd871e189832218782c201c81aa01983ce05880b203880cb3c990e501cc1220b082ba024808225a816202983ce0e481a1014c01604889ce0ae80720688322019861e0b081aa014809225a816a3dd839227d90e601b83a20444067068801604889ce0ae8776189832218782c2032816201b808e05080664398a8a0fd8bce05f811a04e8256135406704882ba1dd83220b0861e1c785ee18985362628ee61ac865a0db819601941430ae87761c785ee0488952257896605a90e63b98ac1032c01604882ba1dd83220b0861e06889ce1c7801a0e8817e20b80b243985362628a6603a80ca257816a27d8a262b583361c940cb0ae89ce0c8861e0b081a20e880b243980ca40740eb2a08a9e2b884c643840cb1ac81a2006817e0e882ba1dd83220b0861e1c784560558726289871102cca8a259905901cc01604889ce0ae87761c7807206a80ca189832202c816203883a605a89823ac8ea618e40b300581220ae877601c81aa0c882c2187871e02c80ea4398a8a259836a2f186a204684d903aceb227e829e16382de0d340e30b081ae0ae87761c785a6034817e05c87ce08e849a43981e63ac895e05a40d30ae861e1dd871e17b882e0168ea6241901226286b20388169032c07206a801604889ce10e8556058817e126833e1be8f560ae87761c783223c981c618782c243989522a2901d01cc01604889ce0ae87761c7862a18280920c881ce0b0896a06b8f7603490e60368eea299807206e80be050814a2e382de11580ea2c8834d005c1b206a80ca005852a054c04a3d08029005c1b206a82ba1dd871e06882360c880ba058801a013817e06b8272053818e08981ea05a89f6047815243980be1f4801639a8b0507ac1a206c81aa27380ca02e816201381ae0ae87761c7801a05f8272063814e0c882361828a0625683b627e90e207582d22f783922fd903a37b40cb06c81aa0d883c60f083ca0ec81a2058816e01381ae0ae87761c7801a05f8272063822608d80760328c0a3548bfe391816a18289ce0c889fa25681d63e383da32c877a37b80163b2400f003812206c83c606a803a068400f003800a00b89ce0d882ba1dd871e00d804600f81a206a817e0f383d620b816205a85ee1898322194865a1ac898a038cfea439400703d81ae00d81a201181aa00b80e21bf816a0ae803e05f80da094888e0a081621dd871e20b800e00185ee1898322196895e26290e62a2849e3d240f703d812200d804600f81a206a855605f40f706c81aa010803a05f8f52068400300b81ea068800207e86fa06a8046034812203d80d907ec00207a81a200b80e203780f60a1812200f817d000c1ea068802e0ae87761c7802a06a800205a89821bf86260a640030e0800a07a81a200a81aa06b800e00b82ba1dd871e17b86260c889da0008dee1b68fea21d90e5000c2ba1dd8322189800e00086c2221835a3338516)) (q (ReplayFast.packedGroup 6 0x3c6b20ae800a05f812e001819a000816202980a218587761c780de039802e01783fe048816a0ac86c22f481ae3168302032400b000816200381aa00286b200581a20a084a9005c00a0ae87761c7800e06a800205880a61b286c6004c16a3c081ad002c00e06a800205880a60ae801206b88860028016068851e001819a04882b2000816202980a20ae86161dd86260c889ee0508cd61ab8cea1e48be5005c00a000816202982ba00481ae221800e06a800606680a218587761c7828201680f203780da06286fe0fc83e605a812205b89e20a583223338c4a060400b000816202982ba00481ae221800e06a800606680a218587761c7802e0028016068828203780da1bf83f205a812227886260c88cd63a9895e06440170008162029851e056401300381aa057800e06a855606882ba1dd871e09c818e0008162001819a02980a2185801207d88a20068f0205a4013001819a000816202980a20ae86160e6822a438817600482c6007400f00581a208d800d007c22e2278a15006c3862788ec9005c0020588282014800f001819a000816202980a20ae86160c880ba07382ce27b812206b804607281a5000c00606682ba00381220dc82b200581a2000801a0a1855601481aa18280561c0832205a896a2768156052401b00581a200a81aa00581a2000805a001819a00381220ac83720ae87761c785ee18983220349012026400300581a2001819a00381220dc80020ae877605f804a12681aa00681ae1f3831e189832224a80e1006c016068804a06a817e0038122001819a00082ba1dd871e3c0807205a40170ae87761c7801a05f801608f822606b827206340170ae8006066800200381220ac808a006817e0c882da187801600883721088d2208d8dee00781a9008c61e2fd8bfe2f68e5a046813e04e832643890e613184ba2a98451007c006066808a0ae87760c8861e005801a05f800e04882b2000871e00882f200740230ae87761c78322001819a000800e048861e0ac837227b80b24398a66022801602a85a6100840626f806a0aa8efe062886a0a48c4a0be401f06b827204982260634017001819a00381220ac8372000801d003c00e00581a1003c00e169815207081a9005c2ba1dd871e006817e0e7801a05f8006066837e00082ba1dd871e18a823601381ae09c818e08984662ff8e46008825a0c8802600590e60478169008c37e04e82b6045400f001819a00082ba1dd871e0d883220b38022068801a003817e3858ebe06a804e04581ae046813e004813a438825a12c4023001819a0ae83220b3861e0d8800216983fa05a89da07081aa012895a00e81be00a828601481d640a400f001819a02882ba185836200087761c7801a147817e06b827206382260038126007c176004856a08b84e9003c01a05f82ba1dd871e14781ae09c818e089800606680a21858362000801e0b190e212f800e096814640381da12c8062220817606a822e08d8ec9003c01a05f82ba1dd871e14781ae09c818e089800606680a20d8800215988a21468ec630f86ca300816a02d83e201d816d001c2ba1dd871e003800600d81ee00881b206a860a019816201b83620f183ca0ec81a205a816e08d804e00681ae05f8272096818e04e903601d8bfe0838e460ab835e1538ec61de8f8e0c8406f01981620ae802206c81aa1828036001800e1dd871e0d481520ab82d606890e208d804e00681ae05f8272096814e063808604d406702e802300d81ee001800e0ae8022019816202983ce09786160d5835204e809e228854e0ab88fe0744067008806605a807e00383d60d5854e048833a0d483220b7807a166806e0e2816e26f8a3e242833101fc6fe1c0802a06a407b0ae87760c8871e25a896607c81a901bc17600d81ee0018112439849e2d28e860bd4067048800600383a60c882c2257803a01982ba1dd8626008812200d800603380d602081aa01c89063d3817d00ec2ba05d8012025402301b816a068803a006817e04883a200d80060ae832218782c2257807a04e80860258bee05d8456127846a4398022438407b006817e0e882ba090825a06381ae1bc8b7e12983ea37b406f068803a006817e04883a200d80060ae87761c786260c8861e0b0806e37b807a0ef808205b81aa01f85ee2608f0220b820e196906206b824206186b228c8f72063872630085064398ca635e407b01b8dee04882ba0c882c218781a200e83a200d81ee001800e0d5835215382de16684ae05d8012229820e19d8ec501bc1220c882c2068803a006817e001800e023806e0d583520bc82de06b859a069406f02382ba1dd8626006817e0e88036001871e02081aa17b89823c0882e196906206b818628c8cba1c990e500ec1a2048800e058806e00e816a0f4810100ec08e00d81ee00182ba0ea86ca03183222fd82c225783161844037001800e0ae8322187803605880ba029810204883ce0f482c2068816a02389d61b2836e10284d60468be500dc00600d81a2) (ReplayFast.packedGroup 3 0x48803e0ac8be60db8cd62208479005c01e00382ba002817e04b8006066800205880a602886162218016335812200f8215007c01a06a800205880a6001819a27389f2278817605a8b9a0ff86fe291401b000816200681ae02e81cd006c2ba002817e1f58042003812e001819a000816202980a2185816605a801604882e225d8d05005c00214a400f0008162029800e06a86ba1ad80fe05a400f0ae800a05f812e001819a000816202980a218587761c7800e07b828e09781ae1f386c205a8cca260812200f82b22f18be62fa8a8230e8c1e146817a0ba857611590e611d8175))) (q (ReplayFast.packedGroup 2 0x1b286c600481a9001c00205880a6001819a00289ee0c8400b002817e00381a200c82ba04b8006066800205880a600580ba048401702886161dd82b20dd8be60db8bfe33580c622081ee11e400f0ae800a05f812e001819a000816202980a21858776003801a06a801e00581ae13f828e) (ReplayFast.packedGroup 1 0xae87761c7800205880a600381a20018236))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z946:=zu 18 0 [19,2,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z955:=zu 18 0 [22,2,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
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
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  intro h3 h5 h9 h45 h53 h69 h73 h81 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u3 (R u1 (zu 0 0 [1,2] (by decide)) 1) 3)
  have u17 := (R u3 (R u1 (zu 0 0 [2,16] (by decide)) 1) 3)
  have u66 := (R u69 (R u65 (zu 0 1 [1,4] (by decide)) 65) 69)
  have u67 := (R u69 (R u65 (zu 0 1 [2,4] (by decide)) 65) 69)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u102 := (R u101 (R u69 (zu 36 1 [37,4] (by decide)) 69) 101)
  have u103 := (R u101 (R u69 (zu 36 1 [38,4] (by decide)) 69) 101)
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u70 := (R u101 (R u69 (R u65 (zu 4 1 [5,0,36] (by decide)) 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 (zu 4 1 [6,0,36] (by decide)) 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 (zu 4 1 [0,12,36] (by decide)) 65) 69) 101)
  have u85 := (R u101 (R u69 (R u65 (zu 4 1 [0,20,36] (by decide)) 65) 69) 101)
  have u114 := (R (R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 (m.sepC 49 (by decide)) 114)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s23824 := ⟨⟨⟨⟨⟨(R u3 bk1.2.2.2.2.2 3),(zl 23 1 [22,21,19,31,7] (by decide)),(zu 43 0 [35,59,11] (by decide)),(zb 7 3 (by decide))⟩,⟨(zu 9 1 [11,13,25] (by decide)),(zu 29 0 [31,25,61] (by decide)),(R u114 bk113.1.2.1.1 114),(zb 42 4 (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(R u3 (zu 34 0 [35,38,2] (by decide)) 3),(R (R (R (zl 54 1 [52,50,62,38,22] (by decide)) u103 103) u115 115) u117 117),(R (R (R (m.outerC [1,37,55] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1026,(zu 39 1 [47,55,7] (by decide)),(zu 61 1 [63,53,45] (by decide)),Z1026⟩⟩,⟨⟨(R u3 (zu 3 0 [2,11,35] (by decide)) 3),(zl 26 0 [24,30,18,10,58] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 14 4 (by decide))⟩,⟨(R (zl 10 0 [11,8,14,26,42] (by decide)) u9 9),(zu 29 1 [25,21,61] (by decide)),bk49.2.1.2.1,(zb 55 2 (by decide))⟩,⟨Z804,(zl 35 0 [33,39,43,51,3] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide)),Z804⟩,⟨Z1171,bk41.1.1.1.2.2,(zu 63 0 [62,59,55] (by decide)),Z1171⟩⟩,⟨⟨(zu 5 0 [13,21,37] (by decide)),(zu 27 0 [25,31,19] (by decide)),(m.sepC 46 (by decide)),(zb 25 1 (by decide))⟩,⟨(zu 11 1 [9,3,27] (by decide)),(zu 30 1 [31,26,14] (by decide)),(R u114 (zu 51 1 [49,55,35] (by decide)) 114),(m.conC 6 (by decide))⟩,⟨Z820,bk37.1.1.2.2.1,(m.sepC 58 (by decide)),Z820⟩,⟨Z1210,bk41.2.2.1.2.2,(zu 63 1 [62,61,59] (by decide)),Z1210⟩⟩,⟨⟨(zl 7 0 [6,5,15,23,39] (by decide)),(zu 27 1 [26,19,59] (by decide)),(m.sepC 47 (by decide)),(zb 35 3 (by decide))⟩,⟨(R (R (zl 13 1 [12,9,5,29,45] (by decide)) u70 70) u77 77),(zu 31 1 [30,29,27] (by decide)),(zu 53 1 [55,61,21] (by decide)),(R (R (R (m.outerC [1,22,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R u3 Z946 3),(zu 39 0 [38,47,55] (by decide)),(zl 59 0 [58,57,63,51,27] (by decide)),(R u3 Z946 3)⟩,⟨Z1232,(m.sepC 43 (by decide)),(zu 63 1 [55,47,31] (by decide)),Z1232⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.1 3),(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 43 1 [42,35,59] (by decide)),(zb 11 0 (by decide))⟩,⟨(R (R (zl 9 1 [8,11,1,25,41] (by decide)) u66 66) u73 73),(zu 29 0 [25,21,61] (by decide)),(R u114 bk113.1.2.2.1 114),(zb 47 2 (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 34 0 [38,42,50] (by decide)),(zl 55 0 [54,53,51,39,23] (by decide)),(R (R (R (m.outerC [1,38,41] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1037,(R (R (zl 39 1 [38,37,47,55,7] (by decide)) u102 102) u103 103),(zl 62 0 [63,58,54,46,30] (by decide)),Z1037⟩⟩,⟨⟨(zu 3 0 [7,19,35] (by decide)),(zl 26 1 [27,30,18,10,58] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 19 2 (by decide))⟩,⟨(zu 10 1 [14,26,42] (by decide)),(zu 30 0 [31,28,26] (by decide)),(m.sepC 51 (by decide)),(zb 55 5 (by decide))⟩,⟨Z808,(zl 35 1 [34,33,39,43,3] (by decide)),(zu 57 0 [59,61,41] (by decide)),Z808⟩,⟨(R (R Z1197 u71 71) u85 85),bk105.1.1.2.2.2,(zu 63 0 [62,55,31] (by decide)),(R (R Z1197 u71 71) u85 85)⟩⟩,⟨⟨(zu 6 0 [7,14,22] (by decide)),(zu 27 0 [25,19,59] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 26 3 (by decide))⟩,⟨(zl 11 1 [10,9,15,27,43] (by decide)),(zu 30 1 [31,14,62] (by decide)),(R u114 (zu 51 1 [49,35,19] (by decide)) 114),(R (R (R (m.outerC [1,7,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z883,(zl 37 0 [39,33,45,53,5] (by decide)),(zu 58 0 [62,50,42] (by decide)),Z883⟩,⟨Z1214,bk41.2.1.2.2.1,(zu 63 1 [62,59,31] (by decide)),Z1214⟩⟩,⟨⟨(zu 7 1 [3,15,39] (by decide)),(zu 27 1 [25,31,59] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 37 5 (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(zu 54 0 [55,50,62] (by decide)),(R (R (R (m.outerC [1,26,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R u3 Z956 3),(zu 39 0 [37,35,55] (by decide)),(zl 59 0 [57,63,51,43,27] (by decide)),(R u3 Z956 3)⟩,⟨Z1236,(zu 43 0 [42,35,59] (by decide)),(m.conC 10 (by decide)),Z1236⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.1 3),(zl 25 0 [27,29,17,9,57] (by decide)),(zu 43 1 [41,47,59] (by decide)),(zb 11 4 (by decide))⟩,⟨(zu 10 0 [11,14,26] (by decide)),(zu 29 1 [28,25,21] (by decide)),(R u114 bk113.1.1.1.2 114),(zb 47 5 (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(R (R (R (R (zl 34 1 [35,32,38,50,2] (by decide)) u67 67) u97 97) u103 103) u115 115),(zu 55 1 [54,53,23] (by decide)),(R (R (R (m.outerC [1,38,55] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1041,(m.sepC 41 (by decide)),(zu 62 1 [58,54,30] (by decide)),Z1041⟩⟩,⟨⟨(zu 3 1 [11,19,35] (by decide)),(zu 27 0 [26,25,11] (by decide)),(zu 45 1 [47,41,61] (by decide)),(zb 21 2 (by decide))⟩,⟨(zu 11 0 [10,15,27] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zu 51 0 [50,59,35] (by decide)),(m.conC 8 (by decide))⟩,⟨Z812,(zl 35 1 [33,39,43,51,3] (by decide)),(zu 57 1 [59,61,41] (by decide)),Z812⟩,⟨Z1201,bk105.1.2.2.2.1,(zu 63 0 [61,59,31] (by decide)),Z1201⟩⟩,⟨⟨(R u3 (zu 6 0 [2,22,38] (by decide)) 3),(zu 27 0 [31,11,59] (by decide)),(zu 46 0 [42,38,14] (by decide)),(zb 31 2 (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 30 1 [22,14,62] (by decide)),(zu 51 1 [59,35,19] (by decide)),(R (R (R (m.outerC [1,13,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R u114 Z922 114),bk37.2.1.2.2.2,(zu 58 1 [59,62,42] (by decide)),(R u114 Z922 114)⟩,⟨Z1218,bk105.2.2.1.2.2,(zu 63 1 [61,59,55] (by decide)),Z1218⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,3,23,39] (by decide)) u70 70) u71 71),(zu 27 1 [31,19,11] (by decide)),(zu 47 1 [45,39,63] (by decide)),(zb 38 4 (by decide))⟩,⟨(R (R (zl 14 1 [15,12,6,30,46] (by decide)) u71 71) u77 77),(zl 31 1 [29,27,23,15,63] (by decide)),(zu 54 0 [55,38,22] (by decide)),(R (R (R (m.outerC [1,31,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(zu 39 0 [37,55,7] (by decide)),(zl 59 1 [58,57,51,43,27] (by decide)),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1240,(zu 43 0 [41,47,59] (by decide)),(zb 2 1 (by decide)),Z1240⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,7,11] (by decide)) 3),(zl 25 1 [27,29,17,9,57] (by decide)),(zu 43 1 [41,59,11] (by decide)),(zb 13 4 (by decide))⟩,⟨(zu 10 0 [11,26,42] (by decide)),(zu 29 1 [31,21,13] (by decide)),bk49.2.2.2.1,(zb 50 4 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(zu 55 1 [63,39,23] (by decide)),(R (R (m.outerC [7,38,50] (by decide)) u103 103) u115 115)⟩,⟨(R (R Z1144 u70 70) u85 85),bk41.1.2.1.2.1,(zu 63 0 [62,61,59] (by decide)),(R (R Z1144 u70 70) u85 85)⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,11,19,35] (by decide)) u66 66) u67 67),(zu 27 0 [26,31,59] (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u102 102) u109 109),(zb 22 2 (by decide))⟩,⟨(zl 11 0 [10,9,15,27,43] (by decide)),(zu 30 0 [26,14,62] (by decide)),(zu 51 0 [55,59,19] (by decide)),(m.conC 0 (by decide))⟩,⟨Z816,bk37.1.2.1.2,(R u114 (zu 57 1 [61,49,41] (by decide)) 114),Z816⟩,⟨Z1206,(zl 41 1 [43,45,33,57,9] (by decide)),(zu 63 0 [59,55,47] (by decide)),Z1206⟩⟩,⟨⟨(zu 7 0 [6,15,23] (by decide)),(zu 27 1 [26,31,19] (by decide)),(zu 46 1 [47,42,14] (by decide)),(m.conC 11 (by decide))⟩,⟨(zu 13 1 [9,29,45] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),(zu 53 0 [55,37,21] (by decide)),(R (R (R (m.outerC [1,19,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R u3 Z942 3),(m.sepC 39 (by decide)),(R (R (zl 58 1 [56,62,50,42,26] (by decide)) u115 115) u121 121),(R u3 Z942 3)⟩,⟨Z1228,bk105.2.1.2.1,(zu 63 1 [61,55,31] (by decide)),Z1228⟩⟩,⟨⟨(m.sepC 9 (by decide)),(R (R (zl 28 1 [30,24,20,12,60] (by decide)) u77 77) u85 85),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 41 4 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(R (R (R (zl 33 1 [32,35,37,41,1] (by decide)) u66 66) u97 97) u102 102),(zu 54 0 [62,38,22] (by decide)),(R (R (R (m.outerC [1,37,41] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1013,(zu 39 0 [47,55,7] (by decide)),(zu 60 1 [61,62,28] (by decide)),Z1013⟩,⟨Z1244,(zu 43 0 [41,59,11] (by decide)),(zb 2 5 (by decide)),Z1244⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.1 3),(zl 23 1 [22,19,31,7,55] (by decide)),(zu 43 1 [42,47,35] (by decide)),(zb 7 4 (by decide))⟩,⟨(zu 9 1 [11,13,41] (by decide)),(zu 29 0 [31,21,13] (by decide)),(R u114 bk113.1.1.2.2.1 114),(zb 42 5 (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 34 0 [35,42,50] (by decide)),(m.sepC 55 (by decide)),(R (R (R (m.outerC [1,37,59] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1027,(R (R (zl 39 1 [38,37,35,47,55] (by decide)) u102 102) u103 103),(zl 61 1 [63,57,53,45,29] (by decide)),Z1027⟩⟩,⟨⟨(R u3 (zu 3 0 [2,19,35] (by decide)) 3),(zu 26 1 [24,10,58] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 17 0 (by decide))⟩,⟨(zu 10 1 [11,14,26] (by decide)),(zu 29 1 [25,13,61] (by decide)),bk49.2.2.1.2.1,(zb 55 3 (by decide))⟩,⟨Z805,(zu 35 1 [33,39,3] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide)),Z805⟩,⟨Z1173,bk41.1.1.2.1,(zu 63 0 [62,59,47] (by decide)),Z1173⟩⟩,⟨⟨(R u3 (zu 6 0 [7,2,14] (by decide)) 3),(zu 27 0 [25,31,11] (by decide)),(zu 46 0 [47,42,38] (by decide)),(zb 25 3 (by decide))⟩,⟨(zu 11 1 [15,3,27] (by decide)),(zu 30 1 [31,26,62] (by decide)),(R u114 (zu 51 1 [49,55,19] (by decide)) 114),(zb 62 2 (by decide))⟩,⟨Z821,bk37.1.2.2.2.1,(zu 58 0 [59,62,50] (by decide)),Z821⟩,⟨Z1211,bk41.2.1.2.2.2,(zu 63 1 [62,61,55] (by decide)),Z1211⟩⟩,⟨⟨(zl 7 0 [6,3,15,23,39] (by decide)),(zu 27 1 [26,11,59] (by decide)),(zu 47 0 [46,63,15] (by decide)),(zb 35 4 (by decide))⟩,⟨(zu 14 0 [15,10,46] (by decide)),(zu 31 1 [30,29,63] (by decide)),(R u114 (zu 53 1 [49,61,21] (by decide)) 114),(R (R (R (m.outerC [1,25,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R u3 Z953 3),(zu 39 0 [38,47,7] (by decide)),(zl 59 0 [58,57,63,43,27] (by decide)),(R u3 Z953 3)⟩,⟨Z1233,(zu 43 0 [42,47,35] (by decide)),(m.conC 7 (by decide)),Z1233⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.1 3),(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 43 1 [42,35,11] (by decide)),(zb 11 1 (by decide))⟩,⟨(R (R (zl 9 1 [8,13,1,25,41] (by decide)) u66 66) u73 73),(zu 29 0 [21,13,61] (by decide)),(R u114 bk113.1.2.1.2 114),(zb 47 3 (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(R u3 (zu 34 0 [38,42,2] (by decide)) 3),(zl 55 0 [54,53,63,39,23] (by decide)),(R (R (R (m.outerC [1,38,42] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1038,bk41.1.1.1.1,(zu 62 1 [63,58,46] (by decide)),Z1038⟩⟩,⟨⟨(zu 3 1 [7,11,19] (by decide)),(m.sepC 27 (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 19 3 (by decide))⟩,⟨(R (R (zl 10 1 [11,8,2,26,42] (by decide)) u67 67) u73 73),(zu 30 0 [31,28,22] (by decide)),(zu 51 0 [50,55,59] (by decide)),(zb 59 0 (by decide))⟩,⟨Z809,(zl 35 1 [34,33,39,51,3] (by decide)),(zu 57 0 [59,41,25] (by decide)),Z809⟩,⟨(R (R Z1198 u71 71) u85 85),bk105.1.1.2.2.1,(zu 63 0 [62,47,31] (by decide)),(R (R Z1198 u71 71) u85 85)⟩⟩,⟨⟨(zu 6 0 [7,22,38] (by decide)),(zu 27 0 [25,11,59] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 26 4 (by decide))⟩,⟨(zl 11 1 [10,9,3,27,43] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zu 51 1 [55,59,35] (by decide)),(R (R (R (m.outerC [1,11,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z894,bk37.2.2.2.1,(zu 58 0 [62,50,26] (by decide)),Z894⟩,⟨Z1215,(zl 42 0 [43,46,34,58,10] (by decide)),(zu 63 1 [62,55,47] (by decide)),Z1215⟩⟩,⟨⟨(zu 7 1 [15,23,39] (by decide)),(zu 27 1 [25,19,11] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 38 0 (by decide))⟩,⟨(R (R (zl 14 1 [15,12,10,6,30] (by decide)) u71 71) u77 77),(zl 31 1 [30,29,27,15,63] (by decide)),(zu 54 0 [55,50,38] (by decide)),(R (R (R (m.outerC [1,28,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z967,(zu 39 0 [37,35,7] (by decide)),(zl 59 1 [58,57,63,51,43] (by decide)),Z967⟩,⟨Z1237,(zu 43 0 [42,35,11] (by decide)),(m.conC 11 (by decide)),Z1237⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.2 3),(zu 25 1 [27,17,9] (by decide)),(zu 43 1 [41,47,11] (by decide)),(zb 11 5 (by decide))⟩,⟨(zu 10 0 [11,14,42] (by decide)),(zu 29 1 [31,25,21] (by decide)),(R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114),(zb 50 0 (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(R (R (R (R (zl 34 1 [32,38,42,50,2] (by decide)) u67 67) u97 97) u103 103) u115 115),(zu 55 1 [54,63,39] (by decide)),(R (R (R (m.outerC [1,38,59] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1044,bk41.1.1.2.2.2,(zl 62 1 [63,60,54,46,30] (by decide)),Z1044⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,7,11,19] (by decide)) u66 66) u67 67),(zu 27 0 [26,25,59] (by decide)),(zu 45 1 [47,41,13] (by decide)),(zb 21 3 (by decide))⟩,⟨(zu 11 0 [15,27,43] (by decide)),(zu 30 0 [31,22,14] (by decide)),(zu 51 0 [50,59,19] (by decide)),(zb 59 3 (by decide))⟩,⟨Z813,bk37.1.1.1.1,(R u114 (zu 57 1 [59,49,41] (by decide)) 114),Z813⟩,⟨Z1203,bk105.1.2.2.2.2,(zu 63 0 [61,55,47] (by decide)),Z1203⟩⟩,⟨⟨(zu 6 0 [14,22,38] (by decide)),(zu 27 0 [19,11,59] (by decide)),(zu 46 0 [42,62,14] (by decide)),(zb 31 3 (by decide))⟩,⟨(zl 13 0 [12,15,5,29,45] (by decide)),(m.sepC 31 (by decide)),(m.sepC 53 (by decide)),(R (R (R (m.outerC [1,14,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R u114 Z924 114),bk37.2.2.1.1,(zu 58 1 [59,62,26] (by decide)),(R u114 Z924 114)⟩,⟨Z1219,bk105.2.1.2.2.2,(zu 63 1 [61,59,47] (by decide)),Z1219⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,15,23,39] (by decide)) u70 70) u71 71),(zu 27 1 [31,19,59] (by decide)),(zu 47 1 [45,39,15] (by decide)),(zb 38 5 (by decide))⟩,⟨(R (zl 14 1 [15,10,6,30,46] (by decide)) u71 71),(m.sepC 33 (by decide)),(zu 54 0 [50,62,38] (by decide)),(R (R (R (m.outerC [1,35,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z989,(zu 39 0 [35,47,55] (by decide)),(zl 59 1 [58,63,51,43,27] (by decide)),Z989⟩,⟨Z1241,(zu 43 0 [41,47,11] (by decide)),(zb 2 2 (by decide)),Z1241⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,7,19] (by decide)) 3),(m.sepC 26 (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 14 0 (by decide))⟩,⟨(R u3 (zu 10 0 [14,2,26] (by decide)) 3),(zu 29 1 [31,21,61] (by decide)),bk49.2.2.1.2.2,(zb 50 5 (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide)),(R (R (m.outerC [11,38,50] (by decide)) u103 103) u115 115)⟩,⟨(R (R Z1145 u70 70) u85 85),bk41.1.2.1.2.2,(zu 63 0 [62,61,55] (by decide)),(R (R Z1145 u70 70) u85 85)⟩⟩,⟨⟨(zu 5 0 [7,13,21] (by decide)),(zu 27 0 [26,19,11] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u102 102) u109 109),(zb 22 3 (by decide))⟩,⟨(zl 11 0 [10,9,3,27,43] (by decide)),(zu 30 0 [22,14,62] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 61 1 (by decide))⟩,⟨Z817,bk37.1.2.2.1,(R u114 (zu 57 1 [61,49,25] (by decide)) 114),Z817⟩,⟨Z1207,(m.sepC 42 (by decide)),(zu 63 0 [59,55,31] (by decide)),Z1207⟩⟩,⟨⟨(zl 7 0 [6,5,3,15,23] (by decide)),(zu 27 1 [26,31,11] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 35 0 (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,5,29] (by decide)) u70 70) u77 77),(zl 31 0 [30,29,23,15,63] (by decide)),(zu 53 0 [61,37,21] (by decide)),(R (R (R (m.outerC [1,21,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z943,(zu 39 0 [38,35,47] (by decide)),(zu 59 0 [58,63,27] (by decide)),Z943⟩,⟨Z1229,bk105.2.1.1.2,(zu 63 1 [59,55,47] (by decide)),Z1229⟩⟩,⟨⟨(zu 9 0 [11,13,41] (by decide)),(m.sepC 29 (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 42 0 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(m.sepC 34 (by decide)),(zu 54 1 [55,62,22] (by decide)),(R (R (R (m.outerC [1,37,42] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1014,(zu 39 1 [35,47,55] (by decide)),(R (R (R (zl 60 1 [61,62,56,52,44] (by decide)) u109 109) u117 117) u121 121),Z1014⟩,⟨Z1245,(zu 43 0 [47,35,59] (by decide)),(zb 7 0 (by decide)),Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.2 3),(zu 24 0 [25,26,28] (by decide)),(zu 43 1 [42,47,59] (by decide)),(zb 7 5 (by decide))⟩,⟨(zu 9 1 [11,25,41] (by decide)),(zu 29 0 [31,21,61] (by decide)),(R u114 bk113.1.1.2.1 114),(zb 47 0 (by decide))⟩,⟨(zu 15 0 [14,11,47] (by decide)),(R u3 (zu 34 0 [35,42,2] (by decide)) 3),(zl 55 0 [54,53,51,63,39] (by decide)),(R (R (R (m.outerC [1,37,61] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1032,(R (R (zl 39 1 [38,37,35,47,7] (by decide)) u102 102) u103 103),(m.sepC 62 (by decide)),Z1032⟩⟩,⟨⟨(zu 3 0 [7,11,19] (by decide)),(zu 26 1 [30,10,58] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 19 0 (by decide))⟩,⟨(zu 10 1 [11,14,42] (by decide)),(zu 29 1 [21,13,61] (by decide)),bk49.2.2.1.1,(m.conC 9 (by decide))⟩,⟨Z806,(zu 35 1 [39,51,3] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide)),Z806⟩,⟨Z1192,bk41.1.2.2.2.1,(zu 63 0 [62,59,31] (by decide)),Z1192⟩⟩,⟨⟨(R u3 (zu 6 0 [7,2,22] (by decide)) 3),(zu 27 0 [25,31,59] (by decide)),(zu 46 0 [47,42,62] (by decide)),(zb 26 0 (by decide))⟩,⟨(zl 11 1 [10,9,15,3,27] (by decide)),(zu 30 1 [31,22,14] (by decide)),(R u114 (zu 51 1 [49,59,35] (by decide)) 114),(zb 62 5 (by decide))⟩,⟨Z822,bk37.1.2.2.2.2,(zu 58 0 [59,50,42] (by decide)),Z822⟩,⟨Z1212,bk41.2.1.2.1,(zu 63 1 [62,59,55] (by decide)),Z1212⟩⟩,⟨⟨(zl 7 0 [5,3,15,23,39] (by decide)),(zu 27 1 [25,31,19] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zb 37 1 (by decide))⟩,⟨(zu 14 0 [15,6,46] (by decide)),(zu 31 1 [30,27,15] (by decide)),(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u102 102) u117 117),(R (R (R (m.outerC [1,25,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z954,(zu 39 0 [38,55,7] (by decide)),(zl 59 0 [58,57,51,43,27] (by decide)),Z954⟩,⟨Z1234,(zu 43 0 [42,47,59] (by decide)),(m.conC 8 (by decide)),Z1234⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.2 3),(zu 25 0 [27,17,9] (by decide)),(zu 43 1 [42,59,11] (by decide)),(zb 11 2 (by decide))⟩,⟨(m.sepC 10 (by decide)),(zu 29 1 [28,31,25] (by decide)),(R u114 bk113.2.1.1.1 114),(zb 47 4 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(R u3 (zu 34 0 [38,50,2] (by decide)) 3),(zl 55 0 [54,51,63,39,23] (by decide)),(R (R (R (m.outerC [1,38,47] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1039,bk105.1.1.1.1,(zu 62 1 [63,58,30] (by decide)),Z1039⟩⟩,⟨⟨(zu 3 1 [7,11,35] (by decide)),(zu 27 0 [26,25,31] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 19 4 (by decide))⟩,⟨(m.sepC 11 (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 51 0 [50,55,35] (by decide)),(zb 59 1 (by decide))⟩,⟨Z810,(zl 35 1 [34,33,43,51,3] (by decide)),(zu 57 0 [61,41,25] (by decide)),Z810⟩,⟨(R Z1199 u71 71),bk105.1.2.1.1,(zu 63 0 [61,59,55] (by decide)),(R Z1199 u71 71)⟩⟩,⟨⟨(R u3 (zu 6 0 [2,14,22] (by decide)) 3),(zu 27 0 [31,19,11] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 31 0 (by decide))⟩,⟨(zl 11 1 [10,15,3,27,43] (by decide)),(zu 30 1 [26,22,62] (by decide)),(zu 51 1 [55,59,19] (by decide)),(R (R (R (m.outerC [1,11,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),bk37.2.2.2.2.1,(zu 58 0 [62,42,26] (by decide)),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1216,bk105.2.2.2.1,(zu 63 1 [62,55,31] (by decide)),Z1216⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,3,15,23] (by decide)) u70 70) u71 71),(zu 27 1 [25,19,59] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zb 38 2 (by decide))⟩,⟨(R (R (zl 14 1 [15,12,10,6,46] (by decide)) u71 71) u77 77),(zl 31 1 [30,29,23,15,63] (by decide)),(zu 54 0 [55,50,22] (by decide)),(R (R (R (m.outerC [1,28,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(zu 39 0 [37,47,55] (by decide)),(zl 59 1 [58,57,63,51,27] (by decide)),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1238,(zu 43 0 [42,59,11] (by decide)),(zb 2 0 (by decide)),Z1238⟩⟩⟩,⟨⟨⟨(R u3 (zl 2 0 [3,6,10,18,34] (by decide)) 3),(zl 25 1 [24,27,29,17,57] (by decide)),(zu 43 1 [41,35,59] (by decide)),(zb 13 1 (by decide))⟩,⟨(R u3 (zu 10 0 [11,2,26] (by decide)) 3),(zu 29 1 [31,25,13] (by decide)),bk49.2.2.2.2.1,(zb 50 2 (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(m.sepC 35 (by decide)),(zu 55 1 [53,63,39] (by decide)),(R (R (R (m.outerC [1,38,61] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1121,bk41.1.1.2.2.1,(zl 62 1 [63,58,54,46,30] (by decide)),Z1121⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,7,11,35] (by decide)) u66 66) u67 67),(zu 27 0 [26,31,19] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 22 0 (by decide))⟩,⟨(zl 11 0 [10,9,15,3,27] (by decide)),(zu 30 0 [31,22,62] (by decide)),(zu 51 0 [50,35,19] (by decide)),(zb 59 4 (by decide))⟩,⟨Z814,bk37.1.1.2.2.2,(R u114 (zu 57 1 [59,49,25] (by decide)) 114),Z814⟩,⟨Z1204,bk105.1.1.2.1,(zu 63 0 [61,55,31] (by decide)),Z1204⟩⟩,⟨⟨(m.sepC 7 (by decide)),(zu 27 1 [26,25,31] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 31 4 (by decide))⟩,⟨(zl 13 0 [15,9,5,29,45] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),(zu 53 0 [55,61,37] (by decide)),(R (R (R (m.outerC [1,14,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R u114 Z927 114),bk37.2.2.1.2.1,(zu 58 1 [59,42,26] (by decide)),(R u114 Z927 114)⟩,⟨Z1220,bk105.2.2.1.1,(zu 63 1 [61,59,31] (by decide)),Z1220⟩⟩,⟨⟨(R (zl 7 1 [6,3,15,23,39] (by decide)) u71 71),(zu 27 1 [31,11,59] (by decide)),(zu 47 1 [39,63,15] (by decide)),(zb 41 0 (by decide))⟩,⟨(R (R (zl 14 1 [12,10,6,30,46] (by decide)) u71 71) u77 77),(zu 33 0 [35,37,41] (by decide)),(zu 54 0 [50,62,22] (by decide)),(R (R (R (m.outerC [1,35,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1010,(zu 39 0 [35,47,7] (by decide)),(zl 59 1 [57,63,51,43,27] (by decide)),Z1010⟩,⟨Z1242,(zu 43 0 [41,35,59] (by decide)),(zb 2 3 (by decide)),Z1242⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,7,35] (by decide)) 3),(zu 26 0 [24,30,10] (by decide)),(zu 43 1 [35,59,11] (by decide)),(zb 14 2 (by decide))⟩,⟨(R u3 (zu 10 0 [14,2,42] (by decide)) 3),(zu 29 1 [31,13,61] (by decide)),bk49.2.1.2.2.2,(zb 55 0 (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide)),(R (R (m.outerC [35,38,50] (by decide)) u103 103) u115 115)⟩,⟨(R (R Z1146 u70 70) u85 85),bk41.1.2.2.1.1,(zu 63 0 [62,61,47] (by decide)),(R (R Z1146 u70 70) u85 85)⟩⟩,⟨⟨(zu 5 0 [7,13,37] (by decide)),(zu 27 0 [26,19,59] (by decide)),(R (R (zl 45 1 [44,47,37,61,13] (by decide)) u102 102) u109 109),(zb 22 4 (by decide))⟩,⟨(zl 11 0 [10,15,3,27,43] (by decide)),(zu 30 1 [31,28,14] (by decide)),(zu 51 0 [59,35,19] (by decide)),(m.conC 7 (by decide))⟩,⟨Z818,bk37.1.1.1.2,(zu 57 1 [61,41,25] (by decide)),Z818⟩,⟨Z1208,bk41.2.2.1.2.1,(zu 63 0 [59,47,31] (by decide)),Z1208⟩⟩,⟨⟨(zl 7 0 [6,5,3,15,39] (by decide)),(zu 27 1 [26,31,59] (by decide)),(zu 46 1 [42,62,14] (by decide)),(zb 35 1 (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,5,45] (by decide)) u70 70) u77 77),(zl 31 0 [30,27,23,15,63] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114),(R (R (R (m.outerC [1,21,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R u3 Z944 3),(zu 39 0 [38,35,55] (by decide)),(zu 59 0 [57,51,27] (by decide)),(R u3 Z944 3)⟩,⟨Z1230,bk105.2.2.1.2.1,(zu 63 1 [59,55,31] (by decide)),Z1230⟩⟩,⟨⟨(zu 9 0 [11,25,41] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 42 2 (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 34 0 [35,38,42] (by decide)),(R (R (R (zl 54 1 [55,52,50,62,38] (by decide)) u103 103) u115 115) u117 117),(R (R (R (m.outerC [1,37,47] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1015,(zu 39 1 [35,47,7] (by decide)),(zl 61 0 [60,63,57,53,29] (by decide)),Z1015⟩,⟨Z1246,(zu 43 0 [47,35,11] (by decide)),(zb 7 1 (by decide)),Z1246⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.1 3),(zu 24 1 [25,26,28] (by decide)),(zu 43 1 [42,47,11] (by decide)),(zb 10 0 (by decide))⟩,⟨(zu 9 1 [13,25,41] (by decide)),(zu 29 0 [31,13,61] (by decide)),(R u114 bk113.1.2.2.2.1 114),(zb 47 1 (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(R u3 (zu 34 0 [35,50,2] (by decide)) 3),(zl 55 0 [54,53,51,63,23] (by decide)),(R (R (R (m.outerC [1,37,62] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1036,(R (R (zl 39 1 [38,37,35,55,7] (by decide)) u102 102) u103 103),(zu 62 0 [63,46,30] (by decide)),Z1036⟩⟩,⟨⟨(zu 3 0 [7,11,35] (by decide)),(zl 26 1 [27,24,30,18,58] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zb 19 1 (by decide))⟩,⟨(zu 10 1 [11,26,42] (by decide)),(m.sepC 30 (by decide)),(zl 50 0 [51,54,58,34,18] (by decide)),(zb 55 4 (by decide))⟩,⟨Z807,(zl 35 1 [34,33,39,43,51] (by decide)),(m.sepC 57 (by decide)),Z807⟩,⟨(R (R Z1195 u71 71) u85 85),(zl 41 0 [43,45,33,57,9] (by decide)),(zu 63 0 [62,55,47] (by decide)),(R (R Z1195 u71 71) u85 85)⟩⟩,⟨⟨(R u3 (zu 6 0 [7,2,38] (by decide)) 3),(zu 27 0 [25,19,11] (by decide)),(zu 46 0 [47,42,14] (by decide)),(zb 26 2 (by decide))⟩,⟨(zl 11 1 [10,9,15,3,43] (by decide)),(zu 30 1 [31,22,62] (by decide)),(R u114 (zu 51 1 [49,59,19] (by decide)) 114),(R (R (R (m.outerC [1,7,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z823,bk37.2.1.1.1,(zu 58 0 [59,50,26] (by decide)),Z823⟩,⟨Z1213,bk41.2.1.1.2.1,(zu 63 1 [62,59,47] (by decide)),Z1213⟩⟩,⟨⟨(zu 7 1 [3,15,23] (by decide)),(zu 27 1 [25,31,11] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zb 37 2 (by decide))⟩,⟨(zu 14 0 [15,30,46] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(m.sepC 54 (by decide)),(R (R (R (m.outerC [1,26,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R u3 Z955 3),(zu 39 0 [37,35,47] (by decide)),(zl 59 0 [58,63,51,43,27] (by decide)),(R u3 Z955 3)⟩,⟨Z1235,(zu 43 0 [42,47,11] (by decide)),(m.conC 9 (by decide)),Z1235⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.1 3),(zl 25 0 [24,27,29,9,57] (by decide)),(zu 43 1 [41,47,35] (by decide)),(zb 11 3 (by decide))⟩,⟨(R u3 (zu 10 0 [11,14,2] (by decide)) 3),(zu 29 1 [28,31,13] (by decide)),(R u114 bk113.1.2.2.2.2 114),(m.conC 10 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(R u3 (zu 34 0 [42,50,2] (by decide)) 3),(zl 55 0 [53,51,63,39,23] (by decide)),(R (R (R (R (m.outerC [1,38,50] (by decide)) u2 2) u66 66) u103 103) u115 115)⟩,⟨Z1040,(R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u109 109) u121 121),(zu 62 1 [63,54,30] (by decide)),Z1040⟩⟩,⟨⟨(zu 3 1 [7,19,35] (by decide)),(zu 27 0 [26,25,19] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zb 19 5 (by decide))⟩,⟨(zu 11 0 [10,9,27] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 51 0 [50,55,19] (by decide)),(zb 59 2 (by decide))⟩,⟨Z811,(zl 35 1 [34,39,43,51,3] (by decide)),(R u114 (zu 57 1 [59,61,49] (by decide)) 114),Z811⟩,⟨(R (R Z1200 u71 71) u85 85),bk105.1.2.1.2,(zu 63 0 [61,59,47] (by decide)),(R (R Z1200 u71 71) u85 85)⟩⟩,⟨⟨(R u3 (zu 6 0 [2,14,38] (by decide)) 3),(zu 27 0 [31,19,59] (by decide)),(zu 46 0 [42,38,62] (by decide)),(zb 31 1 (by decide))⟩,⟨(zl 11 1 [9,15,3,27,43] (by decide)),(zu 30 1 [26,14,62] (by decide)),(zu 51 1 [55,35,19] (by decide)),(R (R (R (m.outerC [1,13,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z920,bk37.2.2.2.2.2,(zu 58 0 [50,42,26] (by decide)),Z920⟩,⟨Z1217,bk105.2.2.2.2.2,(zu 63 1 [62,47,31] (by decide)),Z1217⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,3,15,39] (by decide)) u70 70) u71 71),(zu 27 1 [25,11,59] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zb 38 3 (by decide))⟩,⟨(R (zl 14 1 [15,12,10,30,46] (by decide)) u77 77),(zl 31 1 [30,27,23,15,63] (by decide)),(zu 54 0 [55,62,38] (by decide)),(R (R (R (m.outerC [1,31,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(zu 39 0 [37,47,7] (by decide)),(zl 59 1 [58,57,63,43,27] (by decide)),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1239,(zu 43 0 [41,47,35] (by decide)),(m.conC 6 (by decide)),Z1239⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(zl 25 1 [24,27,17,9,57] (by decide)),(zu 43 1 [41,35,11] (by decide)),(zb 13 3 (by decide))⟩,⟨(R u3 (zu 10 0 [11,2,42] (by decide)) 3),(zu 29 1 [31,25,61] (by decide)),bk49.2.2.2.2.2,(zb 50 3 (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(zu 55 1 [53,63,23] (by decide)),(R (R (R (m.outerC [1,38,62] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R (R Z1142 u70 70) u85 85),bk41.1.2.1.1,(m.sepC 63 (by decide)),(R (R Z1142 u70 70) u85 85)⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,7,19,35] (by decide)) u66 66) u67 67),(zu 27 0 [26,31,11] (by decide)),(zu 45 1 [41,61,13] (by decide)),(zb 22 1 (by decide))⟩,⟨(zl 11 0 [10,9,15,3,43] (by decide)),(zu 30 0 [31,14,62] (by decide)),(zu 51 0 [55,59,35] (by decide)),(zb 59 5 (by decide))⟩,⟨Z815,bk37.1.2.1.1,(zu 57 1 [59,41,25] (by decide)),Z815⟩,⟨Z1205,bk105.2.1.1.1,(zu 63 0 [61,47,31] (by decide)),Z1205⟩⟩,⟨⟨(zu 7 0 [6,5,15] (by decide)),(zu 27 1 [26,25,59] (by decide)),(zu 46 1 [47,42,62] (by decide)),(zb 31 5 (by decide))⟩,⟨(zu 13 1 [15,9,45] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),(zu 53 0 [55,61,21] (by decide)),(R (R (R (m.outerC [1,19,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z936,(zl 38 0 [39,34,46,54,6] (by decide)),(zu 58 1 [62,42,26] (by decide)),Z936⟩,⟨Z1221,bk105.2.1.2.2.1,(zu 63 1 [61,55,47] (by decide)),Z1221⟩⟩,⟨⟨(R (zl 7 1 [5,3,15,23,39] (by decide)) u70 70),(zu 27 1 [19,11,59] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 41 1 (by decide))⟩,⟨(m.sepC 15 (by decide)),(R u114 (zu 33 1 [35,41,49] (by decide)) 114),(zu 54 0 [50,38,22] (by decide)),(R (R (R (R (m.outerC [1,37,38] (by decide)) u2 2) u66 66) u102 102) u103 103)⟩,⟨Z1012,(zu 39 0 [35,55,7] (by decide)),(zu 60 0 [61,62,28] (by decide)),Z1012⟩,⟨Z1243,(zu 43 0 [41,35,11] (by decide)),(zb 2 4 (by decide)),Z1243⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,11,19] (by decide)) 3),(zl 26 0 [27,30,18,10,58] (by decide)),(m.sepC 45 (by decide)),(zb 14 3 (by decide))⟩,⟨(R u3 (zu 10 0 [2,26,42] (by decide)) 3),(zu 29 1 [25,21,13] (by decide)),bk49.2.1.2.2.1,(zb 55 1 (by decide))⟩,⟨Z797,(zl 35 0 [34,39,43,51,3] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide)),Z797⟩,⟨(R Z1147 u70 70),bk41.1.2.2.1.2,(zu 63 0 [62,61,31] (by decide)),(R Z1147 u70 70)⟩⟩,⟨⟨(zu 5 0 [7,21,37] (by decide)),(zu 27 0 [26,11,59] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u102 102) u109 109),(zb 22 5 (by decide))⟩,⟨(zl 11 0 [9,15,3,27,43] (by decide)),(zu 30 1 [31,26,22] (by decide)),(R u114 (zu 51 1 [49,55,59] (by decide)) 114),(zb 62 0 (by decide))⟩,⟨Z819,bk37.1.1.2.1,(R u114 (zu 57 1 [49,41,25] (by decide)) 114),Z819⟩,⟨Z1209,bk41.2.2.1.1,(zu 63 0 [55,47,31] (by decide)),Z1209⟩⟩,⟨⟨(zl 7 0 [6,5,3,23,39] (by decide)),(zu 27 1 [26,19,11] (by decide)),(R (R (zl 46 1 [47,44,42,38,62] (by decide)) u103 103) u109 109),(zb 35 2 (by decide))⟩,⟨(R (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) u77 77),(zl 31 0 [29,27,23,15,63] (by decide)),(R u114 (zu 53 1 [55,49,21] (by decide)) 114),(R (R (R (m.outerC [1,22,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z945,(zu 39 0 [38,35,7] (by decide)),(zl 59 0 [58,57,63,51,43] (by decide)),Z945⟩,⟨Z1231,(zl 42 1 [43,46,34,58,10] (by decide)),(zu 63 1 [59,47,31] (by decide)),Z1231⟩⟩,⟨⟨(zu 9 0 [13,25,41] (by decide)),(zu 29 0 [31,25,13] (by decide)),(R u114 bk113.1.1.2.2.2 114),(zb 42 3 (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 34 0 [35,38,50] (by decide)),(R (R (R (zl 54 1 [55,52,50,38,22] (by decide)) u103 103) u115 115) u117 117),(R (R (R (R (m.outerC [1,37,50] (by decide)) u2 2) u66 66) u102 102) u115 115)⟩,⟨Z1023,(zu 39 1 [35,55,7] (by decide)),(zl 61 0 [63,57,53,45,29] (by decide)),Z1023⟩,⟨Z1247,(zu 43 0 [47,59,11] (by decide)),(zb 7 2 (by decide)),Z1247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
