import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36777 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (lf 57728186064937) (lf 140200551833775) (lf 15906676933)) (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 118208171532423) (lf 125358688288814) (lf 118208171532423) (lf 118208171532423)) (lf 7010591510958326464662) (lf 62127843385361) (lf 13872528070709319761976)) (node (lf 35736342749201) (lf 35738222026797) (lf 9150593986187708924056) (lf 70926621089889))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 106115288670369) (lf 66528037642313)) (node (node (lf 96216999387271) (lf 3506557) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 100344827939109294114897932) (lf 111225898279995991999184944)) (node (node (lf 7969822186296669536392) (lf 126458065846336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 132505178546321) (lf 70926889492541)) (node (lf 106113677910173) (lf 68723570745373) (lf 139103053652125) (lf 141304224751809))) (node (node (node (lf 40134925950981) (lf 3162439) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488486564) (lf 117111478853765) (lf 128108474212521)) (node (node (lf 97317584773261) (lf 15436791942) (lf 97317584773261) (lf 97317584773261)) (lf 8855301943827497320592) (lf 5436465167) (lf 139104933028053)) (node (node (lf 103914654638221) (lf 126458200178766) (lf 103914654638221) (lf 103914654638221)) (lf 136902151184567) (lf 9003002018649834291348) (lf 14093889002892771967038)) (node (lf 123708011454617) (lf 139100905971885) (lf 122609976598687) (lf 3490053))) (node (node (node (lf 92919001391241) (lf 3178845) (lf 92919001391241) (lf 92919001391241)) (lf 131403384971431) (lf 127007486173319) (lf 132507057627309)) (node (node (lf 117110136348821) (lf 125358553939998) (lf 117110136348821) (lf 117110136348821)) (lf 134702859493557) (lf 8781650092566125265038) (lf 136905775440087)) (node (node (lf 105014166282391) (lf 138553767673980) (lf 105014166282391) (lf 105014166282391)) (lf 1414164371881812010) (lf 1549304248956297240) (lf 70927023841401)) (node (lf 1026919682631049348) (lf 69823216672799) (lf 141302345474209) (lf 3473689)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (lf 89464347826474012186542088) (lf 9371810785588751483038) (lf 15369543845)) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 647245) (lf 140203773452495)) (node (node (lf 1253401) (lf 125358688337972) (lf 1253401) (lf 1253401)) (lf 9076653869361651826838) (lf 114912858284177) (lf 141303956054201)) (node (lf 35736342732825) (lf 68723570860085) (lf 68725987057693) (lf 141304359002361))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (lf 11678351531) (lf 7121298999747529801888) (lf 1621361844068098088)) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766697) (lf 14027432077) (lf 111225898279994892218925104)) (node (node (lf 32437673631771) (lf 1035940077903642696) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 8855446076609772716176) (lf 1711438235534327868)) (node (lf 123705863954585) (lf 103916399665325) (lf 1826911) (lf 141303956250849))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 1026937276696404100) (lf 9150666052579047833768)) (node (node (lf 7674566190327676371080) (lf 125358688043024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12215287987) (lf 7449862223) (lf 136905641074869)) (node (node (lf 8117414157133615939732) (lf 131956697890928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 14967038151) (lf 141304358953183)) (node (lf 1351717) (lf 35738356244535) (lf 1144037465621446814) (lf 3326223))) (node (node (node (lf 7379454317793767399558) (lf 3440993) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8781505959233624260750) (lf 1646665) (lf 139104127393965)) (node (node (lf 954862087519248516) (lf 126458199785502) (lf 954862087519248516) (lf 954862087519248516)) (lf 9002857885867424759956) (lf 44535523123217) (lf 140204310323383)) (node (node (lf 8191210140627843104918) (lf 138553901891708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 136903762043081) (lf 70927023808625)) (node (lf 100617059377319) (lf 140200686117051) (lf 8302034753247350751392) (lf 3391773)))) (node (node (node (node (lf 2483134469) (lf 3522861) (lf 2483134469) (lf 2483134469)) (lf 128105521160359) (lf 70922862567457) (lf 15638257863)) (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695639569) (lf 5436448837) (lf 1144046262788341966)) (node (node (lf 84628054252196339615170568) (lf 126458065764406) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339772813337) (lf 123709085556937) (lf 9187586568371679461560)) (node (lf 53330676293661) (lf 35738221977629) (lf 139103322218709) (lf 141304358969585))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307651620) (lf 9445602264933327044768) (lf 136904835915977)) (node (node (lf 1187857) (lf 125358553726980) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 15906611405) (lf 141303419117745)) (node (node (lf 12483543195) (lf 126458200129608) (lf 12483543195) (lf 12483543195)) (lf 66524816023577) (lf 14564368581) (lf 9445872513900345131196)) (node (lf 88521223381137) (lf 139100906021021) (lf 69825364353055) (lf 9482770506746634698944))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (lf 61027123585067) (lf 118211393167559) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 125358553890840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674337476644) (lf 14027448519) (lf 134705544077493)) (node (node (lf 18144022421519) (lf 131956832108656) (lf 18144022421519) (lf 18144022421519)) (lf 136901614280873) (lf 14430036119) (lf 140204578889967)) (node (lf 99517413531813) (lf 35738356211743) (lf 53332690051161) (lf 3457297))) (node (node (node (lf 24740152582149) (lf 3539297) (lf 24740152582149) (lf 24740152582149)) (lf 26941189365777) (lf 99135754527527676485877828) (lf 1135037413527748780)) (node (node (lf 152835740385303) (lf 126458199867432) (lf 152835740385303) (lf 152835740385303)) (lf 1499191) (lf 53331750395977) (lf 1144050661371592886)) (node (lf 1318945) (lf 102816351084699) (lf 136904298930389) (lf 70927023743041)) (node (lf 127005875314855) (lf 106115691307167) (lf 9445746396616225063072) (lf 3440927)))) (node (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 96718788228421268288176160) (lf 16577781927)) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526737) (lf 5167947789) (lf 1144045712428351662)) (node (node (lf 119309428072601) (lf 126458065797178) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023607) (lf 123709085556881) (lf 16913490106)) (node (lf 53330676293649) (lf 68723839311901) (lf 139103322218653) (lf 141304358904001))) (node (node (node (lf 22541129293829) (lf 3473729) (lf 22541129293829) (lf 22541129293829)) (lf 97318390243469) (lf 117111747322053) (lf 132506789388489)) (node (node (lf 82209907429036952849072140) (lf 125358016872524) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 121506572230805) (lf 126458200162380) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974297) (lf 14832803989) (lf 9445872510601273245884)) (node (lf 123705863938193) (lf 106115557073053) (lf 140202833862863) (lf 3424517))) (node (node (node (lf 110510650499205) (lf 3359055) (lf 110510650499205) (lf 110510650499205)) (lf 91277957943850287122137102) (lf 118210990497927) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 125358553923612) (lf 29139004465157) (lf 29139004465157)) (lf 11363464596172608667668) (lf 14966972615) (lf 1135041811574325428)) (node (node (lf 52231030431759) (lf 125359359705184) (lf 52231030431759) (lf 52231030431759)) (lf 136902151184537) (lf 66526963769417) (lf 9445881521099734106334)) (node (lf 125906229502117) (lf 69823350956063) (lf 106390194929471084095471648) (lf 3326231))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (lf 62125695688745) (lf 99135754527527676485877768) (lf 62129856700463)) (node (node (lf 100615582834823) (lf 125358688272428) (lf 100615582834823) (lf 100615582834823)) (lf 1396146674501730326) (lf 53331750395921) (lf 1693423836756508728)) (node (lf 53328528793629) (lf 7010609527555859234970) (lf 136903762026649) (lf 70926889590849)) (node (lf 127005338427527) (lf 105015911243935) (lf 16443580645) (lf 3162407))))) (node (node (node (node (node (lf 1097860) (lf 3457321) (lf 1097860) (lf 1097860)) (lf 89462576903014139050622984) (lf 140200551833759) (lf 15906676901)) (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 8560262138234951729288) (lf 140203907735759)) (node (node (lf 118209782210711) (lf 126458199916590) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651925158) (lf 62128917192721) (lf 141303956299993)) (node (lf 53328528793617) (lf 35738222026781) (lf 1810525) (lf 70926621089857))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 141300197695665) (lf 66528037642281)) (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 14027432133) (lf 111225344864161882050265136)) (node (node (lf 7969822190145161576584) (lf 125358688436288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 132506252353681) (lf 68726792364093)) (node (lf 123705863954589) (lf 106115557187765) (lf 1008927826794610844) (lf 141304224686305))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (lf 8707655931444491223180) (lf 125908377247941) (lf 136905372803273)) (node (node (lf 97317584773257) (lf 963853892804870160) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827497287824) (lf 6375989319) (lf 139104933028021)) (node (node (lf 121508719763613) (lf 15302574292) (lf 121508719763613) (lf 121508719763613)) (lf 101717107875993) (lf 14967054551) (lf 14093889002892771967038)) (node (lf 123708011454609) (lf 139100905971869) (lf 140202699579551) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 3244381) (lf 110511187435657) (lf 110511187435657)) (lf 7010555477762724118670) (lf 127008023044231) (lf 139104127590605)) (node (node (lf 810733705035423876) (lf 126458065567774) (lf 810733705035423876) (lf 810733705035423876)) (lf 101716973625493) (lf 1712209) (lf 136905775440055)) (node (node (lf 122606352326799) (lf 139653279301758) (lf 122606352326799) (lf 122606352326799)) (lf 105016045559963) (lf 123709622509769) (lf 70927023841393)) (node (lf 1368103) (lf 106115691405495) (lf 141302345441441) (lf 3490073)))) (node (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (lf 89464347826477860678582280) (lf 1581121) (lf 9003074085041038983332)) (node (node (lf 774704907479523460) (lf 3424633) (lf 774704907479523460) (lf 774704907479523460)) (lf 62125695672337) (lf 1695949) (lf 140203773452463)) (node (node (lf 84626873552489231146975240) (lf 126458199965748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1515577) (lf 132506252353743) (lf 9445854497302812360920)) (node (lf 53328528777241) (lf 33539064438813) (lf 68725718491165) (lf 141304359002353))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (lf 12483657899) (lf 9445602264933595545776) (lf 136905372803303)) (node (node (lf 113811198697607) (lf 3441023) (lf 113811198697607) (lf 113811198697607)) (lf 97318390276241) (lf 14832738501) (lf 132507191877809)) (node (node (lf 155035032059931) (lf 125358554284104) (lf 155035032059931) (lf 155035032059931)) (lf 66524279119897) (lf 1761493) (lf 14020102025498287898684)) (node (lf 106113677910161) (lf 103916399665309) (lf 69825498701903) (lf 141303956250817))) (node (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (lf 34637770743847) (lf 1026937276964839556) (lf 9150666052578913616040)) (node (node (lf 7674638247921714299016) (lf 126458199670800) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12483723443) (lf 6375989263) (lf 139104664461525)) (node (node (lf 8117414157133615939724) (lf 136354744402040) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703129) (lf 16577716439) (lf 141304358887647)) (node (lf 24741763391493) (lf 35738356244527) (lf 1144037465621381278) (lf 3375377))) (node (node (node (lf 7379454317793767399556) (lf 3473761) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1450033) (lf 57730333745223) (lf 1135039063399366860)) (node (node (lf 1237015) (lf 125358554021928) (lf 1237015) (lf 1237015)) (lf 9002839869819446395028) (lf 62128917192783) (lf 140204310192311)) (node (node (lf 8191210140627843104910) (lf 139653413519486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 138001528610995) (lf 119311441666201) (lf 70927023808609)) (node (lf 96218610196615) (lf 106115691372719) (lf 9445746397716005191840) (lf 3440925)))) (node (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (lf 101716705222821) (lf 96716463925156082222497824) (lf 15638257831)) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 6241787981) (lf 1144046262788341934)) (node (node (lf 84628054252200188107210760) (lf 125358688354358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136309) (lf 132505178579145) (lf 9445854497302006923448)) (node (lf 35736342700049) (lf 68723839311925) (lf 123709890928797) (lf 141304358969569))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90673421184014633310388236) (lf 9445602263833815416992) (lf 136904835915945)) (node (node (lf 82208726765350394861289480) (lf 126458065354756) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132503030833297) (lf 14832738445) (lf 9445818464107210014928)) (node (node (lf 85835946946058649289785356) (lf 125358554316876) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524279021593) (lf 16443449557) (lf 9445872513900345000124)) (node (lf 106113677893785) (lf 106115557138605) (lf 123710025162959) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3440973) (lf 110511187370119) (lf 110511187370119)) (lf 61026049777679) (lf 127007486189767) (lf 62129722466349)) (node (node (lf 1220629) (lf 126458065518616) (lf 1220629) (lf 1220629)) (lf 1387141674337476628) (lf 14966989007) (lf 1135043461982748884)) (node (node (lf 34636831121423) (lf 136354878619768) (lf 34636831121423) (lf 34636831121423)) (lf 136901614280857) (lf 16577650839) (lf 140204578889951)) (node (lf 95119098552453) (lf 69823350956087) (lf 106390194929471084095537232) (lf 3490065))) (node (node (node (lf 42332338626565) (lf 3178857) (lf 42332338626565) (lf 42332338626565)) (lf 62125695688749) (lf 99135164195684672269221896) (lf 1957999)) (node (node (lf 87421443301511) (lf 125358554054700) (lf 87421443301511) (lf 87421443301511)) (lf 34638307581975) (lf 62127843418185) (lf 1144050110474928310)) (node (lf 18144022470681) (lf 138001260109995) (lf 123709622493337) (lf 70927023611969)) (node (lf 127004935774343) (lf 140200686117039) (lf 1892581) (lf 3473695)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424565) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560118005452542083208) (lf 96718788228421268019740704) (lf 15503777959)) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849709) (lf 7315628109) (lf 1974385)) (node (node (lf 6789122479188201341064) (lf 125358688387130) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772715033) (lf 132505178579089) (lf 17047707834)) (node (lf 87046201075363972919820312) (lf 33538661785629) (lf 139103053717709) (lf 141304358772929))) (node (node (node (lf 40133315338245) (lf 3506497) (lf 40133315338245) (lf 40133315338245)) (lf 130304007577765) (lf 125907840344261) (lf 132506789388457)) (node (node (lf 82209907429036952849072136) (lf 15302557830) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 88521223348365) (lf 125358554333262) (lf 88521223348365) (lf 88521223348365)) (lf 136901614297269) (lf 16443416773) (lf 1720445434923434078)) (node (lf 123708011454621) (lf 139101174472877) (lf 123710025097375) (lf 3449251))) (node (node (node (lf 92919001325701) (lf 3490127) (lf 92919001325701) (lf 92919001325701)) (lf 97318524510375) (lf 127007083520135) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 126458065551388) (lf 99516339658901) (lf 99516339658901)) (lf 134702322573477) (lf 16040845519) (lf 140204444672231)) (node (node (lf 86441664369572614550798358) (lf 126458871332960) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614182553) (lf 53332287234073) (lf 9445881521099734106302)) (node (lf 810742502202318980) (lf 34638576082975) (lf 106390194929471083827036192) (lf 3375385))) (node (node (node (lf 24740957888517) (lf 3441009) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622097) (lf 99135754527527676485861384) (lf 69826438094895)) (node (node (lf 118207768879239) (lf 126458199900204) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579666835849238) (lf 62127843418129) (lf 1693423836756377656)) (node (lf 18144022437905) (lf 9224227824150620029082) (lf 136904298930377) (lf 70926889525345)) (node (lf 127005875298439) (lf 140200551866543) (lf 15638241477) (lf 3326247))))) (node (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (lf 89464347826477860678582308) (lf 140200551768223) (lf 16443547845)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 62125695672361) (lf 8560262142083443769480) (lf 140203907735727)) (node (node (lf 118209782145159) (lf 125358554120244) (lf 118209782145159) (lf 118209782145159)) (lf 9076653869361651925142) (lf 123709085573321) (lf 141303956299961)) (node (lf 53330676293663) (lf 68723839311931) (lf 68725987057741) (lf 70926620958785))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (lf 163831125213227) (lf 141300197695649) (lf 62129453998121)) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 14832771277) (lf 111225898279995991998988336)) (node (node (lf 7969822190145161560200) (lf 126458200064064) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023605) (lf 8855446076609906966672) (lf 1711438235534458972)) (node (lf 88521357598865) (lf 106115557187757) (lf 1135030266232406172) (lf 141304224686273))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 954875284611965060) (lf 136905372803241)) (node (node (lf 114910844690577) (lf 125358553825296) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827363070096) (lf 7449731143) (lf 136905641205973)) (node (node (lf 121508719730837) (lf 125359359688800) (lf 121508719730837) (lf 121508719730837)) (lf 136901614297257) (lf 16577667287) (lf 1720444884026638398)) (node (lf 7084274890716363292816) (lf 139100905906333) (lf 1144037465621446862) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (lf 8781442908838841073806) (lf 1035945575865450695) (lf 139104127590573)) (node (node (lf 954848893111279748) (lf 1117009266424610846) (lf 954848893111279748) (lf 954848893111279748)) (lf 6936804533563976614036) (lf 53331750412361) (lf 136905775308983)) (node (node (lf 7010483411371519295630) (lf 131956832125040) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 103916399648939) (lf 136904298930391) (lf 70927023841377)) (node (lf 30239724216359) (lf 106115691405487) (lf 141302345375905) (lf 3522841)))) (node (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678565896) (lf 70922862583869) (lf 16040927463)) (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416572945) (lf 1687756) (lf 131407143362735)) (node (node (lf 84628054144109948558278664) (lf 963875885587890230) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737953558581) (lf 123709085573265) (lf 9445854497302812360888)) (node (lf 35736342732817) (lf 68723570860077) (lf 1567320846287601692) (lf 141304359002337))) (node (node (node (lf 11208417415) (lf 3522871) (lf 11208417415) (lf 11208417415)) (lf 12483674283) (lf 9445602264933595545760) (lf 132506789404873)) (node (node (lf 927837191354318991) (lf 3473791) (lf 927837191354318991) (lf 927837191354318991)) (lf 132503030833321) (lf 15906480325) (lf 141303419347121)) (node (node (lf 102815008792731) (lf 126458065911880) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 1753300) (lf 14020102025498287898684)) (node (lf 123705863954577) (lf 139100906021045) (lf 53332689936415) (lf 141303956119745))) (node (node (node (lf 92918464454791) (lf 3490121) (lf 92918464454791) (lf 92918464454791)) (lf 61026049810471) (lf 1630279) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 1026932875427676184) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12483739827) (lf 7449731087) (lf 139104664461493)) (node (node (lf 8117414155484147122316) (lf 138553767657596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184565) (lf 14967038103) (lf 141304358887615)) (node (lf 29139809902597) (lf 69823350956091) (lf 1144036915261587614) (lf 3408145))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (lf 26941189365801) (lf 57730333745221) (lf 1080994217999302828)) (node (node (lf 30238650343447) (lf 126458065649704) (lf 30238650343447) (lf 30238650343447)) (lf 9002857884217955877012) (lf 53331750412305) (lf 135805189939383)) (node (lf 8191210140627843072142) (lf 105015911211163) (lf 136903762043033) (lf 70927023808577)) (node (lf 127005338443943) (lf 106115691372703) (lf 9445746397716005126304) (lf 3490077)))) (node (node (node (node (lf 2483200005) (lf 3457327) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 96718788228421268288241712) (lf 16577847527)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526761) (lf 7315529805) (lf 1080995317645164718)) (node (node (lf 84628054252200188107194376) (lf 126458199982134) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558569) (lf 114912724066449) (lf 9445854496202495295672)) (node (lf 53328528744465) (lf 35738221912093) (lf 139103322218701) (lf 141304358969537))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 1613893) (lf 128108608430249)) (node (node (lf 82209907356971112272592904) (lf 125358687944708) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751733905) (lf 15906480269) (lf 9445818464107210014896)) (node (node (lf 85837127663781805736230924) (lf 126458065944652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288719541) (lf 14564368533) (lf 9445872513899808129212)) (node (lf 123705863938201) (lf 106115557138589) (lf 140202833862871) (lf 3391749))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 110512261111943) (lf 110512261111943)) (lf 91277957943850287122169894) (lf 113812943986823) (lf 68726792233005)) (node (node (lf 15944596496389) (lf 125358688108568) (lf 15944596496389) (lf 15944596496389)) (lf 1387139475112755220) (lf 16040730831) (lf 1135043461982748852)) (node (node (lf 34636696870935) (lf 138553901875324) (lf 34636696870935) (lf 34636696870935)) (lf 106115288604825) (lf 9076798002144061472918) (lf 140204578889919)) (node (lf 125905692598437) (lf 35738356146207) (lf 106389051217826615441096736) (lf 3522833))) (node (node (node (lf 24740957921293) (lf 3228009) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622121) (lf 99135754491495030974873608) (lf 69826572574799)) (node (node (lf 100615985504407) (lf 126458065682476) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973103861798) (lf 44535388905489) (lf 2039929)) (node (lf 18144022470673) (lf 138001260109979) (lf 136903762026697) (lf 70926889590897)) (node (lf 100617059360903) (lf 140200686117023) (lf 1884388) (lf 3490079)))) (node (node (node (node (lf 13221568645) (lf 3473717) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123400) (lf 96718788228420168508112928) (lf 9076870068535266164902)) (node (node (lf 1216014783430770703) (lf 3441021) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 106114751783081) (lf 6241755149) (lf 62129722695729)) (node (node (lf 7969714099905612644488) (lf 126458200014906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 132506252353737) (lf 2072701)) (node (lf 88521357631641) (lf 68723570810925) (lf 121510330736797) (lf 141304224751857))) (node (node (node (lf 22541666164741) (lf 3522881) (lf 22541666164741) (lf 22541666164741)) (lf 130303739076749) (lf 112713432342661) (lf 136904835899593)) (node (node (lf 82209907429036952849055752) (lf 15436775558) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7084346957107568115856) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 103914654638229) (lf 126458065961038) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 14295802005) (lf 1720445434923434046)) (node (lf 106113677861009) (lf 139101174472861) (lf 140202833862815) (lf 3457285))) (node (node (node (lf 110511187370117) (lf 3539279) (lf 110511187370117) (lf 110511187370117)) (lf 131403519221927) (lf 127008023109831) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 125358688141340) (lf 117108525703317) (lf 117108525703317)) (lf 134702322573461) (lf 14966972559) (lf 140204444672215)) (node (node (lf 86441664369572614550798350) (lf 131956697907312) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9150449853405433594024) (lf 66526963769369) (lf 9445881518900173848766)) (node (lf 1026915284316102788) (lf 34638307647519) (lf 106390194929469984315408416) (lf 3408153))) (node (node (node (lf 42333143932933) (lf 3457393) (lf 42333143932933) (lf 42333143932933)) (lf 62126769446959) (lf 8560262142083443769540) (lf 140203907735783)) (node (node (lf 118209782161559) (lf 125358554071086) (lf 118209782161559) (lf 118209782161559)) (lf 135802505339063) (lf 62128917192777) (lf 1693419987324829752)) (node (lf 35736342749209) (lf 1548349) (lf 136904298930329) (lf 70926889525313)) (node (lf 1035927981531660455) (lf 140200551866527) (lf 15638241445) (lf 3375401))))) (node (node (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (lf 89464347790445215167578120) (lf 9371810785588751548590) (lf 16443547813)) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (lf 35737416605713) (lf 8560262142083443753096) (lf 132507191861423)) (node (node (lf 963870386419859607) (lf 126458065748020) (lf 963870386419859607) (lf 963870386419859607)) (lf 9076626847213796245654) (lf 132505178595529) (lf 141303956283577)) (node (lf 18143888220177) (lf 33539064504365) (lf 53332555702301) (lf 70926084087873))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 141300197630113) (lf 66527500509225)) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 15906513101) (lf 111225898279995991730552880)) (node (node (lf 1269787) (lf 1026932878648901704) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 8855446076609906933904) (lf 1711438235534458940)) (node (lf 106113677910169) (lf 106115557187741) (lf 1135028616360984732) (lf 141304224555201))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (lf 8707709974640019669132) (lf 1026932878649892996) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 126458065453072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619602099) (lf 5302181903) (lf 136905641205941)) (node (node (lf 8117288054694580748428) (lf 126458871316576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297241) (lf 14564384919) (lf 141304358953199)) (node (lf 8265006124671624773776) (lf 1564735) (lf 1008928926440472734) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 1035945575865442438) (lf 130307497500845)) (node (node (lf 954862087250813060) (lf 125358688157726) (lf 954862087250813060) (lf 954862087250813060)) (lf 9002857885867424759972) (lf 62127843434569) (lf 140204310323415)) (node (node (lf 8191075032088930599054) (lf 136354878636152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105015911276715) (lf 123709622509721) (lf 70927023841345)) (node (lf 161631833538599) (lf 106115691405471) (lf 9445746397716005191888) (lf 3162395)))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (lf 101716705222823) (lf 70922862567473) (lf 16577798375)) (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446953) (lf 1679437) (lf 140203773255855)) (node (node (lf 84628054252200188107210772) (lf 125358554136630) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813353) (lf 132505178595473) (lf 9445854497302812229816)) (node (lf 53328528777233) (lf 35738221977645) (lf 123709890928845) (lf 141304359002305))) (node (node (node (lf 13355901063) (lf 3473723) (lf 13355901063) (lf 13355901063)) (lf 90671650296583557193433100) (lf 9445602264933595480224) (lf 132506789404841)) (node (node (lf 927837191354310790) (lf 3506559) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 13758931085) (lf 141303419314353)) (node (node (lf 12483526811) (lf 125358688501832) (lf 12483526811) (lf 12483526811)) (lf 66524816023593) (lf 14832836821) (lf 9445872513900345131228)) (node (lf 123708011454623) (lf 139100906021037) (lf 69825498701855) (lf 141303419248833))) (node (node (node (lf 110510650499207) (lf 3539273) (lf 110510650499207) (lf 110510650499207)) (lf 34637770743823) (lf 21878128711) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 1035940074682417176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 100949364644900102929432590) (lf 139104664330421)) (node (node (lf 8117414157133615890572) (lf 139653279285374) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101716973658265) (lf 16577650887) (lf 141304358756543)) (node (lf 29140078338053) (lf 35738356211759) (lf 1843297) (lf 3440913))) (node (node (node (lf 15944059559941) (lf 3514795) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622125) (lf 57730333745161) (lf 1135039063399170220)) (node (node (lf 152834129723415) (lf 125358688239656) (lf 152834129723415) (lf 152834129723415)) (lf 9002857885867424645268) (lf 62127843434513) (lf 1144050661371723958)) (node (lf 8191210140077751713934) (lf 138001528610971) (lf 123709622493385) (lf 70927023743073)) (node (lf 100616656707719) (lf 140200686117047) (lf 9445746397715736690848) (lf 3359007)))) (node (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 96718788228421268288241696) (lf 16040911047)) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783085) (lf 5436448781) (lf 1144046262788145326)) (node (node (lf 101715631349911) (lf 125358554169402) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558553) (lf 132506252353741) (lf 140204713140411)) (node (lf 53330676293657) (lf 68723839311917) (lf 123709890863261) (lf 141304358904033))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (lf 130303739125901) (lf 42336097181701) (lf 136905372803301)) (node (node (lf 82209907429028706310520840) (lf 126458199572484) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607913) (lf 8707854109071898083468) (lf 8892402629997261095088)) (node (node (lf 88521223397525) (lf 125358688534604) (lf 88521223397525) (lf 88521223397525)) (lf 101717107974313) (lf 14832804037) (lf 9335178535360133824700)) (node (lf 106113677893777) (lf 139101174472885) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 3490125) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122169870) (lf 127008023060679) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 126458199736344) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 14027448463) (lf 1117027413064843444)) (node (node (lf 52228882882575) (lf 139653413503102) (lf 52228882882575) (lf 52228882882575)) (lf 136902151184553) (lf 1777753) (lf 140204310388927)) (node (lf 125906229469349) (lf 69823350956079) (lf 106390194929471084095537184) (lf 3162391))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (lf 26941189333009) (lf 99135754527523827993837576) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 1117009267364134956) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103861782) (lf 62128917192781) (lf 1693423836756508760)) (node (lf 35736342749213) (lf 138001260044443) (lf 119311307448473) (lf 70926889590881)) (node (lf 127005875364007) (lf 105015911309487) (lf 15906709733) (lf 3326241)))) (node (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034107016) (lf 106115557105825) (lf 1908841)) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 7315496973) (lf 111225898279995991999184976)) (node (node (lf 7969822190145161576596) (lf 125358554218560) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 123709085524113) (lf 70926889492573)) (node (lf 88521357631633) (lf 68723570810909) (lf 139103053717661) (lf 141304224751841))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 40133852209157) (lf 40133852209157)) (lf 6936768500368374268044) (lf 125908377215173) (lf 136904835899561)) (node (node (lf 97317584773263) (lf 15302574214) (lf 97317584773263) (lf 97317584773263)) (lf 8855234388183685070992) (lf 7449747535) (lf 139104933028069)) (node (node (lf 121506840682645) (lf 125358688550990) (lf 121506840682645) (lf 121506840682645)) (lf 106115288719513) (lf 16443416725) (lf 1720445434923302974)) (node (lf 123705863905425) (lf 103915996946589) (lf 140202699579599) (lf 3482023))) (node (node (node (lf 110512261111941) (lf 3178841) (lf 110512261111941) (lf 110512261111941)) (lf 131403519221903) (lf 118211393151111) (lf 139104396091565)) (node (node (lf 117110136316053) (lf 126458199769116) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 16040714383) (lf 140204444672183)) (node (node (lf 86441664369572614550765582) (lf 136354744418424) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9150449853405433594008) (lf 66526426767385) (lf 2105473)) (node (lf 1026919682362613892) (lf 69823216672815) (lf 141302345474257) (lf 3424537))) (node (node (node (lf 42334217674757) (lf 3482023) (lf 42334217674757) (lf 42334217674757)) (lf 62125695688721) (lf 7969930299079227113608) (lf 132507192058063)) (node (node (lf 100615985488007) (lf 126458065698862) (lf 100615985488007) (lf 100615985488007)) (lf 135802102669479) (lf 53331750363153) (lf 13872528070709319761976)) (node (lf 53328528793625) (lf 35738222026805) (lf 9150593986187843141784) (lf 70926889394241)) (node (lf 1384489) (lf 105015642808479) (lf 16443613413) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p36777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a5a0c5950be127c64f88414967f02e400380ba967b0f4418c841a96771f4c10687c310092ce6079819d02392cde3548b35956a2262599c7cd1663226c44c4b2f911e1be2596c5110a0a1232413c827111a22aa595c8a70df12ca64c780bc964f165c2f842fb85f6080a3a1c743164b261c4194b238a12145424642fb85f62c8641187fc963f143428c848c963b11fc51c84af01912c6e08d853502452c661f88266962f196c35b4b1586a2074410f4b13835a033a588c7950e292c3e36d861c961b223c43e86a6961703e455f4b09860e2794583c3e305952c1604189ce96070214580c2bb0a36034257dc08515f52bf628a84b5095a2bf40654aff8a2a273c06784af15fb00ac2404afb855e273a516c0a1054628b425480ce95f315143ae4af7853a07ac10e4a2186b6288257ac4a309052bce36e855495e312d435e4aef8d8e1c52576c0db038d2bae04284b695d3165c25b4ae7810a0aac0654ae58dce1872571c6e50e212b8615c821c942f19b450b4adf8f761f7a54ec5090909287654e8a1c95bb1e9435e4adb9376176a56cc75f0bb52b5e15d850f019d2b56120836786ce0b32569c1eb0429280e24084850c12280a568c4b30a812b3e33084b6959b0d6c0904acb855a0862564c6730c392b1e2cb8a14958b1b042a04ac393e21072560c61304292afe1f58308957b1e8455dc6bf0e292ae6371861c956f1f4420d464b8b521382324c64b0be61922405c80b156b226c43c4a358f5e17ba453c8871047229c411462d8c5a28d2181c3e3058e0c0a3fdc8130ff91ece3d987fa95670f1c2164ab1903622344064aa985422aa23fac7c30fe92abe3cb8698955b033c25480c695570a7c554c1eb04312a9e3e28892954b159c5004aa38b321ce2550c0a3056a2a7e0e1850d019d2a762b68a9b8af214b254cc35b0245090e2da85e6810f021c12149b98cba26e23f6c7c30fd92a5e15c86bc952b29f43544a93877a053a548c7e310de2242547c6350c8217d2546c1c3056a0342545c7d310de22023f8c7f1151322344134a878aae1552518c7d314621062542c7c30fa52a0e17782eb15030e8c1664841912a210253fc1b3023529f6445887a94f7204c3e54a79890613442434a778c6618fc2fa4a758f0a1c02539c63f043d29c63538a6f90fa20e2536c86b10fb21fc43e4a6b868a07c4319821a814b029434684e094d328f424286350be9299e43585da94cb18c431e85f494c70ee41244a618e2e1cda52fc0a103ea00ca40ac7bf1029204e453881294bb0fbc1844a5b88c207ec01949fd837a27f252cc78507aa106a52bc1c1067e048a52ac3b70f1e10aa529c1bd0235293e27e8781149e176a528c5af0bb5293e37f8a4d911621a2525c89b111129263c783b70e71291e2b1856f0a5920f63e2883c948b1b0c1774a438f021aa2520c56b0aee14b251fc6a911071f144414a39947211fa51ec47f0bf6121251dc3b305dd28e624285fb089528de44587ce946b18e42fa4a3387a21e1c20d4a318f8620ea517c65d0b42285a4cec459133928b605082a3018d28ae2b385730a5921b6437886c94531afc39c488b911a222a513c0c709ae03424f9c9f3104528961a58a23824a151c08d49e3837e278a510c1bf0245287606f8a1c943f229c43b4a1d86a6049250dc5e90f2617324bcc97910052866424888d10f5285e1e186c30e7128560dc85190be1284e0d185bd0bd52846317863b0be9283e31586370be92836289843b0901282e15b821c94130fb41844a0786aa048a502c63509021214501c531089528063cd85b50bd527fe36881d705dd0ec60a78147076204c24fec56d06b2048a4fdc0f300a2278e2b9811c8fa31f4443f8838825305d404b8129016a278c0ae47ef914e1fba4fcc5710aca14b24fbc5690aea14b24fac4510ad211f24f9c8a710650e9e0a3814f074e04c24f8c83513df226c40c49ed8c7e27ae363871093d31c44303821a93cf128c22549e583de0c2242cc0bb099e1f2c453885893c71fbc45387ca93c31b243d685710e1d277e28c858f0ae217c24eec43700e611ec4c780b4898302cc26080bc93b706ec0a74059809e016400149d98b1e15bc2a049d78bb6266c05d49d58aee017424349d38a3610e422d862d009e12024e8c32f007208324e7c0d1003e03324e6c9a308391846401823790fe223a0b0c1d1009a07cc0508219042a18343088337069e09941338033046e041c0b080c69397226c40549c9817a271e00d87cd138b226c3da49c383e208724e0c9a1111526fe1db87a50e6526f6402884d90de21324ddc7c510e126e633e89b78f161aca4dac87f0fa126ce2ac84e508f526c63178681135f0a8435b423184de08c420c880b135b226c41a49ab8e721cbc35983ad0cfa1c6a4d4c3b70f4a1ce24d3c0d502292696106841b134720044d0c88d106d267e02a8480933b15ac23f499b8fa221fc43549998bae12f42ee499783220cbc20e4995906e10724c9c7a30be1264605d8475131f21244c6c88d0f9d262e3e78989911a20023f4c89b0fd11d063a0886590ca261e45388a4901f1efc40749858fbe223443440af834a02ba4c1c86913032234424497f8d7a183435c497d878209224bdc84b12f321fc3f0497784ca25d613383e5045525ce25c848c92e31aa425f86a084630e04111823092df09f44b6c6790d4d) (ReplayFast.packedGroup 6 0x2aca65cc1f9006532de28c8567024604741a580e90106285421180d0996b025405c4cb381b204d2658c56b171532be3d78c72995b193c3544cab8c3e0862654c7ab0d7517b63d785230bd9329e4c285d490ab146c316885483db0a740f6821c94d3158c5344b95972a044a652c0770179212665180b710031f3c44688011092083400c847a994700440098ca1841a26f423d4c3b987602f25e3c5b702022f1a5f4c017001e2fa2063c2ab018d25ee4bd84788f7b1ef400d4c9f83f61b8c1844c9d8f221bca64dc21b193300b40904c978cfa17d264ac5f308b62f22649c7d10839324631e848286ef0ddc39b4c6d8a3216dc04f85e909660322130c5b718d9021e508866113621adc2fa81d504322aa413080870005323e2da8c6a991b03f41a181229917158c288843c971718b45c54c898112053a643c7a9164d2f7e0eb80e89717144c21e487190e22e2c08a4a6b868a2f7a16dc1ef006507c636385f514d60b6c0f84c1f855a307a642ca1105422aa45fb86bd0c0617d221ec487090a10f422c80029907183c2fa4c81877a16840a74a158b2e285463fc5430bd9298e3308a6298fb06d45934c7b900621aa63cc6c7150531de1df814c98eb02ec24b80b298e7284435e41e9867a07a41804c718b6e06bc2f748a3907e228a637c5950cba12da62bc1a318ad31b62cb81a30bd131ae2f78a7b0bd531a63d586bc98cf1bac6154c658ffe0832631c6eb18511f7e05e87cf111a1f7c400810b002a0832630c77318912fc61548bf098730d643d58a0f0e2528062b381c10f3616d461c8a0098bf06cc06d811e98bb170c62dc3f502d931661f3812e98af158c28885970b6e17a262ac8390835314e4fc85b70aa931462da89f90aa9313e5b0873e989b0f4c625c76d1893106c592873e988f284415b8216988b01b44e74c43876607641244c4183b2196c5078c3f8d8e182a61ec63908f930ee0078114987312942f74c378b96155261ac9f90e2530ce507889b8ad21c4a44cc89b11321ca2614c567185130c604185970372053a617c7170e6130b627f85d49857158c614c5b50aa9017e02a805f0005309e28d87d29037223440d4c258fda2282611c56b08b215525d7cbaf05e930862be85ea983f2844600821d03aa074c2fa81f30005307613f86770d4d306e1f583e3045930660508266982f0d645f14c1587a60c3420b4c138dc2118c2aa4c1196c602f2607c9ad0e5130363d48a0f0d792e763328b9c98171e1c0cc8c098d52127c05e40af819602bc0684b658a5a15ac23e8485087a2d92603c7910d0a1ad2602c3150835300e1db82ee94f712942464a4f8ab2293a49ec5c3080a05b249dc93d1275096659f8a7b04b12b4e14a8ad298032844156821e97ff140405e4a6980aa144422c8a6897fb1e4c3ae493d8be624f25fdc03b0a0201bc5f4cbe901792ca6594847897f31b443054a978a362a5a5fbc2a10d022fd635a84a70d752fce11b847a97e3074410b41f18dc607c418347bf83e62fba396c72d09421efc44f4bef80c22b825f6c071016d2f962318be497d7150c2704be9931e11ea5f3c89b10a212825f2c6ed03f618725f1c6e117b5277627a803b13b92f864d6841897bf1b943894bdd8dca2f6e2b6871297b31eac38647c38f8620aa5ebc41b0fa22cfa5eac0a908aa2e3a5e9c2b9019d2f460ce8bb6979f07ac0538266979b266c05e447188f200342384bcb83d602ac1334bc9889612025e3c3f1014e05b25e2c8a705e92f0e111822e97830fcc47e4a19943211e25dfc39708312ef622a848c81eb03d408d4bbb8d321ada5dcc281072e107258ac2ab16292ede06d811a976b144c283848c84630e0411849a3879e079413a82031346104a4bcc20d12f2045202bc04d00ad2ece2c385dc9763143c28d848c85f7079413682fa975f2c8410147c58f8a20825d6c8650e7d2eae40c86fa975301445d3c05b00052e965988866974700a400145d7831616242eb4ba18ed6255a5cfc1bd144d2e761dd8248914b1a0c4ab47c78f8e229439f4b9b822a2e5605e898d931a1f7a57ecb950229215657e86bc8f7f1efc42a4b9985ee208c3ed4b978a16145c2464b9592f611ea5c9c0a3019d2e461db8432971f16ec27047b793de1f723dac7b70f6a006a5c6c0270042033a4e3c23708f1212e43f884a9343268408a47e3938e13023e1c7c30fc604425c5c7c50fc92e260c388da970f03fc4f24b8581fe28225c1c44b08f92e060c9811296ff21bc3f14b278a2e2c9a5bec29b11fd2dee2f884d30bd52de63b886750d4d2dde13f80950175271600d89c50fb92dd637b8237846e212a5b9c8030419015e02b800296e320dc20d4b5f8ee20f643a1c74308351f4e0428b5e8f7721ec44087bb0f8620043e9820d002213023fdc7fb04b1119e233847c9343106c4d087de96df1cb45b6c9ad08392dae4bc810a96d319343984b6780ba2d96029800294971be440cca4b103126b64d6889896c712843e6889b10a12d864c3888696bf028414c80ca96bb2d5c1064b5b804e04725acc1710239224e41d87ed026920f6449883d0839286650c86a6818f02040634b579032226c3ff4b55954e1be25a9c6110415200e43f880296a3060447342058416002c1024b4f868e2d3607c812296970f4c4b14b49892a1a9a50fca1f11492d1e1c9894c968b1ebc2f84b43930e)) (q (ReplayFast.packedGroup 6 0x10aa6dec21b043a36ee15481e09b730adc66a4db78f560adc1ab8bf50c2a36d638985330e1936ce0f78337043529ce1ab8a72969b0d0c5a64db18f5a2bba6d7c62d0a3a1af26d6c87d0d4536ae028821c9b5327e46d3c7a90e292d2602b8a1103aa032c01482188d432d243504da5839608326d1c5f313f21ea431b8c0d1b3e1acc15386989b431bac200875c9b3f16d43cb85ee8a9315246724d9d8c9e1dd44284d978ace0d643d68d970bdd366e3cf87389a07036c6814d9998d6365e2a58d8c9b2b145c2ca87a318fd364e0ea8d6487770eec39c4caf8a2e32ba6c8c6e50aa9363e4fc87ad06821b946c6c7131b1717e43874caf856e19646574d898cb20ab46394b0583722c126c3c2b718e52bbe1a68aee9b0b03ec0258cb6940f01445034d838a3236060e18afa99c310ec6704d0b8f5e145c0e18c7f0966342a6bfc7af0a2e165c0dd8c7e9afb0d543208ccc9af707543054811914620426bcc1d919bd28fe51f820c9aef27dc31e834d157935d61ad821a9ae70d6c60f4d71824604840d980e89adf0d5415b8d649adb0f041234d6b8f0e0a4c5e64d698616359254cc56d153128fe51f8806992315b422c843b00a632421b9c3730459359e22c843b0a2a19044cf4d65843e008c10b4b91837a0d2c3d28b909ac706c45824d01836234023a0c5af07b21d021e5c98108f508c61e58230901b012c0de80ce8f731ee44064d5b83b6182a506c45900a62832634c63718d121c643885da8aa318f42a98d5b0aa135860eb86cd0cae182a6afc0790ca6304242bc9b510fa215a6aec35b0e21216e35f885a980307546004d5b8c0a1c426acc21318e5355e37289e09aab10ec28a899c9a97012c0de8a2c877b0ef46a54d538e8e15525ddc2bb0cb217cc508804d152e1adc3cc86991776109457b4d5188b201645064d4f8dba1c2a6a6c2bb18d1352e2d087389307116421d8513130530fe0eb8c3e9a930ef439c4d478e1a151438a4d4588b601642904d438c62260a6a0c8a10e4934fe53e86f898cb1ed46324d3d8cc20ac44bf4d3b83861eb42f84bb783622eda69cc7011a6f18441064b03857607cc317804d1a2a282c10c81e116061984212897e9a6b03941774d338b422b3a698ca2b04c134be02c8d169a43342c15d84b51a4134b604289ce99eb03ec0df804b024603ec0df804b06a633d2695c597159d34a63d781c30576342c25a897e9a1327e46844d2784ea2962692c1e10431348e31581f3152e013415c8cd50cc208641a881e09a1b06dc6864d1585760d2468a4d218c5631a268fc03d022926ae3d189aa9a3b00fc1988afc8f7f0d3c3df4d1b8a2618b44dc4c6d835a31b268cc09f033e032268bc9f70c622bd24fec0fb009627f268ac04d19a92c660fc8681014f029c58c4d138202314a688c1f30065343e13b8b3e8e831d042ed4d0d8106342e28d82bb139d34261ab87ad0e25341e0c98071050e2e6a567c089159d34060418d00942b146450a4d058cba31ca681c56d06a6047a680c51b0572273a67fc47b046e29d267ec88707a633ee4c3873c82c7261c39d40bf83e603ec231805100661b842b68a7706b6304c10e861d0246097c0b180bf015928960d98a2499f3108c39c4af595ea10f267bc4ab094a267267ac0e9023933ce1a9856d0e1d33c602680fb037e33be1a7812299db01fc0e587b48bbf1cc42ef873699d72a3c033848299d30acc6064ce7936a02f228fc51f00b211fa43ac05510e9099600f802304c9339628e862d08f9338e076811099c3158c28f805908b211fa66fc081077e092266ec7830e0131fe63f85f08a4318b42908480998b10841774c0b83320a3405e498393ee11f243fc32f10fd25e630889d0912b1ee43e0488d813e3172442c32d051e065c4bc487f93a2184453a487593ee191c241486f930611ca42ec1710245216e3ce871490af0a4c60548318dd61d723fbc8310fed1f2641887c88fb320c43ec4853910a21d23fcc8950ff11f9e44a87e68faf22543eb4809912a202241fc83f10a5133e43784ce894321bc250401b90de006a3dec87f0f791ee644687b8899f216c267485390ba133a250c85709411f0642984a080371f0400d47b98f72006a043c2a1010d32de0e08cb683e30cec0f8416185560582527c621149d32560008c9498a31b7462849a3862a268a52cc18514b128ce0c28a32932f1e144cb49d1851a2742502c5f3140928560dc8a148f7f18bc3df4a2180c2288257fc04f15fd2c2e19f8b0a93f706a44fd4c6f855233122f6c1c30bd9318e28b8c6e97e30d245f84c2381f6308a62fc34b18bd2fde07e8c6297ab14145ea4aab8c5e2fda506c63914192676029899c86070cd41814aa1809a2aaa4f6c04d154127861a889ec93b30d344f049d588722762220c44113a9336e07d8cd8938b271408a4cd98ad6048a5e6cbcd0bb915462a385510905335e548811499ab17d45088cd383e60872668c7ab0e29333e5f986fc977719642f9851b145a2eea427c09504b11f163e2884e999b0aa40ea821e9993332434f4ab5842a17f410e4a298b4228a21b2c3650595214625086a9156a2142665c1ef05b628240564cc99102213423d4cc7877202241244ba397462ab2662c1d107660922661c583096d33062a28cbf86122c1e5838306997b21b42ee4ac19582087a65dc48d196214b2559c75f06fa) (ReplayFast.packedGroup 6 0x316a0b4c1a102d105ae0d0816a9e27154c3784f11853a07cc19e89c307d6183c4f2802704cd209e41382f49e1f02ac0194eab81e602a401940f5833a03d207ec0fd1d553c363c2841a9e1715642ed4a6f94de1072784c76d0df53c1e29a89fe9e0b13a423984c701753c0e31f8efb0f4215143864f018b2a198c751c3b71d453bfe0e080fb0ace281a77ec19301792aee3cf8aba9df718fc1ab8abc9df31b743c4870a93af025c2d689d6996b060c65a4b1186ae2c4277bc6dd13c13bd62bb8e18808706540214ef38376169a021c04301752b7632b8adc84031bdc10086fa9de32e9439449af8d0e26ba5fcc1d717f13ab61508eac9ddf284421d8bb508b2267a6c9c2ad1b253bb64fb8bb500be28e2775c5930b7617a2774c2ad1d613b9e31c8a471da93b962db85670bd13b8e3b98eda9dc3007c0b64edf9cfe0b5276ec4df00653b6e2d585da9db318fc76c4ed786aa3b5a76cc1d506ae0aa46b24ed780a22b4a76ac43b1c553b4e26680ba9da30d5c6b24ecf93ee29e266dc05319b53b361f183ef0e353b2e0288e6a9d931ce439b878f0e353b1e1ba81309d8b1b346f84ec38c8229e2760c3a905993afe4f782d482d304b40b44ebd831a398a0b5c12d02d53aee02380bc96af2d5c16a4eb98eea1aa22eec5850bb9125e43487cf032a125c05e4eb78b26150275ac5890bb12ba628b8ae89d67195c3d28eb18d7a135435a4eaf8b561dac2ed4ead83d62ad219ac3eb066a3aae37683089d53100407c8c9e92eb25d413246b98d7217dc35d4c5998b205b2753c7890e2e1cca752c2af0102289a521c62114853a8e36687389d43272c1174e9f8ace0472654c2bb19513a762df84e09d37117c2704b9397261232589c09f16253a660df856702453a5e0418d189d2b14c42424a5b81f2296a749c49b0d513a4608c85549d1f1dfc196819717713a364fc8da69d17065c2ee4e898d9a182a743c539096d3a163c08adb8aba043e56d810e9d0719443524e818cae1e743594e7f8f6e045273ec6570d7903d61a180f494a31dbc5284e7b976239da73cc4c308e539de05082a7019539d61a189e4916b2c8c24248b1916214ac45a4e7383e639c224bc497093a1772738c463020200ca737c1d5049139b626486a69a9f15b46a74e6b867a07bc55a4adb95b61f92460c43b1bc1126624b849908f522f6460852b117939a63c183310835399e15d87af12fd397e02b8e5e9ccb163c22184b69cc70e6420e4d5793f2355a730c09f035a032272fc0a1053e032a72ec9f90f3e17c272dc4bb08ed39662c785110ade17c226cc4d909b61872115c26704d20a5c1154e578b2227e42f34e558dd21d724e1c33d1385394e3cc867d17ea1aec287848c9ca32bd4246855509a61212727c509091939361e982f4917722ec29588be9c8f163c28c852b1c8d33462bc8cd09c9714ac31e89f708cd38de0258e3686cb16741b24e498e2a183c3874e47809615cc2f885e90f361734079809f1636108c5564e4583861eb44ef4e438a360aec32c8c689c83012c2bb845b0a2a10e423f4e3f8cba1e944bf4e3d87e61a2c1334897930e225a71dc01708f538e61a083ed01fe327a690c51b1a412eee28d8bba9c6f2ab471ac0271635186e4fb8357043a186c30c84830a761c42719c2b506ae29dc718c00300ae334a581c51b160538be19e81ef170938b64fc8c869c5714446f04ceb887e33aa714c0d3023d2cee59d80b69c4f2cc43934e2583823762233cde108cd388e01784a5147929b653685da9c431b4406f8a3b83b228ea70fc1d713fe380430583b70cdd387615b8a1117e9386e53b86db0e25386606f81209c2f1eac50786e30e19276e2c989da9c2b00c410d4e138b1636726e4c86d0bb1370652686fa8eaf017c6e0413799a204da3a8c20d003211d21ddc59b07750dee53b8dc8826f1b14221852b0cb218dc3d5860b0e161c5457783570682076c37982c90562301c6348bf5094a12a43a887570a82038c1dc842f048a04dc1bd822c99a31b1431b835919a138460e08e0f8b1e2d12706c0dd1911382e1aa80511b71328e401884b041a006423b48019946200405e4e09802e11ca703c2830419381644786fc9c070df41774e018692074451d4dff85de0bb419a82cc9bfb03e40904dfb837e1464025808301ba2d6e5ad80c89bf3020c2ce84b69bef19a439c4c97941e30345fa8659192d37d6360873895c328445704885802e00644424da7941e369a6f9c4391bcd37c61e187389bdf03842a04b458a2e2d126f6c5e7035e17326e5cdcb0d4d37ae0e58de9967602f26f3c5130c5a37826f2c4390aee014c06e81b31bba04742fc802f1bc715dc0298482927f24ec295893f0be625026f0c487004a11f26efc4430d8a15e46eec59d01ba1502644c3b9191131ee63d820c9bb70d642bc80dd0366376608f802102493476371871099cf0f1439c4be983260cc42af8be9022a34743f0801319cd29c6538841c810f0ab40438d891baf2abc35b4b278ae6145c2c7852b036a037459385e913f61e5c2e64dd58ae606d46e9c0dd024937460da80dd029d373e06e89fa9b9b1dc41e98c4881e3210c3ec80f09b97287c39d4dc993f21eb41ab8dc78d8a1c526e2c667055207546634dc381ae0cac08a4dc18c6a116c2468439090535ee3338d7a9b7f09c405e4365876a053a131c26306ca))) (q (q (ReplayFast.packedGroup 6 0x335e66b86fa9f63015c06b800b007e0b54495881f16462a3c242886d1edb155c2ed4e85949a176a25ec52d08c61b9c2f9805701ae29a42da892b007e2c7c29683231606207c5bf8a87031205f446c8e9711c10ff6296832301ae24ec2d483fd097a17cc23186e711c205f42d687c314d224ac01f8a870fba27bc581c2d306fa0e4461888d8950f042c08a80eb150d12f61fe852d0646015c06b893b0bea359c471892d02fa16b401f87c315b60b4c40f8b7f0216045407685570abe244425e895295b70df41c88c3111b512f60f786eb13d10ff62d4852d0646015c04f810107fa1f0c0cb8e730bea359c49d84c3097a24b4546c0d7007e156c08a87e10fba212c4f784730fe3006416a47c3928a17cc4a343fd963e06b4064816702da020c1fe812e882f0e4c3bf8416874f22cc06b848d1f5a015c15a87c3074e3db4556817103861fc42468057056a2ab40e181711eda14b42fa846303e638cc019894b128a03ac1958ada8fe30ad402b848d12762eec73585f311c6254448888ff128e0c4407681eb0b5a13ac55a83571d0a254a1d3c7c301420e9c2f988fe8f870ad402b88b301ae1fc4014802b013e0e9c2f98e6b156a0c2c1ab87c3043218242598a4f96463daa3e1ca8f0967238c4888953125a03b41ee82f70abe00fc3e143a780520ad402b83a706160cac10e8a7712950e9e04f88b301ae04240738a4f01ae12344708057128a250c2fa8b03163e070c1d38a69151a38cc4a488d9125612cc4a581730abe00fc63f8621022a1d7c7d7ca910ded293e04f88e1056a015c246893b02fe16b456d80ed0bea2c0c719894b121e252452789c3151e24aa56dc93b091a23842fa8b030b5a38cc4a4894b09d63a123f8c2b500ae123449d8f6d155a05c40e1852d0fe217d458188e1128a118c0f98e33129216b40198adb12951fc62f98e6b128e238c48885ad01360c4407683dd0fe2057a56dc78109d603ac1958ada9f5b23ac2f988ec874f070c2cb8083074d3eae2d9848c9f5310ec23341e987d607a27d3c33d06013e96013802b0aa905a61f381689f4704144f248b593ee013c53288b49f430e4c3be841c93cf12144f3848294a7012c5294f99837a3e627cfc0fb00a23e760f58f0e9f370d5415484289f33012c1578a269f2f0a7455a4f958ada304a7c9c2bb10193e4613b8f8f808e082a596ca47165a28f27c6c2370df93e2e3c88712887b2994027843c9f1307ac050805700653e1e346861c93d329dc1a289e89f0b16cc7c1c68701563a6a7c0ca4b05a53dfe3168bb50d653df63428f329603024c33984cd1d3624ea578c7af05762bc45804f7b80a612127bcc05914712e0e04f8e7088a717cc245845317053dde375840306113dd615781dc9ee706940b340ff81fe07bc1804bc98be6114c5e44f718afa2aea7b7c1d705d5348e300844a990b29dc026848b0f5230345fa8c97190a196469186989a0b2ec43c58d049edb06ac15a8aac9ed72a3c03284809ed319f4508861c8a53069c0b645278a52122c2934e4f9746393c0674f6787ce05b27b2c1d90c1534fe69f86a89ec71e9c2cc85ea9e9f16cc7a74f6186b207042be811e9e1f117c7874c3780a23d4a5a9c56703522e5c6cf42ff88be028c2d9803305fe155251acb9714692b9e5a986fe8fe31fc417b46178d023d32109c4ed04ee026402141198b2e3b92057c21300c2122c34c86970be6185c30a8bb103c2021457380af01a2009c04f81bf023230dc2964c09936a21f4604496d84f225b22a6c45f03e619fc019854d09c122ce45988b09ebf16dc0808554916717cc4594f5d8bbe3d6e1b582cc9eb306fc58f8f369eaf16fc5794f5592e624ea781c6bf06ae3c0a7a9c10505b53d4629588ec9e9f1ebc28585ee9e9b18ac370861c9e9707e40534f4989d2011c23c4045808a157c23c4f478146142402c84e10c1a32522ffc70b0bfe1aca6c8c5651b213d1649985f312693d0e3c183190dfd3d0638685ff1d613cfe02b82da9c1f2a3c02a821a9bdb17cc3d78a0f13f23cfc6f68713069a383c29586d90b2a38fc2108e5c9c1f27e424587af0a5a163c70785e7084206bc64b85cc9bdb27e424587af0c2a1b6c37086b30a5a12c46f68e0e9e7f27e450787af0e16369c30a8c830dc21084707852c953b016454e4f3d8cea1da43534441976a110279dc26904ce089c1624d2f8f221a145fa4cc38d4e1aa4264864d1986174a22bc4571a5d3ce6245850914713cde2d985670bdd1ad62f9860f17ea19c435a4c838d72320c35d4f358b6627e40dc850d0bdd33761988cdc9de717bc77985e69e671b743ae4f3193ee18f453c4f2f83720204066406b89f201cc605406980d600040344bdb8c8a1e4436e835b17b520fe27685ad107d3cb63d489de93eb190c4fa4c538dc2314a795c5b30aa93ca61f9875c9e4f036c0ce811e803b11f400e84849e1b06647864f2587660ac421940778b0e01dc5e64f238cfa0fa2790c36905993c7e2c981bb0be12a4e2cf8a92960f2c1c64f4f1d83f61ba407c833f14b93c6e2b985409e33262c1014f178e221e8436c4975803e25d203cc4f500f202f278ac2a903a22b026dac7ab03a5177627c85dc87d31d643ae83e90e31074e1ab8db480b7074c154835500b62b02544ca890f9d2b960d38b1a88bb11745724c5b94220adc5cb87af0cfe1aea2dec1af0b7a) (ReplayFast.packedGroup 6 0xff4057832901ce123429681cd0be633844698fb3009603ec2b381bf0082189c08e80d301d20b5458289f1903a09ac5b9443d865224ec246852d039a10f42f988d31aaa3ecc02086270ab213946d1888f1112212c4f7847b0bab005c16a443d865224ec0e688d10bea27c453e85d50b5a23840d2843c94fb123453e8fb30ab2368a53ec52d0bea118c0258cb116462d944a4861f0f021be22eac93b0a5a03ec025848d1122222443689ef05aa0b4406980d906fa23640d88083023a053c2ab8a410b063ecc27285d493e324ec24685f502e210f4470818502f22b6446c8d4b1a1a23f44a484eb0c461e0437c8a7d12d910f6246852d08c6012c04f8e71155a078c309826b13e23ecc02086270406200c2ac8e0481cf02bc246852d11660ff40e680d7064e0b5440f882116fe2a9c0738d1f087a11640278b23116a0ddc37e861f191612043e1843b095e05fc0c588e11a32236221ec8b307fa035c05781cd064e0b5440f8b7f007a039c08880eb1a3e05c44108aa7102e261c40e884b127612342968fb31b460ddc21e87c3032e05fc56c8adb0bea23846b18d21013e31742a18949129e05b42d58675078e1d1256dc5f31c86238c4a8809f18ba24144ab84c3098a2b6a6b1c52d127612342fa88e11826348404f8c5d0b5225244a7867515b71dbc39d443d916602bc1fe832701ae073416a8821154e039c2468fb31b460ddc40f8b7f1a3e05c440e8803007a14b458f8565087a2b6c6b14da38c4e1bf256dcb1f0a5a12342f989510cb2342c6cf8da315b2255c784837681cf22cc1fe80d7015e073419382d5103620dc4108aa7103a200c08480e7007a123429685571cb61f0c58f843d1f723ecc2af83771ac617cc4a886591a16368c6068ad902e206b413582a715b6238c47f83d50825358e2fa84491ac625227dcc04f19c22e2c4a44e5b8a5a156c2ae83771f66360622c88b4887b12342968b1f1cb60ddc21e8d81041a3ede3128fb3925a17cc4954d81963e0a141478d809cb72c7c31186f9041a1e0c1428d8195b236046424d638dc217cc50787a90e161b646ca865d18c603044bf497b807a156c272897b1a3d2c1e4f78906920b139c312847091cb03e437181fb160d1b5e1a380f900962d3c72d812088db05c406343a785560782057c3fd074e12347d680570a5a2c0c07d8f5506ee24140578ad886ef254c2f9894a815f22cc1fe848d00ae14b407d8f5511ca0ddc6b180af08da17d44a481f314220862236c52d01f6015c24685f312a22ec4508865914d62aa410c821f0d6e1a640188ba30e8e1d2c74840af91660ff424680570a5a03ec7aa88e506ee358c19281c905a220744108aa7015e17cc6aa8fb303aa24b45d88a6b1a0232143af88db0df21bec06c807b08da11bc3de40af80ae17d40f089490cc22ec45088cd513621adc33e80ae86ef0df41bf839307220e3c64280851f6e091412481d50dae245c4a688d9036216841bb814a9f6f199c334894c9ac71e0c192852d00ae358c0e4801505a6208455386f90df6187c3108557043200c40f98af51259358e34d852d1f66358c2fa861f0c42118c49589f196462d92472c0570a5a03ec7aa848d11660ff413582b9053e0aac64281cf071e23947d9894b129223f4192878307aa27c41684fb38be635544a8892d12a618846b14f558ada2a645668e5b836203a26b1c3250f06292c16848e58a5a03ec02b893b091a0ff4472881d10fa396c2f98d5512a2238c4968d63034a23fc2738a9912de1e0c4a94e5b8a5a015c2fa88e1170707cc5c14d6381f6015c2f98d5511c624b40d286211532254a642c8f50be623ca472c8b311ca0c9447bc2d1002a0b4a472c8b3190a2394185835b05a2073c47b48e5823604840d2856d11c9321645980d301d20b5c0d881cf153223da581c8d10be6234a483c39101b20b62482c057056a06f46a583551746046c10a8ab501d2078404183b91ac63e6c2538a7b048a052c1b6822c87fb24142f98906874f042407388b3074e3d547d683fd15b127a60f789e89593396c23d43fd8a5a0ff419180d7190a17d44a7846315923ecc3e18a69160624ac40f8821007e2dfc553811502223c240be80eb1296314c4704fb38646035c49d81970ee616ac7d9892b1f6b00fc27288709f671dcc0cb852d0bea118c19180d7116a3ecc4a5800b1e1239fe40c82d4959314b42fa846315921f0c2ad855d125622d44a54ac98aae24ec2fa81f30a5a118c191805714d22c0c636892b102e23842af898707b216c44a5874514ee1b845644c858a5a0ff4191805701ae24ec2f98d6712ae24b401f8e7f0aae156c2af87c312a62c7c56d8c6d1f6a0b4c471881710360f642d88987106e104c3a2826b0cea32144a84e7f864624ec73f87c3032e13943b98115130a3b6a73fc323163e2b6c7da8e7f05a52b6648f85f3124129ae32c84bd857231ca1fec93b0a5a12f42fa8d6707fa0c8c06b892d007e29ac3e1819709ca156c7d8811512a21f94508865913762b6454b4a6b8a5a17d46b3892d0646015c58f8adb05a6207c5bf8fb5021604542ab855f18da254c4718a770f2603b453589109f6b06240be88db1d2e238a7d8c1970ab61e1c43844bd87fa14b419180d7127617cc23181f30dce3da425e87c3032e25243c384eb1f623ecc495855b10e13ece02b8b23116a2a3c242894b0aae)) (q (ReplayFast.packedGroup 6 0x393e0ca8dc2984f1a1c6134d91901e20660e78818984f196c5d7c29b0d6d26be32d89ae962f01c414384c0949f17cc7d449a18cae1e7435e48d185721ada40cc38f04691f66532857b08f902be05780028f7b1a0c35c421f94ee0d6c10f474785662c5a1afc5b31b210be63a386ee85e32a446e140af815e14b422f80a3091622cc7a283fd05e222d417c80571ea6309c6b18b0301ae0c441af85f303e639cc719892b0066238456c803f01d605f41e8846d9732042a1afc31101ae015c4968437007e0d7c5d88b1f12a21f0c2ad87bd05aa10f440f807f00fa2dfc64288db08da04523dec5f50622035c53b81c9039e2a8464288ff1db22b641e7878704fa065c4d0435f8bea29dc02b835f087a07240e78aa1190a23fc76c82ab15b2032c10c83cf0102078c46d82f5072220944f782d2887b0b5400d881e86bf01b403f80cb0556321217cc0af0a5a117c17888b507fa122c7a280a311663eb40e68a4f11a224b421b8041175e0be458180d705aa207440f88030f7a2dfc036807f00fa321440c88da85f33eb45d788b3015e14b422f82f1116a0ff4468892d0082122c7a284370bea293c0e680a30972042402580fb13fa15b40198ad90dae078c6b181fd087a254431282f906be1f0a21ec04b0146122c3438a0f1cee0a9c21e42f98c4a03441478209089e1ff44018843104620e43ec82f9146603ba5d7c8b3015e14b422f82f1116a0ff4468892d0082122c7a28437149e073405184e317622c7c26989510f8618945d78b03009603ec4fe856d00662b642aa86d703c61b746b1820912ae1ff41e9882305e9234652781cd0a5a117c45a848b1e8a028c2f9892b086e010446884e317622c7c26989510f8618945b98b03175f035c2ad82d50f8a11ea5b9c0fb1f29293e296832706422c0c4fe8ad891a3010421b81cd0a5a23440258b0301ae0b5440e881f10061ef45bf806d00fe01f464288d9103320644e78f2f02e21f0c501c55b1a3d23460208437039a234416a881d1006280c3de48d181a6035c06c8b0311b203ec2b688d094070104036807f0196321440cc26b05660834312895085e30ff4057852d08be028c24588b306ee0bc440c8fad0652280c2f98b731255280e0e6852d125a013c5918f790aae151c52080331606078c06b803d05aa207440f880316fe080c68f826b02e2393a40cc8b3015e0bc41bb83fd0a5a117c051848b00ae3d4c6b18313103217cc4968b23151e3de45968f6b1406155c2a1854714821f0c3008aa100662c0c5d788ff03c625443c086fb112222244438b7f13de208c65c82f51b860f1c1ee817102da238a40cc44b149e24aa178c37707fa14b422f80a305e220647d680571ea6358e48785f31221206629681cd0652189c02084b31606012c07d803303c608243ff880713de2a9c16a86fd1cb615362ac87c289670ca40e684b285e3122c7a2843706ee0ff429680a30626358c3e18b1f05e23eb40e6862700820d7c0258b030967035c2af82d51032368a1afc1cd1cb60b5440e88030f7a0834036826b01950bc66b187c3163e0ddc1fe831305e2122c7a2843708d214b422f80a300ae27b456c8e5b1ce22c0c1af803f0abe12cc4a884f30c422fcc7a144b3814614b422f8b1f1ce22c0c02b82b90a9a33547568b13096623fa4a8c9490be62542738c05701f606fc74c8033041e033a72dc0d301ae2c0c07d8e05837e3a7a6b1c37707fa0c4c29680a30ab238144238845109627bc411888f0df61bf46d187850f02187c7d68ad91ac6396c16a4e0586ee15642458f4509e20ff418984370a5a028c65b8e050df61bf46d187850eee187c7d68ad900ae0ad473885f312922ec42a64e718bea25444aa8bb115b9396e06980d7160603ec1aa8a529c0b0ff41bb848b1e8a10dc18984f1196e1564296845f014612e4444888713de208c65c847b08e6187c313844f1f5a210c02b87d91ac60b5406b8b031f3e03ec01981e303e60bd417c88ff07ba03ba6b1c05706ee0ff418982f10392073c5508c85055608640f181f305ea17d44a888ff079e2ec432d8ad9101a2eba65cc00900160b5265bc5590c421e0437b847b19632224004800b1d7d309e02b80fb1ea92ebe15c8c73019e087c212835e96e72c8c5b940d1851e13cc068820c96e7117c2458f470a863de24dec1711b8510f606786b70362196c04840e785663cba068c9bd08e902be07380af091a14b445983fd039a2c0c21e804b01f627f42b68ad90dae0c8406885f5121e118c22b8fb3008229f447e8275164307941e78bae95b72c8417a4a7d814232e2068c8b307fa02bc073852d160610f44fe8ad9064215b407d804b039a17cc06882d5120e034c46d88d183620472068c0af11661234073852d160635547d98041087a15b436b85f312220ff44fe8ad90642012c0e6881d1036200c41b80d102e206c40d288db11c60e441e8841313460a3c14088ff12a2309c64240d1815e22cc24680e70a5a2c0c6aa8fb3008210f42b686d70be624441fe89fd15b20c8407d804b039a0474074808301a20834101862503ca254473d88fe81a309ac14780d11762254221ec8b307fa02bc1bb832901ce24ec246852d03fe073421e87c314fa23442fa804b01f6159c65b81bf08c631b474c811d15b20d745fb8a5f11c2034c4a788fd05aa1db41ec867b19f6205a53ecb1f1166) (q (ReplayFast.packedGroup 6 0x10dc2508d40914b3d14039848d15b230542f9813918ea0ddc50789a112aa36445f0875f0ece22926c8c5f3051a0a1c13d8fad190a26bc47f4be18be6283c4d0895507262f84326865b0e4e23d46c8889e97c3283c35b8c0d0d061a1c3e1895711fe16141eb8be10e5131d62f980730a5a0c9463a8fad1422396c47f827b1cfa325c47183d5012a39ec20d4e7d8ebe1db4452c8a50d7539ee41c8837136a206c65c80b29cb714b47c28f9f0f862c0c71fc7850f6d31d619285f30a5a0a3464b88e318ea23fc7c28f830f8616a42df878512ae348e1ec8c4898eb0a3401c81cd064a17cc1ea809518ea1f343e789b513de262441c88f713a2106c1c9861f0ebe39f44aa4c978b8202a47c18e9b11fe19cc3418957164b1db41eb841b164a1cf209ccad90a5a117c0b88193031a06040cc8b0311b604e44714c159e8a01cc246852d08be17d42258c1512960c9464b861f0c5a183c508892b1f5a13d401d84b3039a0a345818de90302066447087c30ace3d7a64bcc15129617d433f80730a5a117c5f286bb1ac61d7c64b8fad03e6267c30e892b0a9613d401d8f831d3623f404980a904f602dc47089b5030220e459e4c97864a14b40e68039051a325c3e18f85164223f264bc28d0072073419280730a5a066427c87b71bd22c0c313899d125530562fa867f0a5a117c5078f4d17ca1aec01481f303f2358c3af87a90f223a6c7d688fd061a0f3c3e1894f0b520a340cc8c4897b3014c5208a3c8f6f0cac0ca87b694631eac51889f496a716cc3d78a0f0aca1aec779867f1d6617d2531c489127614b43e187af03823cda518cd230d7925e634187990d7120462b38f4e85fb266c59f42cb84f632d41ea8a3082731f0c07d85670b822d4c0548ee502ce3e147af816d027204b408f82fd080d003600180af11660ff40068ad910220b2a16cc41d107220dc4da881b05b2002400784c0902317cc46288110ebe25fc32e894d0efe1de43b387c306ee325c4a748118be6122c49d881112f225fc1bb87a9141e1e444a286b7129e066427685ab0ce61a0439d88fd115a09ec04c89b5167d25e62f98811064a0fdc35b861f142225e2408c64d0cc21974642894d00e20e3c143881910221c9a1fbc3250be614b433986810cfa23f44a7827b07ae1cf44558987103620cc47b841b1e1a0e4c0b887c31b2a2532165c52d09160ff436c85f50cb2231c16587c3181a3b9c4a98fb3064a00ec1fb8a630f461e5c4aa8957072623dc40b8821130e2a9c37c8f090c3e189c2af86b71f5a2c0c339869903d6014439e8ab507a60d0c4884a63864a1af4639861f12f33eb437c81cd12f10fde2fa8659181a254c192875f0ef21af463989550c3e17ec7d68d9518c60734146817100da37a2165c5f50cb20b2c3af87850d7a283c1bb42cb833217d432c852d09160ff45318377141e1adc35e867312761e743c8895512ae1a641c985ab0e7622ac4c3881b1066305448881050dca07d447b830b060e0c241fb82ca94c70664296848b12760c943db8b03141a3ecc01d85590df6223c44889b5109621b4460cf0b0986132c239801301691ede01b8e7a84cb156c7da400d800602bc00682650db3122c49d85f5118e13a42768fb31dce1f0a132c5f3118a122c49d84e909da3ecc3e1862d148e1ebc35e84ad1c550036459800307fa02bc00687af04ca34f44bf852d1bda12b42588c7f02e20704168c5f3190a2c0c462894b039e035c01b832b1dbe1edc2af8fb284cb00343d788b300060ff429685f51afe196465788db1b5e31a435e8fad01b23ecc16883770c3e073425982d51606208450081c1154e255c6ca86f90ec22552006c8b300060ff4057800d04ca17d432c8c6905a317d41bb832b06520c4c5818fad1d962442132c48b12761f0c29685f5118e1964634837704ca187c35e86b70ebe1e6433989570b561cec45788ab10da222c16886fb032a15645818a0d1f650b4678585db1f66155c46042658bea31a41bb893b04ca1af435b875f0f3219cc37c8957110e16ac0b14265927618b45088fb31f5a00ec2ac8da3039a223c444884b13de17544d9400d9c7e1f0c00688b3015e000c24583fd0be61b645ec852d08c624ec462894d032a063c58188d901f6382c7d681df039a00e45318b19190a0e7414182d1103a26d4401880f016e080c11780930132078c110803311fa1a041324bd98a5a17cc4628e5b032a3eb47058b02801b17cc71f86d9000614b445983fd001a0c2c72d8fad1422382c66a8d65160600d402a81c901ae2f647d94e71941e1eac60b400d916602bc00183fd0be638fc36c800d1ce13a7e3cc8f2290e315744384e719c7e17cc459800307fa02bc462894d1ce2382c58180d7006e39cc6428d3d0ebe1eac1bb8e7b8aba370c54886fa9ce701c40e7843c9ce302bc46288b309160ff449d8fad03be073401c8a63087a036446c8b19190a0a0c1ce84c105a2331e4f787cc963319846634a6380da01bc03888d914c63212006c52d0be6122c49d8435003200340098017118a1edc7d98bd91606382c7d68e5b05aa20744da84c1016a09dc04b88fd1632238272dc30b06520ddc50787ab0dc21c325ecc52d0be6156c76f830b064e0c441958fad121e0ddc50886ed17b11ede2968463133a379c6a18b030aae0ddc1958dc30f6e0b520a3c4b50962051a697c2a51a5d) (ReplayFast.packedGroup 6 0x170462e855502da0fb437742298d7e353a08cc0551659006e0398a850036124405e400d801a000c05788b307fa14b416585f504522b6408c832306420c941868b031f5a0ddc48881398ada014437289e882330b2c463811915b209ac09c8fad14220a8415688ff11ea01c40e7838f11ee207440d89b5101e20dc40c822f0826107432683d7049e1d7c3598957167e1a0c36c848c82730b2c463811915b209ac01c837906ee227c14d411995b214b40b88193031a04e40cc81811606236c24687c30232238a44fc1cd0bea14b43e687cf13de262416a820d01ae189c581892d141a11640298a4114710a6e463826b113e01cc0388f45190a122c36c829b12762cfc04c88fe913f231c01c852d098202cc05e893b0db2325c7a288e300d602543e18f8511fd0de656c8321118e00e40e685f50a5a09ac5078379113e231446d8a291e8a1234039843d01ae2c0c2b68a3100d61f0c3d481b51e6d28c619081cd04d61f343e789ef131223dc1018393071e2554642879d0d7e0a6c38a88ff068e07946b14a298642231c01c85f504d6122c36c893b129623dc40e89b5162e2cfc642809916f9252e32c837d072625543ce8a28918b0364037843c913f2b6429681710326063409c81991606236c24687c30ada321a1bccad90642231c01c81cd0026005c16a881d136a0de405e8c0b02e2063409c87c311b638b424643798db212447a24229815e22cc001800d07fa0b2c463852d04d60adc15282b11f5a23fc11488f5039a00e42508379113e041458180d71ce60b5421a881d103e200c5bf820d0406187c0f188c506ee1b941a08cbe918b00e4259892d1bc2291c2ab8e4f0f85227e05788c7116600e419f889f0f5623121bcc3fd039a0b246b181e504061ffc3fe89ef104623dc17a837d070e0e6c1e383dd1232236c1bc812d11c5227e05788c7116600e4296833f113e23161bb88c50aae290444e892c918b000c29680fb015e231c4598039039a35c4029892d0c4e227410685590ffe1f0c4f781c11c520b5244fca0f17b912861858329064e0c3c1bb8b0312220b4650787ab17b90b2e296826b0be62314165848b12760b4450784a115b20adc15887ab1bda3eb46428c170f86073401c80711606065426080d7064e14a675f87cc8943283c165848b127614b423185f309422294294881d102e26d44c3889f125627dc68b80210046304c7a686170b5219cc33e88fd129e0f5c3a2452991ee0e3c2948c8508920ab45b28fad1606073406b82d4914b14b41918321160602fc7d6489f807613a4135889e85a317cc46282cb091624ec135894b05a224ac22484e900760fdc56c8325094214a447b881d136a227e58b8b3f190a026414d88fc8a530e441c9838f11b225346998c84894314b40b88193031a06640c08b0311b21f0c08c88e087ef00ec274826b056e0a941588fad11fa32140e683290c4e02640388b3a85a317cc4a588c50a5a118c3168b651606035c01b832b0942243c5f283f715b20ac46428e73086a37841688a47032a1f0a250c52d08c618b45b28b03065600dc06b85f304d6128434088fd07ee2b6415b8fad039a07945ab820287ef17cc33e894f0eda0fda250c52d08c618b45b28b03065600dc06b85f3094210d42568e731efe32143af82b1055a0a6c3db8ad91f5a23f43e18193039a1e8c5a389a28943118c6f0848108a71514011861c859717cc2968f45091a112c039867f05962c0c06b80370a522f946b183110942252c44f892b08a632542a1801f1d35227e01b80d7086e12cc7398fad055a3212250c52d08c617cc6a18f4d125607cc21b8fad039a10f2165c48d0cfe14b423185f304d6267449584a117ca358c165894b1e9a1b842b68b7303e607e461c85a90b6616fc7d688fd15b21f0c4a7830f079e066463042cb8a5a123433f85f309422f946b1803b1e8a13d407d807308c609ac18982cb14c61f0c56c8f850b66159c47e8e9b0aaa0f3c04980a90dce02dc470894f136a06043b68c54859700ec7a284f500e6123429684630be609ac2ac889d1f5a0adc15081f300a20ab456c88fd1d5632140cc878511c20e3c165489d839a189c69b8da2894300ec7a2843709ea01cc246852d04d6187c5088a0f0d5e3eb44a581cd065237a41068171100a3cdc426889d0f85003600180af116600341fe84a10f8323142f988c6894314b42468f4500e6229425085f30cfe112c44f8b0314c6382c4ce84f91f5a24ac01c84370f82187c507894b065215644bccbf31b451f062f9852d17ca1aec35b8d630ebe1eac3d2864d061e252c4a686270b0a1be444587c0913f14a435d875f0f561ebc4a587b70f8514a63168a11141e24ac7d684b312951286452848d1e8a17d44bc895709420ddc294876b0ec2298c4aa8b031d6618b4508892d09663eb2294c48d1e8a14a430f862d142224b47d684f5086e00ec19484b30df22c0c4478a63109622762ac847a8a5317d44bc895700e614b456e8955113a1adc35e867309b6137c3d787c309f21edc2c28b0301f614a445788a910da2cc4394839f0712236c48c81b31ece238c0c185af0bb114a639d873d0b5e0f1c29488e2913b193432d860311ea073c1ce8727113e2274407881b046a23dc141830b1aca3eb2250c48d0bea25e44ab80730a5a283c5a98c6914622b743e1864d125a255427c85850eca))))) (q (q (q (ReplayFast.packedGroup 6 0x163636e86e112ad128641c8837136a206c5f080bc8923155c3e0819312a20a4c01b852d151e116402a89e7147a2bd459685f309c614942698f450f8601cc3c3855d017a0ddc3e789b515be20e4543841b0dba0f4c4ab41df881a155c29681df0a9e1bb437285f506ee0e1c207c55d1f6604643e1440d83260a4c01b80d7022a3b7c3f08011136a02f426084fb07ef24ec1b7c48b1e89077e296810503be0ddc1c38fb3151e0dba1c3c293006e14043108be886df116402a8e5083bf07bc296810503260a4c01b80d714ee0d1438983090ebe0f1c20d8839106e26d440d8be105aa02f40e485010257383c7d940ef800614b41fe80ef16060c8c0ef8ad881df000c29683fd01f603bc1bb856d06de2b64190830d02563eb46b1845f14ee04e437281ef0bea13642aa436f800614b407783770ada03ec18583fd1ae2008c0288fad061e358c3728cbe81df000c29680fb06160ff4192832906262b647d68d6300a207bc6608d70801b000c1fe852d01de2b6400681df16060dbc1bb832906263eb46b182b714220de21b7ca0f1ce212842fa889f1f59077e185832706220cac7d68d6306ee041437281ef1611003645980af0f82003424885131f6600ec28b87c3091624ec27183fd03be2c0c06b855b032a29fa168cedf16ae1f820efc8b300061244245893b01de2b64296800d0a2e1f0c2898fb3015e1f0427183fd01f6077c47b881d102e20844da8987154e228c1b78377141e39c41ac87ab05a215b42fa87131ac62af46b8854b0dba255400f802312ae1d942d5873b0e521cfc339867b0b120f1c1f088ff11b608ac0b588e286df00ec2ac86fd1b46187c7d680511c1635bc1aa8ead0be6075447f8c85013209c45f641df91661244245893b01de2b64296800d0a2e1f0c2898fb3015e1f0425284a70952138c1fe837d081a0ddc0ef85f306de05c40c7818311b6238c0a5812d12320e1c1c48c8512aa0ac45ce86071d91077e00684910a263ecc45980030a2e1f0c1fe852d091624ec0778ad9081a0ddc2ac837d015e1f0401d84a70952382c47581df07ee2274124828319090dbe2ac837d007617d42078c85073a0e1c1cd89551232236c3d2873503661c5c0a58957025a0dbc3b588e3085e09ac4eb440f80760ac412481d51f5a368c313888f111226d442589ef1c762d1a206ca0f1ce20d643d5856d0bea1c5455e860712aa0e741cf8c8511b605761588b1881df22cc05787c1001a12442898fb30076000c29685170f86122c49d84a70952123c27183fd03322cec581812b01de15641bb815d1f5a07341468225190a10342f984630596077c47e8099167e1f343e789ef131223dc101837d03c609243558f4c881b283c0cc848b127617d411482d90722252c46d42298ebe1dcc3bf895704522552112c38f162e331c47b415d81f6066449d8051118e02fc5ed89e9190a255c00c8287071e1dcc16c412b86420c941868fad06ee358c45281390be903be59d8b03033200ec34d8bdd0fe62074414886b11ee0df41c8837f07260e3c6428b7d0f961f3c40989811312302c16a801708f611cc26184c7098a30b42ed858d0f0a103c206886110c61fe440487d70fce214c112812b0c52095c0ae820303ce03bc17b4c0b8392073412482ad1f592f86008800f05a92df647b838f190a06645a3800f16f92f7659d8b03033200ec4da884b16ae2f74434881b05aa003c00b8b5297bb066401d89b5162e32144258b7d002611cc78284c3051a176c7d68785118e0dda5bec199181602d47d684cb118e176c3c2837696af212c4da803b002200645a9c0b5098e11ca5a3c8f705aa0df40e48011049209ac2604b3b833200ec06b83230ab629fe08a8a8d1dbe1f842638a63802226d405a4a3181ae156c08a48c780a235ca44fc2b70f560d5c6b286071a8d134615b83551569124600684e31166000c1fe80af1e8a122449d84d109ae134c26a850b0a0e124444f848912761f0429687c300e603ec7d98437118e00ec7d68a111f3e01447a980331ac607cc2fa88ff13d20ddc5068ad91ade0d540ea8a291ce63212514c0d301b229fc46d4a0d833209ec1e780bd0fa23c324f4c56d1ae62b3464280d31ce5231e7d9852d01f601cc01c897906ee2dcc2b688c70aaa2b6437286dd03320a346058d6312ae26d41e9877318a925e621b85590c4e25e2463c039039a03ec0398b730ada0d644968437087a231406988db0366047a44fc8b3015e000c1fe800d09c63d14244893b09aa142c283849109ae1344296889f15b2231c7d684a1065239c41bb48c79166000c7a2848912760ff400684d109ae02bc27184d50a16141c248852d113e2b6407d830b056e28440288e0b06f235c42f98d630ada0c4c4a9489f86420c347d68c371ac51246244893b113e14b41858b0306460c9c188832b15b23eb46b18377056e2844248489f8d362c0c3e1889f15b21f040ca8fb3091210dc2ad803f01ae24ec34d8a8d022a3b7c22787e10fca073c0e6884110962a9c6428fad10e611ec1588a110c521bec3af87771d62197c32d894c913f2c0c7d9819701ae122401f8437151a156c22781151dbe21043f087e5039a21cc4258aa708f618a43c286fa8db31cfc43285d88c2f1dcc39f44918f561b945f28f410be90b4619f82d086f301440f7834304390b2e23181f90c2d0a6e21b847a849f) (ReplayFast.packedGroup 6 0x187c28183771f661bf411b8cb6845b0144135829304fe2b641aa8ed7158223fa05cc1691606000c028852d01f603bc0068951015e1f044598821154e08b41bb80b905262b641aa8eff1ae21f0c2ab87810df502e64108aa7103a21f44da80510a5a02e449d848d09de103c2368fb308b20b6a236c52d0c421bf437c8f3d0ab21e0c4ab87c314022b62207c0510a5a03ec23181f30066024c59f817106823ecc31086fd0df2155c3c18a0715b10d0602882db94822a3c57a40b9902e261c40e89b500a214b407d848b08be3e7c7a284fb00e602e42f981f311fa00cc1a0809309ba02dc611803b1f6502e62458f4500e614b422f8817104620744da805101f617d416880b9016e05c401d8fb314822cb450387c303322b62168c52d1f3e23fc22f805101f6024c04a82db0066238c6b181e30b820bd41e383cf02da069c56c422d903620dc40e89b502d22c0c00180510a5a03ec077800d12a202bc3e088b30ada0d6c54c8acd1ae205c40748ad9036a067414987c30a061e1c59f841b012608b422f82db0066358c0f983d111c508b649d80bf012e238a0efc52d01f60734148803905aa20744018203041a078c30f86230c4a0ddc7d9856d08b2014c57a8a390066135c246416981de000c296800d12a202bc3e088b307fa035c01b81df15b208b42fa846302d20b441bb86e1081e3eb40e682910fe60b547a2881d103e205c24589b510062dfc4c3893b041a2a1c27784c10c4a16a43fc806f1f66025c26688d911c21aac62b873b0ede1f0a207c5f50a5a1b8406b81f306ae29dc2078edf0aae3c5c389440f8392073c10b82a919090b460b4852d0bea118c01b80d707121f0c16888e108da21847d6840f0fba27bc5f087db11fa20243af8769129e16d43458f2890c300dc06b81cd0522188c429cb5d05a911b637686e71ac6253c07683e108d920260f9852d08c6103c3f28aa70df61be4430861f1f0e1232207c40f0a591f6e29685f508c609fc04a80b30f961f3c4c38adf0682103e08a8a8710c23eaa1c4c7810f6d0b4629685f508c606bc5e388fd04fe103c1688be105aa3eb40e48019039e07cc3ed8c851ebe0aa43078341043222b402a89b517fe3eca0b4c52d0bea118c01b80d702e206540c3817b0f86236447085b7178e040447e8c5306ee103c47b82d500321f6c7b1894d071205a448b47db8aae291c7d985010c42333a207c52d0bea118c0808c5306ee205c4108987154e0d047af8557148e1bf43108fb286831bb43738d63129e0f7c33b87690e790b460e682d5103a200c101820d03ca188c6b18e3906ed08b601b80d70a5a25442f982d112ae103c0b88195030e05ec3e188db11c62f1c08088ff0d2609fc1168fad039a0b5440e8803040608340f181e50c46358c1bb83410dca2822116c5f30a5a2f1c47f827f006e035c116893b091a13bc04c8dc5190a01c40e785298a5202da116c5f30a5a2f1c47f8677020216dc01b80d7091602a45ea8e9b1e8a3d9c7d984e300e608b421b8e73087a32140e48ed905520ee41bb82410ed2157c310864d1991103e2f982d112ae00dc06b852d12a21f6c245845f1e8a1fcc7d6840f06ee3b6464281cf0516006a207c76919ae157c20747f3806e035c0e6829100370b5400d881e8fb717cc1688957006e035c4a8893b091a1a4427786750fb604543f98c8510123eb40e682910ff20b5404b8099103a238c47f8803052e080c0f180a69013218476c83768fe700dc06b8071039e0a2c16a8cc709811f6e01b80d70fc21f6c3ee89b5130e27bc5f082d5016a13040e684cb012e02641358fad0e8a238c47f83c7179d0b462f9803701ae25443f9893b091a214c27782d1099620243fc83771f5a218408a8edf14c61f82430c52d0abe15747d98a690f851fce01b852d09163d1427d807310c21fcc0ca817b0f86238c080840c8fe714b42df845f017a1f3c56f8115150e1fcc36e87c30aba0dda430c26b04fe0a4447f8fad07e61a3c5e547f38a5a16fc22f810b150e03ac3758d6301da238c206c0a90b790b462f9803701ae14b44a884b912e613bc3f9880906ee214c20687f90f863eb45348fb30abe0b4408a48538a5a05c40ca817b0f86238c2db879b178e0fd4635869515f120262f9852d0dba1e544048195030e05ec3e188db11c627e42cb8a12901300dc06b87f91f5a0d5c53b87131db2155c64281cf1dbd1fe60e6829105aa331c59f47f389de00dc06b852d0126025c26388e3020216f462e85c30f8605c45468fb308b210341bb89f715e510363c0887083bf1f0401b80d70a5a25441498193081a155c0ef8fad039a0b5440e881f102e206c4da880316fe006c4c38837041a042c7a28fa10c3e188c31280eb09160ddc7d9893b08b213bc59f84cb012e1334248858d0aaa1aac2f987e68d5723842e1894e89231dc439d41df8f822544206855703260a4c01b80d70a5a077c6b184911f6614042ad855f0f860ddc53b84a11f421aac3e687cf13de2b7c47b810b06fa0e441c780ed190a1fcc2f984630dc23d7c47047f38bea255446d86070faf19943cf8aa28d5700dc0c984a101ae14b459f80bd00e62f847a2881f102e122c5bf89871276042c26584cd01d61f5c1e986ab0fcf25544ab86071df11aae355852c8faf14b420d87450ebe163438586070d5717cc2318c51129d181e2fa86bf12a9)) (q (ReplayFast.packedGroup 6 0x315621c85770a81314e2bf8540989b18b421f860a987f06fc51585f088cf17cc21f8466829b03840a64c378aee33aa617c79f0e2930b60708c76982f06e4064425188361a941288232982b1e4c3794c0b8daa1502604c9f90b1e1502601c1bd0249264e2ca899297ff1de475e40b38fa202ca517c79d145d2fb62c88e5c8e5b193c3be872c97d31e7c332873897cf132c05d4be185063aea45eca7706ae085a45dc8bb0be622f25eec4eb19850cf619e8cca845314ac1144bdb8692387a5a4c2ad16912f3e5b38cba8fe70c9c3f94979808225e244ec3291139034631280d09797116c7a34bc9975235ca424c03b10912f1e2ac8cfe941b0c645064ba789fa3ec25cec4fb18110bfe08282fe80ef063c03b449789f2125a4ebc4ed13ad2e4615d8e5296fb06646b54b5d800236123a0c1850e812d662b68cf496af0a2c6af4b4d806e2fa25a3c04119452cee01b8d0690ab013c42a4b2789d22d5a518c03f14611b5e00086d69633122c5e4461b8c62186a585c1c11c8d04de2f981369613122c59348578a06215a580c3191899121e27b8486845b191411646ab8a561aaa521c52b16011ad630a86b480d700e4035483f812e20fa4bac02312e90cd627e8a4283ef07dc19a4b058632393257cc43f1c952bce0d98e0c877719a41dd4aa58382365a551c5731bf52a6e28b8d288aa3151c2a84a8d8ace33c22c6c52b0b1929fe0e08aa4934318dc4d0410382063dda531c1af178d29862858f84947306ec7b14a298a322c12512c0f91ce927d628389f487cf0d2478a416b87ce05aa22ec68908b928860db8ea4942719146da4a098c7e30fa4f4c5731c2126de2918e6692e701445a6494b85762e4248bc0671af9236606d8a24914b15f4510489f83ea2c2a438c52b1275121e327858517cd066e0f5819a88a329045b3811c888315e406f8acc80bb106c4f982f4803b29045da862d090e000c220805d003a14b42288cba890f29045da8053090a121c22a848d087232ea431c5171bd921867388a9b1871217619681890215202602b82148ff3284477447f780ae2b823eec63b11a11f6e58f8e648e27062c4d342118aba0c7c108405b94ee0d5c15487130bea016c001805119a51c4e1ab8ccd1db22e9a164c2c9075a0b32250c78b185d10461a58c02881f1ddc2ee42db8cae26da116c35b0f3a1b0438a42118ed61bea0efc88b0df5066e14a821882d3123c246415388b210ec02a8a8f0905054622c843b10e9046e054812d02dd03be01d8bfe81730f4c39f40af8d4e1314482400d801a22cc00183fd015e1f044a8852d01de05a458180fb03be034c004800f002e005406c80b91f5a084408d8ad902a23ecc5208053023905461488b030a0218941068de9100a1ff44268a85104611ec23a80b70aae131c08f893b089e0d6419f848b10860ddc6b18f450fee25e40cd815102a60bda08dc2911606046c0298fb30a0218941068de9100a1ffc4038199109a2a144f78aa708f611d405b88f7098e104422786f91082217c2b04211841e0a440b881b3036a2b643e1811b0a06014c7db8de8841f23642f988da82370a4429680fb02363ecc280862504222d646f4411b852214b407d8459148204740b8811b11b2279c0da861f0f86140c6f4411b82e229042968459052203ec2f9846d147a236c3e184e3033a1e1c6f484a111c6106c30f862307b239442c68376817322cc00183fd03be036400b800f0012034c2968169160603ec077800d12a202bc3e08051017223dc1be811b15b20e4c1c78c85045a3ecc22c8a41151e0b4409081d5041d08b6149850104222b3408e837702e218843c185250179084629685570ada159c1bb87c30c4233fa08dc0d901a60d5408d8a29036617cc46c41df800614b40b48b0301f603bc0068951015e1f0445983fd03be3eb402880b911ee32e45f082d506fa072400c81cf190a08b416d8ad907220e4c207835b06ee1e0c107861f151e084437c8fb3111e14044da884b016e11d4049844d0065083e4a8835b06ee1e0c3e0822d00a214b407d820f0be6118c0f9803301260b447d985010c4202dc292ca370df10b4652089e6841f0d0c6b1835b06ee1f044a8822d00a214b407d85f511b62554332820f04320a5447f82d11f6611645208485068211b401984d70a490b463c185010c421be44478887136a21f441180b712de0b4449d446d88b22cb2107c5f50f06078c01881eb041e23fc12483cf01120bd47a2882d09f62a9c50686f90f8618845968fb2881f22cc00182db15b202bc3e0800d12a205a458183fd01de077c7d680b905aa07240e78c85045a2f84028852d01f62b4c207856d14ee2a64566821b02e203a40f981ef033a06d447f8d6311c61f0c04a8e7b1465103e00180af0f8200344a880ef02d22c0c45983fd03be3eb405c8cb917c20b540e48019039e321411682db15b20144569840f11ee0e4c1bf837d0a5a03ec1bb87830df61be42ab861f0c42048c090821b1f6603a401881f303de39444f38483027e24644aa86ef0c021814530440f80a214b407d888f110e208c207821b03c607cc0f788ff1ac60f3c17a440f909626d430f8a8f1f66140423d80bd0aae217216dc8b300060ff407780af0f8200344a881691606077c7d680b905aa073c64280190392014429680fb06aa3bfc1548d711aca1f0c10f85571482) (q (ReplayFast.packedGroup 6 0x23407283c11de6091a70dc34d1f8108ae1f581f50455323617782ed06720b325efc50f08be028c6d7804d0572032c7a980cf091600042f981b117be02445e486ee97bf143c02682b90146032c067863b08be122c00080fb036202443a38c1f09b63a4216dc0510a5a03ec31d845f000217cc2d985670aaa0b6c37781ef0686323410d8121036a2f7a16dc5670b662e5c24587970d06367c2f382db1c353bb6296845f091600047764d3584de0172302c2ad1ac914762b1851d1e9e339420f8421037618243028d349fdb157c21b84f508f531fe0ec815c9063199430545bf8d0616fc3cc88308b3302044e740cd819a31fc2cc80e501220f041208ef385da0dcc398488d8356223254bc2b706923592468caa1152e2abc4684e9d8cb61fe22f1c50b0b66117c2458a11000217cc02682b901461ef406780cb1ea606e404886ef03aa196c3fc82190bc600b42aa4daf8d063a72574c04f165915260418ae88a3b1ebc2b1851d1b5e2b7430085491de53fae5a1873a9fd30e5c3934fe78b5619d439d4f958f0a3e527f2c6eb1ac537066e089989f0318841928f809fc71b743ca8d8c9fc31e4434c4fdf9d9a10aa7eec7d11f412fde6b1876d17ed3f5e2af8fd69fb7358c5fbcbf712ad271e2af862109ce271c66e4fd9851a1de41cc8c0f17fd398e3be81891cc539b64cd8e6c9faf3e34022407580ea2f827eac625051e1a9a7e9c84b08e53f464b486cb0a8102ce0c680b28d731a1435c40478522140402380b6935b26b439340b3872a01d40594985930a1772000c00111753f3e2c286550e493f362d9875f12aa3bcc3b184d512ae16341f44fcb8f963f2641182f69f8f09ac1438c0d0cb632126abc5f312420cc419183171ea2306c1fe8d571ac53f1619d8d629f8716147bb8ba51d153c8e4ab8f2312a91f9e2f987710efa1f9a59bc5ef0bd21d7c3cf8583166e25523ebc3c50fad3f063d58a0f0d8e2bbc2a28e3a9d73193c75c4fbf837610ca7a8c5f315b20cb47a84fab8bee3eaa7dec9f90f5a29dc38a4fbb87560b32286c5b313f214343d681c30bdd3ee61db85a69f6f16647624fb58732226644c87cc9f63196c7584fab8b461ce2418c3ef106120460e088108bff283c36e86830f2217fa559cab30df13b0e2b58ec288231b342084ca5831a32925d9c1911765306e2f9895286cf306c1b34fa98b3e15026a4c6cb0cae1e946a44f958aba1bea7c5c64d0b0630427c2ca0f19513c5e2d787c696df0e5c5b7478d8b721414523878c995b16147c28f16966b16146568b351eed2cde7bb864f166d3e1e4b48f6312d53e165d28f7694df29bc3544be98d8a14ac2f9837d07320e544b488fb0b222fa27bfc32f0df13df63298d3e9ef31f944dd8f04892f157424b86fa9eef193c3924f6b89b61ae26a4c59f1a913d9e36285790a8132b627b877b19593d8e2dc878c9eab137c35c47bd8f2e1ef23c6c5910f1a179a7a3c5bb03893d0e19d86f29e831e7c72b4f3783262e52654cbb119513ca63c0862305222e72793c78106660a4437f84979116125a791c68305b53c5e3bd85dc9e2b0ee41f88f0d8f2a10ba782c18b17653ba65078d6a816702cc20e4ee58526125a283c5070c5a12025b6c5f30c9a198c333896911f60e5c393828916d93b5e2f989669d9717cc492833111ad3afe11b8da2949f18b45274df189de37c2706c7a91c19321e0da8c869b8f00e46e34cc3807a0cbc14681931a3e330c3f04b8b8ac601645c54ebd83860abc2194ebb85d60b941db86d29d4b0ecc0e882e4985f1b046174af18a32070c5784e7d86420832736c4eb17ce17644408e6c97af025c1e88bd68b87170c3c88f7c944706c406d8a229cf722044368a851ceb176c2658b3e9ce31b4c1774bbf850e2efa07bc0f71e4d39be3648a8293e327c416a4e678db63e2a725c6cd1c95226e532889a9cb726ec6f684729ca706dc2194e5185d60b9c1da80e49c9f130c785456994ca15a43884e4d8cb218e43054e4b876e0ba2087c5db10d22b7c0898009021d391e0ca8ede9c771eac507870c93531b3c4d44e2d876e0b9a17ec76f09d6065404c827f05fa3b6a527cbb5149d38a626485da9c3f132c2ed464388722ed42ba864308f9362e6c58c349c3706d42d34be790da2a145f385d89c2301bc09a4e0d941e1b8461a4dfb851601c40e789c89be309fc04c80ba9bdb130c2ed42d1898a1a9a033c067151e0b426e3c1cb162e262e4c589d09b6b0f3c02e4d978d9e10426c4c0611b1136463c98e1a9b130a7c10e4d858af2371a6bec523187d35ce2ba8a650e2935ae36f87910e19357e0e08e5880c729040314d4f96fe1c4a694c5950f4e34a26a0c1cb050a0832694c5191a5134ce345861c9a53070c63f4a4d949a266268bc0830362053a683ccc3111d33fe04282ab19eb199c73742438a22090a678c661055a191428b87a90d7933ae28b8d8899a7146433082b30f5225fa583cb070ffd2b162cd8ac499970efc0a74cc3936a200c260801113a133061e087389977065c1324cb780de06342604ca38312269a5a6c4e91699325e28887d8992b163c28c8c3e90f3072c43d88791312272c1068007046931f62f9851515f1018e21c851500c531de426847498eb159c29181bf1b3d31a6002800290df176c00b886e98c328ac63e4c5d8d9e37c262bc59f07860532031c06308fd) (ReplayFast.packedGroup 6 0xc1629585f311da05e44a986370002003470d892108f222ec3e08039051a06642ff893b091a13b44c1892d01722c0c2ad83050efe255451788db00de31fa182c4ed0a5617cc000800d1c3624840cc88bb1fe6275c41d88e3083604041e3822912220f4c1e789570b8623fa114c3c70a5617cc000800d1c36248436386370dca0cec6b5830512ae0b1c1e6891881730004295800d0d8e17cc2b683530452252c38888330b1a1b944c385ab0172244223cc0010a56003436385f306160c5419684788bff14ac2f98001001a23b40bc89531c3624843e08199051a18dc245893500d626d441c86b9149a3ecc5da89f7201a17fc4888ffb12ad293629585f311da05e44a986370002003470d89210f820a340cc848b126a01ac4da88390d72252c58187cf13122b7c45d845f007211a4034855b1702347c07580150406078c0198f0f0152135c26f88ff11c61b5c1ea895512f31dfc20d494b800214ac00686c70be615b41a982290e22106c2c686e507a6244235cc52b0be62484000800d0d8e23b41858f51062a11e64698d630ada2b8a0bcc52b0be622ec35c87c112f224ec2468d51125a0104313855909ca05e4490832f0f0a29d45e3888f11220064401884b10da083423c82810986321478581711a5905e62f9852b0d721f0445d8979091a354449685590c4e010449d8bb11a1a236c0bc8b0306661c4c5488da282f3000400685f31f26252c04f895511c61ddc2c48179149a1bda4bcc52b0d721f045d885f31176122c22f80a3126a36bc4ab876b12f22484197889f1f6618b400e8a9d1606150c7ca8f831d36221c47f8673130e0f5c39e49798a5617cc35c87c1176222ec22f80a31b5e255c3b5848b126a3e4c581803d0666157437d889116fe1c4c10781b715ae0164496889f89e225e235cc52b0be62e8449d848d09da227c7d9862d179e2ed458183330aba1ae4490828d0f0a3e54759cff311211ae60ca855d066619642768039000200342f986b90df61d7c3bb86bd12aa09ac15886cd190a0ef403888db18ff03545cd46b9832a157427685f3111e22444da886d04263abc47f8957054a1ae244fc52b174224ec2f9889f12422f463c281991bd9227e2958ba1091a24ec2f98bd106660c74469889f1ac52f462ac862709da00e4000800d1b46223c4da8803109626cc7a480130032131c10680b50506063c6428c7f041d227e000852b001a0d2c2ac86271742123432c893b09da00e42f988bb17a237b43af87770ed625544ab83b70d9a128437583ef077a246444f8a55085a236c47f826b034e01bc59488e30253130c1ed81289bdb156431384ed0dee223c448884b10da37b47a44bd1800214ac006834b01f617cc0b88183031e238c10780f707da2f442a18ee0974300e429585f3091624d403984f917423ecc3168bb5003a2c0c199855d032a3c8c24b86fb051a3acc8054f238be61ddc3b58f229d6717cc245893509f2223c44889b510da02f4207826b1d6625525d0c52b0be6122c49a86270ab210dc4bc847b063a0cbc4258d632016223c2df8ba10ded4036000852b001a1b1c372833b0ad1402e2958ad8a01314ac3e14f7194ee0d6c7b85007856a39aa60cc2a3183140160f58d888f731ee440c5003879e0c5c20d50018086065470f4c058d4a287c39e4afd9072169e1e98c04828b13f40cb8afc81d3169c0a280e908593ff64da8cb69f7307bc1a28ab49ebb1eb41ac81c11b3138b65328ed49b3327e46cc46dd8dba1e243864d7183aa0aac6b2488d86ae29dc00080fb0ada2ea454c8d711e9e109c5774695820222320fac6e507de3ccc18481f50d290d7e22f810506bd2aee2d9845f01f63ff42aa4a9981f62a62418c1d5106121461a68aef0bfa31e235fc64f10a103a600086bf14722aec07485fd0bee3d747164145828a3ee40744fff8ee2106a2d1c03717990dce2d180e91ada0f041b94d6d811a35b4074413d92fa04ec09e824892fb02344be80e895332ea454c4ce38636338a760c2eb1d820bba7fec0fb00963d643828e989ff71dcc7fcc3d308350dae1b5871a9fef013458f87d289a7117c5208b671846134c51e4ff5909621f416884709fe721b45428ff1833239d27f7cb230fa5323e0ea819a85f30be42aa479b8f36323a503c0fb1482281a7f0cb6708d9333615a800106aa33327e0c62108e13e6e01d8df0999b06f46664f9783d63e5a1a0c459068133365d18ab4849f117c08080a9049d0dce17383730e6d2b561aa8001012203a40ea8ccd07663e6c2fc85f715aa0b9a73dc4eb052239ec3534f5b8002000c025845f14823ce27a7c1d7069e35923a3c6370a3619642f982b30fa61d1c7f086bc9693146c0428b48810f18ec32c85f3010d364e31d8d929cb71f3c3ea89811cb534b628d82b31a591fee05082a7019d097e3fd820484bb097c12e80329de71b1c766c3531d193a0608e812306a603a2687c18700de2e6a4c1c637130527ae04c8d0e8d731e6435c46d78c6e3a02343cecd1eb5143e1e182ec880f028c07d845f009600cc53082ff03f90db60df80ce86c7028c29680fb08be012c019850f091600042f9856d0c6e0d8c0d8836d03fa1a1c73b874701210db62b683470dca27ac36b42ff809603ec2b382ff1d310d8e02580cf169e0a9c0fe41678d8e3d92096c16d02ce101c1b6812d06c602341234e918b4e)))) (q (q (ReplayFast.packedGroup 6 0x2e45cb80cd0c76075c11480f70a5622ec06689510c76000400681d7152e402c05c8229183617cc23c8b9703be24ec24686591dde24b401d84e9010e2c0c0c9855f057a0ab46428b1716761f3c06a888b041e1bec3af87791f6e255215ec001001a075c31d85f31aca31cc35b83370ebe1e5c33989110df633f44ab40878be614ac4a880b9019a08a445d81df091a3bbc496803b000224ec31d800d03ae2a5c8058c1b08f22e5c2b38ba9069e101c6d98ead010e086c48888ff190a078c1e78b1704bb2a2417a41df8a5622ec06689510c76000400681d7152e402c05c8229183617cc23c848b08be298416d8935023223fc5818073125a111413d80370326157c27a8d61017a25543e7877903bd08a631d80010a56003436383511b5103de3e085e3091a196446840cd8a56254405c8b971176000400685f311da033431b86c71c3627e43d4871520161c2c18583530676152c2c68b03122217bc01e83d301ee06e40d688db11c603540768b9910b903de3d489f90a562e5c000800d0d8e18dc385854b0bce154c2a7871506a6386c3e08fc701ee123432c8983095630340b386b300d2097415e40f78a562e5c3d489f90002003436386370e16152c2f781710bce17cc38a833b122216342a9854f06a60c2c70d88ed0916298447f81fd0bfe08a43b389f512aa18243008fb713423a4415e40cd8a5617cc47680b912a222ec4a980cd1276123432c8ee7125a010431380f70f82342c805832f09262c0c2af8da3111e22444258b7f1946083c2a484351591124e197852b172e000400685f30ace03ec63a81bf0096255c69687fb023a31b43b68c8511fe036c47182810cf60f5446d85b102ee1d0a07bc52b0be623b44a98951017222ec066848d1dce24b43138041127613a407b8b030666157c7eb8da3098e223c448884910962dfc13b828d08f623fc56c801714c604540bd88e281ef14ac2f988ed12a6254405c88bb019a1234773892d0c4e010449d8b970ace03dc805828d080e124c4ab876d1a0e3dfa249c32f0ace14ac5cb85f30f2e16d46cf85e7036a160c2ca88db1fb22552203c52b0be606040c6826191c6098410740f78172159c2f9852b12a222ec066848d1dce24b4000893b09d2254c4768b97001a35fc3d781c10696280446d8c7113262d14792895700de238c4aa8583190a05d43b08be107422262066c5f30a56254c476895101722e5c45d8001001a122c22f8a61126a03dc3e080a3080e2ba46d78b03125a255c01e83330c4e157c21b8da3111e2244444884b16fe2cc423d84990926125428e89550cae1e8c3668fb711b603544d38ca30f6a05c480581c90576033228ec7610e4903de29585f31176254405c8a6111fe122c49a85b308be254c4768b9704ee1474805832f01ee2c0c0c983051f6611b400f8daf09c2255c3398b2481ef14ac2f988ed12a61474805832f1176254405c8a6111fe09dc245893500e600e42d9845f003a159c07d892d0aaa189c27a80f7017a1f3c4c4888b040a1be40f28bf681ef159c2958b97000200342f98171030206346cf88e3041e1bbc19c80f68a3b14ac2f9848b126a22ec22f88ed01722544000800d10222c0c2c083050a3a3eca182c3330072189c1824581866600e42f9861f0c7224b4182c55f1d7e3fb2114c48b000200342228069188200cc15e8f54817314ac4a888bb000200342f980b90c76075c54b900b20120c1436383511a8e364c6b2875f0f3a1e443568c8504d60a8415c895512ae282447f87c1072e0f5c1148199083224ec41985ab0cf6058a182c52b0be6402445d8001001a18ec0eb8a972016254c3c283051276123432c8eef125a156423c86fb111e22444da884b10da170c3e08bb1057201345508a6b0fba3d3c10c86990e96160401680311aa5170e27285590f0a066401d88c088f3000400681d70be60cc418c88d31ac62ea46d943058a5617cc45d8001001a18ec0eb8a972016122c22f83050f822ec45ef82b9009a028c58182191b6636bc19881e31222255c7ca8363914e2c12182c52b0be624d445d8001001a18ec0eb8a9720161e14182801d00be2c0c5548331006e23fc13d8496860b14ac2f9893509f201cc45d8001001a18ec0eb8a97201606643c2892d088a156401d8d6112aa103c2c28869179a222c1358d690df508a6000848b1dda11120bcc52b1f6502e629589511176000400685f311da251c0bc89530c6e1b1c70d8921060a2ec46c0892d00820d8c49d848d0cb202e4581819704521d7c3bf87730d7a25544ab82a7056628bc36e88ff190a236c19d81cb072a268c48842298a5617cc000800d02f2254c70d8921032e22ec6c0892d176218dc23c85c3045224442ff88ff054e1adc603867312ae16ac1e987428bff07946da42298a5617cc000800d1c3624843638637020a0cec6b5822912ae16ac62445c3832e18dc000800d0be609ac14086bd190a1e440ec8cdf12ae236c2d580d504c902e6295848d000224ec31b85f3001a386c49084790ada03ec1a9804b02461d1c0b88c85050202e21b1cd810a562ec42f988ed0c6e00040068e1b124211e4245836308be028c49a8445160636bc0cb89570ee6310464282810b8624441e9805d189207942d48f8311fd170e29585f30002003470d89210d8e18dc08286e5067608a4386841b0f3a20d44aa8b311f9d) (ReplayFast.packedGroup 6 0x122c49a84fb11da0a4407b85b31176117c3b48957027e2c0c1828fb30ac611b4282801f00423a6c2f78c7118ce19cc347817111c6244447f83dd03ca213a09fc0010a5600342f98087023e1dd44aa83b70d9a1da44ab875f091624d403984fb11da00e414888bb08be03dc2b380fb1fc20d2c62f81c114fe30a4206892d085a236c2c188e3086e1d540ba8b691821047e29585f3091624d4039808709f623b414880f711760004006811f13f20d7c1a687ad15de21446c5861f0c7a17dc2a9892d01d210dc07281bb1f6e2dec4aa85830d7d047e043852b0be6122c49a84fb11da00e414880f70b66306c311811f16060ccc1828d3f0df23ecc327888f0ac625545ce8a391711047e043852b0be623b460d8623091624d403984fb00720a4407b869b11760004006856701f63f841a58c5f0382047c127892d088a192446d80d311c610dc0ba89c901de07243ea88830d523ae43268e8912a904f62d9845f0ace03ec7ac82ff05f103a6000852b001a0d4c4fc85b309162a947b08c5f038203a42f540f7810e1a6c45d852b0be64024476813d12761234275813f12a6050c6c0892d008218941628b0301ee156c24981fd12ae07d48058197065a134e24c84c509922d1c533449989d6286435384c314d907d62f9852b1b0224b42ad8001001a1b1c49d834d0d2a1e547f188e31a8e151c2a185ad02fe17f40fa85db18f2244443480d315be338a249c087000214ac006826b050a0a3c64280cd15b10b1604385f30a5622ec6c0892d0c4a000400686c709d603ec2b68353009627f40918bb7201605c40d288db051e1e1c47181fd0b5a16344ab8cf30f1225542c483991de217620a1c0010a5600342f9900911da04f409f89530d8e123449d80870d3622ec3e082910072050c581819501ee0ef47d9845913ee10ec532900d1bc22bd448884a7003e0084011831b02ce182c64281c900e213043e587cf130e262410181e511fe3f9c2c689570ad21c2c2aa834d0e9e1d2c1628266877b065401c829109d618942ad82bd1cf503de000852b001a1b1c2f980870ebe1e1c3bd876f15b225544ab834d0cc60edc36e83bd0bfa03da15ec4c5099a2ca40098990828714ac2f987c10072021c1488001001a1b1c804869b1176324449685270c4a050c3af876f0b1a33ca0a1c0010a5600341a9856d117603ec36385f3010e07f42c6895719e61c447f187890bfa17ec2fb900b12aa050c46d8cb70b123ed20a1c3531a06036c1778143028212da0fec4eb0cea16ac6e5413f8a56123449d80870c461e0409f8b03007a0ccc2ae86f9111e22444da887d16fe21b4389820f03fa1f0404182bd015e3ecc21d851517b90af6000800d04d60a1464286671af107f62758291200104fe295848d127617cc04388bb027e1f046aa892d015e09e414788ff1a962b6209fc0870f02188c295893b09d6123445d8291007202bc7d98459087633dc2b58b67133a2bd425385f9027e402c1978f7f03321eec44786a7136a3b4a09fc56b117603ec043878109d60004295800d0be60d2c62f8cdb11b605c40d3806f0982238c3ea85ad110626ec2ec8f3d0b12255c5248954815f1e0431184eb0ab21bdc447884b10fa02ba09ec52b0be623b4804808711760004006848b126a04f4581803d03fa254c36382bd0f823604496843704b6211c249875f0f0e1dec3b7900b12aa16341a683b70e1a17f42fb8a451d46034c072813f19da10cc1578c848927021c2f9852b11763604496825b130221ec425886b108e2cc42ad862509ee0004006829b1e0a2554107849320160a3c7498e8a89270f0c1a687a1036e10cc13582af0d52194c64242bd807a021c29585f3126a13dc000800d0522065403980bd0f9a1f3c4da8b31130220e412d8fb313ee2994806891106360af43af87e715de402a15ec5f30a5640344888a6513ee000400686c7010e0a6c4aa8d771df2402c7fc8956853716147bb425b807a13dc312855b053507f601e80870a5617cc245893509ee22ec22f8001001a188c3c083330aba0b6c37c8f271f66223c44887c100b22c8c401887d16fe028c79c87130a8e150c10780331d36078c339820915ce1a7c0e481cb04d6193466f8c84827b021c804852b0be6122c49a84f71176117c4768001001a03ec15e89530ada0d4c7ab89570ede04f402589fd1446048c80588db02e206942c388e30b5e0f6436c413d800214ac00685f3201223b415e895306a615b445d80fb010e122c49a84f708be1f04148803900e6124c5b3900d19b63cc451e812102e210d4304860109ae034c06d80bd006627243e681fd0396121c6428955027a096c6b644938a5617cc3e08039010e0a4480482bd12a622ec07d845f0ada3d5c4ab876f091624d427b869b125a149c3128b3512aa124c805819910ae01ac43587d511063f543548c1d0ce6126c47f84958bb202ac3254493800200341a986c7076e317c3d08fab15790af6043852b0be6122c49a84f70c461e0416d8fb31eb61f0401c82bd20163dfc42b888e85b7010411442bd800214ac006834b010e1e0431188bb01f617cc245893509ee00e41148fb309a615ac66d8c5f02e2069c46d8f2911c6161c435888f0bb21be42d7831d1fca255a114c559086e077e5f986f681ef039452240cd810a199c62140b9802e0452043c8bb0a56000400685f312a2)) (q (ReplayFast.packedGroup 6 0x7d607b900b0332021c149852b18361e0c2f980e91176122c49a812b1f662a3c23c81f5160600dc24b41f5951e0004295800d03ae17cc5d4834f1f3e23fc7078db303c636d4488412b8a0600ec310822881ef14ac2f98c1b01d2021c45d8001001a04ac4a38eff160607d449d848d14d203dc49680450ebe1dd416240458abe188427786f7111e212c43e82d1008907d629585f301d222ec09589471dfe2c0c01b8001001a0d2460d80870916117c49a8119125a18842af8fed1096223c37b86fd0ed20c7c4ab8d630dd60fbc7d1412b81d20004295800d069217cc60d81d7010e22ec3c0812b127612340fa8b03006e15740ca80f7057a3ecc547805f1b663e5c48888ff063e37c451b86fa857b140c3c08621057a126207bc001001a0d240eb826b0516359407b8c8483eb14ac095848d000224ec0438c1b0f0203a40068349117617cc5d4834111b23e5c49688db11fe156401d8621031e09fc33c84988257021c281852b18361e040748001001a0d242f981d71176122c49a807303ea2c0c01b855d032a0be46b2826b092e02f42d1831f0faa126c6b1888303de0cd409542f9810e14ac60d87810be603a430f8641045224b20fac52b0be6122c49a8073010e140c60d878101d222ec000800d17523e7c46c88ff11b609fc2c381771f66281c48b8ec3034e321421a88e30ca62d8c65a41778ab200ec03b4143917603a4026845f01463d4c0438781000214ac00681d706920ad44048d6503c619042fc81790ab2050c5818e51063e0b3437f83a3110e0bbc41180e505ea06dc1e3842882870ad42958001001a075c1a48809005a013422f80a31ea6122c0de8a5311b22b54513411f8ace2ea407d8cee81ef17e46e280e5147503a604388bb0a56000400685f301ee23b4074893b091a047c3e0851919c2124c49684e70c4a050c4a989f905f2402c0bb8b03065a07d417f875f0efa0fe42ca895485ff14ac2f9851913f207d417f88db09960fe43c9879f12ae255433a839914e10fe629585f307f2238c2f385a90b6a09844ab44cb8be6160c2ca89551cc60e6460743f9835a16dc2f742ff93f2146429585f30b2e28540dc85e90f2616a42db895711c6098633a8b5e83eb14ac2f9818902fa09820bbc52b01f606fc6818b58828714ac08f87c101d212342f980f7010e050c3c1877515b234a44aa41438a5617cc476808701d2123407b88bb023e1f04670892d0c4a24ec27380410926050c5818333027a1be400c8d36828714ac2f988ed010e03a424680f71176047c3e08ce1125a18942498001001a159c07d804b16ba381474c8c6d2016036c185833911c63dfc46d891107a2222c0bb8b70823f14ac074848d000224ec2f988ed01ee021c45d800d052200e427781f512a61b1c4fc8e2d125a189417c900b023e1dc43be87e70ebe16344aa85f71b1a33cc2ca8fb706162c0c39c88db03260f040378deb1909047e07b80e90be614ac0fa895305f2402c4768087091a22ec4fc8e2d125a189449d84ef00720a4408f8b0303260cb405d87bb12ae25b435385b50f2623fc3398f331b4210144888bd711c5047e4fc80010a5600342f980fb06a6050c05d858d12ae1e4c6c540bb89de19d45bc888110ee2a144c3811f01750be64fc852b000200341a68d8f1eba1eb44288d99037603920fac52b01d212342f980f7010e000400681f50ebe1e0c3ba8ad9058b3c044aa41f58a5603a449d85f311da021c127832f06662b640fa88d2849f188c277803905221be444789b5100621f410686a70022133405b41f5810e14ac2f988ed0c460004074893b09de0a4424680f7117600342b380fb1fc2317c500892d11b6255c0b6c06f0cea3cf44408877150a261c023811f89961cea074c52b0be623b407b80871176122c22f85b3126a03a43e08b1f15d224b40208625086e13cc08f875f1eb22c0c09e895313f20d7c2868f350bde24448058d5711b605c40d6877101aa238c2c680ed07a22e64543413d8666157c667411f810e14ac2f9848b126a22ec07b845f01d21f04574892d09e623b43128041014616cc58f8e9b0ce6047c4fc835f0a1a2aec488900b16060a3c7ea8b37110206e40d68b7f11b6238c06a80ed10b9047e043852b0be6122c49a88bb01ee117c07487c115d224b4279843711da189402080a30b662c7c74d8c1b027a2c0c199855f17e61be2074c52b0be6122c49a80f70b6622ec22f88ed010e00040068291007213ec03980e92016047c3af87830ee21df44a9858d0c0e27e41af8d8b19e63d7c2aa891106162c0c47180eb03260f447e580bc823f03a4805852b0be6122c49a8073010e13ec4768039052222ec22f80f7023e254c1af8911062a05b45818193017a26d441c841b07a20f4c471858d1a2505b62f9852b06be244418a8291091624d422f80fb1fc2314449689570c4a0f4c0a1841b173a20e20a1c0010a5600340b8818d027f340c107411f81d2402c29585f3091624d4039808709f623b401c829101ee16cc45d8001001a188c1978f7f1a7e223c32686530c9e26d4401887d173a32144aa80b7040a1a9c0b8819303020f04366809304a6290c46988e311fe177c07d816d07f224f438d40e981ee16cc245808711760004295800d0be6047c3af813f12a627e41af834d1f9a28e44288d8b01ca154c074413f823e1d7c043852b0be6) (q (ReplayFast.packedGroup 6 0xccc0ca8071074624943c28f95092e223c49c89b509162c5c49f43a38be6021c465819501d214bc2ab825912d21ddc203407586e6021c2f988cb126200e4313855909fe0e8c2f98087119613fc13580e90da20ac41a082a511f61ddc3b58903039601c44b4896b0cae35241db84a111be24740c780750716088c75087cc86e703a445d83730c5a2ed400e843f1bc2155c29a844482731b4409c4445810e17cc46588d700720ccc22289250f0a0a347ca8497111e224449c89b510da122c49f84ed1fe111162f9808711960654199803901d21b4456e8a3b12d223ec3bb828300e2101e37d8497111e24e44da848b098224fa1fcc0390396381a1b9c0870be6232c49880390c4e156427f8373074724941978bc7003221fa1b9c0e90da2021c2f983410eee1dac4b4896b0cae0edc12c8a55094214e41f782cd1c950d062f98087119613fc2ac8627007203a437b8229111e224449c89b5109621b4245847b08e224fc00984c7098637b405b85d3032a063c141858311ae237c57988fa866b03a445d8059087e115429042ff8b3e3b1217ccb47111d0b460de8b8d01be294a12cc657135107d61da80e105dd01de27c807682a30b1c174414387821ce429c82ee82770ecc173824106ce10aa09cc65b03b23132096c9e1182a1c5207bcb751f8103a62968087800217cc295800d1176021c07481d701ee29dc36383511a8e35943af812d009a2a8415a8db30436402c0f188ff12220f3c09c8947151a1e4c5818957062e19dc413873c827314ac2f98a77000200340eb8aa111fe01346d98911079e0d4410d81e31aca09ac3638d470ebe04e45818197028504e629585f314ee000400681d7154223fc36383511a8e35941358d811ae201346d98911079e24b427e8139091624ec33c875f153215b46ae81a50b1a238c2d5873d03fa026c3a088af08d6133a09cc5f311ea1d7c34d8001001a24d42228653141219bc3c4813912ad04b645d80e901ee29dc000852b001a075c1a88d6504d61b1c6a3875f010e17cc3e0812d13f23ef43c9879f13c2402c4ab89550a9e1b9408c8911125a0f4c280813b091624ec33a873d115a26d443e86a50c9a19445048c8509460a542038f9b11fd04ee2f9895504d61a6c000800d126a11143278a090cde0a5447f81398cee3012096c52b0be61f0445d80e901ee29dc000800d03ae0d446b2826b0d8e351c3af80872012140c096893b091a0544496803b0276402c0cc81391606156c7f988a1115e3f9c4ab86dd12aa07d414a8c8504ab19447f441f58a061a6c000800d0be623fc1608df10cce396c21a8a088273402429587c10276402c0cc8001025a24ec0438503117603a407b8a77001a075c1a88d6504d61b1c2f98ba9027215b46ae821b122216340f181eb07a619d447f809904b104ee2f9852b01d222ec07b812d091a05444968001127640243e08a77001a075c1a88d650d8e351c043888d0f2a0a74581895711fe156c17e412d810e14ac3e090090a0617cc45d80e901ee29dc000800d03ae0d446b2826b0d8e351c3af848b08be24d403981f51f6627dc02f8875201a15442b48e0f1dee10d430089111f3a152c2c681e3005223fc33b83df0e7a22b445489b5102a21f42438cb504aa1a944aa88e30442194c7818c851d820dcc1e0812d0276091a0fac52b0f8217cc245893500e6021c8048503117603a407b8a77000200340eb83511aca09ac3638d470ebe1a6c234803b086e149c2228a090c9a07d4805819901de30443ea85870b0a220c4dd820f12aa1a941e188310ce60bbc16080db01562c0c74d855b0b52176a0facf031db219ba0a1c31700b903de0748087117614ac000800d0be6306c07b87c1009a050c49d848d1ace24b4273862103ea2a34581803f0abe08dc80587830662271c66e84c5111e224443e8b7f0d4e328c1358a29041d08de0eb800106920ad40e18ba3101107d6043852b183617cc07b87c1117603a40a1848d1ace24b431080011276139c026800d03ae40242a687810dee223c448884b10fa21b47e084c509861a9c785826b02e22ab45d180a1101223fc1a4896f2015050e45d80e90a5603dc3e0804d0be6306c0438001001a122c49a8143128e2a344f6846d1606402c496803f0c42157c21b84f302a711ec11b8cdc828717cc29588bb01d203dc3e0804d08be028c7a989111836000400681d7010e1a6c3c081431f663d6c5918a8f1e722c0c55085570a8e150c18f88ff0066138437d81e30d26221c41182f5079e0f74805869511c5050e043852b0be6122c49a84f718361e0445d80e901ee1f04026845f01463d4c4888001001a156431086f70452050c448803f201621b44698bb3069e288c10740f78a5617cc60d80e9010e22ec000800d01ee402c3c1829302a6251c0fa893b091a13bc534892d007618841c388d30ace2ea407d834f0242048c06d81710352236c05d88e3196e255c3ea89b5110620e44b78b3d11fe358c20086eb144907d629585f302a6251c04380f720160a4c60d878301d222ec000800d0916117c49a811909f601cc496803b0c420e1c4698567175203ec1a78f9f024623fc0b881a901de2e7447187d51072220c59e8c1d1fb5054e04380f720160a4c2958c1b0f0603a445d8503033207d449d848d057a3ecc0a98a8f0aae11e4162ceb30df50af62ac803b0579) (ReplayFast.packedGroup 6 0x28c2c08965051e13cc3c1813d0df234fc46b888f0ca6037c2b981bf0096200c47d8dd9019e081419c8299122a07944814581917612342f9808705da232c0518967111a2494197862700ea01042c088d70abe368c447889110062dfc65188df0c0223ec1408da48b0303a458f88bb010e17cc06f8573037e012c6ec89e3019e1fec19c80eb0566240c48a858111f50bb604385f312ce2234492832f127203a4246862700ea0104368828d060a01cc27a88d701be15cc32d89650f061be469f888f0c9a193c32989b5173a25a447d8ca502e216441e0873703b2237c1768c8c8cb70a3419780e90da2021c2f98b97112a37a405e81cb0f9e23ec445865b0df21d7c3bc89690b22330244ac171031a060446f8eeb11d1223604385f3127210dc074848d12ce189c03a80411176152446b8305027a232c279884f12c921fe070859303720204665485d8e423022400c0411001214654580ee909f1ebc5cb82bb1ed6152a41ac65b19d120c606a88948823198c208482780e213fc21b86550b0a30423f3c3a1046910463d084108fb3122c4fb8a4e8e4318dc746865905c6182a1b2c083036e03841b2471f86e204ba387c4ef030e13043e687d50fd2220c35386a30e421c7c38747bb888615bc3208e2a8eab2a444d341479bf2020c07081b9028e30c468c83ab02611c3e06a81871c211c063d38f008dff037c78d46ef888618ec32c8bf88dd701cc0c980ee8dcb15c40df86b88db31b7c38746cd886e01cc27a8c108a17142c2f986370f523a343de8f430e151b1e02682ab1d8207bc10a46bf85323cba35ec455087e14143ec46b981be0d4c6ec46ad8386273a347c63f0d1d1a7e77d83b71e0d1a4e1a8805101be15e464d468f887e0154767466f81c215e41a981b11bb1195e19d80df0af2012c6fe45ef8c6e17ba31cc79d05fd182622a843f0c7a378a1f2c3eb07ca0b3209dc34d0da207641578a3b027614d42fb8aee8c0f0acc7d8460183b20acc32d8cde8bf30d4c6c245ef81be012c2bc835302421c4438a80f9193917b61a680df0af206f46ec45e388aa22d22efc0df0b6f15e46ec42c3848e092411382c28b4b064c5ce45a381be15cc1a781bf1bb1165e02880df0ae60d3c64d458d809a2b8208cc455023116061e782fb83960bea2b5c1c91c05141e22a843f00aa141a2b3c5f718dd154e22f86d108aa10fc320805517b614d424145518b223a8a2a7c3b31d7915362858455087e15bc61e454b838617b42978a348a93037c2b9834b1c4914861a481d701d21b4445d80df17520bac4ff8e6b1501133e0eb80e9088622ec5478e0f17f200c4253899e899718ec7a744a19762028c7c9445f83ae18ec54b434181d203840eb86d111762ea41a78db313fe3eec7b74075810e17cc03a896682732d9c06f8a41067237f203ac37300ea03a445d80870be6259431187810682122c221894109d604e422f8925051e0cbc7bf8d3f049e223c445864d119621f441b8059164625bc6fc890311be1f4c4cb839511f5117e04385f30916250427587810c4622ec22f88d7007a0ccc2ae824f0e02232c447889100b221f45bf896d0e26240c46f81b7145904e604385f309162504074844312ca07fc3688649126202bc142813911f50d061b987810c4622ec04385f3091a24e427b82db126211541a08925051e0cbc7bf8d3f111e224424d89b510fa21b403586a7119619cc02c80a31646138451e85a90aae174a1a0c0e91176123422a843f010e17cc49c83730f02188c368834111ae00f4199855d1e4e1c044658891111201645918b7f166228f42408713053614d429785fd0bee237c4b483b5036e3b2439b82ed85da0dd40a444938696388223cc0591fdd117e1a583a286830d2c1a044118b363a8a203cbd911750e8e07486d111762d9c06f8c551482388c77a434181d222ec2468455087e1b445b380df1482378c09285410bfa06cc20885a48273199c7b24075810e17cc4b3837300ea0c2c07488bb0682101c3168bb5003a10fc6f0813908be19642ab85f3010e03a449288d7074600f46fc8f9511be11b66a7889088bf03a409c843f0c5a22ec5da8de1003a123419a83a38be6021c49288cb051a0e8a203c07506e60d0418580e908da2ec422f848b088619646fc85f3010e2494498894111be1e14313855909ca064453a888f1122212c436840688bf01d4185845f06e511b62f98087124a24c4465845f0f0a06642458ded1281117e2f980871262227c49c434186160d2c2f9808701d222ec46b803d0aba0d04498862d176a10fc6f081390a5e23ec12c89690eee1bec448888916fe2cc43898fcf11be24e468688cb05060e8a1a0c55d007a03a445d85f3010e227c6d1893911220b445bf89690e261ddc46f8d0d06810bfe32b82fe888b2a4465142d18b36096203ac0870be6259c1b9807501d222ec5d885f3010e0b44498862d003a10fc6f0833511ae155c246803d066619646fc88df0e261f9455386fb1f2a1d7c49282bb10a90b4607488bb1762021c2f986270ab20b444928785065e29d444f888f112224e4425886d0916110c32c8df9127e237c2728191080f393c23842d18ab2010415d82d111ae0ccc44f8da3127222446868b7f0e26237a1b9c5f3010e256a03ac37304d603a445d80750c5a2ed400e843f1bc204e41d1c0870be6232c46b88fb0072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25040748e4306ca259446f818b019a0a9c31280410ef6162424c8999098a21ac4258904819b17cc1358285019a23ea119c0e91176021c2f986e50bda0dcc119892483b303a409d844302ba1b4404385f303b225943128291049a235c16883730b1e302407088df030e01bc07787cf136a262441c8411124a0cb45f483f91cc6107447d89690ebe199c1e08df4882317cc043824d11ae03a409d84430da2057416883731812038446f818703b22594148806f01de1f3c4c0862509162504274804113b21c044b4870f0cea13144b584750dbe006448a831b1bd10b462f98087049a235c0ec89650276122c4a0815d01d20ef43c3877b124a0a9e2088968849b17cc04381d912ca0a44312813b09162504074844302ba010445d86d101be15e435c8ddf1ece3024562817111be160c1b9896900de1dec73680ee83b3021c2f9813b0916250427480e90886057402086d1188223ec14181d9124a093446b8193162e1f3c4da8adf10720a9c42e8372854f0cb42f9808701d204ec221815d188223ec020855b0e263a3c46f8a2f12d109362f9808701d2110c62088fb0c6e122c4a088bb01be3bcc2bc86b91bbe3d9c2fc8373158a05c446f85830ebe25a41ca8be711421ca20ecc5f3010e03a42218c4111f601c414186590da218dc30581c909162504002834d19a20b4409b8e8d11ae25a42ab8373032a13043e787d5131226ec0ec896b1dd234bc48a89030636079410141d98eca3b6a09dc15d008203a445d80870be6123449c813b124a076412683730ae22c7c37288d7065a0a9c4b28625051e13cc285853111be164c0dc887f1cba23ec4b48653072e21e4354453181d203545f4818900fa124a285c7710efa3e1a249ca6f083a126c44942a78be6021c07488bb0dca235c1968b1f0ae21b446d3850b106a0cec13582a711f6245448181cb164109360ec85f3010e24e409d8925086e03a4246815d008222ec278823311ae0cb42ad824d12ca18941478145828a0054650424d865a065c07480870be62ec431b824d04b223ec0e5807f138a035446f863912d20a663bf85850caa2dba12cc0870be6180430388df0ebe3de4651424d8be609d41408903184e23ea119c5f301be15e41a986b90096195c0d28121122a23a4075831507a20bdc4118833046625941478a3284671b442f985ee83b317cc04389390276249421b80e9091a057402081ff08d222ec36888cb051a01cc27a81d906e615c41198109065a064c03480bd0f9e26d456f8981131220e412689650c4a37a47c78475002a078c226810b01d600cc26b80ab0152137448188e907aa106c3af877d1cae25a2126c5f3172e369c3d4863706761c2c37986830b721acc7c585e68467057407481d906e615c404385f31272232c27a8073027624941468437091a12e437a80411176235c77986b912ca05c40da862501de237c3e78bfb1302158423a885f1082113a0ecc0870be624e446584f500e604ec492828d086e12340ae804103fe11a445d819900d61f3c4da8adf1302262441c81d911ae01a4196855b1702096c5cd847301d6259400a844d0406078c01984d7015602a426f890311d21b5c1ea897912d107662f980870276249403587d511061f3427a8073051a10dc0ae80e90da2037c1a9823312ca18943c384870d5225a432988fb03b20f04177423382ba0d4c074857901be17cc043813b124a01ac3e68b3103320a3402086d10c6e216c2fc89690ebe1614413872911f60df40ec82ee827710dc0ae804101d222ec36880870be60d3412c88cb0bda235c11983730ae21eb47468b1f0276259469d8f1f11f613cc2c188df039601fc3298830846717cc04380e91176057412c88cb0bda235c21b804109e2156c14c89650c4a096c423884b130221344e5886b10f6201424988fb039601fc3298285041a08cc10386a3063609340f18673122a240c1f58c1889270d3436885f303b204ec0fa875f1e0a237a14cc5f3010e03a445d85ed11ae0d3436887ab05762ec431b8d4d02762b74326860311f625a40fa81cb00fe161441888de84b305741a68437008203a445d86d1010e17cc03984f504b20dcc2b885490f5a3a346d888d712ca17dc2fe82910aa207d44b488df0c9e061c2c58c1084b313d4039843702ba010407488bb010e17cc14c88d7032a09644b2829104b6263c07742598be6021c07488bb0082057421b84f50532235c0ca834d0da21eac31b87150a6214bc620825911f625a41418826853317cc2bc8ddb19a2124c35c88df12ca23ec0b8858716ad057602080e911761b4404385f312ce01d431382990916110c2c789410dfe235c199855f1b46223c448880316fe05744928ca311be0bb44658a2910fe09ac6d288fa85db189c1468b4c82bb021c2f9896701d21b4414c844300ea163c37f88d70666157c6d18887130e22445bf888f1006189c02088bb0e0225a40ae88cb163e070c1b28afb11be23ec06a89a7039604440b9820d041203ac474826b050a09b40f1809f0b7a2594481897712d6152c33987610b521cea0aec0870be6259c07486d10532110c03a858f0dfe235c199855f1b46223c4258803136a122c4a08627008213a47a483f9027a131c47d8013016a0764023818712ca057446f4299810e17cc4b3862700ea010407488bb091a24e421b888d124a0cbc17688cb163e) (ReplayFast.packedGroup 6 0xf403a863d13ee37842718bb516462594465829102ba122c28884a7094a25041b981670c1615040ca88fb05c601c46b980bd0ebe1f2c4da898710723f9c4b587950f122494747896882bb17cc04388f101d201d44fb843f117618f46f08bb512ca2c8c465829109c604ec01e86d1091a24e479886bd09ae1354039802300420dcc0ca80bd0f9a26d4598883902ba24943c3832d08360a6c1e3896903be0cec48a85ff0792240c79d891c83bf0f1c4fb8d730e221e244b586f3079a0c04163891c82bb27dc31e85f31aee2bbc4b4875f053501d609d803d01d222ec04385f300ea259c2b7833302ba122c77385111daa25044b2861f0bee39940ef86f9049e223c4658803010a350447d41df8be61e0c3ba89250e0225a20aec5f3010e03a4368843f00ea15bc0a388df0276259c199803d1176123449c84550a0a153403e8ae908fa2594465861f0bee13ec1488187017a1f3c3ea888b11061be475c875f0f0625a42a88924828f038475b413b80ba03a445d80870be6051c09d81d71262235c02a8c370c820d3c70a414780ba021c2f9812d091a24c446b8353074504ee02e80e911761b4404385f3126223c446b805300ea037c59689d5177904b607488bb010e17cc498860911ad03360c9850100e22144352405d819a17cc04380e911761b4447881d702763b5c31f83510d26359446b826b028e232c0268aa1056a0ae46d9821b120624944b2891503c60f3c02e83730ae204b202ec317032e1e1c02e41478be6021c07488bb019a23c40eb813b1dae18fc34988d7007e0d446b2826b0da2051c24584430dde250450489650c9a198c333896911f601c40ae83730ae20dec38a89250ebe064c1cb8b1716661c9a0aec4e90be6156c0ca877b179a13042c487cd11be2cc4070872706fa27fa0a3c5f3010e03a445d80cd11e2075c09d8ed70c7e1a4c46b803f06a2359413586d1091a24e425c843700e613d40a383730ae20dec7468c2f0e2a24944b289690ebe064c375864f0f9a3044598858b0e4e237c1be80e113fd051e27a88bb0be623c431f81d706a23594135869311ae156c0ca80bd0f9a1f3c4c0847308f6113c42088730c52121c4b48147124a2df42c388df01c20f0c4ff414786a21a7a09dc5f3010e033447880e9117604ec026815d08861bbc4b2862103be235c01f855f049a0dcc58f8147046e237c4928ecb03121d5466e424d8abe122c4a084e70c421e0437b888f1122212c43e886d08e2131426186a71e1609ac0b8817f155a027c47441df810e17cc0ae848b128203a406688f10dde25942738621117604ec02681d70da2037c1a785a3199a1b1c1b9892511f615643c082890dee3fd4447415d827617cc04380cd11e203a445d848d127210dc0ae8373163e168c4f688d7124a3b2c01f855f049a259431084f30f06077a126c5f313da249402681d70c760ae46d987bd043224544b581e306c63c220aec0870be624e424688bb019a23c409d804d03ae1564278815d11ae00fc12589650c76117c15c8aa11b6624947658219120624543c2819704b2078c1e78d3511f5092e27886210f0208a20aec4f10ab204ec2f980cd010e23c40eb80e911761b4406f834f0d8e23ec0ae89250f0a092c4b286210ca60a2454a86f684970ae4265415d856a148209dc5f3019a021c47881d701d21b44465803b0276122c377894112ca13a4310815d11ae157c1c38925069207d446f818700de08cc1b9870112d21dd437b888f136a212c05a84c708e108ce3c086f7111e22444da886d1c3e02d20aec5f3010e03a406688f102761bbc4b2848b1282110c46586d102ba249411783730b1e1bfa117c29303320af20aec5f3019a021c478834f01d204ec37789650916250446581d711761b442a4852103ea0dcc13588df031e0af209dc5f3010e232c01d80cd11e203a42468939097210dc03984f50276235c2af815d124a3b2c0c9838712ca05dc1b98b9703b202f45cd87cf01aa222c46f86fb0ebe1de417f896883b318ec2f9828704f623ec4d7890282ef064c2af84f50f0a3e5424b888f112209ec4da884b16fe21b405a84731702176c2278157013b210c3e4809c82bb17cc04388cb127204ec46b855f086e033447881d701d222ec36880050692117c0fa896511be0234310818717f609ac1458d650ace23ea09dc4f500e610dc2f980cd010e23c40eb80e911761b4406f834f00a227fc7b7813b124a05741b985730b2e048430f85fb0c7603e437f89650592160c1498d9d12d105762f980870276249427a803b019a23c445d87850452187c1a08f4f11be09ac0bb413b8be6021c06688f101d222ec2a4845f06e625943c0812a819b03a436880870be6057409d848b088625040ec88cb0466235c06683730ae22c7c2c78c091c8a0384390892511be25941968be903121894273828f045e25a43cf86631bea1cbc72b82df075a1c6c3a98d8a845f17cc3be8b6d14de1f6c328808511f503362f9808702ba0764465823311ae04ec2458941008213942ad80cd124a0cb40cb822f12ca1894147878709a508be0cb832d010e17cc245894101d2110c3688bb10cb218dc6208df90c1623ec46f81c900f60e5414087130fc21f9456f8803101e26ec41b8203045e3b8c7478413049625ac4b489030d0a1b5a066c5f3010e05740ec88cb0466235c2ad813b0916)) (q (ReplayFast.packedGroup 6 0x358c56c810503f62f9471c80330cfe02b2176c05d0a56027403a800500060b2c47e8a0f0f823eb4370856d06a62dcc61c82ed17c6399c2d48ad910e21d7c4a7819913d619ec7f544cb841a003c5b544ab869a1eb444d414b8262052a229c1b51a05112e1a687ab18650fe62b285b318250bb6231867f1e9a008c01686e10ada0d4c5b9886102420b6c70685c115d90b6e295856d1a063a0204ec075000a000c231852b00ba027430f81351f5a1f043118627129224ac5da801d16060ccc0b6848b10e20b6c21a84ad09960bb41fc87c319160084053894f089623f433d8453164a2b62229c2ed091621c401c852b1afe1ebc1078d3d00de035464281cb0fc5112e02e80750a56132c01c868104861acc642875f0f5e1e8c0388ad9129a13043e88bb887f3017403a84cb066600e42ae84ed07f2084c26088fd00e2090c64243f98f9e1f5444589bb0df63abc3bb894f1a362532176c52b032606540c38ad90f8635fc10742db800a05b4245887100ea14ac00e8b03176a000c231805d1bce12042ab85630a8a008c3e1861d032a13b433e8681129e23f4757899b042505b6295807500ba0014246844b02d9090e3408bae814f1b9c615409d8a56017404e8b03026a1f047d6833305b6122c43880a71f660bb44a8824f0ebe1dd43c08769129a1f0c4a78595148e090a176c005091614ac03a8871014e3ecc1998037000601745da862d08a61f0c5238de7095a12ac17684cb09a60fe41068c85002213043e7888b0df21d7c26744d3891621c4295807500ba20144038a85154e130437c80710ebe3214267c5e71a7a16d456c876d129d132e13582770d6e1a0447e445380ea122c2958871014e3ecc5da833300ba15740ca84ed03be1bf456c888f1122200c43683f91d5e32144a787991a790bb6295817103262d1456c40a7866600dc295800500ea000c02e855f09d20bb456c813d1fae368c00c8013098e223c42489b5100609ac1488277016a08244a488fd02f6078c34080a711c10dde1488ca085b714ac002805d089601d42468b030f8200dc7a283051f66036c0b687c312a2094e2ae8f2683af2e5c695416d8cfe001400184630a562ed43168b1908a611f206dc075148e001400184630a560174246844b0b6614146f0847f0c1e00842aa409d80ea001400184630a56017407d87c1026a036c4a888eb013a3ecc520805313ce183c3098c2300661374438816d15b20cbc3c1824e82db001403a80030a56014c02e84631482279c3078c2301f6184c01984dd10e21f041a581d719b61f0c0d38781015a093c0fb831d1ac5027629587c1052200e402e850102da2b6419787831efe093c447893b136a200c425887d091627447c786a71266004400c8b9d008e11d40c08253013a113a0b6c52b0f8214041488005000603ec02e82db091621c405787c31456280462f894f041e1da40b642db869614ac03a87c10a020a4401c8005000603ec231805d12661234039843704961f0c51585b30382317c2aa8dd90dce1bb4069894f1ac61da418e86f91a7e3194447864d0ca6193c0e4887d190a25344be8c1d052e23f209ac52b06ed036e295800500ba01d400e8449000603ec2318fb30076036c56c88eb051a04d4245887117a21f0c5cb82db1b8e3214695820f196e1f3c4458f7f0eda12c64a786e718510b6e295818d0302083c69888e0826b0a341978075003a14ac7d98005000603ec231805d1266123444f867f0f8628ac5cb85b314c213842aa88fd01521b9c37688e1129e358c0c0876d0bfd036e00e852b1f660014001805d069623ac16d848b01b621c4107806f09621f0c51581c114021ebc5cb8b451b2a3764792894f18e2160c4a680d3190a23841d0876102ea04d46128728896313a41a5800500ea000c295805d0ab2063c6f687770ed625344a78f1d1ac60c74400826b04ee2f0452a42db803a14ac7d9805d1266123427a88110f860b6c44f876b063a253c2df8d62879b149c25b40db876a036c0d983cd096212d40a743cd8366036c1da834b079a0ac40ee82ef1d761b4c3d285a1085a1a1c39a43cd8366036c1da834b079a10cc0ee87a51ce10f361d9834b01b606cc0448c8108520914369836705d10bae0e883cd05d512e606f834f03a20aac36382150a663262238c6cf01c2143a173c36902610b96173853f05c9117e3c18d3e88b315e41a98e18882311d426380b6846f09d411b43cd85ce0efc07243c986a2191415e43a38a5a01544fb84590c8e279a17fc64505fd0d8e036807f1f3223e21a0c65f1be90bfe38a8c9d0e210b8e1da8e5285a30ed47df42c981f606cc68142bd83a21812153c2b91625096615a8b9e849b06240be88dd1d2e239a11bc28112021f4c47c41df807a0a340c98cc3001e00544c584c083af014c07d834b038233620b3cbd511cd057606f85770696300a09dc5230d6501d62fa805d80ba17cc04380e9117601d4498813b02ba3b5a09dc5f3010e03a445d807500ba24c432081d700aa36cc48a843f17f204ec18f81670dde1eec267896506e60d243c08925032e2db20b3c5f3010e03a445d807500ba24c432081d700aa36cc48a813b063e10fc246893908aa04642a9850714f2267c1b9892512ca155c59187811f2a232c44580371dc905763478351099e123203ac13b00ba03a445d86d1010e17cc49888f1087e) (ReplayFast.packedGroup 6 0x2f43e78adf1302222c23d86f70dfa005c3b4831f021a253c48780eb0dce2972080c52b015a2c0c2af811f12a21f04145809d069200dc02e82110f8600140018171030e05ec10788e1076a298c08088fd02da21c4022875f0ed210b41fa894e82db1884245840d1266253c21b86530ed219dc664411f8a5601d40568b0300ba08443e187c1000a000c04e81f308c60b244a7811f123e08bc4958a6902d908be0c98331006e14ac2af8f09111e22444da884b16fe04540078017016a02f4239827b098e23f4530893a823f01d45cb809d142214ac3e08037000a000c0f9805d0692282c15b8c470f5e2fc402a897f027e072435d82d111e6022c224864d11fa19fc107807104e2123443881870982318c3e6894d13961f9a056c0750a56017410887c30f820014001809d03e6118c1a78ba901f6019c77f811f145600cc495891f02e206d40d480930076083c47080ad00de23cc05a8287072a26d441c84b10eda0f6420c42118a5601d402e87c1000a000c04e81f308c608444a887810a0608bc58180370aba0654119892b0c6a017c4f385450a8e187401984df10e2090448f833105260b12120c075013a017429587c1042225441178b03006e15740ca82331256017c002800303e6118c31a89e70a8e00cc2a2861d09be140c3c08349043a2fc40f6826b11e601c405e87cf067a222c6b1831f0df508ce28187810a56092c3108f450dee122c4478871109626cc0098232845f14ac03a87c104222544281878100ba0274002800308c62ea4033892b0076156412586211e8a1bdc245888f10e2212c4d9822f00262b6411988d9031e083a108c52b00ea1f0404e805d000a284410884e309fe13b4495893b00be2c62108c52b00ea1f041208b03032a157401b805d000a000c231809d03e60b244a78a1104220bac48f83311e1222445bf886d022a3abc00780171276122c0b6893302ee24aa175c09d00ea284429587c1000a000c0f9805d06922fc450582b711e604fc0388dbf11f908462ae852b0f9e1f5444589bb04223abc487893b0cfe2f92120c52b00ba01d4002800308c602740f982c9129e28443e0834f175203ec00e8e0b057a0874019892b123e23cc13582a1012600ec2ac84ff033201c447e8b3f141a1f5448789bb17ca3abc33f893a819b1944066423f86a215946c88e0d03e618cc23186e10c3a074410d8d6500420a541fc8696817f07cc31984630dc218745d480fb1dba02fa072c1d1159502361d982a903a20d2417581bb01ca3a9470086d30f4e10ac1b38241047e19a404642eb87660aa40e88349085210cc3d386d305d60d9c120823f096a19aa056c1f308c600cc0e88ad30436183c79580ac84cf0f9413342ed8cfe3a6a164c6e71ed109de3f084c31fa504fe3408974813b01d4002800308c614ac02e809d0dc23eb43e0827712a20a4409f8a6513ee279c011802100a618746098b0309b621c427782ed0f8612ac1648193123d0bb6295807512a2001453286e10006118c02e89f713ce008c30e80211826136c43884ef0b52014c581829100720654176891f065a1e1c229894f0d561d2c5eb8fc51135114e6e68c491ac60f1c19d8c9e85db14ac03a80050006299402e846313ee279c0298b03032a173c4a886e1004618740108c1309b621c427785a9069a15a444d86c30ebe1d2c4a6894f0b961a5c7f383f1115a22bc4da886d017a112c038820f190a0ed40d08297085104fe03a852b000a000c7d687c104ee25441488039013a1b84231805d1f661894280813f0f8615947af88e105da2c0c0bd82c901d604146b1831b06de0044265436f80721f7a164c52b00ba001403a800308c61b842b28f5f11c20fe46288c1310e2253c2d480970cea2cfc3e5898709221d1456c83c707c20d3416442ed8a56017400280750006118c37085651ebe238407d835316e630a422983f90b52253c10788710cea01bc0ba80bd0f96261c3a283c707c20b2664f8d62827f14ac03a87c104ee25447d98501000a000c7d68625052202743708463027e2c0c034855b032a2004185831b065a358c56c810503f62afc71c8033012602b44ee836e827f14043128291007201d4002800308c614ac02e80fb0ada0d4c5b985a9027e0bb443882c9123e1e1c0fe894f0d56025c59f87cf0faa26044418fd5098a11d400c80131bd20c546b18c9f080225bc47e42c980ea001400180fb027e2dcc2d486e10a560174164820f00de02f43ea89bb0896253436187a119e5112e3bd8eb485db14ac2458f571266253c039876f017a2e743ea886b11063a4c2ec413f8a5605c40c7813e84ef14ac03a87c1000a000c7d6809d0dc2118c02e8a0f059623f413b87c305da27dc00e816d0896279c581848b123e008c01088711e9a304c10986730cfa16a43e5894f130e1dcc39d42778a560b2c47e8277141e1b8423185650f523834385830b069a0cec1a986c3123e358c581894d032617fc3b3894f18a219f40168f4c85db14ac7d98075000a000c7d687c100ba027416588fd04ee00e423184ff05da2c0c034855b032a133c269848d10e227ac3e78adf1312347c3898017002a083c72d8203145e078c4a68f4d0eca19f44a744d380ba14ac03a800500060b2c47e82770072118c245867f12663d3403981e3173602f400a8f18899f001400182cb141e14ac231831b065a))) (q (q (ReplayFast.packedGroup 6 0x52a078c52b00ba001403a800303f2023415180a11c7a253c04f8135059625443b789fd1606118c45a817909161a344998f4b1832096c47083c71e2e2112056c52b00ba001403a800303f2023415180a11c7a253c04f8135059625443b78463116a05e431289fd1606029c487831b015a123443885ab01b607f457d828511e5036e0b881b704ca035410740ad8a5601740028075000607e404682a3014238f44a7809f026a0b2c4a8876f13fa2c0c23188b502f2122c052868d126616a460c825b078e1f1c42240a780ea00140018463011a22d40bc852b13fa2c0c2ad834d00ba041464f8e3902da0f1c470894f02fe16bc053895109fa1dbc5d68a50814f14ac02e800500ea000c71c88e1069a05b44a785af011a27f4581817f020a327c1e38463116a05e42ad86e1141e0aec65487ab1c7619cc33f82e30d861d14438820f129a22bc27285890eca32f204fc52b011a01d4002800308c601740568fb31646016416e848d01e22b6404f8b03014e1f0c16880db148e31b430f895111c20a3c3c1817d1efe222c41b8e69167a0f64487894f020a319a053c03d065e023403a80050006118c295805d0aba3e540cb889111162dfc41b87130226083c07580831a3229f44708d2711f9027e197800500ea023416e8871091a0164591852b0006118c02e80fb003a2d9453e89510c3e183c30988fd051e1e0c33c8c2300663dfc2d4809f110e222c4708987106e296439d87c3014e253a078c00500ea023416e8871091a0164591852b0006118c02e810306122c0c47e833301e21f0c0e181f705a2291c3cd89510c3e183c58e8fa5129e19e42d487690e762d8437c40f1866600f42ae80f10c46254415d88551a1a1d7c107846d0df503c62ae8333007a1bf4447889110fa2dfc389820f1a1a2544275878112d902b6295808d000a000c02e80410c4e02b458183330abe368c44788911006212c5bf80fd15b2328c10781230f862c7c10888fd04ea2d1c106820b002a00640f28d1f02222b240be80f1089d08460508211041a072c35f8c84842309ac1408f2f1909048e199855f1b4622445bf888f1096189c020852b113e065c4998d1f0916005c4d9887081fb0ccc2af8da3110e208c44788030c4e0104295808d000a01d4001805d01fa1f0c58f81c3024623f40fb895104f2083400c81cb027a32142798afb126507de58f82ed1a161232091c1c30a560a8c05081f914c62e3471e88e103ee253c48783e101da0bda07ec3330abe368c443898711222dfc447884b0c4e0104295808d000a000c02e889f0e2624cc107848b1a1a21c44a889b30f023f9c00b894f1a3e1a540bf88e0815b189c295808d00ea0014001846300ba012c07d8a7d11fa02b456c832f04ea03f43e182110672243c0f283cf15b6081207ec32f0c4e010429587850ab2227c37b8933111e122c401884b10e2083400c89b2815b14ac025846301f629f447e8627047e0d2c46c81bd128a048c2ac8543015a238407e890f063a07941ee8bc51b4503f629581fb1e3a03f44a783c70ed616bc62786f68613118c29582a3014207e43e98a7d12ee151c30689e6823f023403a8349023d0b1618482c5060d097e0f2825e82070d2c08142ed814616cc17642eb8ee61d0216ec48b000a000c231852b00b22f2c2a18f3885a3023403a80050006118c295805d00b2291c4f342c5858e1022120cb7306a603ec37081fb193e0c1c16e82c719e61d3c204423f809603ec1a58e98846705c4622422f8c223dfa06dc08d1716036a108c0fb1d3105b6373810503f629720b1c2af15f62e4a08fc005056a18d47184103837a336a080c7a10e7103360e882ab101102b604f8c591ee5027603a8a0f011a001415c83511c6102360028075000614ac02e809d0f8202341a883a302f202b427f85010f8638344a840ad80ea0014001809d03e6023431984630dc21874339852b017e2c0c02e83a302f20d443e080ad0f8608fc7068d09186a254456c875f0f3e0a4c47980cd129902b603a852b015a2b6408089510f0e1f0414980050006027404680bf1606065402e83a302f2156c01d81f30c66118c370861d06a2047c4388ff313ae20ec45788e11fce253c345810311fa400c487411f8a5601d43e08293000a000c04e81f3011a18cc23186e10c3a19cc05f8b0300ba0e8c0bc848b08ba1a34499894f11fa1bac1eb8cfb0f95040603a852b015a2b640028003013a023405f8b030f82065402e83a302f2156c01d81f30c66118c370861d07920b2433f887111e6253c58b899b1dc502b629580ad12a201d404e808d0c66001400181f317e214ac05f8b030f82065402e83a302f2156c23186e10c3a19cc01d835111e601c414580bd0faa220c4dd810110e2058c76d86a5129e19443ca811e82c71d7c3bd811f8e1a1b0c4a641018a56122c22e8933129e194c3b786a4815b023403a809d06a21b8471d86c3000a000c0f9863308c6187433f8871059214ac05f8b030f820654339805d074605e401d82eb129e25343e585ab0eca058a046c1350a561f0404e805d04221f0c086892b011a13a427a83f6811b0174295809d026a08443e1810d12561f0400280ad1606047c4a8838715b2023408088f2821b00140018a6901b504062958075023e25443e0828b00e202741a480ad160600dc02e8005000607cc2af86210202) (ReplayFast.packedGroup 6 0x2bf204ec02900ba23bc01c88c880cf019c01481690a5a017447788c912be23541998305125e02744ae82910c4602944ac856f015a1be4055888f0b4a248a056c52d0ed21dd44b1878d12c102ae27d86f91a7e223c3278b9d12c205c4053c7a70b222dea052c62304a5027602e802911de232403a8305125e0ccc0b48c690a5a118433f862d176a0274491828d0326027c4ac856f17aa1214473801f09c216a42dc89630eda348a04fc785092d027603a800502d2017401488ef11920c144978bb50c5a19fc1998c690a5a1184247809d0562023c0ee809f12b215bc3d78ce50d6614ec29b853d0ce217c41db8cc4813f09ac03980290a5a017427c855d032a125c3bb8b9b12c2034c06a86cf076e237417784211525027635d86b70ebe1ebc3d287990c9a25644b089630aba06542c285dd174a1472033c1690052017447789431192257c45f8067125e15dc09c801d1226257418e829109f6188c04e89230f061be4447887d10ae2e743538959030219cc0b3409d8c46037c1a585491bb225640b887811e522cba033c05d005222fc4a188ef091e001423484f50c4e111c033895d0522092c4ac854912460cbc3c18d3f0c9e2584046c6cf0b221bfa033c02900ba23bc31384f500ea00140b488bf08c201cc33f806711f207740e58283011a248c197889f1bd225640c08b9711ce024e0548b8e811b00a402e894301be22fc2a4895904521ddc6cb896080cf01d40b4867f0c4e13d402e8029117e1184039894300ce248c146832f113e25645cb808d0672244c04e84e1012602ac05b89010f9e07944c48f90813b16a42dd85b911ce258c0c083d1189502362b9832f051a037c6ec8171036a37a405e88dd03921f3c4da888b10723dfc5ff875f12c21b3c32f814280cf189c02e8029117e250c1a5854905620ecc4ac8229113e1d7c3b5831d00af10ac4b183ef122500a62958075013a25440338b03000a000c04680291f5a015c5c181f308c60174470809f123e05f405280a7026a1b8445a83510c662c5430e81791c6223cc339826b053e23f41ea80ad0d2e02fc4a6877d072e19444d6841a817f1b0c36e40ad8a56122c22e8933129e13cc32987711809029e052852b00ea019c5818005000602340148fad00ae2e0c02e88e1013e247c0be809d12a207cc2318783014e3ecc16e810d0c6a279c43887c30aae13ac7ca85ad1d09029e01f855f0c421bec447889110962dfc089811501d6005c0198ac9014624ea052c52b00ba027c48f807500ce2c0c0028003011a00a47d68057170607cc231830b06620c5c09a890f0dc218cc0828c9f14be07c45f282c50e9a351a04fc52b00ea01740028003011a00a47d680571706238404e895100ce2c0c0f982b507ce0d24719811f043a23cc09a81790c3e183c306855f013e243c076831f0dfa221c41182f7078e0f7460c88fc813f07cc231852b020a3cfc55f89e502da028c47e83c7129e21c433c827309ce16c43a28a1f1e79027603a852b000a000c0148fad03e602343fb833706920c2c04e813508c60b240338b0300ae2e0c02e88e1121e253c48f80ed07c20bdc4168aa71f2a3c243e1855f021a3eca033c0750a56001400180291f5a118c02e806702f2023454687c303e60d3c3fb895109fa02fc09a862100ae03ec01980a310e21e042ac80cd1f1223f447986f70cf209cc58640298a56023403a80050006118c02e809f026a1b8445a81790082029c56c80ad16060cb401487c3163e15947af88e102fa03f44a88625051e029424688710222253c6288103020a23f448783d50cf2026c12f41118b620982081c5650dc21e4c2da868b17fa1d642f383fb0b2a1c62052c28f08c614ac05185b306be029474d890f11fa1a242ff8771129d03f6295805d000a01d4001846300521f0c04f81350dc215947af88e1011a2c7c0538ad9116a05e402080ad16060cb41768e0d0596123419d88fd19a6243c1ea88f301da0bea014c52b00ea001402e8003011a027c09a8463116a05e402080a715b202b4581855b00522544312888501e313f414786250ab60cb40208144805301d429580a715b2001402e8003011a027c09a8463116a05e402080ad1606065c19686e11762283c078875f0ee61dfc4a7894d0cfa1b0c4dc8f4d0e1612340148bea81e314ac16588fd04ea283c2ff890f0676041464f8be5078e19cc33f867d10e2253c06dc5ab0e8502b6231852b009603ec1a982db0ada29f40908171034a23f412088e104ea243c1ea831503ca0bd42ff88290ebe200c5f1861f0415029e03a809f026a14ac0468005000601741a680a70f862c7c0e181f70aca14343d689511a761234438879b0a9e31ac56385830b2a253c47985a9041e253433a83a10ec6194439d88970e55029e2958075011a0014001809f026a27f45818463116a05e402e80a7121e0c6c05688fd03ca036c4a8862504f208143fe882305ea0f7c1ee894f0d2a238206dc52b00ea0234002800313fa2c0c1a68463116a05e4370805d141e32a471d8b910cfe1b0c4a7848d10e2253469085ab0eca036a056c52b00ea02340028003013e04d44fe8b0300ba029c487831b08c622d40bc855b069a010415180a1059607e471e8951129e18943b780ad01e212344388a7b0952129c2d581fd1fce036c14288af190a2dfc1d982450e2610a4113820f07e2)) (q (ReplayFast.packedGroup 6 0x1d400281690a5a000c02e848f1752009c02b88c8804f07cc2308eab069e335433f8a110c3a1b242bc811f0db6110472485c9004e1ac4270409f8d920d4450987ab056e1b6c72486b5028614bc29a83b7137e0dac17440958d9218cc1a881f3175215e408d821d084e392202bc075000a05a4001846100ce123c014805d00ae248c4af809511aa00dc1988135029625741c38293125e027c502850512b1052e1988193006e01cc03a816908c207cc244802900ba284433f80a901ca187449788f909ea10dc2af828700f205dc5ca87cf12b2222c05f8f0911ce258c07686e9122504d6198803700e601d40b48461091200a402e801f00aa24bc21b83870abe05dc4ae89590cfe02fc5cb88e709c216a42dc89630eda0f646278f08812b01d40028169000611840f980290a5a01741a78ba91d56239c0c0809512ba1e0c1498135125e04e477a891301d60c6459e83d1028b27cc17b413585261e0c0c08029000a14b406f800300ba00ec1258621173a256441c8573167a048407c8912812b00a402e800500ea05a45d4800303e6118475588e7030214b406f834f00e6284433f801d183e335430e892f11f209ac150803b09ea01e448087cb0faa0f5404a87ef137604d44ac8b970ae6048407580270c96057a09ac1810f0a283478589130b5e059a054c005091e2ed4502405780e601d400281690006118403381f3091e00a402e834912be05144ae84fb00ae19b447c8653051602a409a814b11aa00dc05e87cf0faa2604441815b125e18d450281ed0a0a135448089590c3a1e0424b86a5063e19dc48981678dd2258a0adc0370c423fb20a5c02900ba001403a800300ae23e414584fb069201cc0b4846103e614b406f85491d5625644738781025624bc31a8a411bc607b410e8125086a14ec29b8901084e107c39c8cb512c2121c3e6413589f601cc014805d006a015402880bd125e23543e784370c42157c1e540a980ea00140b4800308c2019c0f980290a5a123c02e81710296056c46a819502f6061c4ac88e711ba02a409a415b8a923aac4ac818311cd052e0b88029000a05a4296800300ce123c02e8035003e0154028892f11aa092c0bd818712b2239c46e81358b7604d202bc34900ea07cc014805d03a20ecc1548bf107ce383c30f803500a224bc46a855f1fda212c44786f70dfa1d7c3b4831f00ad05161a4807300ea001400181f3005205a4296848f00ba284433f8e0b188e0adc62d8db917e225d446a81c912b200d402a88f9120213e40ca8447125e15fc1388437104e27244b080d5022223720a1c3b70f4a10aa09ac0e1076a276c09a82a9011d04d61a480e1076a276c0b58429011e0fb41668ea4824f017c2828a04822303840884123851a0cbc6f4411f8ae21b241a980df023639242f285e10a82111c3188f7a817f118433f80be82370d4c2ef41118d9e3ea2086c33b1a39040e00f8e34817f2e5c04940a58b160e6439640698d9215c40864067805201d4002816918d214b404e80670d92118402e88ef119201cc052895d052213ec05f88d5020625642b8810d12460cb40c980bd136a20e403486310a0a11f4242853700460084088875f0f3e1e4c20e841b12c2258c1c283c7020a398c1ec891b09b2237408d88e682231c2c2f386e30db616a44898dcd12c501a602e8029119202944ae84fb013a23bc1488073000a01d40b48c6900ce02fc46a852d0d92040c4ac8571021a248c0c980bd136a20e43e78989065a1184247892f00d2111c312814706de082c46e80eb03c6398c019896109ae13747a0410d869a1eb4724410389f60a4403a8073005214b4364805d032a02f43e687cf136a2cc44c0883904b624bc2ba863101fa248c196878708360a6c4b081050e221c2c19d87890205041637186db02072d2c48940fd8d920d346b9875f0f420a6c4b040bf9192257427d82910a5a1b2423080df06a615e46ec8171017a1f343ea89b51662220c4dd88391c921d7c05f8959036a1e7c46e89610b163dda05fc75f0af2037c1a98dd902e223244ae84fb05221b24247829b12c21e243d08963124602fc09c85a7122502fe2e7895d119224bc22385270c4a3f542a08c1d0ce6160c24a8900814b01d402e8029119223bc002816918d214b404e80670d921184247867f141e029446a80bf12460a34196819301fa25642b88b970f523a3438586b306761b6c326891312c60f4c0818ce517aa14dc4738b7b0bce03b40e285a905ee312441587670fea25840ad83c30cbe049c047814c820700a402e88d51192248c0c9800502d214b4247892f088e1b340a3858316f63d1c2f340fd8052017404e8067119202fc49188ef014a01d450781690cfe01cc634852d08c213e403587cb0f9e261c4c480fd0aea2ed42428023003e187427086e30db616a4489896307a6185a07ec02900ba2354464819311de0cb4146807518d2118449780690ab63cdc5cd80eb002a080c0f1861d00661b8c054891301da239a05fc02900ba23bc05288d500ea283c039800502d214b436487ab069a38ec38a8d731d1a1b8c2ab852f0a6a24bc4ac89131cde10dc0ca831b039207744e282b107660354758842b05d2237411e82cd06d20532052c075141e00a4634852d0d92017406f83530af2376438a8e8d1cce1c440b8875f0f5625644b186e3124601ac489828d136a) (q (ReplayFast.packedGroup 6 0x16402689ed020e03044ac80e7125e00fc1254059806600a4002852d00060174477862300b224bc21b84f3008204f412580e70a92256202cc02900ba23bc311800502d2000c0518033004e14b42478b2300b204ec0ae895901ce1e0401e83330aba1be4448888916fe2cc4389829b11ba25841da81b71442167c36780cf0cda33e40a54033804e01d4002816900061184014852d00ba123c491808d00ce23240f9807300ae13ec14986c906a218cc0198447125e10dc01d80a512b2023c3c3819901ce03bc2ad87d5195a01dc5be888312c223742c1849b0d4a038408883c30ce60bbc30e81d10e06285a052c6c90ae2051c61788dd014a258204fc58b0e5900ce03a802900ba248c04680671192015c3198351000a05a429686c9052613ec039800303e61184247887500be15d45028d731c1e10d408687110a0a135c3af81d112261b6c0828959011e00cc47c89630332039c0758653006e0c5c6088f370ba23122046c075000a05a40018461005214b402e848f014602344af86c90bc624bc279809f11de07cc02683510c6602fc01980cd018a087410d895901d623e4073826b053e07243c3807f0ca6065c2ad803f12023f0c118896112360eb4089831712260434163853505d1044e08987e115be203c43e883704a1027e02e802900ea00140b48003011a257c2f1892f086e028c296828f023e256407880e7013e296c22c80f3122603ac4738315028b0f440a28a32823f01740148075000a05a4001808d12be178c4978625051e13cc24784470a5a1b242308b1f0ae2047c0a380e711ba0cb40c4807d01aa05f43b8877d12c63d8c4b0417d8a5a15c4249837d07320e0c4b0891b0f3e16445f68ea70bce06b44b185a91a46239a046c00500ea05a400180a308c200a4296805d091e1e0c04688ef009a0304497843709e618840a980e70972296c47c89130512194c18c8d3e82a7188401f855f02a502363c18029000a14b402e848f051e0cbc31186f9111e21f40be8447125e10dc279804104963ae409e895912c20234073417d8f060a3c311832f0df2223c43e86a10ce6200c10281e3110e261c448886d000a01d40b4800301461184014805d1646016427085a902da256427b8d3f0936174c2ec855d030a039c75588e682db16a404985b911ce258c1ec873e820f01340518a5b020d04ee002800313da016409d416b83ea3dd41714167876e1b3c0ee866d0e621ce438b85391bfd052e510814983ba07d20a1c03d0666083209dc0751646001400180a308c200a4296805d153e070c2b7851f055e032429d853703ba02442f8842303e9041e25c834f01be0ad40de82591bb20244299852f076a0ba42148f210291023e0148075000a05a429686c90c660d4400181f3004e118402e848f01be027c7558a1d0af21a4c0e38d5d1c92074436d87b1011e19b42cf83c318ae0ba47638736818b01d4002800308c207cc755834f014600a429686330d9228742bc8d5d1c62185436d80c50187172427040c1800a2c8c50240bf80ea07cc002805d08c2047c01480a3163e01342f18033088e18cc3648b150ae204340a381070122398204fc0050006012c028806680f3028c58f836c804f0014001816900520174013809f094201e405f892280f301d4014800502d2000c013807900ba23ba05fc0750052001400181690a5a009c051867f08c22ec4270809f091e02fc060813500ba24bc4ac895f065e227a060c5790236283c1a98e67034a172205fc0df0096028c33f846109c21b944f181bf0b7203e40168b8d01923c4c159861d01221abc2c98c3e813f027c05f80e700ea0014001802902d214b42308027176204d403c867f00ba23bc4978959032e248c7c280c0813f02fc0738075000a000c01481690a5a11840138bb1026a01e402e88ef125e256404f80c192be0ccc44f409f80ea0014001802902d214b42308027176204d402e892f017e256427880e70ab601e4477803d014619fc27085a90d92283c7c2809f12460cb406188dd01c204ec0ee88f905020a644b0879d0786167c23886bb0e660b341ba8c570182052209dc2b302861aec0cf87910b91030e6518587194d02fe0738075005200140b48003004e01e45d880a30a5a017424780bf018605c4473817d02e6248c46e82bb136e1ebc09d40e78052017446a40c3891e017403a8029000a05a40018027018601d40028169000602fc014852d08c2009c5d8813500f2028c02e848911de24bc473895f007a10dc199855f0c4e1bf444788911006212c5bf8477022604544d3844f01da005446e8843041a082407387b303ce09b447c41438566166209dc0e10b26039c1da81dd0ce2052423882e7085d030e29686c9018504d602c8d450c5a3a52061ca0f176219fc3d480c305661aea061c0a30cfe11845d884e1141e027c2968571017e1ea4083870b02761aec30c86710066030c5f6409f83f61b8c26c4079814619fc2308bb109c207cc50882b90fee136435d8351066e1d243784027804e01d40338a11000a000c0f980290a5a0174464892300ae2fc404f402780ce04d403a800502d219fc00181f308c2284430e80290a5a017401388c911aa24bc02b819300760d44364810507921b8c36d8e8d11f2244c4b18959050e0c5c3b98ab700f104d603a800502d2000c23080a980be02a2013c0670052) (ReplayFast.packedGroup 6 0x30c07480870be6122449f804d02ce27b415a891512b6092c76b83571db229cc55a88fb039200b403f815d11ae035c188843c833f2ad4016815c82f7021c2f98924818703a404385f3091224fc0618107126223c422a81cd052205ec46b812d018a014c76b861f165a0ca4106895b100e1e045aa417b852207340748087091224fc06b83270fe6214c0ca862306e61af476b4107810e17cc244893f126223c44658455039a082c2f1804f164628f446b8ed70aae035c19586231cfe1bf2061c0e9010e17cc244893f086e13cc061807311e207343128291020e235c08f8ed70652092c1068373100e029c4418eb912d1047e03980e9010e17cc244893f023e376c4ad88df01b2063c4e440c381d2021c2f98489127e123c0bd8ed7049623c446580c306e6044446b417b886e03a404385f311e2232c0e680c311ae049c6ed891511be0c3c0b1c07d01b210f2061c625039a10dc04385f301ae0c9c21e885305aa01b403e826b103a237c42581b704b6273c58f83728157001400180c3000a000c0fd80ab124625742fa8005091224fc001848f08c214b40b1892f024a017c019810111aa23244ac817b0712257a0bdc1f306ae07120b1c1f303ce23240b1817b0392073c47c82a9117a257c0ad819f11a9056e310815b0656157c7c641638a5a035c06c88d511ba01441aa805b1baa058a0bdc1e7119201cc2798437091224fc296843d0f6a0c2c3e6817b11aa016c4af824b062625644898573038225ca02dc05103e600140018a7700b505ee230832b0622257c4898a771c7207d4473868d02f62ddc48041e7800a122449f8e3313da058e4af824b12b102ae00280030156030e0fd8908815717d4002800303f6058c0398489127e11840618003124614b44ae88ef039a0a44103892f015a02ac30f86231bc6257c21a8ddb118a2372055c291039a02ac42940ad86160c3c194891311ca257a055c489127e29040298291039a13ec296807301a6036446e8ddb03ce2ce44af830b11ce37a40c18959015a02aa103c005091224fc2968003091e11a421b8625088e081c06980d911ba376c4af824b113a25642ab80a70b26302a103c1cd00061ed463287ff06160c3c19482071226257c0f180f902f9058e002800302c607ee295800c82c7030c244893f091e248c296895d11de23240de81cd00960444093836312b2244c27b830f041224bc2f18b2312be07ec0b186230f0209ac7be88f8841310dc125843d12be034c1ac85b6818717d40028489127e000c23080c300e60034295890912ba23bc46a87f3039a0c9c14880d7032a214c21e89590c46189421a895f125e14146a140c3800a122449f8003001a14ac491890912ba232447788d50146073419380d705aa20744108803154e0a6c49785e31646257c311814304121be4135827903c602b406189008537000c48480d7064e073416a881d109610dc312825b087a214c4ac806d04d62c7c35642998b2606d45bd426d868e1b62130c051037e097e0518bb117a509661bc8c830f2e1bc2048c1b701223a742128d9284a71ea42b8870a84a3012c2bc80dd0362047459c802d161e1722120c35b06f2090410e4245857201441ad86450af22fbc1bc824185fe00b429f8acc847f0d6c3d48d84847b0144508800501462ec415c80cf1c62045c118414b8bea07cc0288a1106b6231c0a5423188c23442113c2b706ae1eac6b286031d61083e1ad8a77011d07ee520804b03f6033a0b4cbb1009600140b480a30006123c10742118ae603742c981b516f615043d487a30da9083e0df807901920acc04880dd1baa164c4f18d7d01f21ea41ae420b88aa1424203420582e228c20fdcb8d0056114429e847e83f32e5c3d785731e3d07de07c8cbe83eb07ec55c41f18cfe3e120f3c1b31ba5079606b8037032a37ea0e2ce0f1b76186a061c4610d1a38f47a580c2824b014c092419f86aa0144560405b80b6052a0c3ca651bc505f63718cbe82d70d642bc8e4882cf0134803415d837a2c6a0a5c1e1043504ee0798ae4824f012c0de80f9067e2c6a092ca8f06aa17d40f98dbc823f15c43d683590382376429c8b7a814f15cc0e080a6822707341bb410781ae07341488106822315cc0e0800501462c7c025880d02c603240488f1f084602fa083c32718c904060028126813f0e4c04f40e7839a0c8407340fd839a039e01c8de8819b115461b40c588aa10fc6f140bf81ba06c4092408f809a17cc0f9808e814b073c03f86530f71015e03f82890ca6015c3544095839a019a047c21b074e0872046cb1f009a028c002835b037e01e46ea80c90556024203bc197064628c2033c28f1cf901662b886c10b222fb42a081b901c5015e4058818806701340b48a8f16461154013ce95133d000e02e8029004e2574013802900ea0014296800300ba123c019805900ce23240f9807300ae13ec3648633012a01a45f880e712b219b447c8037032a0a2c32980bd0f9a2cc407e892f104e1b344b08583076e040202cc033004e00a403a800502d214b4001805d091e01644af8e330d92178c1a685ed00d223bc49780e712b213cc2ad825b108e212c598886b00ee1d7c3bd876f1c9225844b1852f0a6a0edc0b38ea70e660ba41578fdf059901de1a686c905363c144b088dd0f4205aa02cc03300ea00140b4800308c200a4296805d091e))))) (q (q (q (ReplayFast.packedGroup 6 0x7601f8323086e13c42ad807701221f840e481cf109623e423d82ab1955006e02d8005091224fc0018059001a030c0e683210156007449885f5119611540398039051a006c46b812d018a101c76b861f09c61414091819912b50076055805b01860c840e68059091224fc2f98461119224bc0398039051a006c46a801d1482014c4ae84fb00d6256428284850c3e183407e809316a101ae27d828d007201cc2f98321039a122449f819900d61e1c07387cf136a187c3118989107212144af8203083613540f181050c39006e06b8193003502ae02c8489127e02c405589310bea0cd408389648157016c0618321039a0014001800d00b2122449f85f308c224bc45a8b2312be04d44ae87830c463dfc4478889100627bc65c806680b3016c0028489127e000c21b800d01860734020832102c6016446f85f50156232c03984f5051a047c46b80c906e615cc14c875f01a225945cb87a9112a3b5c31380e681a313d41908041039a10dc244862501a2044c04a844f100e2104553885f0df21582064c05b051a13d403980050bea10dc0e680410642058c46f8003001a0664035889f01ce1f3476b862513de259447b837d07260e3c4b488fb0b3e19943ce8df481570014244893f00b217d421b80c3039a010402d832102c6237c001800d0816028c0558373163e06e408488d7009605a42b98299019225943af808109e6189402b88fa821310dc0e6804100b60c840b188df000a17d405583730372000c0068593163e035c08f84b305aa01fc24e849f1dae208447d8e5d114620d44b489650efa1c92055c0050bea10dc0e6804100b60c840b188df0006003444f8ed70122235c02580dd036215e45a78b39023a245447480eb030a0f4417b8825104627bc41988f7082e0e3c4b488fb0b3e02041d8409181ae065c2ad8ede80b310dc06181cd0082016c1908163000a000c0068469091224fc24785f3088e237402c88c900e610f408f80d311aa02444ac85730422164c0da829912ba15046ec875f0c4a1c1c04a822f12bd024614684f500e610dc0e680410642058c46e8005000600340cc806b113e039c3e6895f0c4a27bc4ae88f706fa0e4c1c7896111f2167c3ce834080b317cc21b80c3039a010402d832102c623740028469091e111c001800d0816122449f80a300b223540258a5b01ba02444ac85730b260a646ea85410e0e0d72048c489127e028c2f98437039a010402d832102c6237423085cf113e257c2bc809112ba19fc5d88a0f04a21382048c4f10096016c1908041039a1894147878710a6015c51f80d301b223e432788dd010225840d88b390b3e0ec202cc00508d2123c223832100820734001800d086e042406b811f09660b5403e849d093e257c40f882111ba2dfc451807712b22c7c2c980590ae206e42f889610ebe1c9202dc005000607ec00180a701220014244893f0006003408880c300b602ac2f98931019a00cc46b8037119502ae02d811101860014001800d0122248c49781250066235401b88c880b704440618005000600340488035007600fc02d85f302f6235c05588ca80b7024401f803b0222030c0028003001a122449f892311aa17d470588c906aa016c4ae89ed024e023c4af89591226187c3c0831302bb32c437c41118122122449f8041007a00e408885f31262235c10588ca8223024401c803d00820014001800d006a122449f848f1246235449785f51192007452084550bc62c8c056811112ba12144af8cb912b2187c3c08a4a818723bc2f988f081570d5415a819e8123001400181fb00060244053c0a70be6242a053c003121102460538489127e02ac2f980e902f6030c4788a110a0e089c4988ed7086e0244465807302ba07240e78d6f11f6235c74e875f0f5e1edc4ad415d856e03a42f9815d11ae01441aa837909a224540168313163623140d988de82bb035c195843c81230adc0028489127e123c051804d1762097c04880ca818703a42f98489127e07340618931003a0cd43168bb5087e153446b88cb1bc2256c06b83270aae391a061c1cd01d217cc21b80c3119601cc08f88d719a23b5c19488c5113e237c0fc8372818710dc0e680e90be6122449f8bb1109e128415d895b11ae156c06b8327023e08cc76f40ab814e122449f89230bea118433f80c311de382c50881f318b602a446a861d12b224bc06b855b086e05744648195036e3b7c7398115039223e43f280ab1376257c20787b712c21d7c32f87f8836f0cac188895f0dc6244a0aec67f08c207cc30e82b7009a07c45c889c30de1030e0028489127e17d42308003001a0734061892f003a18b45da88d5026a035c19388c900e6047c21a8de10aae15bc0adcedf032a2562061c1cd000a122449f85f5000600342478469086e111c06188c900e6047c46a80ad118a23746ed821112be227c4ac411f839a035c193843c8187122449f81f10942257c25988d481570adc3228ed0814f000c05585f3010e242c05585f3010e25940bd80e9091224fc06180a71262033408c868f0066235c4ad8ed70712232a053c0c301d2021c2f98489127e10dc279815d119601cc0ad88d700a20d547cb890304fe047c76b862104960dcc0538dd512d2384c46f411f810e17cc76c811f039e23ea0adc4f3086e03a404385f302b63b5c76c837b11f607944ad415d886e) (ReplayFast.packedGroup 6 0x26cc3e288f680d715e46ed8dd91672248c18588e7051e02540c287871399017e383854080370b3c2f9852d0006006c061893711920734720892f0c4a016c4918d4b015a240413c885280b70c84147885280b30b3c2f9801d015a27c2019c43908b6061a00ec1bd06b238da00dc5f31192006c2f9801d11aa12342f980c3023e257c0e6832700da188c2598853125e09ac13c8515009e032c0508900803b006c24685f30a5a007406188d5127e24bc0e683270c4a0b54429881d051e212c4918ac91c8a156c4ac401d88b622d200dc5f30006122c49b400398d2001400181fb0006029c244893f0036007401980590be603a4066893080b3016400d803300a2007402d8005091224fc24785f508c207cc755892f11ce040450280a912b2135c4ae823114b60a4c0758913061a0512019c01d0036016c244893f00be17cc07480331262235c08c868f12b638fc76b403381d217cc00e801b126200cc465405f803a006c02d8005091224fc24785f511aa118406b832300b201cc0c98037125e017c50280a909c6135c4ae8231052603ac05e898d02150166296801d003624bc01988c8803b006c02d8489127e10dc00e80590be603a40358051119601cc27a803b00fa3b5c192808112b615cc049808d12ca2e5c0ec80bd0f9a27bc47b8393072225a446f87a30531024e0c0818d11d2373c46f40818be606643c28559178e1bec30f888f136a02f4143827b11f6323c481407d803a01642f988cb09ea01cc00d806b00a203a421b805b14ee0d6c03e895b047e3dc46ea896512d2027c46f407d80d601640748579003629dc00e85f3119600ec028805b033201f44b28bc9045a090447d896904d6209a03ec01d00b217cc465805b033201ac00d8a7701d20d6c6c286c50af235740398051086e0a4c07787cd0fd2121c03e896911be1e2406e86f301f22b32035c0590be6016c46b832300b6007402c85f31196235c0c980d7007610dc00d8489127e39cc47d806b12ca3a743af80811dae157c66b40818ebe064c3d4879d12b625a42ad898500ed01ae02c85f3003a232c01d843711ae035c73988fb00b6064c27a807301d20a4c1c380ef17363b5c3e689b50ab61b144f7883912b623dc7d0839112d21f5c46f40598036016c244893f0bea11840f9805906460c3419288d500a2244c4af86e314b629dc26f861c80b3006c244893f0bea07cc230801d00b601640e4800b0022073c46488f909ea01ac46a80511d56239c0c0807f12be02044ac808d12ba19fc50882ad172e096430e408d852603bc31087830a4902063c2824b0452257430f8aca80ff29dc6ba406b891224fc02c81cf11f2072400d85f503e6118402d806b12ba19fc50882ad0c3a086400f807f12b22e5c64186b709c21d7c3d1864d02da258445483931c4d01fe02c81c90036122449f806b12ba28442fa81f3039e23e4156821708c219fc30e805b003a23240c98011001610dc03b817715be257c41b81050e0a105c3fc865f12c101ae02d801d00b223240c984f50022005400585f50a5a006c149838701de2e6c4af87cd136a155c2ad8a7713de20e44ac88f71f420df41bf896112361e7c36085910e163a9c0828fff12c501660028489127e14b4234848f088e007421b800300b201ac03f88c912ba256401d821102c6237203fc489127e17d4230801b03e601ac0288eab00b214b400e843700b613cc464895911ce01cc01d82930ae606040b180bd11ba26d40da8299107225cc3af841b00f30f44489406b803a10dc46488d500e600dc06b843c80b3006c0028489127e17d40f98461003a016c00184f100b20144755806b11922574473807300760664508814b12be1e142ac86fb111e224444389b510da208c05e80b51e1609ac0ab815906f20bdc489406b891224fc2fa8461003607cc02c80511d5613c4296801d086e016c3c388c911ce01cc01d819902560a4c21e80bd12be034c4da835b0af2048441c80f91466244a02cc01d00b200ec01f88c280b3016c02bc09111a9007602b81cf03920164035801d0036013402d8489127e235c47d82ab00f2087c040895b1dae0c943c28559175623da02bc05901d201ac00e801b009a10dc02d8489127e123c46b807f06160c3419289151dae03e40f78fb914ee0914362808d0af22d3c0908d8904d60aac6c2896512b635740d280d3120623ec3af84f30dbe23a4052805712d611bc33b82ea80ff0074244893f00b201ac46b80e90036016c247807f11be241c40d88210fd62a9c03e895b011a098458f85731dae259428586210df101f61c8807d0b0e0644659407f891224fc00d804d0146016c0d8825f018e259447d807f0512194c1c78819156223da035c01d00360134244893f0146016c06b8323007e016403581c9039e23ec155808111ee207c5bf807712b62c7c58980cf11d205c4085811501da157c48a8fb91dad02061be8393072225a446f866501020922035c03f0646035c21b809102c610f44ad88df00da2c7c60b40598bea007600d804d000a122449f80a300b6000c2f9846103e608c4075801d11aa08f452d820f1d562574489895f11ce0c341e887830c422cac17b401d803607cc2f9804d091224fc051843700b6035c191803f003a256402c81c9039e23e415582190c5e29dc4ae895f09e6054a02ccb1f087a058c0368c1711b9)) (q (ReplayFast.packedGroup 6 0x9ac46481c911ba03641c88185196d023e00182cf000a003429581810b1e122c49f88bb11aa035c191805f1192064c11288f901da0b4c1be8393011e2582076c2cf000a003429580030302122c49f822511f20a4c2c7881d103626d441b8cb71f4223744b083c5011f1b043cf8df680bf14ac46a83230b1e122c167804d011e056428c824d068a038c46e891307220b4c40f8b7f021603b447381ad1cc2277c257805e812302d41678005001a14ac0308a770bea05f449180030302122c49f88bb025a24bc27381f30d361e1c04888d500a204ac107807f04d623240f082390476066414a81771202239c33c80991be216b407e87d510b2220c235896e8123001400182cf001a14ac0c0848b127e139c06b83230ab601dc5d380910fc2130c00c8fd282fb0b3c002800d0a56000c0c0848b117604b449781f3127e0d5c0478dbd11920084028817d11aa244c06b831102ea25644fc858f0f5a029c6c8871512c2258c29f87630cea06a4455881b05a60e7c1ce88dd11f206ec64441a98e7a1cec1f085a911ce06bc2f5417581ae001400182cf001a14ac0c0848b127e156c0ca8a31025f3b7c59387e0816b018453b800500060b3c006852b0302122c49f88bb0be61b142218d7b11f6073c05a8931025e2494144838f02c60d6c0b48ddf1b0a0dcc46f80d900f60b5c40e8817101e261c40c816781ce19444b5878912d1058e0e78003059e0014006852b0302110c36285f3091624fc45d88d7064602441b989f90b1e302407181591196064c112412f800a000c167800d0a560604245893f0be602d449884e70886018453b86c51af623ec0e788bb0d360dec0a0835706e6235c06b855b02c6232c293828b00e206545cd812f0622240c48a82fd12d61e5436f81d282c717cc0268167056a245410e8311174605c476f40b58be60b3c002800d0a56000c0c0844300c229dc3628d7b11f6073c245893f117601f405480c913ee129446583730a820a2c03880d3016a13040ca819911ae050449240b58f961f344c389ef01ce0b5c4b5838f16222492030c003059e0014006852b0302058c03085f512be18840cd88d5016a248c3c183250df20694444895913de163c47b837d071e0e4447c88dd0112374205ac8bb059e0014006852b0c42066c46a805103e6000c0c0848b127e139c1aa81371b7a232430781f712260c4c0d289591baa070446e8b1b00de03ac07988e7012e05d405a87cb0f9a1f3c41189ef11160bdc55988f6834b18840028003059e00342958181091624fc2ac87810dee223c444884b13de26cc00b87f080c3001400182cf001a14ac0c0848b127e139c2f98ed70c4201844928783064a1be4447888910fa27bc4b788f712060df41c7839111f6237c044829519e9018645d85f3059e0014006852b0c42066c46b805100060604245893f09ce01841aa88cb1f2e240c13f86790132067c1b98a2b1baa070446f8b1b12e601bc07580f3122a02dc47483130f960f747e4419f8c4215643c08b0d0ded066e0028003059e00342958181091624fc06b832b0abe1bf44478889109627bc3f88ac8830324dc2f9893882c70b3c002800d0a5622ec24581630bea24bc4af813d02de04d446a8a4711920e244ac4163800a122c49f82cf001a14ac45d85f31dae110c4988055151e1eec1b9878103022494192818711ae055c46582930332058c47d81d51af6066c365890312d23f746f841878aba03440cb82f083030b3c002800d11761eec1b9878100aa110c2f9848b127e14ac0c088d702ae379448b83551196237c47d8af701b2063c1cd81cf120637c40c2ccc705ad06061678005001a14ac45d832b0aba1edc37d88cb11220ad45bf89bd15fd05ee28c81bf010a0aac4e741778af20d6c02880f3159a2c6c29e853903520f3209bc2b5026d05be31a845b00aa1d5c4f3416d8ab61e1c0cb849882d31b142218a771af615e41ad87111b0a377c02885f30f261bcc07c81ef169e229403f85e50116180c7324163871e324c58b40ff8d22171437983ff02de09a438f80fe81430a7c0504159809a146404181b9158e346450d414186aa01442f986c514ee15e46c28b111aba1bcc735842712e504be1ab8ed914ee1b14221848b0be607ac14e8f9712ea22f434886030f2a2c441f98431085614bc25b81410115045e1d2812e814301440f580a11f122ad408b8aac82af190452081538a2a37820a2c05510ea00c455a413f8c8211542848026827b29043ab413786aa06f471b413588b618d428a8026825b27dc3ab412b8c6607cc1ad8daa824b0d1c07c857903821eb452b81030bd609b401185cd0d220fb40b2822b06020dc4134411f862a17fa08cc4ed1fe50126024813c822713b45f3411185723412060c52b0489019603280c0820b17cc08241098ede07f2083c48b0e8d02ce14380b282031e0c7c040fd8306275a013c055004d03be152813e81cf1dbc7f3406180c23332068c3311f29033e2958466819b122c58540cb800204da064c57b1c59031e2918834818b18ac73340ab88763932054c48b18f9029e2b88c2e814b122c527409f8afa321a049c59f18b9020628b899280fb17cc57c4073960e0252035c59d15e5006e2f9852d0006006c06980d701b2030c49b88c911ba23542458e41154616740d88d17009624fc497895906fa1894035895f0652) (q (ReplayFast.packedGroup 6 0x2140ed4007859e019c00282cf03f6122c45d800d0036002c01a869b059e14b400380b1006e00ec01c80c3127e02d40678a7706b615e421c8033090638ac2fa802b006200bc3628ddf028236140a28b1b1af6357446f89250ebe09ac0e382c1012a03fc18686df1229001e24588bb0a5a003400d80090016001c01a82cf000a028c49f8063016a15e402180cf0082030c53b813706b6083c49280bf200a17d446f890302d235c46c2839104fa0dcc47d82d7103a205c407898702ce08d2031c52d007a00fc06180cf0152018a030c6c10f4205aa021c439008500361678067091622ec030801b000e00d41678005001a24fc2958087014600dc01d803909de030c05a80cf027a290421c8a8f0bea3b546f18373089a00c4066830b064a2ad4492826b053a04ec064890311d21f5465a40cd8a56006c01d80cf1972208440d88370199033e49785f312610336295848b127e22ec00d800b006a04f45208439151e17d476a8de306e611343c080c9124a0a4c0cc80951f42237c4b486cb1bb90326295835502762bdc47489030cf220fa05ac08f0be6235a051c8c90be6232a04ac18d07220b62030c2cf00c2019e0018005001a14ac0c0406180ce018400d82cf000a003429580c3010e0ca43118cb910422a9c37c875f0f0232541b98958810f3b5c4af406780c2006c167805b0be60196002808f001a00f429580c280b7016c061803d11ad018600d806100ca31a424680a3000600d4033823101f60602033c00300b60602032c0670bea000c45c88cd091a118401f8065124d019e00185f301d222ec467848d007e04fc4944061810e019c03088bb000a006c167800d0a5604dc497895f12461884192878302b9021e03082cf010e023e00281fb11a9021e0308067003600fc0bc892e80cf018416780639176001400681350be9018645d801b001217cc04380e90886018409b815712ce24c4492810106fa0e3c67f88fa80c3021c2f9801b00c224c401f88d680c303a404385f3091622ec00d8a8f0a2a1eec06783730aae259c46b878106562eac65c405b810e17d200ec90104e623e200dc2cf0006001400688bb0a560604245893f00c2030c0e68063003a17d403388d5006624bc31284e700360a44047892300b60254048c017001e20144268a850821023e0e6852b059e376c056805991ba0364429401b859e0014006852b00c2030c00e88bb00c6000c0c085f500ce2354019892f0c4a0734464801b002e01640474067803a17d403182cf000a00342958061018607340018181091624fc45d80d70122232400d8067086a248c021805b0c4a24ba048c32705aa205c4c3881d100626d4295829110a6080c30f862503c624bc22d843913ee38ac4ac80e70426258c48086db1a65019e1678005001a14ac03080c3039a035c19382d5102e261c40f8b7f003a17d403180030302122c49f88bb1192006c722843512b2039c4b18043125e18945188853031605fc13c828511ba239c480809111f1010e53289f702a5007603182cf000a00342958061018607340018181091624fc45d85f30086377c46f80d9003a232c1488067124a0c8403eccb7198e241a033c2cf000a003429580c30be622ec0018181039a377c46f80d9003a232c14885790d8a122c49f869b06b2019c498862510a60c3c48a80f900fa25ac08483730b1e1eb40e081251842040c2e683ed086210b40b28117057d01f63ca826c80cf01bc245893f09de1b142f9852b019235cc1b98795031e25ac05e8b4301cd00762f9852b015224c4312805b124a049c00e891504d60c3c429404380060b3c002800d0a56060422186c50be6030c0e6848b127e22ec46b80d7064e0b5440e8817103626d44c3883700ce232c14884ef10a6187c312893100fa03244fb84a5094e0dcc2a0860b032a010c10980e701c6076c04b890312d623a404889251f4225a43c48ce6812310141dc81a1052e3c32033c1cd064e035c16a8817130e207c5bf85f3000a000c167800d0a560604245893f015224c4312885300b609ac13c8285124a240c47d8e4506e628c40738171031605fc4b588df1e2a23a2031c2cf000a00342958061018607340018181091624fc03185f512be0ca4311806711aa01cc49781a512b228ac0488291049e214c3af87830eea034c06c892312c223740e08b4109522a4a048c2cf000a003429580610186018c4af83290bea019c46a8073125e06944ac8623039a000c0c088bb1192006c0668017011f016c4914073800614ac0c0848b127e22ec22d84391c82014c52088c908fe093c288878112b1019e3118329039a000c1678005001a14ac0c088bb01ae066c429892f052209e414288c9120211e447c4063839a001400182cf001a14ac0c0848b127e22ec2f98ed708860ca4311808f11ae018c49881a506e6163c515806711960334551892500e6237a033c623065217cc0e6852b0522093c429877501a63f42031c5f30a56018c3af87830f0224946af837280c7188c19481cd091624fc295824f0df2232c447851500c6200c015820d00ce09ac4068924811f188c19481cd00060b3c002800d0a56060445d80d70336214c498829104f20a14465890308f223ea030c00500060b3c006852b0302122c49f88bb00c229dc05a85f503e605f4491809112b227e4047805106b604ac107807f1baa) (ReplayFast.packedGroup 6 0x2492013c48b117624fc01c80c3039a14b40158009000e009c2f9801b006624bc020803512460164051828d00b6256404f807d11b9016e24588bb127e00e406180270be600d4491805901460a3401580090a5a00cc4978041000e006c50781cd0af20664045822512c223e432e808e80b3009c2f98035124622ec01580070036283c01c80c3039a002429685790096146c0418077046e01944ac88dd12c206441c889070efe2b0a01ac48b117624fc01c80c3004e17cc01580090a5a00cc4978041000e006c50781cd0af20d646ed806118721eac431805f018a23744b0861512b2028c4b180d9031e2fd42c4876505aa09ac089881e804f122c45d8005127e00e406181cd005600242968579000e0b3c2fa8ddf12ca237c01380cb006a0364067892501460b54020828d1ffa207201cc02b001222ec00382cf000a00e42f9814b003500e645d852d000a17d44b286c506b615e401c82fe8057001400488bb000e0b3c043802b064a0ca418980590be6006c061862f1c1607cc02d890c80b3030c2fa88bb00a22594492891503de1342015c087091624fc00488bb000e00ac2f9801b0a5a015c497806d012a256428b89e90186248c0e6862700820164051828d09d22744048885280b3073400488bb00962a8c11b8058812b01b424588bb0be6002429680070036015c497893f0ab20254061406d800a122c45d85f3001214b4003801b00ae24bc49f82cf03e618bc705806d1246256428b8b09014223740518391007613a40c6806f11ee089440e88f9136a198412180bd04f62402050c051057205ec692406d8012122c45d8e0b0a5a015c497893f0ab2248c3c286fb111e224444489b5109621b44f785c311ee028c1c88d0111b900ae245893f0012001c29685f508863b5c4b28659004e033c01588f1039a189c02080950aae15644ad858f0a2e27a4732892500da028405184e913a2048c4038171154e17c43af8f7e814307346fc808511be23ec06c828110a502560208627039a368c4478889109627bc2ea8ac88057122c45d80090bea001c4b2802708ca033c32c852d000a025449280a10056256a050c00712ca122c49f88bb0ab21e1437d888f112222244da884b10da27bc2e188f711960e3c5a488fa812b122c45d80510c7624fc65784d1026e0d5409d8af706e6078c0f780a3180223a448184e5122a23ec04b83dd030609c412e8b3e8057163c28b802b187e1f740508aae811f166c360879d1bea1cbc38583af0db61c6a045c1990efe0e4c16c40658cba1b0403240838f52325203bc04b01ba06c40418b5a80cb1e7438580638c2a1aca02fc1bd1a41016e028834306f2086c15681e080af29046f9403981f218dc6c28ddf0af219642218051180203041bc8acd01161ac474340358cb2110c36286371ab6012c083402b80a218ec32c848b1612145c732808b03aa0ab46758aa91bad009e52080a48013122c45d8007059e00242f9852d004e24fc00d80c3011e01940e6832701ae0b5440e89b5006a033c2598087141e00e4051817509d225643d489f90b1e145c43185f1124605c411289eb11f200ac4804039859e22ec00485f3011e009c0618007003601940e6832701ae00d406784b3010e0b5440d8837103e1fb45bf852d0072248c02b89590f5227e46698f2d158e23e40b881ad11ba0e3c140810b11ce01ec2098155026500e616788bb001217cc04780270186001c00d8065039a0c9c06b8035019e12cc04382d5103e2dfc4318d21040a256201ac52d0be610e4316851313a637840518557148e056a018c45b0c8500ae3308242804f0b3c05a8009091622ec29680070036002c0678005127e17cc06b803f004e248c1918031010e00ac0518175032625641128cf111f100ae31781f30a5a17cc28d802b0aae156c02f8958806317cc01389230646122c45d852d000e006c00580cf007e035c317893f03e6157c0c389590a2e00ac01c80a280570c8c15c804d049a08640e48ede804f122c45d852d000e006c00580cf007e035c317893f03e617cc00680870656157c01380a302ea13a44ac85170f5e34f455588f91202073c038809904e214a2013c2b7009a3434578821911ba25640e4818b1dbd006e2f9895c801b18bc6db400b8c5e116c28980268013001400382cf0a5a17d4221896511ae196406b800b00b6030c0e6832705aa207c5bf8009019e12cc04386c50c6e182c0ed800d014605d4015895a801b001c4b28e43018e249403b83728013030c19381cd01ae22ec16780050012029477380a30aae391c1b9400b8bea001c4b2865911ae122c45d852d000a110c167863b0062021c362800b0fb235ec30580a3019e23ec00d803702c60dcc49281750f560c4470e800d122900c606b848b0a5a17d449f800712ca0cac01880cf007e157c01a80a302ea256c65789250073064c0978dc2806b035c245800712ca196422188bb0a362d245dd8df911f6249446f81cf03123b7a018c32b01ae22ec29685f5000e259432c80a50a263b9c2ab853306e602ac0e482d510422a9c37d80d10ebe361c492402b9812075c071401b8f523a3428b8d58801b0adc3d583571dd207bc7dc86990042007c1f5826303d1002e0268a770d8a110c24586590572146c25e86b71bf21e4434c80e31d5a397c3848ad0801310e428a80a50cb214bc2998c4d096e)))) (q (q (ReplayFast.packedGroup 6 0x10e296843901a21bf44ac861f00ed01063138078802700f4245893f000e00a402e8043098a01040678013010e0cbc040862711aa01e62af82f91b45004e00380290082033c245893f007a010c26484c5097e22ec296807500ba1b2400988d50af2046c1a981711c921d7c032895d0cea19e404e896312020c54754891280cb1b24724875f141e027c06287111226258c08283151891004e00380290082033c245893f007a010c26484c5097e01d402e832d0026006c00a8959032e032c2ad886f04c9005600380290a5a1b2401e807500ba27e4032807880270cb4003848b005214b43648041019e24fc01e8043098a12fc02e8625002a0274065877d12b225842c7806d11f2072c10688050ffe21344e58475086a004c11a839513f2051c46e409d8c4a1aa451f8881003231da00ac00700520174245893f007a010c33a89630082033c312832d099212fc3af8793147e256400a8cba8083122c49f803d0086132425f8673000e22ec014852d00ea017422d843900822354196809d010e299432189f712ba120c33a802301432c3c4b1409d800e00a402e88bb013a25640cb878501a21574742409d8a5a10e45238de71c56257430f845e808300f4003802900ea22ec00280810066021a01ec1ff000e22ec014852d00ea0174020803d013a24bc72088d48087122c002893f000e22ec014852d00ea017402188d50102021c36480330af2046c1a980cf02e239243af80a10036283c746809f018a1c444ac891312c6041418a80da81431b242bc83531c921d7c08d817101be1894273897111022a140508315122603e432b8c9f014637c405d89010802258a050ca3f0ad629c2040c48b127e001c014852d00ea0174197801112ba1e0c3118d3f00e6139c0674011865e001c24588bb005214b406f893f00ea017402b80cf0c4e020437c888f136a200c425820d002200644d98ac912b2155c05080a309d21042040c0070052122c45d852d00ae033c313893f00ba1d7c3c2877912b22584515858f1afa318432e86cf0102028c46e873902e213a403783c10246072c47c4043800e00a4296807500ba0cb4021875f0196256406680870f061db43bc801b12c6258432e8d1b0152024c067861f11ba157c22286fc819b001c24588bb005214b402e832d0086032c4ac858f0ebe24fc03a86c900ce27e4067806512ba1df431284e712c21a8c43d8989041a072c03688f880cb145c507806504a6258436d876712c5032e00388bb005214b403a805d0f0e1e143b9877f0036021c4b189610062283c4dc8a2f019e138c28d88dd0ab6028c06a8d0e80870cb4245893f000e22ec014852d00ea0174021801b008e24bc21c89d30062379c05180870aae291c37d8959019304644484047865a122c49f8007005214b403a805d00f2256427281970ab6018c402883b112222bc20d80d1078e021c3648a0f020a011c10180c70e76043c4b182f30f22244c19d870c818f16a42d589630cfa1e443ae4047800e122c014893f00c622440688087141e156c0cb84e5065a005400c804704ee099205fc20d002a0994261897a80f30cb400380290a5a01d402e8079018e2014448820d0df2072c04388f90d92198405f40c7865a01e4245893f000e00a45bf884d018e021c2af8ac9003234e2063c32d00f2145c00380290a5a163c03a86c9141e011c3d489f904a617c40828171134901e628b8007005214b42c7807500ba187c31380870d921ea44fc82530be2179c36d810502e216a4624896280c721b44268b7f065a13940cb855b1a3e176c00b8e78808f001c014852d0d920cb403a805d002a072c47c866100c625640cb8a0280870cb4245893f000e00a4296807500ba010c067862502da139c4b88959147e34fc440887710fa004400c8087109a2a144c3883908ea1b244fc84c3098e1244023896301461e4c4ef8e4902e206b419d841b00f2239a021c48b127e001c45d80290a5a01d422d8439008625c4352862309c6350c0434043800e122c45d80290a5a10e403a845b127e01744408a850086187c3118039010e028c3648d4313ee32dc2528def11b9010e43d888b131222045428007117600a4296843900ea116c196820d0df2004404380431a86028c2718efc81830d4404740bf941e018a050c58f0a2e012c05040b58d921eac0b540b187560542055c0ab0c2a07741588bf4815b1b2470b40ab8d9239bc29a87148153163c28b865d0d9e26aa052c34f19a902860df8d7d13c600b43578b8c813f1b24507810c812b1b2476640918d920d4474640638a2e1ea40318252811f07cc2c6408b809a146c4d884b51ced020e367857906a61e74724407d8cba166c4d440538696014a03bca471c5501b61e08df680cf116c21c8c9680c30d4453b870c80bf0774522405b856a013410e402d8b1e122c0df8c950096146408e85e9005a00bc07985cd0e961d2430e404f88b610e45238511009e11fa02cc0df069606f409381371c6e3764157853303ba2a0a029c06b029100e622d8439009e14542404007800e0ff4295890b0be6242201ac04308ae14b2019c5f300a600cc22d8a4114ca279a015c6e91c5d009e5238756801301341534007859e019c167800503f6002445d82cf0072030c0138321000e17cc0568922800f009c01c80c3064200ac004852d0af2001c2fa89650196) (ReplayFast.packedGroup 6 0x188400989590032235406f8051069e28ac2d18dd51bb2048405188dd02e203e403780148033001c0148783004a033c007848b127e00fc00c4025801e001c01480110186122c002893f117614b403a805d027a009c09a816f11aa256405185570085005e007800700520044061848b000a24fc45d852d00ea017400b88d5004a24bc013813502de04b44ac80a30aae021c3c38043823222440684025800e00a402e801711aa003c03a848b1176004406181f3127e00fc2738019010e29dc1a8821d042e009402681d1014623e40c98b170f961f544c38883006201044b0877d1d0501060038351091629dc014852d0d9224fc03a805d014e256407389630db61e2403040318ce619d405040238db6258a00cc4e70abe1e0c4e3862119ba13145864017801e001c03a848b117600a400880c303e614b402e80df027a01441a7812b019e087456080870c3e07443c188f90026256451585a31bb20484051817101f201c400ac91306320232009c48b127e139c0cf8559098a03da007c00700520044061807500ba22ec135800f00a20d3c0528ac112ba074414488f8801f09ac0038075117600a400880c303e614b402e88d5001e2574149828904fa028c47c8901026a01340b08ff703a202143e982150492128c252835105c20b7c629400f84d6001c01480110186122c49f88bb0a5a01d402e862f0016033c01f8013010e157c19880150df6223c44889b510962dfc01180a30326045400b800f0031008e31781f3009a022c072890104de23e200cc4e916a500563af876d17ea19f44b1401381820f24051828711f10046245893f000e22ec014852d00ea017401e801104d60a3c146828104ea006c05188f91202274c042851b0cc234b473b80cf048625fc0b8804b0c3e18ac3af88d5010e0cb42af86f9111e22444258b7f01722b22008c03d0916001449f8007117600a4296807500ba0044364801511aa00cc2bc811b06a6033c0b88e490ebe004c04a86e50f26257405189630c4a02ea009c011000e122c45d80290a5a1b2403a805d002a23542bc83531c92046c0b880050066033c009840b127e256400c895d0c4a04244b186db0f121c444b086130ca223e40118315122603e432b8307193e0b1c20181c7026216740448c2c8047001c02e80290022122c45d852d0d9201d400a88d50af20d4c7248005127e046c0b8801912ba00cc06786250212258c3c4896109ca1d7c06f8013007a008c01884c50082107441c880310961d42020c37d0e460bbc2ec81c918f500c63538a7111021c8c6e4402382e216b426488e714e206741cc88dc8033031403285ab12c50056008803d091624fc003802900ea01741968023019e006400d8015006225644358869032e032c272855b10962b7c0238115098a382200cc0070052008c067832d007a122c49f805d0c4a010c00c8959032e02fc03188048033010c00380290046033c312869b00820cb4245852d00221b24009864d007a07fc205893f00ba163c4fc804911f201cc10681c90032019c29e84af00da23741df887f029a053c16181a3026101b6273818900da29c41be83991b362582036c4e7098a19d423a896310961e4c41c806d1cc62582033c007091600a4296858f127e01740a388dd196e019c0514073800e0174014804911f2122c296858f0086008c067893f09ce189402080130c9a00f44028807109a220c7ea84cd098a01dc23a80a3086a019e28c8aea8093001c014852d0b1e010c01180cf0c4a0cb400886c90026193401e805d0ca2072c4b0820d0f3e1ce4049880306fa237441c81890839010e00380290046033c312832d0a5a004436480130c9a00f403a805d0ebe032c3be895912c2163c4fc8739012601b472488dd11f20b7c06a807b0396302421a8c648083001c0148023019e0cb4245852d00221b2401e893f00ba1f3c3ea89811312220c4dd803112ba1894273820d16f200640e5896301e211d447c8959098a163c3c986a700da1df44b04031800e00a401180cf065a004401e848b127e017400a8959032e032c272855b1c52011a011c32d000e122c45d80290a5a0044364803d127e01d402e845b0872019c01a8a6513ee00c46a189590146120c086895d094a065c06580231226150408f80e11202237465b87cb136a261c41c80e70836258c0828d328023004c32680070052017445d8087065e004446a802d125e01240218aa70faa1f940248007091622ec014852d08720cbc01e893f00ea0174651804111ba187c311859d0072006c051851303262c5c56788f88093001c24588bb005214b421c832f127e01d402e809c8083001c24580290a5a10e4197803d127e017465181df00f22372016c48b127e189c2af80410dfa12ec4478049100600640a14011805a001c0148087065e00f4245893f0a5a01d402e801112ba1e0c31180730df2033c44784e710fa3f52016c0070052021c197803d03fe122c49f88bb0a5a01d402e84c50102235406f801112ba1e0c311824f00e61be405180cf0c92223c0578b4712b2155c0164081891624fc262832f0026193401e8007117600a4296807500ba01044978439010202762ab855d1bce25644ae804f0f06093c0514081800e122c45d80290a5a10e449f84cd097e0174021888f112226d45bf8ca311ba01dc03cc0a30a2a37e203bc193167d)) (q (ReplayFast.packedGroup 6 0xfc47c8011063e244c71783031e22239c48d890107b6088c1c5867901360d8412b8815105d0046003802900ba001445d852d0012248c02c88d506ca237437e889116fe269c389817312b2239c28c8b12801f001c014805d000a22ec29680091246002c051805911aa0d9446e8075007a0ccc00a892f13a6013c01c895d12b2187c2ae87811f5e1c4a005c48b127e001c45d80290a5a01d402e800f11aa0044009892f0872002c0618333049e006c6f38557148e1bec4ac888f112213b40ca89b510da39d2005c00700520174009892f0022003c46a80370012248c2458005127e22ec29680750692002c013816f0c6a01544ae89590aae07b40ca80fd120237c447382fd0f9e258c44586fb063e00ac48940138022001c014805d001e235401b80091246122c49f88bb0a5a01d4274855f002a0114061801b03e60d246238db900fa07240e8802101de258447c890100e2026405b87cd0f9e272c44586fb063e244c009891b071a2f0a009c3e3058e3e9a008c0070052017400788d5006e0024491848b127e22ec29680750ebe00444ae84ef0f021dd43b4895912c2258c2c786cf07760edc47c87390e6601c432687171236004c067855f0c42005406181f30692005c18f891307de1ba452a842d170a0a740b881bb11ce2404594812911b9005e310855f09de3f5c37e84c51b5a223a00ac3330059004e3af8007091622ec014852d00ba003c46a801112ba1dd44b086cf0f0225642c7800912460edc39c84ad077623e4038893f09de00dc03a8027148e38ac72c80c30c3e05c41998dea80231d7c003805d0052002449188bb0a5a01d403e89610ec21ddc4b189590cfa38740618333005a24bc21c8a471bcd003e003805d0052002449188bb0a5a01d42a48959001e1e043bb801b00fa2582007c48b127e001c45d80290a5a01d402e800f125e04f402b813901862574489831d049d003e003802900ba0024491848b117614b42a489590696037c002893f0076156407e88e7034e04ec6ec80510a66030c0298ded031e2372004c48b127e001c45d80290a5a01d402e80110186003c009801b0c5e002c0678015002e021c01189590152258400480a30076006415e88f9072e009446a80df00a22c2451589fb11ba048447380f9012e244c18c80b2804b157c1988193107a1bea00cc0070052122c45d80750a5a004406180130036002c067805d001e005400b80870046256400480a3007624fc274830b069e23542af81930df6223c44889b516fe30ea004c52d0c5e02a44b0851703e60134047808b0f7e0024072830b1202235447388f90abe0f541cb80188047001c0148017010e01d4009801b001e0044061848b127e017445d802512c2008c051808f0f7e044419b88d512c6244c0cb85ab1601008e003805d005200944b0802311f2005c043848b117601d429680110186004c00d800b019e156449f84e5002a003c0cc803b023203f458b889111ce1f5437d89bb06323abc785891312c616a433e878b08063952012c00700ba00a401188f9002e021c24588bb00ea14b400880c30026006c00580cf0ab224fc2728015001e0e5c012808f0146066401d811901fa01c441d889111ce2f3420e80d10b120c6446a88dd1226037c02880f4804b0c2c1a786fb11aa222c0cb89948047001c0148017010e122c45d80750a5a004406180130036002c0678559002a18bc00781f3127e039415e804d0616028c06486fa803310544e086fa802f00540038029091622ec03a852d0022030c009801b0016033c317800f127e017436480c101220f241a880a312b223e4274819900762c5c3ea89b5137620e400b8961177e0f1c08280c71eda1c4200bc3510d92020c3ce88d500c204140124015800e01d401480110186004c00d862f0a5a017400b80870d92005200bc7850ef225640548960802b1d7c00380750052004c00d8011018614b402e809100c2256436d877312c5004e00380290022030c296807500ba004c04386c9002a1d7c3b8802300c100560038029091622ec2968011018601d40098087025a033c02e893f001e005446a803f06a21b2400c80a3032600bc00b88f9162e1f440124017805e001c014805d091622ec03a852d127e0044061800f0026021c00a88d50032028c0c9812d019e139c00b81d1052a240433c8f9b01321f2c3ea89b51026261c441883904ae0104352841904422584326837d0732091c04488dc805f001c01480190146122c45d852d0022030c03a8013010e04b4067805d127e003c00a88d5007e0d4453b86c9078e041438885570a6a27e44ac811901fa228445788e70082258412a88f903a22e1c7604019800e00a402e848b117601d4296893f0022030c0078013010e005446a83510d92005c02682ab053e23e44808019005e00941e3810507aa0f3c4738b87122500be245893f000e017401480170022030c14f89010cf20aac47c88bb0a5a01d40098087025a033c273800f107220cc43e89870d4a01043288960804b106c20c8317072a0e0448988dd123603840584019832e093428c8958802b0d4453b86c903e6014403f8579023611640e88d5d0e2a05c4075802f01e623e436d81050ebe00c447389630b621cf445789870fea20cc0af8419012e0e54051866f11b9004e00780070052004406188bb0a5a01743c18025019e) (q (ReplayFast.packedGroup 5 0x248c245893f117614b43bb84ed0032005c448886d003e23540ca8edb0bb6258c2d487990cfa3a7c3078bf4803f001c014800d010e1ddc00a80a300ea004c00d800b00ba0024491848b127e22ec29680571c16033c0618ded0506063c47c806b11b900662ac855d125e015c46a40178dee1bec100861f0616030c15e8db911f203bc1388900802b001c03a80290026006c006808700ba0024491848b000a24fc45d852d06ca016468a8a9b11ba23540618959031616242ae83330eee3702009c00700520034043800b00ba0024491848b000a24fc45d852d00ea1dd400880a306ca016400788dd11aa25640c585890aba2664434886711162cc437b869d0e4900461358291051609fc06188f9120207cc1a483e7076607445f8801f05ca1834133400f9b06070c00e88f9145a0a1402680c2801b002c003805d00520024491848b127e22ec296807500d2256400687950f421eac4b1896112ba16ac27580e7115e21b400780a305220a2c06188f903e629dc5f8400f86ca17b446e88d50316112a006c00700ba00a40048923069a22ec29686c9001601d40028e490a6a003400a800f12c1003629686c9069a392429a826b03e6003453b80611c02257410e861512ea0072007c00700520174002848b117601d400489230016003c4b1852d00d225643b2893f0b561b241a68e490aae05ac46a80c3002e257414880e7014622bc1b2886d0bae2372007c52d0d920d34724853500d209ac24586db001e38ec38680c3002a2574306827907d224047a585c68017001c02e80290012248c2458005127e22ec29680750016021c3648069069a256400880c3002e257400989630db61e540b58e490e1a35cc46a85350c1a033c00a896107d21dec2e383bd07ea38e4051875b1cde06ac38c81dd075210b200ac34d0d920eec1db805e8027001c014805d00ea122c45d852d0012248c005808700d22564002893f0022005c4ae84eb01860d3436485ab002a23540738013115e24bc436845b087200d46b989f71a86028c3d084a5032a25842a0844b01c2237200bc34d0d921eac0568a0f015638ea00ac00700520044061805d00ea122c45d852d0012248c005808700d22564002893f016a00cc4ae80cf002718940844011800e00a402e8075091622ec29680091246002c043806912b20d34364893f03e600340968a7712ba033c5f8805b09ce23e405180710076003c4b180e7115a26d405e8171032a046c46a400f8db61e54030400b800e017401480091246122c002893f117614b403a800b01460d9402c88dd11aa003c06181f31a2a0d2415a805b026a01344ae861f0c1e183406783e70abe) (ReplayFast.packedGroup 3 0x614ac00385f300020012001c0010005001e00080068007000c4594007800622c2002c8b70007000c00280070a563d12003c00303020016002848b1176001c02e8075005214b449f80091246002c006808700262584367807d076e257400880a306ca016400788dd11aa25640c5855d09d61e0400a878f12c6039c4328eda802b166c1dd8739003a23e425384b51cbe0a1406140138016001c02e80290012248c03a801300360054051801712b2145c3d78d3d11f20a0c13880c31556240200bc0070052005405180750026006c38e800d010e002c135805d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36777 : (runProg 6 (evenMask 217) (s36777,get4 s36777 0) p36777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1829 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3939 := (m.shareC 16 0 56 0 (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4497 := (m.outerC [7, 11, 42] (by decide))
  have Z4681 := (m.outerC [7, 41, 49] (by decide))
  have Z4682 := (m.outerC [7, 41, 50] (by decide))
  have Z4688 := (m.outerC [7, 42, 49] (by decide))
  have Z4689 := (m.outerC [7, 42, 50] (by decide))
  have Z4874 := (m.outerC [11, 37, 49] (by decide))
  have Z4875 := (m.outerC [11, 37, 50] (by decide))
  have Z4891 := (m.outerC [11, 41, 49] (by decide))
  have Z4892 := (m.outerC [11, 41, 50] (by decide))
  have Z4898 := (m.outerC [11, 42, 49] (by decide))
  have Z4899 := (m.outerC [11, 42, 50] (by decide))
  have Z5081 := (m.outerC [13, 41, 49] (by decide))
  have Z5082 := (m.outerC [13, 41, 50] (by decide))
  have Z5088 := (m.outerC [13, 42, 49] (by decide))
  have Z5089 := (m.outerC [13, 42, 50] (by decide))
  have Z5252 := (m.outerC [14, 41, 49] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5255 := (m.outerC [14, 41, 59] (by decide))
  have Z5259 := (m.outerC [14, 42, 49] (by decide))
  have Z5260 := (m.outerC [14, 42, 50] (by decide))
  have Z5405 := (m.outerC [19, 41, 49] (by decide))
  have Z5406 := (m.outerC [19, 41, 50] (by decide))
  have Z5412 := (m.outerC [19, 42, 49] (by decide))
  have Z5413 := (m.outerC [19, 42, 50] (by decide))
  have Z5541 := (m.outerC [21, 41, 49] (by decide))
  have Z5542 := (m.outerC [21, 41, 50] (by decide))
  have Z5544 := (m.outerC [21, 41, 59] (by decide))
  have Z5548 := (m.outerC [21, 42, 49] (by decide))
  have Z5549 := (m.outerC [21, 42, 50] (by decide))
  have Z5661 := (m.outerC [22, 41, 49] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5668 := (m.outerC [22, 42, 49] (by decide))
  have Z5669 := (m.outerC [22, 42, 50] (by decide))
  have Z5766 := (m.outerC [25, 41, 49] (by decide))
  have Z5767 := (m.outerC [25, 41, 50] (by decide))
  have Z5773 := (m.outerC [25, 42, 49] (by decide))
  have Z5774 := (m.outerC [25, 42, 50] (by decide))
  have Z5817 := (m.outerC [26, 31, 42] (by decide))
  have Z5857 := (m.outerC [26, 41, 49] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5864 := (m.outerC [26, 42, 49] (by decide))
  have Z5865 := (m.outerC [26, 42, 50] (by decide))
  have Z5935 := (m.outerC [28, 41, 49] (by decide))
  have Z5936 := (m.outerC [28, 41, 50] (by decide))
  have Z5942 := (m.outerC [28, 42, 49] (by decide))
  have Z5943 := (m.outerC [28, 42, 50] (by decide))
  have Z6001 := (m.outerC [31, 41, 49] (by decide))
  have Z6002 := (m.outerC [31, 41, 50] (by decide))
  have Z6008 := (m.outerC [31, 42, 49] (by decide))
  have Z6009 := (m.outerC [31, 42, 50] (by decide))
  have Z6039 := (m.outerC [35, 37, 49] (by decide))
  have Z6040 := (m.outerC [35, 37, 50] (by decide))
  have Z6056 := (m.outerC [35, 41, 49] (by decide))
  have Z6057 := (m.outerC [35, 41, 50] (by decide))
  have Z6063 := (m.outerC [35, 42, 49] (by decide))
  have Z6064 := (m.outerC [35, 42, 50] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6172 := (m.outerC [41, 42, 49] (by decide))
  have Z6178 := (m.outerC [41, 47, 49] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6185 := (m.outerC [41, 49, 55] (by decide))
  have Z6186 := (m.outerC [41, 49, 59] (by decide))
  have Z6187 := (m.outerC [41, 49, 61] (by decide))
  have Z6188 := (m.outerC [41, 49, 62] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
  have Z6191 := (m.outerC [41, 50, 61] (by decide))
  have Z6192 := (m.outerC [41, 50, 62] (by decide))
  have Z6199 := (m.outerC [42, 47, 49] (by decide))
  have Z6200 := (m.outerC [42, 47, 50] (by decide))
  have Z6206 := (m.outerC [42, 49, 55] (by decide))
  have Z6207 := (m.outerC [42, 49, 59] (by decide))
  have Z6208 := (m.outerC [42, 49, 61] (by decide))
  have Z6209 := (m.outerC [42, 49, 62] (by decide))
  have Z6210 := (m.outerC [42, 50, 55] (by decide))
  have Z6211 := (m.outerC [42, 50, 59] (by decide))
  have Z6212 := (m.outerC [42, 50, 61] (by decide))
  have Z6213 := (m.outerC [42, 50, 62] (by decide))
  intro h3 h5 h9 h45 h53 h57 h69 h73 h81 h109 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u42 := (R u57 (R u41 Z2088 41) 57)
  have u43 := (R u57 (R u41 Z2092 41) 57)
  have u49 := Z2488
  have u113 := Z2489
  have u50 := (R u57 (R u49 Z2492 49) 57)
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u58 := (R u57 (R u49 (R u41 Z2901 41) 49) 57)
  have u59 := (R u57 (R u49 (R u41 Z2907 41) 49) 57)
  have u61 := (R u57 (R u49 (R u41 Z2910 41) 49) 57)
  have u25 := (R u57 (R u49 (R u41 Z2913 41) 49) 57)
  have u33 := Z3893
  have u97 := Z3894
  have u17 := (R u57 Z3939 57)
  have good : Claims4 f s36777 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1007,Z1616,(R u113 Z2554 113)⟩,⟨⟨Z287,Z3831,Z287,Z287⟩,Z1212,Z1886,Z2820⟩,⟨⟨Z556,(R (R Z5668 u43 43) u50 50),Z556,Z556⟩,Z1407,Z2049,(R Z3078 u58 58)⟩,⟨Z785,Z1521,Z2275,Z3281⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1042,Z1668,Z2645⟩,⟨⟨Z332,Z3878,Z332,Z332⟩,Z1234,Z1950,Z2862⟩,⟨⟨Z615,(R (R Z6002 u42 42) u51 51),Z615,Z615⟩,Z1424,Z2075,Z3173⟩,⟨Z806,Z1539,Z2375,Z3303⟩⟩,⟨⟨⟨Z157,Z3642,Z157,Z157⟩,Z1143,Z1772,Z2670⟩,⟨⟨Z393,(R (R (R Z4458 u3 3) u43 43) u51 51),Z393,Z393⟩,Z1251,(R u37 Z1981 37),Z2984⟩,⟨⟨Z711,(R (R Z6145 u43 43) u51 51),Z711,Z711⟩,Z1446,Z2169,(R Z3235 u61 61)⟩,⟨Z822,Z1563,Z2426,Z3336⟩⟩,⟨⟨⟨Z184,Z3742,Z184,Z184⟩,Z1187,Z1829,Z2776⟩,⟨⟨Z504,(R (R Z5252 u42 42) u50 50),Z504,Z504⟩,Z1346,Z2028,Z3033⟩,⟨⟨Z756,(R (R Z6208 u43 43) u50 50),Z756,Z756⟩,(R (R Z1488 u25 25) u61 61),(R (R Z2246 u42 42) u43 43),Z3265⟩,⟨(R Z934 u81 81),Z1591,Z2477,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1013,Z1622,(R u113 Z2558 113)⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,Z1216,(R u37 Z1892 37),Z2830⟩,⟨⟨Z565,(R (R Z5773 u43 43) u50 50),Z565,Z565⟩,Z1411,Z2063,Z3097⟩,⟨Z789,Z1526,Z2345,Z3291⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1672,(R (R Z2650 u50 50) u51 51)⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,Z1238,(R u101 Z1954 101),Z2866⟩,⟨⟨Z621,(R Z6040 u51 51),Z621,Z621⟩,Z1428,Z2082,(R (R Z3181 u58 58) u61 61)⟩,⟨Z810,Z1550,Z2382,Z3307⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,Z1147,(R Z1781 u97 97),Z2679⟩,⟨⟨Z401,(R (R Z4688 u43 43) u50 50),Z401,Z401⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u37 Z1991 37),Z2988⟩,⟨⟨Z720,(R (R Z6185 u42 42) u50 50),Z720,Z720⟩,Z1450,(R u105 Z2207 105),Z3243⟩,⟨Z883,Z1573,(R Z2431 u109 109),Z3390⟩⟩,⟨⟨⟨Z192,Z3760,Z192,Z192⟩,Z1200,Z1837,Z2780⟩,⟨⟨(R Z510 u73 73),(R (R Z5260 u43 43) u51 51),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1356,Z2037,Z3043⟩,⟨⟨Z773,(R (R Z6212 u43 43) u51 51),Z773,Z773⟩,Z1504,Z2257,Z3269⟩,⟨Z967,Z1602,Z2483,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3534,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1024,Z1641,(R u113 Z2604 113)⟩,⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u37 Z1925 37),(R Z2834 u117 117)⟩,⟨⟨Z589,(R (R Z5858 u42 42) u51 51),Z589,Z589⟩,Z1416,Z2067,Z3102⟩,⟨Z793,Z1531,Z2367,Z3295⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1117,Z1676,Z2662⟩,⟨⟨Z353,(R (R Z4197 u42 42) u50 50),Z353,Z353⟩,Z1242,(R u101 Z1958 101),Z2886⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R Z6064 u43 43) u51 51),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1432,(R u105 Z2145 105),Z3206⟩,⟨Z814,Z1555,Z2402,Z3314⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,Z1163,Z1815,Z2749⟩,⟨⟨Z405,(R (R Z4891 u42 42) u50 50),Z405,Z405⟩,(R (R Z1329 u25 25) u58 58),(R u101 Z2004 101),Z2992⟩,⟨⟨Z729,(R (R Z6189 u42 42) u51 51),Z729,Z729⟩,Z1454,(R u105 Z2211 105),Z3248⟩,⟨Z920,Z1578,Z2436,Z3395⟩⟩,⟨⟨⟨Z259,Z3764,Z259,Z259⟩,Z1204,Z1858,(R Z2785 u117 117)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R Z5413 u43 43) u51 51),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,Z1360,Z2041,(R Z3048 u121 121)⟩,⟨Z777,Z1509,Z2261,Z3273⟩,⟨Z971,Z1606,Z2487,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,Z1649,(R u113 Z2616 113)⟩,⟨⟨Z310,Z3874,Z310,Z310⟩,Z1230,(R u37 Z1931 37),(R Z2839 u117 117)⟩,⟨⟨Z610,(R (R Z5936 u42 42) u51 51),Z610,Z610⟩,Z1420,Z2071,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z797,Z1535,Z2371,Z3299⟩⟩,⟨⟨⟨Z153,Z3617,Z153,Z153⟩,Z1133,Z1768,Z2666⟩,⟨⟨Z377,(R (R Z4433 u3 3) u50 50),Z377,Z377⟩,Z1246,Z1977,Z2890⟩,⟨⟨Z704,(R (R Z6109 u43 43) u51 51),Z704,Z704⟩,Z1442,(R u105 Z2150 105),Z3210⟩,⟨Z818,Z1559,Z2416,Z3332⟩⟩,⟨⟨⟨Z180,Z3680,Z180,Z180⟩,Z1173,Z1819,Z2772⟩,⟨⟨Z476,(R (R Z5081 u42 42) u50 50),Z476,Z476⟩,(R Z1333 u58 58),(R u101 Z2014 101),(R Z2997 u121 121)⟩,⟨⟨Z744,(R (R Z6199 u43 43) u50 50),Z744,Z744⟩,Z1458,Z2240,Z3258⟩,⟨Z927,Z1582,Z2459,Z3430⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,Z1208,Z1862,Z2797⟩,⟨⟨Z546,(R (R Z5548 u43 43) u50 50),Z546,Z546⟩,(R (R Z1384 u25 25) u59 59),Z2045,(R (R Z3074 u58 58) u59 59)⟩,⟨Z781,Z1513,Z2265,Z3277⟩,⟨Z981,Z1612,(R u113 Z2550 113),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3512,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z1010,Z1617,(R u113 Z2555 113)⟩,⟨⟨Z288,Z3832,Z288,Z288⟩,Z1213,Z1887,Z2821⟩,⟨⟨Z557,(R (R Z5669 u43 43) u51 51),Z557,Z557⟩,Z1408,Z2050,Z3084⟩,⟨Z786,Z1522,Z2329,Z3282⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,Z1669,Z2646⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,Z1235,(R u101 Z1951 101),Z2863⟩,⟨⟨Z616,(R (R Z6008 u43 43) u50 50),Z616,Z616⟩,Z1425,Z2076,Z3178⟩,⟨Z807,Z1546,(R Z2377 u109 109),Z3304⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,Z1144,Z1774,Z2671⟩,⟨⟨Z396,(R Z4497 u43 43),Z396,Z396⟩,Z1252,(R u37 Z1988 37),Z2985⟩,⟨⟨Z713,(R (R (R Z6172 u42 42) u43 43) u50 50),Z713,Z713⟩,Z1447,(R u105 Z2197 105),(R Z3236 u59 59)⟩,⟨Z823,Z1564,Z2427,Z3337⟩⟩,⟨⟨⟨Z185,Z3745,Z185,Z185⟩,Z1195,Z1830,Z2777⟩,⟨⟨(R Z506 u73 73),(R (R Z5253 u42 42) u51 51),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1347,Z2030,Z3034⟩,⟨⟨Z759,(R (R Z6209 u43 43) u50 50),Z759,Z759⟩,Z1495,Z2254,Z3266⟩,⟨Z936,Z1599,Z2480,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1014,Z1625,Z2574⟩,⟨⟨(R Z294 u69 69),Z3860,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1217,(R u101 Z1908 101),Z2831⟩,⟨⟨Z586,(R (R Z5774 u43 43) u51 51),Z586,Z586⟩,Z1413,Z2064,Z3099⟩,⟨Z790,Z1527,Z2349,Z3292⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1673,Z2659⟩,⟨⟨Z345,Z3883,Z345,Z345⟩,Z1239,(R u101 Z1955 101),Z2876⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R Z6056 u42 42) u50 50),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1429,(R u105 Z2101 105),(R Z3182 u61 61)⟩,⟨Z811,Z1551,Z2390,Z3308⟩⟩,⟨⟨⟨Z172,Z3656,Z172,Z172⟩,Z1159,(R Z1782 u97 97),Z2680⟩,⟨⟨Z402,(R (R Z4689 u43 43) u51 51),Z402,Z402⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u37 Z1992 37),Z2989⟩,⟨⟨Z721,(R (R Z6186 u42 42) u50 50),Z721,Z721⟩,Z1451,(R u105 Z2208 105),Z3245⟩,⟨Z895,Z1574,(R Z2432 u109 109),Z3392⟩⟩,⟨⟨⟨Z193,Z3761,Z193,Z193⟩,Z1201,Z1845,(R Z2781 u117 117)⟩,⟨⟨Z512,(R (R Z5405 u42 42) u50 50),Z512,Z512⟩,Z1357,Z2038,Z3044⟩,⟨⟨Z774,(R (R Z6213 u43 43) u51 51),Z774,Z774⟩,Z1505,Z2258,Z3270⟩,⟨Z968,Z1603,Z2484,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1026,Z1646,(R u113 Z2605 113)⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,Z1221,(R u37 Z1926 37),(R Z2835 u117 117)⟩,⟨⟨Z590,(R (R Z5864 u43 43) u50 50),Z590,Z590⟩,Z1417,Z2068,Z3103⟩,⟨Z794,Z1532,Z2368,Z3296⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,Z1118,Z1677,Z2663⟩,⟨⟨Z374,(R (R Z4198 u42 42) u51 51),Z374,Z374⟩,Z1243,(R u101 Z1959 101),Z2887⟩,⟨⟨Z692,(R (R Z6101 u42 42) u50 50),Z692,Z692⟩,Z1433,(R u105 Z2146 105),Z3207⟩,⟨Z815,Z1556,Z2413,Z3328⟩⟩,⟨⟨⟨Z176,Z3674,Z176,Z176⟩,Z1167,Z1816,Z2750⟩,⟨⟨Z459,(R (R Z4892 u42 42) u51 51),Z459,Z459⟩,(R (R Z1330 u25 25) u58 58),(R u101 Z2005 101),(R Z2993 u121 121)⟩,⟨⟨Z732,(R (R Z6190 u42 42) u51 51),Z732,Z732⟩,Z1455,(R u105 Z2212 105),Z3249⟩,⟨Z921,Z1579,Z2456,Z3397⟩⟩,⟨⟨⟨Z260,Z3793,Z260,Z260⟩,Z1205,Z1859,Z2787⟩,⟨⟨Z543,(R (R Z5541 u42 42) u50 50),Z543,Z543⟩,Z1377,Z2042,(R Z3051 u121 121)⟩,⟨Z778,Z1510,Z2262,Z3274⟩,⟨Z972,Z1607,(R u113 Z2506 113),Z3464⟩⟩⟩,⟨⟨⟨⟨Z61,Z3566,Z61,Z61⟩,Z1039,Z1650,(R u113 Z2617 113)⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,Z1231,(R u37 Z1932 37),Z2840⟩,⟨⟨Z612,(R (R Z5942 u43 43) u50 50),Z612,Z612⟩,Z1421,Z2072,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z800,Z1536,Z2372,Z3300⟩⟩,⟨⟨⟨Z154,Z3618,Z154,Z154⟩,Z1134,Z1769,Z2667⟩,⟨⟨Z378,(R (R (R Z4450 u3 3) u42 42) u50 50),Z378,Z378⟩,Z1247,(R u37 Z1978 37),Z2891⟩,⟨⟨Z708,(R (R Z6137 u42 42) u50 50),Z708,Z708⟩,Z1443,(R u105 Z2151 105),(R (R Z3232 u59 59) u61 61)⟩,⟨Z819,Z1560,Z2417,Z3333⟩⟩,⟨⟨⟨Z181,Z3686,Z181,Z181⟩,Z1175,Z1820,Z2773⟩,⟨⟨Z497,(R (R Z5082 u42 42) u51 51),Z497,Z497⟩,Z1342,(R u101 Z2017 101),Z3030⟩,⟨⟨Z747,(R (R Z6200 u43 43) u51 51),Z747,Z747⟩,Z1459,Z2241,Z3259⟩,⟨(R Z930 u81 81),Z1586,Z2460,Z3432⟩⟩,⟨⟨⟨Z264,Z3828,Z264,Z264⟩,Z1209,Z1863,Z2807⟩,⟨⟨Z547,(R (R Z5549 u43 43) u51 51),Z547,Z547⟩,(R Z1385 u59 59),Z2046,(R (R Z3075 u58 58) u59 59)⟩,⟨Z782,Z1515,Z2266,Z3278⟩,⟨Z982,Z1613,(R u113 Z2551 113),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,Z1011,Z1618,(R u113 Z2556 113)⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,Z1214,Z1888,Z2822⟩,⟨⟨Z558,(R (R Z5766 u42 42) u50 50),Z558,Z558⟩,Z1409,Z2061,Z3085⟩,⟨Z787,Z1523,Z2343,Z3283⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1067 u5 5) u17 17) u53 53),Z1670,Z2647⟩,⟨⟨Z336,Z3880,Z336,Z336⟩,Z1236,(R u101 Z1952 101),Z2864⟩,⟨⟨Z617,(R (R Z6009 u43 43) u51 51),Z617,Z617⟩,Z1426,Z2080,(R (R Z3179 u58 58) u61 61)⟩,⟨Z808,Z1547,(R Z2379 u109 109),Z3305⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,Z1145,(R Z1779 u97 97),Z2672⟩,⟨⟨Z399,(R (R Z4681 u42 42) u50 50),Z399,Z399⟩,Z1253,(R u37 Z1989 37),Z2986⟩,⟨⟨Z716,(R (R Z6178 u42 42) u50 50),Z716,Z716⟩,Z1448,(R u105 Z2199 105),(R (R Z3237 u59 59) u61 61)⟩,⟨Z824,Z1565,(R Z2429 u109 109),Z3339⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,Z1197,(R Z1831 u97 97),Z2778⟩,⟨⟨(R Z507 u73 73),(R Z5255 u42 42),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1354,Z2035,Z3035⟩,⟨⟨Z771,(R (R Z6210 u43 43) u51 51),Z771,Z771⟩,Z1497,Z2255,Z3267⟩,⟨Z941,Z1600,Z2481,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1015,Z1629,(R u113 Z2602 113)⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1218,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2832⟩,⟨⟨Z587,(R Z5817 u43 43),Z587,Z587⟩,Z1414,Z2065,Z3100⟩,⟨Z791,Z1528,(R (R Z2354 u42 42) u45 45),Z3293⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1674,Z2660⟩,⟨⟨(R Z350 u69 69),Z3884,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1240,(R u101 Z1956 101),Z2881⟩,⟨⟨Z647,(R (R Z6057 u42 42) u51 51),Z647,Z647⟩,Z1430,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R Z3184 u58 58)⟩,⟨Z812,Z1552,Z2391,Z3309⟩⟩,⟨⟨⟨Z173,Z3658,Z173,Z173⟩,Z1161,Z1784,Z2734⟩,⟨⟨Z403,(R Z4874 u50 50),Z403,Z403⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u37 Z1993 37),Z2990⟩,⟨⟨Z722,(R (R Z6187 u42 42) u50 50),Z722,Z722⟩,Z1452,(R u105 Z2209 105),Z3246⟩,⟨Z897,Z1576,(R Z2434 u109 109),Z3393⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,Z1202,Z1851,(R Z2783 u117 117)⟩,⟨⟨Z518,(R (R Z5406 u42 42) u51 51),Z518,Z518⟩,Z1358,Z2039,Z3045⟩,⟨Z775,Z1506,Z2259,Z3271⟩,⟨Z969,Z1604,Z2485,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3540,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,Z1647,(R u113 Z2612 113)⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,Z1228,(R u37 Z1927 37),(R Z2836 u117 117)⟩,⟨⟨Z591,(R (R Z5865 u43 43) u51 51),Z591,Z591⟩,Z1418,Z2069,Z3104⟩,⟨Z795,Z1533,Z2369,Z3297⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,Z1121,Z1731,Z2664⟩,⟨⟨Z375,(R (R Z4204 u43 43) u50 50),Z375,Z375⟩,Z1244,(R u101 Z1960 101),Z2888⟩,⟨⟨Z697,(R (R Z6102 u42 42) u51 51),Z697,Z697⟩,Z1440,(R u105 Z2147 105),Z3208⟩,⟨Z816,Z1557,Z2414,Z3330⟩⟩,⟨⟨⟨Z177,Z3675,Z177,Z177⟩,Z1170,Z1817,Z2754⟩,⟨⟨Z470,(R (R Z4898 u43 43) u50 50),Z470,Z470⟩,(R (R Z1331 u25 25) u58 58),(R u101 Z2006 101),(R Z2994 u121 121)⟩,⟨⟨Z736,(R (R Z6191 u42 42) u51 51),Z736,Z736⟩,Z1456,Z2221,Z3250⟩,⟨Z922,Z1580,Z2457,Z3399⟩⟩,⟨⟨⟨Z261,Z3795,Z261,Z261⟩,Z1206,Z1860,Z2795⟩,⟨⟨Z544,(R (R Z5542 u42 42) u51 51),Z544,Z544⟩,(R (R Z1382 u25 25) u59 59),Z2043,Z3052⟩,⟨Z779,Z1511,Z2263,Z3275⟩,⟨Z979,Z1608,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3568,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1040,Z1651,Z2626⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3876,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1232,(R u37 Z1933 37),Z2853⟩,⟨⟨Z613,(R (R Z5943 u43 43) u51 51),Z613,Z613⟩,Z1422,Z2073,Z3158⟩,⟨Z804,Z1537,Z2373,Z3301⟩⟩,⟨⟨⟨Z155,Z3619,Z155,Z155⟩,Z1140,Z1770,Z2668⟩,⟨⟨Z379,(R (R (R Z4451 u3 3) u42 42) u51 51),Z379,Z379⟩,Z1248,(R u37 Z1979 37),Z2892⟩,⟨⟨Z709,(R (R Z6138 u42 42) u51 51),Z709,Z709⟩,Z1444,(R u105 Z2152 105),(R (R Z3233 u59 59) u61 61)⟩,⟨Z820,Z1561,Z2418,Z3334⟩⟩,⟨⟨⟨Z182,Z3688,Z182,Z182⟩,Z1181,Z1827,Z2774⟩,⟨⟨Z498,(R (R Z5088 u43 43) u50 50),Z498,Z498⟩,Z1343,(R u101 Z2018 101),Z3031⟩,⟨⟨Z748,(R (R Z6206 u43 43) u50 50),Z748,Z748⟩,Z1461,Z2242,Z3262⟩,⟨(R Z932 u81 81),Z1589,Z2461,Z3433⟩⟩,⟨⟨⟨Z265,Z3829,Z265,Z265⟩,Z1210,Z1884,Z2818⟩,⟨⟨Z548,(R (R Z5661 u42 42) u50 50),Z548,Z548⟩,Z1393,Z2047,(R (R Z3076 u58 58) u59 59)⟩,⟨Z783,Z1519,Z2268,Z3279⟩,⟨(R Z984 u81 81),Z1614,(R u113 Z2552 113),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1012,Z1620,(R u113 Z2557 113)⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,Z1215,Z1889,Z2823⟩,⟨⟨(R Z561 u73 73),(R (R Z5767 u42 42) u51 51),(R Z561 u73 73),(R Z561 u73 73)⟩,Z1410,Z2062,Z3091⟩,⟨Z788,Z1524,Z2344,Z3284⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,Z1671,Z2648⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,Z1237,(R u101 Z1953 101),Z2865⟩,⟨⟨Z618,(R Z6039 u50 50),Z618,Z618⟩,Z1427,Z2081,(R (R Z3180 u58 58) u61 61)⟩,⟨Z809,Z1548,(R Z2380 u109 109),Z3306⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,Z1146,(R Z1780 u97 97),Z2674⟩,⟨⟨Z400,(R (R Z4682 u42 42) u51 51),Z400,Z400⟩,Z1281,(R u37 Z1990 37),Z2987⟩,⟨⟨Z719,(R (R Z6179 u42 42) u51 51),Z719,Z719⟩,Z1449,(R u105 Z2200 105),Z3242⟩,⟨Z827,Z1572,(R Z2430 u109 109),Z3341⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,Z1199,(R Z1836 u97 97),Z2779⟩,⟨⟨(R Z509 u73 73),(R (R Z5259 u43 43) u50 50),(R Z509 u73 73),(R Z509 u73 73)⟩,Z1355,Z2036,Z3042⟩,⟨⟨Z772,(R (R Z6211 u43 43) u51 51),Z772,Z772⟩,Z1503,Z2256,Z3268⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z1601,Z2482,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1020,Z1640,(R u113 Z2603 113)⟩,⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,Z1924,Z2833⟩,⟨⟨Z588,(R (R Z5857 u42 42) u50 50),Z588,Z588⟩,Z1415,Z2066,Z3101⟩,⟨Z792,Z1530,Z2366,Z3294⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1116,Z1675,Z2661⟩,⟨⟨(R Z352 u69 69),Z3885,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1241,(R u101 Z1957 101),Z2884⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R Z6063 u43 43) u50 50),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1431,(R u105 Z2144 105),Z3205⟩,⟨Z813,Z1554,Z2392,Z3310⟩⟩,⟨⟨⟨Z174,Z3660,Z174,Z174⟩,Z1162,(R (R (R (R Z1810 u3 3) u33 33) u43 43) u51 51),Z2748⟩,⟨⟨Z404,(R Z4875 u51 51),Z404,Z404⟩,Z1307,Z2002,Z2991⟩,⟨⟨Z723,(R (R Z6188 u42 42) u50 50),Z723,Z723⟩,Z1453,(R u105 Z2210 105),Z3247⟩,⟨Z900,Z1577,Z2435,Z3394⟩⟩,⟨⟨⟨Z258,Z3763,Z258,Z258⟩,Z1203,Z1857,(R Z2784 u117 117)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R Z5412 u43 43) u50 50),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,Z1359,Z2040,(R Z3047 u121 121)⟩,⟨Z776,Z1508,Z2260,Z3272⟩,⟨Z970,Z1605,Z2486,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,Z1648,(R u113 Z2613 113)⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,Z1229,(R u37 Z1928 37),(R Z2837 u117 117)⟩,⟨⟨Z597,(R (R Z5935 u42 42) u50 50),Z597,Z597⟩,Z1419,Z2070,Z3135⟩,⟨Z796,Z1534,Z2370,Z3298⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,Z1131,Z1744,Z2665⟩,⟨⟨Z376,(R (R Z4205 u43 43) u51 51),Z376,Z376⟩,Z1245,Z1976,Z2889⟩,⟨⟨Z698,(R (R Z6108 u43 43) u50 50),Z698,Z698⟩,Z1441,(R u105 Z2148 105),Z3209⟩,⟨Z817,Z1558,Z2415,Z3331⟩⟩,⟨⟨⟨Z179,Z3677,Z179,Z179⟩,Z1172,Z1818,Z2771⟩,⟨⟨Z473,(R (R Z4899 u43 43) u51 51),Z473,Z473⟩,(R (R Z1332 u25 25) u58 58),(R u101 Z2007 101),(R Z2996 u121 121)⟩,⟨⟨Z742,(R (R Z6192 u42 42) u51 51),Z742,Z742⟩,Z1457,Z2223,Z3255⟩,⟨Z924,Z1581,Z2458,Z3422⟩⟩,⟨⟨⟨Z262,Z3826,Z262,Z262⟩,Z1207,Z1861,Z2796⟩,⟨⟨Z545,(R Z5544 u42 42),Z545,Z545⟩,(R (R Z1383 u25 25) u59 59),Z2044,(R (R Z3073 u58 58) u59 59)⟩,⟨Z780,Z1512,Z2264,Z3276⟩,⟨Z980,Z1609,(R u113 Z2549 113),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1041,Z1665,Z2628⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,Z1233,(R u37 Z1934 37),Z2861⟩,⟨⟨Z614,(R (R Z6001 u42 42) u50 50),Z614,Z614⟩,Z1423,Z2074,Z3172⟩,⟨Z805,Z1538,Z2374,Z3302⟩⟩,⟨⟨⟨Z156,Z3620,Z156,Z156⟩,Z1142,Z1771,Z2669⟩,⟨⟨Z387,(R (R (R Z4457 u3 3) u43 43) u50 50),Z387,Z387⟩,Z1250,(R u37 Z1980 37),Z2983⟩,⟨⟨Z710,(R (R Z6144 u43 43) u50 50),Z710,Z710⟩,Z1445,(R u105 Z2153 105),(R (R Z3234 u59 59) u61 61)⟩,⟨Z821,Z1562,Z2425,Z3335⟩⟩,⟨⟨⟨Z183,Z3725,Z183,Z183⟩,Z1184,Z1828,Z2775⟩,⟨⟨Z501,(R (R Z5089 u43 43) u51 51),Z501,Z501⟩,Z1345,(R u101 Z2019 101),Z3032⟩,⟨⟨Z749,(R (R Z6207 u43 43) u50 50),Z749,Z749⟩,Z1462,Z2243,Z3264⟩,⟨(R Z933 u81 81),Z1590,Z2475,Z3434⟩⟩,⟨⟨⟨Z266,Z3830,Z266,Z266⟩,Z1211,Z1885,Z2819⟩,⟨⟨Z555,(R (R Z5662 u42 42) u51 51),Z555,Z555⟩,Z1395,Z2048,(R Z3077 u59 59)⟩,⟨Z784,Z1520,Z2274,Z3280⟩,⟨Z989,Z1615,(R u113 Z2553 113),Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36777 ok36777)
