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
private def s23824 : Store4 := (node (node (node (node (node (lf 122889) (lf 7084346957107568115856) (lf 66526426767385) (lf 3457297)) (node (lf 99516339658901) (lf 68723839311925) (lf 2007273) (lf 3490135)) (node (lf 18144022437905) (lf 5302198343) (lf 17047609518) (lf 16107044940)) (node (lf 101716705222821) (lf 132506252353681) (lf 141304224653533) (lf 101716705222821))) (node (node (lf 4899151881) (lf 93696104730988573316399126) (lf 53332555767885) (lf 3490079)) (node (lf 10256777044239291973655) (lf 139100905971885) (lf 7449927719) (lf 3441009)) (node (lf 88521357631641) (lf 99135754527527676485861384) (lf 9445818464107209818288) (lf 88521357631641)) (node (lf 91277957880799342247591950) (lf 7852433477) (lf 70927023808625) (lf 91277957880799342247591950))) (node (node (lf 42334217805837) (lf 35737953542185) (lf 1826911) (lf 3391797)) (node (lf 101715094446217) (lf 106115691372703) (lf 16175145161) (lf 3383707)) (node (lf 106113677861009) (lf 5167947789) (lf 2023543) (lf 106113677861009)) (node (lf 62126769446959) (lf 7986683991) (lf 141304359002361) (lf 62126769446959))) (node (node (lf 82209907429036952849072140) (lf 136901614297257) (lf 1843297) (lf 3457353)) (node (lf 120958896808084) (lf 106115691421881) (lf 139104396091565) (lf 11677581358)) (node (lf 6912548903) (lf 62128917192783) (lf 113643749955258445950943288) (lf 6912548903)) (node (lf 106114751783081) (lf 1777753) (lf 141303419248833) (lf 106114751783081)))) (node (node (node (lf 188431) (lf 12215287987) (lf 136903762043081) (lf 3375385)) (node (lf 116560313385109) (lf 68723570810925) (lf 1941701) (lf 3440993)) (node (lf 53328528793617) (lf 56630687948871) (lf 111225344864161882050265136) (lf 14227767374)) (node (lf 8560118009301034123428) (lf 131956429430928) (lf 115457138711701987074490430) (lf 8560118009301034123428))) (node (node (lf 40134926016521) (lf 9076653869361651826838) (lf 53332555702301) (lf 3424553)) (node (lf 118209782210711) (lf 35738356244535) (lf 1908841) (lf 3539313)) (node (lf 88521357598865) (lf 7969930299079227113608) (lf 68727597867093) (lf 88521357598865)) (node (lf 130853696299174) (lf 14832836821) (lf 70927023743041) (lf 130853696299174))) (node (node (lf 25840603766799) (lf 66524279119913) (lf 69825498701903) (lf 3473719)) (node (lf 7969822190145161576596) (lf 140200686117023) (lf 15638012073) (lf 9664315408)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 69826975162455) (lf 1351717)) (node (lf 62125695672361) (lf 7986667543) (lf 141304358969537) (lf 62125695672361))) (node (node (lf 114909770817673) (lf 136902151184565) (lf 106390194929471084095537184) (lf 3539277)) (node (lf 86441664369572614550765582) (lf 9445602264933595545776) (lf 69826572574823) (lf 12214452278)) (node (lf 6912663591) (lf 62127843418185) (lf 113643749955257345633878072) (lf 6912663591)) (node (lf 132504104607919) (lf 66526426882121) (lf 3514795) (lf 132504104607919)))) (node (node (node (lf 581655) (lf 93091568025198314593222676) (lf 136904298930389) (lf 3490073)) (node (lf 30238650343447) (lf 103916399665325) (lf 1613989) (lf 3539297)) (node (lf 53328528777241) (lf 1638599) (lf 132507192107185) (lf 16107044942)) (node (lf 8560118009301034107016) (lf 1744981) (lf 140204310388927) (lf 8560118009301034107016))) (node (node (lf 110512261243017) (lf 31339772813337) (lf 139103322218709) (lf 3440941)) (node (lf 31338296188951) (lf 69823350956087) (lf 66527500755017) (lf 3449251)) (node (lf 123705863954577) (lf 8560262142083443753096) (lf 139104933028053) (lf 123705863954577)) (node (lf 1450033) (lf 16443482325) (lf 70926889590849) (lf 1450033))) (node (node (lf 5301985295) (lf 66524816023577) (lf 52232641437727) (lf 3440961)) (node (lf 32437673631771) (lf 140200551768223) (lf 136904835670185) (lf 10469621788)) (node (lf 11611218085) (lf 7449862223) (lf 140204444672215) (lf 11611218085)) (node (lf 35737416572945) (lf 14564384919) (lf 141304224751857) (lf 35737416572945))) (node (node (lf 114361021636744) (lf 106115288604825) (lf 141302345474257) (lf 3490127)) (node (lf 122058542678175) (lf 9445602263833815416992) (lf 62129856700463) (lf 12885540928)) (node (lf 12215238823) (lf 62127843418129) (lf 9187586568371679461560) (lf 12215238823)) (node (lf 132503030833321) (lf 66526963769429) (lf 3408135) (lf 132503030833321)))) (node (node (node (lf 1677860873) (lf 9002857885867424645268) (lf 136903762026649) (lf 3490077)) (node (lf 47832447000599) (lf 106115557073053) (lf 7047274567) (lf 3506535)) (node (lf 35736342700049) (lf 99135164195684672269221896) (lf 141303419117745) (lf 79171682942992)) (node (lf 129754184655012) (lf 5973385237) (lf 70927023841401) (lf 129754184655012))) (node (node (lf 109962438312073) (lf 66524816023607) (lf 138553499295956) (lf 3440943)) (node (lf 84628054252200188107210772) (lf 69823216672799) (lf 66528037642281) (lf 3187075)) (node (lf 123705863938201) (lf 7315529805) (lf 16980549845) (lf 123705863938201)) (node (lf 35737416622121) (lf 9003002018649834291348) (lf 70926621089889) (lf 35737416622121))) (node (node (lf 26940249612303) (lf 106115288719529) (lf 123710025162911) (lf 3547567)) (node (lf 121508719730837) (lf 96718788228421268288241696) (lf 62129722466349) (lf 11274928168)) (node (lf 3154452519) (lf 1712209) (lf 139654554370230) (lf 3154452519)) (node (lf 97318524526761) (lf 16577650887) (lf 141304224686273) (lf 97318524526761))) (node (node (lf 1220629) (lf 137451705688242) (lf 9445746397716005191840) (lf 3490133)) (node (lf 18144022470681) (lf 14228717765) (lf 69826438094895) (lf 14227767372)) (node (lf 89464347826474012186542088) (lf 62128917192721) (lf 140204713140411) (lf 89464347826474012186542088)) (node (lf 106114751733905) (lf 66526426865689) (lf 3522823) (lf 106114751733905))))) (node (node (node (node (lf 188425) (lf 8855301943827497287824) (lf 123709622509769) (lf 3490065)) (node (lf 117108525703317) (lf 35738221912093) (lf 1908933) (lf 3539287)) (node (lf 35736342749209) (lf 56630687899719) (lf 1974385) (lf 16643981388)) (node (lf 97318121808009) (lf 131956429430984) (lf 9445872510601273245884) (lf 97318121808009))) (node (node (lf 4899282953) (lf 135801968418967) (lf 68725987057749) (lf 3178789)) (node (lf 100615985504407) (lf 139100905971869) (lf 7986798663) (lf 3457393)) (node (lf 88521357631633) (lf 114912455598217) (lf 9445818464106941382832) (lf 88521357631633)) (node (lf 91277957943850287122137102) (lf 5704818709) (lf 70927023808609) (lf 91277957943850287122137102))) (node (node (lf 2080514063) (lf 35737953542169) (lf 53332690001999) (lf 3473717)) (node (lf 101715631349897) (lf 140200686117047) (lf 16175145129) (lf 3441023)) (node (lf 123705863905425) (lf 7315628109) (lf 69827109511271) (lf 123705863905425)) (node (lf 62125695688721) (lf 5973401623) (lf 141304359002353) (lf 62125695688721))) (node (node (lf 82209907429036952849072136) (lf 136901614297241) (lf 70925010329633) (lf 3490121)) (node (lf 52229017165847) (lf 141300197744829) (lf 16980484269) (lf 12080218164)) (node (lf 3691372583) (lf 53331750412305) (lf 113643749955258445950812216) (lf 3691372583)) (node (lf 97318524493969) (lf 53332287348809) (lf 3416479) (lf 97318524493969)))) (node (node (node (lf 319503) (lf 12483739827) (lf 119311441666201) (lf 3408153)) (node (lf 116560313417877) (lf 68723570745373) (lf 1941669) (lf 3473761)) (node (lf 53330676293663) (lf 5839118407) (lf 111225898279995991998988336) (lf 14362001486)) (node (lf 8560081976655523119240) (lf 712789) (lf 141304358953183) (lf 8560081976655523119240))) (node (node (lf 92919001391241) (lf 1515577) (lf 68725718556749) (lf 3457321)) (node (lf 117659959230615) (lf 35738356244527) (lf 66528037642343) (lf 3375481)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 66528305913909) (lf 106113677910169)) (node (lf 130854635831471) (lf 14564368581) (lf 70927023611969) (lf 130854635831471))) (node (node (lf 43433863553039) (lf 66524279119897) (lf 53332689936415) (lf 3506487)) (node (lf 7969822186296669536392) (lf 105015642808479) (lf 136905372803273) (lf 10201169944)) (node (lf 29140078370853) (lf 6376005711) (lf 69826975162423) (lf 29140078370853)) (node (lf 35737416605713) (lf 103367511432038939215052822) (lf 141304358904033) (lf 35737416605713))) (node (node (lf 114910844690577) (lf 101716973658265) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 104464343359638) (lf 9445602264933595545760) (lf 62129856897103) (lf 12482871354)) (node (lf 100617059377319) (lf 44535388905489) (lf 9445854497302812360920) (lf 100617059377319)) (node (lf 132503030849681) (lf 48934106505241) (lf 3547567) (lf 132503030849681)))) (node (node (node (lf 581671) (lf 101716973625493) (lf 123709622493337) (lf 3522841)) (node (lf 47830836387863) (lf 106115557138605) (lf 1099008067021340836) (lf 3359079)) (node (lf 35736342732817) (lf 1753287) (lf 141303419363537) (lf 16643981390)) (node (lf 32438747504683) (lf 6241853525) (lf 9445881521099197104318) (lf 32438747504683))) (node (node (lf 92369178460297) (lf 66524279136309) (lf 123709890928797) (lf 3457325)) (node (lf 48932092911641) (lf 35738356146207) (lf 66527500754985) (lf 3473785)) (node (lf 123708011454623) (lf 647245) (lf 16712114389) (lf 123708011454623)) (node (lf 35737416622125) (lf 14832803989) (lf 70926889525345) (lf 35737416622125))) (node (node (lf 43433863667727) (lf 66524279021593) (lf 69825364418591) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 1941613) (lf 10603823134)) (node (lf 12148088997) (lf 6375989263) (lf 140204444672183) (lf 12148088997)) (node (lf 62126769446953) (lf 14967038151) (lf 141304224751841) (lf 62126769446953))) (node (node (lf 114361021759633) (lf 136902151184553) (lf 123709890896033) (lf 3539279)) (node (lf 999903581619609750) (lf 1613893) (lf 69826438291535) (lf 13422395464)) (node (lf 1384489) (lf 62128917192777) (lf 9445854497302006923448) (lf 1384489)) (node (lf 106114751766673) (lf 53332287332377) (lf 3424519) (lf 106114751766673)))) (node (node (node (lf 2751602697) (lf 1499191) (lf 136904298930329) (lf 3359007)) (node (lf 3691241495) (lf 139101174472877) (lf 7047274535) (lf 3539303)) (node (lf 53328528744465) (lf 99135754491495030974873608) (lf 9445818464107210014928) (lf 83569729454104)) (node (lf 129754989985965) (lf 6241820741) (lf 70927023841393) (lf 129754989985965))) (node (node (lf 24740957921293) (lf 31339772715033) (lf 123160135106716) (lf 3457327)) (node (lf 84628054252196339615170568) (lf 69823216607263) (lf 62129453998121) (lf 3391869)) (node (lf 106113677893777) (lf 5436448781) (lf 16980549813) (lf 106113677893777)) (node (lf 26941189333009) (lf 1761367) (lf 70926621089857) (lf 26941189333009))) (node (node (lf 82208726765350394861289480) (lf 106115288719513) (lf 140202833862815) (lf 3375433)) (node (lf 103364831715476) (lf 96718788228421268288176160) (lf 68726792233005) (lf 11543347244)) (node (lf 56628003282983) (lf 53331750412361) (lf 70926621139001) (lf 56628003282983)) (node (lf 106114751783085) (lf 14430036119) (lf 141303956250849) (lf 106114751783085))) (node (node (lf 46731190542357) (lf 1548349) (lf 9445746397715736690848) (lf 3359063)) (node (lf 18144022470673) (lf 1630279) (lf 140203907735727) (lf 14362001484)) (node (lf 89464347826477860678582280) (lf 132506252353737) (lf 17047716091) (lf 89464347826477860678582280)) (node (lf 132504104607913) (lf 66526963769417) (lf 3375377) (lf 132504104607913))))) (node (node (node (node (lf 319497) (lf 32439284441139) (lf 136904298930391) (lf 3522833)) (node (lf 117110136316053) (lf 68723839311917) (lf 1908901) (lf 3375457)) (node (lf 53328528793625) (lf 5839069255) (lf 111225898279995991999184976) (lf 16912449612)) (node (lf 101716705222793) (lf 123159329702032) (lf 2089087) (lf 101716705222793))) (node (node (lf 22541666230281) (lf 135802505322647) (lf 53332555767837) (lf 3375401)) (node (lf 118208171548823) (lf 139100905906333) (lf 7986798631) (lf 3482023)) (node (lf 106113677910173) (lf 128107132035209) (lf 9445818463007429755056) (lf 106113677910173)) (node (lf 131404458746023) (lf 7852433429) (lf 70927023808577) (lf 131404458746023))) (node (node (lf 3154255887) (lf 66524816023605) (lf 69825498701911) (lf 3359031)) (node (lf 6789122479188201341064) (lf 106115691307167) (lf 16712016073) (lf 3539327)) (node (lf 123708011454617) (lf 6241755149) (lf 66528440279127) (lf 123708011454617)) (node (lf 35737416605737) (lf 7986733143) (lf 141304358969585) (lf 35737416605737))) (node (node (lf 82209907429036952849055752) (lf 106115288703145) (lf 106390194929471084095537232) (lf 3391821)) (node (lf 52229017165839) (lf 106115691389089) (lf 138554573168812) (lf 12080234548)) (node (lf 56628540203047) (lf 62127843434513) (lf 113643491687329514818043960) (lf 56628540203047)) (node (lf 132503030849705) (lf 66526963769431) (lf 3449251) (lf 132503030849705)))) (node (node (node (lf 581647) (lf 31339638464533) (lf 136903762043033) (lf 3424537)) (node (lf 1237015) (lf 106115557187765) (lf 2007237) (lf 3490145)) (node (lf 18143888220177) (lf 6912860231) (lf 111225898279995991730552880) (lf 15033172046)) (node (lf 8560118005452542083208) (lf 1761493) (lf 141304358953151) (lf 8560118005452542083208))) (node (node (lf 110511187435657) (lf 35737953558581) (lf 51132995575837) (lf 3506473)) (node (lf 1253401) (lf 35738356211759) (lf 62129454243913) (lf 3408249)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 68727329169461) (lf 123705863954585)) (node (lf 1071961176731410598) (lf 16443449557) (lf 70926889590897) (lf 1071961176731410598))) (node (node (lf 3154370575) (lf 35737953443865) (lf 69825498701855) (lf 3375425)) (node (lf 7969822190145161576584) (lf 140200551833775) (lf 136905372803241) (lf 10201186328)) (node (lf 160532187676709) (lf 7449747535) (lf 69826975031351) (lf 160532187676709)) (node (lf 62126769446957) (lf 14564384967) (lf 141304358904001) (lf 62126769446957))) (node (node (lf 96767761850504) (lf 136901614280873) (lf 106390194929471083827036192) (lf 3440975)) (node (lf 122056529404054) (lf 9445602264933595480224) (lf 62129856897071) (lf 12482887738)) (node (lf 11678318759) (lf 62128917192781) (lf 9445854497302812360888) (lf 11678318759)) (node (lf 106114751766697) (lf 66526426882073) (lf 3358983) (lf 106114751766697)))) (node (node (node (lf 9666409167489918418952) (lf 9002857885867424759972) (lf 136903762026697) (lf 3391773)) (node (lf 3691192343) (lf 106115557138589) (lf 7449944167) (lf 3424615)) (node (lf 53328528777233) (lf 1646665) (lf 141303419347153) (lf 16912449614)) (node (lf 90673421238059478307602444) (lf 5973385285) (lf 9445881518900173848766) (lf 90673421238059478307602444))) (node (node (lf 109961364504713) (lf 35737953558569) (lf 139103322218653) (lf 3359023)) (node (lf 84626873552489231146975240) (lf 69823350956079) (lf 57731273269289) (lf 3506553)) (node (lf 88521223381137) (lf 5436448837) (lf 16712114357) (lf 88521223381137)) (node (lf 26941189365777) (lf 14295802005) (lf 70926889525313) (lf 26941189365777))) (node (node (lf 1187857) (lf 106115288719541) (lf 69825364353055) (lf 3506497)) (node (lf 85837127663781805736230924) (lf 96716463925156082222497824) (lf 68727060930637) (lf 10603839518)) (node (lf 12148121765) (lf 7449731087) (lf 136905775308983) (lf 12148121765)) (node (lf 62125695639569) (lf 16577716439) (lf 141304224751809) (lf 62125695639569))) (node (node (lf 936845490254913672) (lf 136902151184537) (lf 141302345375905) (lf 3375445)) (node (lf 122058542669974) (lf 46734412161093) (lf 69826438291503) (lf 13422411848)) (node (lf 89462576903014139050622984) (lf 53331750363153) (lf 9445854496202495295672) (lf 89462576903014139050622984)) (node (lf 132504104607917) (lf 66526426865737) (lf 3457287) (lf 132504104607917)))) (node (node (node (lf 4899086345) (lf 34638307680279) (lf 136903761928345) (lf 3440927)) (node (lf 5838725143) (lf 139101174472861) (lf 7986864231) (lf 3375473)) (node (lf 53330676293657) (lf 99135754527523827993837576) (lf 9445818464107210014896) (lf 109958008520776)) (node (lf 129754989961380) (lf 7852499029) (lf 70927023841377) (lf 129754989961380))) (node (node (lf 42333143965709) (lf 66524279136297) (lf 138553499295900) (lf 3506479)) (node (lf 84628054252200188107210760) (lf 106115691405471) (lf 66527500509225) (lf 3416479)) (node (lf 123705863938193) (lf 6241755205) (lf 139104664330421) (lf 123705863938193)) (node (lf 62125695688745) (lf 6376071255) (lf 70926620958785) (lf 62125695688745))) (node (node (lf 82209907356971112272592904) (lf 136902151184567) (lf 140202699579551) (lf 3408201)) (node (lf 120957017759892) (lf 96718788228421268019740704) (lf 16980517101) (lf 11543363628)) (node (lf 3691323431) (lf 62127843434569) (lf 66528306077753) (lf 3691323431)) (node (lf 97318524526737) (lf 16577650839) (lf 141303956250817) (lf 97318524526737))) (node (node (lf 46732801155093) (lf 35738221977645) (lf 9445746396616225063072) (lf 3424599)) (node (lf 35736342749213) (lf 47834058006599) (lf 17047617775) (lf 15033172044)) (node (lf 89464347826477860678565896) (lf 123709085524113) (lf 114852675792889672658419772) (lf 89464347826477860678565896)) (node (lf 132503030800529) (lf 53332287234073) (lf 3408145) (lf 132503030800529))))) (node (node (node (node (lf 581641) (lf 102816619602099) (lf 123709622509721) (lf 3162391)) (node (lf 117110136348821) (lf 68723839311901) (lf 2007277) (lf 3408225)) (node (lf 35736342749201) (lf 6912811079) (lf 111225898279995991999184944) (lf 17046683724)) (node (lf 6789194545579406164104) (lf 131955422724240) (lf 70927023595583) (lf 6789194545579406164104))) (node (node (lf 40133852274697) (lf 9076653869361651925158) (lf 68725987057741) (lf 3408169)) (node (lf 118209782161559) (lf 1564735) (lf 108203214782563847118569510) (lf 3506545)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 2007157) (lf 123705863954589)) (node (lf 104465417232550) (lf 102762974726248130400518164) (lf 70927023743073) (lf 104465417232550))) (node (node (lf 5301739535) (lf 31339638497305) (lf 53332690001951) (lf 3424567)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 16712016041) (lf 9664299024)) (node (lf 123708011454609) (lf 7315496973) (lf 66528440279095) (lf 123708011454609)) (node (lf 26941055115281) (lf 6376054807) (lf 141304358969569) (lf 26941055115281))) (node (node (lf 97317584773257) (lf 106115288703129) (lf 106389051217826615441096736) (lf 3440973)) (node (lf 52231030448159) (lf 7121298999747529801888) (lf 1957999) (lf 12214435894)) (node (lf 6912598055) (lf 53331750395977) (lf 113643749955258445145505848) (lf 6912598055)) (node (lf 106114751783057) (lf 53332287348761) (lf 3482023) (lf 106114751783057)))) (node (node (node (lf 319511) (lf 93091568025198314593337364) (lf 123709622493385) (lf 3473689)) (node (lf 2080579607) (lf 106115557187741) (lf 2007205) (lf 3514795)) (node (lf 35736342732825) (lf 6912925767) (lf 111225898279994892218925104) (lf 835662)) (node (lf 8560118009301034123400) (lf 1753300) (lf 141304358887615) (lf 8560118009301034123400))) (node (node (lf 110512261177481) (lf 31339772813353) (lf 68725718491165) (lf 3522857)) (node (lf 31337759301653) (lf 35738356211743) (lf 62129454243881) (lf 3424633)) (node (lf 106113677910161) (lf 8560262142083443769480) (lf 16980582645) (lf 106113677910161)) (node (lf 130854635823270) (lf 14564368533) (lf 70926889590881) (lf 130854635823270))) (node (node (lf 5301854223) (lf 66524816023593) (lf 69825364418639) (lf 3408193)) (node (lf 7969822190145161560200) (lf 140200551833759) (lf 132506789159081) (lf 10469605404)) (node (lf 99517413531813) (lf 5436465167) (lf 65427854778423) (lf 99517413531813)) (node (lf 62125695672337) (lf 16577667287) (lf 141304358772929) (lf 62125695672337))) (node (node (lf 114359947894920) (lf 136901614280857) (lf 106390194929469984315408416) (lf 3457359)) (node (lf 999903581619609750) (lf 9445602264933327044768) (lf 69826572574799) (lf 12885524544)) (node (lf 12215189671) (lf 53331750395921) (lf 9445854497302812229816) (lf 12215189671)) (node (lf 97318390276241) (lf 53332287332425) (lf 3383707) (lf 97318390276241)))) (node (node (node (lf 1122313) (lf 9002839869819446395028) (lf 119311307448473) (lf 3473693)) (node (lf 5838675991) (lf 139101174472885) (lf 7986815079) (lf 3457383)) (node (lf 53330676293661) (lf 99135754527527676485877828) (lf 141303419347121) (lf 17046683726)) (node (lf 103365905588388) (lf 7852466261) (lf 2105473) (lf 103365905588388))) (node (node (lf 109962438246537) (lf 35737953558553) (lf 139103053717661) (lf 3408175)) (node (lf 84628054144109948558278664) (lf 69823350956063) (lf 66528037642313) (lf 3539321)) (node (lf 106113677893785) (lf 6241787981) (lf 136905641074869) (lf 106113677893785)) (node (lf 62125695688749) (lf 16443416725) (lf 70926889394241) (lf 62125695688749))) (node (node (lf 18143082831885) (lf 136901614297269) (lf 140202833862871) (lf 3522881)) (node (lf 121506840682645) (lf 96718788228421268288241712) (lf 68727060930605) (lf 11274911784)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 140204310192311) (lf 1368103)) (node (lf 62126769446929) (lf 14967038103) (lf 141304224686305) (lf 62126769446929))) (node (node (lf 936845490254913672) (lf 136901614182553) (lf 9445746397716005191888) (lf 3391829)) (node (lf 1318945) (lf 14295834821) (lf 61029808201775) (lf 639052)) (node (lf 89464347790445215167578120) (lf 62127843385361) (lf 69827377979451) (lf 89464347790445215167578120)) (node (lf 132503030833297) (lf 48933972287513) (lf 3490055) (lf 132503030833297)))) (node (node (node (lf 2751668233) (lf 93696104730989123407757334) (lf 1810525) (lf 3473695)) (node (lf 5838921751) (lf 103915996946589) (lf 7449927751) (lf 3408241)) (node (lf 53330676293649) (lf 99135754527527676485877768) (lf 8892402629997261095088) (lf 53330676293649)) (node (lf 1062952877965025444) (lf 6241820693) (lf 70927023841345) (lf 1062952877965025444))) (node (node (lf 42334217707533) (lf 66524279136281) (lf 138553297895580) (lf 3522863)) (node (lf 84628054252200188107194376) (lf 106115691372719) (lf 16712081641) (lf 3359103)) (node (lf 123708011454621) (lf 7315497029) (lf 16443416757) (lf 123708011454621)) (node (lf 35737416622097) (lf 5973401671) (lf 70926084087873) (lf 35737416622097))) (node (node (lf 82209907429028706310520840) (lf 101717107875993) (lf 139653010940118) (lf 3424585)) (node (lf 120958896832669) (lf 96718788228420168508112928) (lf 16175177901) (lf 11677564974)) (node (lf 56628540153895) (lf 44535523123217) (lf 113643749955258445950943320) (lf 56628540153895)) (node (lf 132503030849709) (lf 9076798002144061472918) (lf 141303956119745) (lf 132503030849709))) (node (node (lf 46732801187861) (lf 35738221977629) (lf 1941737) (lf 3473751)) (node (lf 53328528793629) (lf 56630151028807) (lf 16108085422) (lf 835660)) (node (lf 101716168335497) (lf 132505178546321) (lf 114852675792886373586534460) (lf 101716168335497)) (node (lf 132504104607889) (lf 66526963769369) (lf 3440913) (lf 132504104607889))))))
set_option maxRecDepth 524288 in
private def p23824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226e2ee852491331544297856a87bf155c1ef489784ea177425f8572912b04dc04080c881e7117416480f29127130c0fd818891230b04079488f8a6a124a446c7750ae5222e25f8889881215ca1efc40708ae0f7a443c2cf01e503be16080a301dd0b66158822d05b122161b3811710f520b641680649107176c25f8524833f138c0cf48818b7e047c43fc50f068e0192431c4b510c51d5e360875690fb171427d851c90f711ac1de846e90f30c841df831a90ef130c0f88190901305840e3817a8f271e4c23543178642001c18b46ab90120c7a2afc3f50d3a196c355850d093e127418b83a10abd21d63a8817690e71c0c199871290e31ba419986e6880b15542b9840508120e12437c5550ae5213e180884e90db1554435c40d0ae521a61c8838e90cf17742b6467b879619ec23446818d020f2a3a7c4450e9e11b2323c647043d216639f80648fbb0f2c236867b8fba19ea40cc21f094e2164324461b8216186c23648178796162440b867c8f471a1434e846506861412025c04b03860d5c40c850c8d27129c2b387a30d25024e08180930ea52196358868908dd218e181831e90c31c942334753817a0f2c3a9860890bf05ec3a8831e90bb16f42b34335866a0c7a42dc3cb094e19fc42cc6a50d2d215e27a85888f73135421387b89043152441046418c820c7a062c0a3018921560e2828505bd214e0f1806c8f271e4c16e47418caa0b72323c6470e820b523dbc7b70a1521460228062909f011c00e8357063e19ac360865a833f0a6c0cf473180ca1836398860c8c2b185406a461b8c3603a2426c00101d1212e0fd82f090930a5c178476b860a0c7213fc14700eb07e403a421184221dac30540fd81fa09fc16f48478d421422422c6a50cc11a0e41780be8bd70f2c2f586829087011c0314841823202f241fc1bb0ec920f6347861089df16a4277850c90770b1417748398386012403146bd86921af432e47598eb2198241bc5db0ad5204600a88110cb520d630780b49067177c12e856e90630c4c193482f85ba1d04306482d869217f435ec6bd0cc91e060a5827d042118a63c086288f53195430c80d48d6f1adc3d482de8f070c6c320c7830a19189e32086bd0c4d1d6e3ad817a90571a943154829829205da413c653093a1fea412c7b70a191afe2a586be8bdf17bc34984a69027129c409850490470d8427588148f130ce428646bf8b1214343c486be904313a440a481f855e08e416e481d8ba610d423e481b80ca15fc2fe86bb8d7a1aea40cc7890cd517b62f680148ec7010c074876300c51db63b6821e8f8f05a4157821f0f8e03a240bc6b10d852056253850d10271e2434945f78bee05ea408c6c10bd9203e0bd880d894e189436086928bef18b42f4c0150bd217da405c0150ec2018a404c73300c919362c487270c9919de31486770329201e06283af019920162b383c508d9200e1d5832a9003194416b47ff84da053c0c847fd8d661fee351850c8ff3054436e47f789561c3a3fac7d90ad11fce29a85748fe312942b347ef82a61b923f6c5550ae11f5e39283168bcb179430647878fae1e1a3f5c5d90a491fa63a5846c8fcf054c37147e589220caa3f1c53107711f862ea87df8a5e15d230dc61b0fbb1b0434247db8b2e11ea322c6bd0d3d089e3608644840f081c11346778d6218c2310c5e90c41178e2f18677074d1f662f586b68faf103420c838e8fab09dc06645618ac2127428643cd86560cc41e683128c3317a430c47d383c605ac0c5476f8ede0b623e8c52b07361f3e2b487ad08dd1f363df850e8f97159c3e4c6110d1e1ad2301c6030d1e1a9a3e3c61d0f8b1ac432347c38bd2180a3e0c6a90a191efe3c786a08f7b16f42b447bb898e06423dcc46f0a1e1ede34586a38d4a1a8a31dc3f10b7211bc1ce85688bcf179c31d46358d8218d23dac2c304511b162f586c48f6705043bc47b18b7a0acc16e47af828a096c06647ad8f1e1a22356c6bb0d7a1ab23d5c403081e0e3a3d4c5eb0cad1e9e2058417071d1e961f285b90ea91aa62f586a88f471b04355448389060ca23d0c2930431120e241832e8f3f0c4c194479d843e17a4325479b855e16fc16e47998a8e159a3cbc40708260e3a3cac3a50ad11e4e32a87918d1e1a322c1c52f0b051e3e35886ae8edb0b743b686448f1b033c1e880c48f0f02143c3478b8c6a1e26360869c8f0f09bc067478582ba02540bc80bb0e3f1c7c31547838cbe1e0635886a08eff07ec0c7477d853e065a3bdc53f02a608623bcc40d04ea03323bbc6c10c351dd62088405071d1dce2048415071d1dc600a805b0ec31d842f6476f8c361db6360864c8ed71af43204769898e1d9e29a85708ecb018c1ab85fb0d8219aa3b1c61b0ec31b042fd475f88860d8c236875d8e7e018a3adc62b0eb31a9435947578cf60f2a3aac56707961aac3a9c6c10cf51d4631686638d1e198a3a7c7290b111d36317846b0e9717ac34847498e5e018a3a3c5c30a35180635286008c2b185435e86868e8b0a5c2ec85828e870b7431487418d62194239fc6010d4a1a2a39ec5e90d1a1cee234834b08dd1ce608b824f05bd1cde031873306351cd603187338cbe1cc635885fe8e5f17fc396c6b10c511cae35e86148e531a14393c6c10d7d18ce2f386328e4b1a24391c6b10cbd1c86330871f8d4a183a37cc3330df1) (ReplayFast.packedGroup 6 0xe2c38588b90aea1ba429a80950cc21b923e7c3f10f9d24760e9817a8877131421d491b88de1c94440491984761a6a45ec4bf03fa09dc0c888bd0195245e0d881eb02f6056c37047cf87360e843e748998b2e16dc2d5871511321c5a48ac5510ad5244e03c80cb018e09bc09a86e500fe1b42488c1ff1135243e2de83f1073e0e9423787ad0f79223e0a9888e921b1cbc0bd490b84ea1bc2484c7331101241e0ff813b00e523ee03d88fb11e1241637b83710d91240e37b836b0d91240637b836f0d9123fe0a385df08f923f632b871c91f7178c30548f987f223c247bc77511d923d62ed871091e717fc03148f180f602fa477c4b90b721412476c2730bbe15ca46dc5bd08dd235612787bc8b6316c42b448cd84de10342b748c7899200c419648bb80be0194021804501ee046436a86e10de2116446648398c0201923cec1c702ed038641c879d01c1227622c8694907310d4152819701be076407b81270dc220e436a489586f6130419340e1886a0a94070488583fa130c2eb852491030c8424c831890b3006c04087c70d3203dc09086f10daa0744456480989820dfc19547ed807e1b72358c6b10db91f5e14c81968fa31b943e3c0dd01b60a8c21c47b9823e0744032443b8ee60cb206bc0d708751df62f280be89a31dcc268832c8d8317442ba4075828201d235cc27b01a91ac60a7877c8d4b075c44040c181b60304178469b82be05ea34cc1370d2f0a5406d4695814a03b2347c42105ea0fbc18384ad0fae11ba340c3cf07b20cb233fc01d0f86198c031800d063d165616184570aae165233cc3070a8e231a303c6b90c0d196632c86788cd3196433445f98cb217e233ec68f0d0119be347866e86af1a3c1ab44a78d4a129a336c6a50cd919ce35886728ce31ac433845f38d6217ca333c6c10ccd17b636085ec894f1a5c25346798d36129a33ac699094d19ce34a84a6879719fc1e546718cfa0f2a1d3c675074d19be33c83a686af19c41ab466d8cde0d5a335c66d06ad19a633983568ccf19ac1ab43498cce0d222fcc669069100562fc80148be317c400a45f38be600523d8c25711751e8e08488d48f37026c3e3462b803e18aa3ccc0031139157e256855e8f0b0db43dc478186da1e8a025c36500951dfe00f87848ed310a444247398036202238ec10b0f611c66085879a8d7b16f439c46af84821e0203bc03100ed1ab6133889487bf029c1ef40ef825603ba346c26d0ed115f603a870909921c6c1c7857b0dba1c342be81fb0efe06442478153092215dc31d86cd0d1a21cc3b981868d1b1a34170c3f10dc21b243728045003206d408d807d04960b82346c3f102d621c411f86450d921bdc36a8095003200fc46d4645858a03aa31dc40b019915f638684c90e361b742bd870f07120f341798491091a06440c681b103c205c4388857d10e61dcc3f6457d8b7215f2306c85908dd15f638886e10d921bdc26c84ed095600fc21083490c8a141a2bdc1f900d915de1e883db06590b8605f82798c1a018a119c7c9017d01de20588c080eb01d403b823304e621ca119c4c303f60644245887300da17741c28524830f17742ba40778e121bd43878075098607ec258807704e20964132887100da0e1438681870b2e16bc292820989ba1c520c3c6c904661b9203bc7090dea1c3c25883f500ea130c0fd871b030e06440a9848b00da0e1428f88a30b2e17342ec857b0a0205ac0d2887104120b9c13c827b0dca1c5c38a86f70dba1bb4295879909b615dc356857c80eb1c2403b8711070601d437a870d03db1c3c25683ef0e3a08ac12c82730d7a21c443986cd0cca16e40f68151032e062c0cc82e102e2134c0d584e70a0a1a9c350868f0d621a3435785670c76151c08d87188e3b1af4332871b83da05440c8418f8a5e15b20c3c187090a063a330c07d016d08ce00e83ef0a5608cc2b486b30d4a1984190831f0fa20c1c08d871a896f1a2c3528661062d01de03b8709071e1c4413886bd0e3a06440c681e103da05c425b80a70ef221ca38ec271091e054425b8873081a1de41ee8570896f199425b84ab0e391af6254848508fe19940f681988ccb1bd438683ef0d79191632286648d7b1bd437b870d0dba1b2400e82f50842136401f86bd064123ae36e81cf0d9101de0fc838300ed23a60fd84c30bc221960c8848b0a49197e432865e8f3308cc3cc48e7832223960c681e102e1238e0ae822f02f523860ae823d02f5237e2b885c90ab123763e6856690c3218419a48db8202010c05e88d98c1a017246bc0f101da0b0405547318e6202f246ac36f0086111c02e834508cd234e01e806491a3150c40748cf859203c2466c2c501e11e760a780888beb1a942fa80148edf1dbc07446118f3a1842465c44508d923260008060918f0c7c462c7590acd230e256830706e60c7a460c0a704be033245fc16b045122f60a9808a917715543b448b984c221ba45bc0630012210245ac42908cd22ce1c08072866b0c1419a48b1811e02f23b5c52f09250cd619a876a802705ec009831e915f029409580f2915b010c03148ab8ee621ba3b0c761002922a609980ec9123116409980a91121229e0bd800b0d23018c19d805a8c571a2c34886a50cb218ac309817b001e02f2452c063001202f2451c4c30a49228622c813308f5227e1ba831e913b00440048735063d)) (q (ReplayFast.packedGroup 6 0x1b6400d81d10e1e058437b860110561ed4031803d007e011436886dd0dc2216426f81df0dca06641208829829205d2077c7090dee1084077887307e216f4237868b0c0217e43da803f0dba0ba626f81f105d117e60d881cb0dba15f626f82e982a20662077c7090716130c38586f708421c3c13b840d113203bc37a803105d215f436e803f0f6a18143a5846f072a17e426d87150ff314bc36047b5919201922bec15110ed0ba60d881cb0ff20642077c42107de197c14440d7815e1b24384870d0dee108438780d710e60fc40778711095616e4347846f0dea1a2c30086a305d21b6400d81d510fd0ba6384838b0e161bdc1388031099215f438d81b10dba136428740ef8e1a1c241c5870b01ae21cc1f880af0d921bdc210870f10521b640b0801b0966249c23784670b2e16bc2d184410e2a1c5c26e80ef05121bd4260892305d208ac133825b02f61b94374862f0a56151c3ec856485d31b64491870f0966006c0b082e903d205b4370804500c617fc39688e10dd2029c2ab87b485d3248c00d851d09ce13ec370804500c617ec2ff86350e5a068c0bd82a704920ba414b86e4924706c40dd851d09f61b82077c70f0966006c32e87230cc61cac2ff862d1246238403186e9008603bc36a49278e1e12cc00d870907161c2c34586870c0220ac395892311c2018c3748043008a029c36a86e102561912491c7090362071c36e84df033609ec14c82930da21b9401e88b780fe0352414c70d0e120e2c38580d710e60fc405786c90dee108438784c303f615f437a838505121c8c344846f0b2e16bc10488a28afb09c420580310afa064409b881b8922054c34fc08b0aee032a144c01d123d035e05786c90e1a1c2437b842107161c2c13a840d01ae1b6414487110d3e165c2d388ab0e2e12043c2c5510add1a7e36480d70db21c241c586f70e161c3421080af04ea1034144871103aa1c3c257801b0d1e1bd426287e10e2a10e426a87850a1e0e5c1ca869f105a1aec01e857f0da209ec09b80de8513006c25f85dd115615d4293848f090e14d429786e50e2a19fc3d886dd007e136c144881a8f6307d40cc467f8362071c170c1990db9035e384838b0e1602bc20682750dee1c3438784c71156035c38883890d1e1bd4018848306620f640c0c48d0ae1035e263840d04ea17740fd88b90aea123c24388e7114600c41c240af8d921c2438686f708421c3c36683f3003202bc38881810de216fc237868b05c2180435186d90d4a035c255887283031c2437b80af0e221b2436680190e1a0fcc210870f030221cc25585b908de1a2c34486010d461794358825304961b6437281530cc221fa332c3470a1d19860d888eb05c70a4c0cb41818e120e2c38580af0e221b34364870d03021b640ea81ed0b2e169c2d987170e2a154429782e3098a1dcc2b542e38e1a1c2405787110d9a060436c86c903aa07b42d987150e1e12bc0b0801907e61bd4332867f0536138c3168829033907b638784af0e120fcc37b84210d1e11bc3c286f50c561c54262877304561f820c0c70907161c2c05787110d9a1c342638273030222ac3b986f5006a07b20c0c2730e12131c37b87110d9200641f984210e1e1a3c23786f50d161a243b986a30bca19842e485d509fa1c5c38a84e909aa142c0d888eb038605440cb86e105c606aa057c7090d921b3400c870d07e61bdc210870f015e1bc40c088730b7a09443a2c46f0d1217943c78923092e15720c0c70907161c2c36480190e1a0fcc37b84210e1e12fc0c086d902c2074412682e108de22643b986f5096a19fc2c3c62d02f50b8612681d100321a2c34486010bca22da0c0c4bf0e121c341f986c90dee10841c5870b01ae11bc2cb85b711321c543b983cf09ba14bc17c83850ada124c0c088a281af1c241c5870b00321bdc387868b0d1221142f2891f0dea1dcc1708243046e035a170c0190e120e2c3858841017e025403e80d78dd21ec437240af8d921b3400c870d0e1e02bc2cb858710e616bc2d187150e2e035c36c81610966094c358860f105605e439c817b02921b740d8819e81af1374384870d098607ec28e84fb10ca1b74170826502a60a5c29d874505e2035c10c486582a2067a2c3c6c90e120e2c38586cd015e006438683f30dee108438784bf10ca1dcc455822b04ba09cc35886e902de1b6430786090c2605a404a882b0e96119c2c381790e7205ec0a486dd0362249626f81988b0f089c0b48499092e17b410f8045054e161c37081af09f61c5a455c5970ae615d42a8852f0e2e167438a4865897e1b24384838b0e161b34057859700321c341f986f70e1e1bd41c28035123e211430786b104561f1c36c824704761b9437485350aaa15b23e3c1fb10c902be384838b0e16006438683f30dee1084387846f0d161a243438601108a179448f86f5015e130436c86b1045608ec374879504a621ca3cac5dd11551ac6384870d07e602fc47880bd00f201f4368808f0dca1b5409287c6815f1e3c2f280190e1207ec4908873015e1574115824b047e1b943748153112605ac370804500ba00f401f86b10da115763ca80be815f1e3c2f280190e1e1c2424c849b092e248c115855d049608fc37286e902a6224c0b586e1008a17cc02e80af0682178a491c0bf074a158a490c4c30bba09cc3b98660923f0bd444046618e12) (q (ReplayFast.packedGroup 6 0x9ec14d829d052e1b7436886e5008222da172c5970e120e2c385840d05ca12fc24087110b7e169c378871704ea1e12172c40d1132242c45540fd81de165c03a86d9015e1c2437b870d0e1e1b341f9801f01fa21cc2dc85af0b7a094c38887150de21ac40ff84dd0c1e211448f86f509820dfc29240fd80ea1b64384838b0e161b3400f80ef015e1c3438780fd0ee6131444c88ab0de208ac12e86b10dd205bc307882b05ca06c40ff8919095e1c42172c70907161c2c262877311321bc445582690dca01f412e86e904560fcc2cb870f05ca1c4425785b30efe1c540a4814b033e1b72172c4c506fe148c039891105ca121c0d3856b0aa2140207ec0750db21c24366801f0e1a0fcc077870f02c202bc37b86f500720bd425a83170e46211433186a10c1e18b407e81b102f6093437881ff03ce07cc38884b78dc21b7427681ed89b2142207ec70907161c2c00f870d07e6165c038806d0706063c25f822b048e22ac37283cf0a6a15b2077c0750db202bc384870d0dee108438784b70dea03bc43983f1096611bc34586890f221a8c2f2878f0caa03f436681ed03620b8c388850f0a1a136427686dd03ba1b82171c1b1005a0dfc0ff81eb00de1bc43708129049e1c7436a41ed805a01c4036837f02821c4417186f081fb007c129855c81df1c241c5870f0e1a1bdc38580750db212dc37a8161015e108407787730e2212bc0f686cd01fa06c43ca86f10f5208ac13186e90d3e1b5405281290d2a03ac22082a70f251a7e34f87188f5300b40c0863b026a01ac31583d90905060626281808f2b00b426282750f6606061ee81810aed03f6016870f095e1c241c5870b0ee60584210806d028204d409486f10da21b540e982e308d6113438b85510c5608ac13782630dca1ba407e869f81360abc413876c8c5713142b8848d0a6a1a7a171c1d30e1e12bc34587910d46195428784d309b221fc36e41ed80ea1b6438787090dee03bc38884af0e1a10841f9846f0c561bc40f681b105c518ae12681d30c550b8e38687090dee10841f9846f0d12179403a86d9003e03bc38886b103da091c0e486e50dba055417140ef8e120e2c387870d0dee1c2c03a86d9096e1bd40578421097e03bc366840d06fe00b4038833100de120c0d881ff03d607dc246813502520f6c1ec86f10dc21b7436886d5122615c41598041050608ac347c7a905a912de21083ef05ea12d425b40ef80ea1b6405787090e1a1bdc210870f07e6007c237868b0d1221142f2891f0dea03bc47880bf031e1b4403c807d0fa103be115824d01de1bc20c7c8f1017a1b4404781230da903be384838b0e16007c25f86b10f2a08ec3744075815e1c241c5870b0e1a1bdc210870f00ea1c440c786cd005603bc43983f1095616e4237868f0d161a2437a86a30f1e236c03681350fde08ac13585690a561b923f7c4c90816206c0c840ef831e1b34015870907161c2c37b870f081a09dc26388ab0d1e1bd436080ef117a01ac0c681e300ee05c20c7c7090dee108438783f3031e21cc25585b90d1e11bc37a868b0d1200bc26486a30bca1e3c46d87ef0ad215741d28921800602e23f7c22b04961fbc0c8418f8e120fcc1c5870b0dee108438784c7031e1bc42df868f08de1bd43458689005e1dcc35185e511b622f4115826104da1ba4372809500fa02e246dc1b103de078c36e86e109b213b4285418f8e120e2c263870b0dee1c3c13988db0dea1a3c2cb85b311561c541e7818e91b709cc0fc802f0ee622f60c880ef8922123c340857080eb02bc384838b0e161c3437b84210e1e07f426186650dea0bd407783ef0d9a00ac0368075026a1bc445e88730b7a12c425bc4b708dd22f601581fd081a09dc45e819107ba123c14840ef8e120e2c38580af0cca1bd417c84c303fa1c3437b84210e1e0fcc150891f0e462114344860f08de165c07786f10b7a16dc2d588730e2a1c5c26e852f0aa2124c2b6815304561b9403e80be81df1c3438486f708420fcc38780af03fa0a8433286f5123e1c8c344846f108a183c17c84c301de1ac4439824b0b5e1b9438a86a582a614ec26e84928ccb07f41bf802f00e103be38483f30716130c37b84210e161c3c2ee827301de11bc4558773079e1bd42b682f5123e149c29a865d0bc601f437242a1802e0084038837f0de903be34485e50d16211438486f70e1e248406bc91f0de902be384838b0e161c3437b84210e1e1b2405780d70de203bc38883890b7e075c34786f50cca21cc36086d902c2006c25786a50d1611bc23583950882216436e82a10f6a018c01e80430da21b54464c1210d290a8638784af0bfe181439686a9119205ec287824109a61354372819d05421c5242cc03f09b220b2352c6010d461a92360c4c5081600c41988483091a0f64148466588420fc4255846f0d16180435186650f690a4613b857081df035c37880af0d921c2438686f7084203bc36c88590c86194c345829110e60fc446d429180361c24210838b0e16103425f889908de0e5c1cc839505221b7435786c104de1b92148c01b03a21c3c0b084df10fe077c370804500c617fc39688c9033a09ec16f82db04820aac37282910dd923260a4815510ee05d243fc19b033209ec0aa82df10ef090437246c1897e074401f86af105a1b9426d85350d821c5242cc6c90e1a02bc06b86f101de) (ReplayFast.packedGroup 6 0xb9415580b70c1e1804205860b05ce1bd420184c907ae0c8c38a440b826604fc36a86d1008600f402e43d78d921b3417386f50dee01d417583d70e210c8e384842b0646178a1ebc6c900ea0c94368803d0f6a06c443288ea864b10d407743238a4e01d4384852d0a521b94439826505db177c2ba42eb8992100c2f0837b03f6149423d848907a60c9a173c07505ca0aac00c86f70e1e1c2417a830707ee0a2c32d88450c1e02dc07b81010daa11640788891058a1ba43708169008a17b2172c08f012a0b8e36a88910dd10aae03a870900f201ec03e86d10dca04fc34b42a18a6a15542b7428b87ee220210ac50f092a142a109c27109921c6a105c3ef1235081e0a881ef0331067e06680cb026e022a07fc40d0fa903f60a082670bb22122079c71f02f5012602481bb00c503060ad8176811312fc44d40758e1a1bdc03a835912020cec1b683670e221bd404480f7018201bc01686cc81131c241c5870b01e61c3c33286d902c21bdc21080890d9a00b4205807100de120c0d881ff03d607dc09a812907b61bc437086dd0da21b54159804d05060b6c32986550ca2179c30c878f0346035424a8399074a244c46a887281e71c241c584c10e16165c07986f103fe149426e87150b3a16bc38b80e710e503ce384838b0e1616f443987731131030607b811d00e607fc37840898cca1b6400f870907e61c3c0b0838b09821c2c04480c10de209340c7860f0c261794415874b0ca211a407981b103d607dc48b817505ba1b840b686dd0966052c15382ad056a0aac43986e50dd21c5c376855104ae081a079c70907e6199436c801f049a063c30987d90c161cac307882b0e1e05841c584c10e16039436881230daa113438b80e710e612cc46a817b02f214a40e281490e2a1b7426e819881cf1dcc2a885c50ad6121c29240e58e1201ec06a827b050e0a0c38a86dd09ba066a060c70907e6241c0ff812f0da21b5403d808f016e182c309872b0e960354234844d0e2e173429284dd09be1c5414586dc8113007c03981b103fe07ac37886e1049a030436a808f05660222060c0af08820f5c23480eb0f220a9c3a040af81da03c404682a7011320bc05e40758e120e2c385870d00ea03dc057859701120b9443985b90b5e168c2de87110e2a1c5c37880e50daa042407f86c90da207fc14e80c100d9039605280f2811302bc2cb807501ee1c34366811b023a041408886c90de21b5436880ef08720a7406d808904161c442dc85a710e61c5c13482c905d502be03a80f70e120e2c385870d0dee108438780af01fa21cc1f8819f0d92084c1618711036212ac07286f102161b5434a844108ba119438b868b09d21fea072c1b101ee07e40f386d90dc20584276850d0d4e1a743c8863508ca110434a86d501ca039c0d142138e120e2c385870f0dee10841f8819f0d9203dc10a81fd03fe1b64378810b0daa1a54220846504261e4437a865505c5085607b870907161c2c37b870f00e601b410a837f002e00ac22086f5123e1b6434a83070cb6058436a80e501c617b20cfc0f70212047c36a86f1014a1a54079864501d6110438b86e1054e11942a1872910ad03f6057807501ee1c241c5870b0e1a1c3c20680fd0e22067c36482a10de2042c36a80a50d2a03ac220845d054e1c5c27482c303620b9c3d4827704c61b6437484af0d7d0b9e384838b0e1601d407b80af0e1a03f438786f70e22067c36482c303620a84378810b0daa1a5422e871709d21bd41c182f5060e12b403780170f050b0e039806d005a0e0a150c70907161c2c387870d00ea02bc37b80fd0e22067c364840d01ee1e5437a838305ea0c1c256806f00e6005c0d881e70f0613b4370419f81ee042408f86d50de2029434a80f30c8a03ac22087170dc20a9c16084e902ce01140e186e90346152c31f86c510ad03f607b870907161c2c37b870f01fa1b240cf86f102161b5434a8441042a07f436c82130dea0dfc12ac02d00dd084e21083ef0046084a10ac709084201cc036837f002e1bd41f7821388ca1c9448f419f897e1c241c5870b081a1bdc38782750f2a07fc2ee88970dea01b42ba85410aaa0fbc17a8307002e00ac24386e911021b6428e81690cb612d427385ee81fb1c241c5870b081a03dc084811f0daa1bc434a83d5112d02be03a80f70e121c3437b84210e1e1b341f9811b023a041408886c90de21b5436880ef08720a7406d8089015e21cc1058711095603f40d881f903ce07cc36c86e10dba058400f825309da13640bd862911dd03f638784ab0a7601e4039806d07060c8c192802f0db2094c07e821304aa067c24986e90dba134c2a381c911b903f617882e70b020b0424980fd0dd1082e14e81ff120e176403682f106fe099401c40af853a036c04480790d9a1c3c05787110a5e175413482f105d607e415e82c10db2082c37484af042a08ec07ec1490efd03be06f80dd052a0222057c7090d9a1bdc38781ff0bba241c150806d06fe1bd401c891f04e6197417886bb04f60a7414a82990e2a1b9436e84db0a5a15fa03ac70907161c2c38686f708421c3c05780750db20584077859701fa0b9443983f1096616e42d785a30b7a1c4438a87170de207fc0a0807306fe1bd417a83170cba196c391872b044e1a2423384410d2a1b5434f82ed05e20a9c161822b0dd2151c04d821e8d3f)))) (q (q (ReplayFast.packedGroup 6 0x13438b82bb0345036638786cd018e01d40a3805f06b201cc0f386e102ce07e436c81ff0e2212bc03780390806005c0d880d8818f017c36686f7067601d417283590e1e1b24481890500321bd438884030bc2130445086d50202010c06386d9006605841e684830922122417d867f0ee1031e2f0840305d6031c09f84dd091210fc44a83d308ed031e0fd88a280bf01d402f8147018e03bc36c82ab0dea008c15042ab86fa0952150c70f00be01d40a380c701de1b640b0889d0daa101c37b87090dea0c4417a8307096a0c6c32d863505421b8402685ed01361ba41ef871709ea0aec2f781a30a82150c0de8873112e1c42150c14701de079c0398381052605bc1ef82bf09fa06aa149c1a9034e0b1c27e40ef805615ea063c07500be051c36680c7002e007c2bd86d8818f1b3403a805f028e1bdc38780c70dea100c1be806f00e600bc0d881ff03ce07cc36c87110dc21b740b084af09da136428486a10e5a03660bd89190456094c28540c780ea1b3417282ab0dee1c3c38482f507ee0a2c422860f017608ac06386d904a608ec12388730dd21b943ba85df0541031e38486cd07ee0aac03a82e50e1e1bdc17a828b108a183c05d822b016e197402f814703f201cc06386d501f21b440778325083e11c438a85e305e214b414a86e4818f0aac03a805f028e1c3c22c80ed05ce0f441ee8873098e23b202fc0750d920ae40a2805f0036007436c842b0de9017e36480750572051444e86d50086101c37b870f01b21b640b080c70526108438884af03aa0d0c07d86d108ba023404d86ad0dd21b9412d849f10e609240bd862d0c5e1f0c354805f068e143c28485970b42139c1d3445d80ea0ae40a2889d0daa1b2437b870f0086036436c80c705261084388834301f61b440ea84af02c2101c22e805f068e00fc36e829901b60204372846902f6238c11582490a171ba424f887288d318b431785e90d5211a2149c709072a058403a81450dea00dc18384b507ea0c6c439865b0ef202342f640c781b21b6436480750572051444e86d50086101c37b870f0526108438884af03aa031c19f834100be181422e86a90136143c28486e90b2e139c27483a78b2a1c5a063c0750572051444e86d50d921c2437b840701b20a4c2108711068603ec36886d903aa1c3c2578161018e010c1d3808d01361ab437486e504b6127c43982490a5605ec31687c30cde0d1402f449f898a177c43743a783aa1c3c257816100ea0514384845d00be0d141a3803f0dba0a6406d80df010210d437287150a5a0e9c33785ed0d4e11a624f850888bb12bc0b085fb0bfe18142f6872d0d52127c0bb85090292134c26a84d90e2a1b7414d819c8687036436c86c903aa1c3c257816100ea0ae40a2889d0daa010c37b870900c617ec2fe85ff0c0a1cac39686a902ee05241a1850f0a12165c273849f09d217b438b809b0b2a1ba21a1c4d30686135426c87150dba1a7c0ce42938e1e1b640b086c900861bdc03a87090dea00dc17a83071102196c2f6808d01361ebc37440d980ea0ae40a284070e1209c421586f505260fd443985df098e1f842b983d507ba11ec23c80c9070e10fc06c884a85271c3c38482b900ea051421586f5060e1bdc17a8311064609c406386c9113a1b5402184071102197432d87230bda17fc04d820d0dd203ec1ef86d10e2e0a4c38884ad09d217bc2a188730bbe131c45c442b84e200c426480770c760d2647384910aed0c8e0ab816902ce1ba437082e383c20afc0d3429380ea178426181fb05e20c8c14e8714841b0174031803d007e06c436886dd02a21f5a063c6c900ea0ae40a2889d0daa010c37b870f0e1201e41cf839907460b8c36c80c702c2108438884af041a03ec36880dd0d32036c21a86e505321c5436e84d5007e052c1a4872d0f3908360ea870f095e01e442c80630dba17fc396817b02ee08ac10681490dca0a4c0ce8487043110860a28407081717841bd84c108f60f4c22b88950912146c29281e90a01031e38786d902c201d420386c90dea00dc1838881018e196c04680a50bda010c36a42e38e120e8c1cc807900ea0ae40a284070d921c3c13880c90f1a023405280a700621b5437486f5008605a4183881111010ae636486f70e1e01d438486cd00320aac17282b910e60fe4171834108161b5409982e688170064080804311b202da173c2e508b203c444882a705921ba438b81690a9608fc21542b980ea1b2436682e70dea100c17282ab00321bdc38784c50bbe0ae436c803302c20f5c372824700ae1c441bd84211142120c07b840b0daa0bec2fd844d808617b202bc161003212bc0ea817b0c5a18bc3e1883d0d5222ec05a834700ae142424f85e887af09a43f942b980ea177c17282ab00321c3c13988b911da15d437485410aa20f541ee853502d21c5c3728231057222a436a42b982020ae430880b485c71b2436682e70dea01d417282ab00321c3c17180f70202043436a86d108b203c444880ef086a0a9c16282c90dd21c54370871702d2152c27a83d70db208ec215c61101750f5e022807508061bdc26482eb06461c4431b81c303450b8e36486cd05ce1bd403a82e50556006437b870f016e183c300882b08160f5c36c803308421c4425781d500c6246402182e28843100c2f0837b08f60f4c24143d780ea1bdc36486cd0032) (q (ReplayFast.packedGroup 6 0x240c14440e58d92063c02f86f10dee02bc03a8057080e1c3c44e80e50daa0cec48180430dea13240188077065e1ba417d816901361dc20c7c05f0de21bdc05780570e1e01d4384835901ca04b409c847308ea1b5436880430d2217fc30087230ca60a2437a837b0e22063c15382af056e0acc37487170dc2097c0538557117d063e16e82d50b7616d413d828310e61c5436e84e30b05039602f86f10dee02bc02b870f00ea1c2444e86d500861a442fd85ff044e1c8c14486f500ee1ba406bc16901360abc2f984a3043d02be0eb85f90e21015e02f86f100ea1c2436686f705ca015c05780170042007c37a86d906fa01bc03880f7027a04c40d881ef03c61b4436a86dd0dc210b403d828300820acc34740af80ae1b34172805f0de21c3c03a8709015e03dc08182b90daa116407880ed054e0f441ed83dd01521ba40b480e501ae0fdc1fc86f510e60df4175847b0c92171c10f854b0e2d035e36682e500ae02bc07b80750572017c37881030daa116407882a701da0f441ed83dd01521ba407286d90e1e05a408786d10dee035c03982eb08f606c430786530b2e02ec16b807904f6036a06bc07506fa0e0406b86f50e22198c25681d30b0d039603a870901ca0fdc37a837d005e120a072c6f70e1e1c2407280d700e601bc0fe802f064a1c42072c70f02d21c2432d8845044e183c10f80bb0a8e01f4439868d0dc902be02b86cd05ca1bdc02f86f10e1e01d438480af0db205840c7839907260fdc1fc86f510e60df41a1813d02621b4436a808f016a183c305882b0e561084415808f0e1e058403a83a702f6126407243a780ea06c40e283a711050d0e03a80570d9a1c240c783f70dea0df41cc80af05ca0ae41758834831f1c3c36680af0db2058402b82e50dee017c37880750e12063c36888f10c1e20ac42280d705d604c436a82f10dea0d0c210c71103a612bc0bd4343811e1c24478860b0e56183c415842d0e1e058403a84c1068605ec259849910e603962fa804d0dc207ac072888300820e9e26f86dc86871c24478860b0e5610b403a81b1038a039436e834109be23ec441852510e6175c294871485e30bd418384b506390bae415870f0d9a1b640b0805705ca01d415c807300de06c401c817b080612bc25984990e2221cc2fa81eb0bb61b8423d804d08b21b520c7c70f0d9a02bc36c816100ae0b9437b805f0de201d409e82b9017a183c2f2882b108a194406b807300de06c401c817b080612bc259871110e607dc2ed881d0dba0bc442a8714815f015c36686f700be1bc438780750e1202bc1f0839907260fdc37a837d005e01c4241806f03de078c17d813d02621b7437086d10daa0a0c0208167009a023c06a872b0be102be38486cd0dee017c37882e500ae02bc388870f00ea0d0c09e818f0da2183c305842d00f6211439580d705d61bd4017807103de1b74141804101a90d0e38486cd0dee017c37882e500ae02bc388870f00ea0ae405e860f108a035c037802f064b1bd4175c369123d035e03a870906b20df406b42b9811a023c36a80e188b203b2057c6f70e1e01d43848665070207f437a807307ee04f40c786d10c1e182c21688450e56247c19d80e480af1b3417286f700be1bc438780750e121b2400c8119015e0e6415c8711120a075c07086d902c212bc02b82a182f600243a440e18d9a1bdc38482b90e221b2402f86f103ae02bc1c98119072a006448288590dba0e640a880e10da200f43da882d0bfa134c39586b90339038638480af0732017c37886cd0d92046400c82e500ea038405a808d011e0a82070c6cd0dee1c2415c87110d92017c37881d7015e0e4c08c83950032241442c86dd05ca01d430785e50c02194434880e100861c5436a85b508b2049c16e82e7854e03c215cc6cd0e120b9c37a80af07f221cc262839900ea100c364837b0bb60ae401983cd090612341ec856a857301d42ed805f0de2046400c82e50dee17e445c86e9012a02d430786010d22010c02286d50dc211640f2847b08ee228c09384dd087d02be03a86cd05ce1bd4201805f0de21b2408c801905ca1bdc15c860f0c020bac1928711120a075c45d8063007a010c36886d5024e116405743258d9a0bac36482e50572183c415807505ce1bd4201801900be1bc438784c1064a1b64019816103a205ec1e68483096612341ec883710e50c9617586c905ca0ae4305872b0c1e180403a870905ce1bd4201805f0de2046400c86f70bf21a4402180450daa1b8422c81e5015e049c368842d007a0392057c7db015d0bc640e847b0e2a115c2cf871685d71b2417282b90c1e180417386f500be1bc408c80190dee01d41ac837b0e22075c45d8063007a010c02286d10daa1b8422c8127015e03c416885a90e2d0b9e364801905ca1bdc387870912060bd41fb828b0e420ae2172c05f0de201d41158243046e093412886e50dd21b6443985350aaa1dd426385708573017c3788119003201d4384884111e2023404786d105431b5422c812701d903661d1831c818f17943c7855c80bf01d402f8359018e051437b80d900e60aac0ff86f506d21c4206cc0c700be01d448189050dea108438840c780be0d6438780750dee0ce4063814700e601bc0d881ff03ce07e401c87110dc21b6420184af02ce13b406c86250c5e18d435485070b2e228423d86d508ae) (ReplayFast.packedGroup 6 0x184a240c9050d921bdc1f0842d00ae007438784ad066a211430784730d9a104c20c870d10e616e4238405d80ae1b2437b83e1085a0e34387830f0902103c20b87730e1a1b3443989010032025c23985450c1e182430087570882111422387170daa0b2446b81250da200f43da805d03620114370849989f606aa240c70f00ae1b2437b83a9075e0f8421686f51206007424088730962151419a8723108a17fc344860f0d6611cc2b386cd08261c343d185a30daa1c5c09582c901ba03c436884411169120602b86c90dea007438786f707c210b43ba84190bba12fc1c286cd006a11cc3078845066a12d436c82730f8d11ce04b80bc88e31c8c42286890d662012132c74b0fb220120a7c265029e1e82234c4b30e1d117616281a6886b02141dc42f5897e0bd2216c057071a1c2a215c72508c9108604180ce880b1dd42ef83a784e60e4e2998574868715cc1d6856c80af015c1c7433184e61eea192c5e103ea137c17dc4c106f6149217ac5db0ae90bc6257815b09da05ec31482eb8f12141a172c1ff11650b76036807306fa00e216dc7750bb612fc44182b90a3607ac28042d78c021a4215cc4570b9611ea144c3d311290a1e21a80de81ff101c13a85df01fe11ea0cec29d01bd063e23b83d50ad503fe1ea807481cb242403240d58aea14d404540af88fe066203fc7750bbe09742aa80758ae6017e240856e80af01d4387805f0de2015c203807f0286035400b86f7015e08b403682ab00de1b5400080050dea0d641c080230e221b6425688c103de078c37486dd0dc20abc26c84ed03461e2c28440d580ae01d403f814300be1bc438787090dee0aac37a831105ea0c1c05780d50db212d40b080e502f6090412782350dca21cc37485350aaa0f7c46687170b2e176c388836909d21e0a072c70f01aa1b640b0870900ea01fc02b814305561bd425a805f0de202bc18386f705ea08b436a84070c5a1894331863505e20c6c1fa835906d221cc039871103d6176c370847b009a0acc0d1845709ea1c5a06ac05f0de2015c03f80af0e1e01d40a182ab0dea0c1c11686d50dee101c01588c100da01bc37481ef03c607f41ac816901361b74370871109b2013427684ad0be6211a057c075028606c4039806d070200ac38881d30db101fe03a8057080e017c378870f0e121b24072801705121b6407f822b0dee063c11680af0daa0004002801d0dea13241438139033a1b44439842d007a091411c86e50dd2054c053818d00fe05ac37082b305ae0f3424482b901aa185c39586010bce193c3da81a305b6241427385970a361c4216bc35906f61ed43888605095616ec27687c08513039400d86c881ff039400b86c900ae017c378870f00ea1c2437b818f015e000c0008005003a1bd407f81390da200f40ce887305ae0d641bd82890f6a1c441cb85ff0c0a12ac2dd878f0d52158216bc6f70d92015c03a80e5002e017c378818f015e000c00080050e12007437a80ff02721b4401e842d099208b436a840709060f341ed849109120ae403f80d50c2e1cac300864f0f6a0b5416f89050566165c38886e103ca149203fc07900fe032c13586e485130d641bd87b50e2217fc30284ab0b761e3c354850d093a159a0cec1390992101c36082770c5611d42ba848d0d0103fe03a8057045a1b54203805f0de21c3c46086e9055e03fc43985470f361db422085970b7611ec1bd871081ff09dc0c080fe81cb1b2403a8057080e017c378870f01ca1b640e886f7031e08b436a8043033a1a441158241049e08d430286e510e61ba435485350aaa23342b885970b8e176c25487170e2213a4482850c845b04b444e419d8e1e058403a805f0de2015c0c786f703a2101c02186910bf617fc113872d01ae05ec37484a9095e12cc38888730bb6098c43740e58d92015c02f86f100ea1c2437b80af031e08b41cc8393033a1c24116839501ca01d402f86f100ae1b240c786f7015e101c387889d0daa010c34885ff050e1bd4481830707ea1cdc43984a9095a126c38885f30bb6026c45c86e8850f08ac143422d81ca08ac03a805f0de2015c364818f0dee02bc203870f0e120b5c09681390daa1b44021842d007a1a442fe85ff0c0a1cac39186a905121bd42648031045a0cbc19883db0922122406582b900f20352116c0570062132437b86c900ea04e4368803d0e1210b4115805f0de2063c05784070e1e0d6423a837b0e2208b437480a7080a032c4398079011612ac2dd80d502a6143c26982b8845b08ac11c822d10e61fcc37242d781ca08ac03a805f0de2015c364818f0dee02bc203870f0e12227436a80430d2217fc39182890dea0a1e0188077019a1ba40c0823910e5039603a805f0de2015c364818f0dee02bc38480e507320e4c16b819d825a04e436a86d1008600f434885fd0e56035413d8283050e1b7438a815109c6067216bc70900ea017c37880570d92063c07283950dee02bc203870f113a1b5402186910bf617fc11380d70dd201dc37a8903060e0fd439b8873095212b447a88b8831f03dc083889d0da9039602f86f10d921bdc057807500ae101c3878709031e039409681390daa1b44021842d007a1a442fe85ff0c021cac391865305121bd42648031065e0cc41ed849109120ae416a80d5055e01e4374825f01950ae613d8283033a1b72144c6f70d92))) (q (ReplayFast.packedGroup 6 0x9c420982050e2208840a7828f85ee231a0a7c05708260c8c216830f0dee1b2437a8387003a0a5c0a788730a8a0fa4146c5ef0cb60cd2110c4e709d213b438b86e1059207840d54205898607ec2f082ef058a0b24160850102e21474245889281a3015c364870f01a61c34191842d061e0e3418980f7086608f406e80df0d9a0ebc1da829d0532040438a86d511ae110422d87170a92034437a84c9112a20c4202871106b221cc475859b09562082068c019085a025c37b83eb0eae182432d80d1066a12a414640d3864610b418786f701ee015c08d8109022a034c36686d50da21bd41388083003a0f8c34c80dd01b61b941d4828f01921bb404680a30dd2153c1028297066a196c113875704421104173429780ae12c42568713030e1c4214ac0a301d50a3611580f700ae0434368843301ba0edc04386e504960bb438940d381ee034a11ec083086603720a7c413098e141a068c01d085a0fac06840d38236045402b86cd0da2105c13880310841034607b842d00ae046c08680970e1a1b4405d843300f20372060c4af0181017602e86f100ae0e3436480d106b2034c17b814f10621304388821986e21bda0a7c14f00ad08362178056829f103c386836f0ded034e06889030de9034602b820d05ee1b240a783ad04560e3438786d906261bdc00d816108d221cc1d3823d049212cc36686e90dca14fc04283b9052a1a6420f86dd0da200fc0e387b50bfa17fc395872d02ee052410c827b051a0a5c06986ed087a03440a286d50903028c064446985ee131429983270aea17742ef8388841b1b240a783ad00ae08ac216870f0dea1b6418184b5006e08341f583e907c61b34389870d030e177c0a2829b870e0a6a106c6f70db208ac02b820d0dba11a443983a704921b34372853f010a0a52234c029063e211430786f7041a1b74115842d00ae14cc23486cd048e025c05b86e500f20a52234c6f7041a1b740148057030e1c440ea86ab007a1b4414c8083026e036a1d6c057075a10be20b8773074e1b321d6c6f700ae0eb41d783e1045610b438786f50db20c3c25a820d0dba0a54372824704921b3420c8712841b00a401f820c852b05543d0420d838e1aaa0a7c6c9085e08ac106805709920e3418982f7065a00c43668017064e1bdc216870f061e0c8c04b82950e220e24202871307da092c372853f02a6053c3308079010e02dc368860f007a20e214ac4c900ae0bdc19680310d9a10b404b80170dee08ac44a81db09021c3436e871307ce092c11f86e50dd2054c14a889300f205ac05b86e10c1e01142fa420d8d92015c21686f508d208341f483e30e26127c38644698dea10b402b84c303f6120438983e9093110be364805704560f841d583af075a11a420784170ee6132438688730d9a092c11f86e9085e1b940a7c1530ef6053c249829709c910be37b81db0dba0a5601f80570dca00640a9877b11260a5c14a816b0e2a1b44370842f0b5e06d4306446987c21b241158469041b1c4437b842d0e1e1bd418784ad003a0cd432d87230bfe083402286e103c20a4c2ab816b0a9e1ba2234c05707c21b240fd846910e6126637b842d0e1e1bd418785450962007419a865b0e4617fc2ab446989861dd420c85dd070a00d43e343b390f60d143da43a78db2094c389434780ca17fc3918878853711f41d980ce84130b1c24c41db89be05443d8419b89c20a6c0cd405d8a161bdc02e86f10d9208243888905074e1b6400d81d50e1e0584257817b08d218b435487c30d2201940218045068e00fc36a86e10a121b7416284e703b606aa234c01b0c0a18bc45343a780ae082438889050d921bdc216838d09921c3c18982f7061e0c8c1968327002e00c41c486cd080a025c43987f70a8a0fb4239860f0c1218042fa8557008a0784370420980ae1b2437b838d09820e9c43985770db2006c234870f06260bdc0b08895064e1c341ac82090362243429d4209885a0f942a28161061e11a400d858102f6203c31784e704ca165c2d782090a39160621683e508d2006c0e386dd09be19fc0cd8149053605e438a862f0b5e09922bbc057098210b41c681fb0aee1c3c18982f7061e0c8c2a2832d112a005c018870d0d9a025c239860f0c1217d43ab8043008a111436a86e10e2e0b1424c4577885a0f941f6870d0d9a0dec138803111d10e9e02b84c1071a0e9c18982f70ac3061c019832c874f177402b84c1074d142e02b805d085a1bc437a850b07d60fa41f186cd10e61c340c382750a66177c0a283870aea11f426383b3006e033a285c70f00ae10b437a83050d92007448186f70a1621cc2a284b1066a196c39188450cc617fc30786b30c5a11cc2b386cd0b2e158438883870b7216b43868715028a10c423e45618a76155c36c81610e7205e436e814909be1ec22abc323041a17bc021804509ce1b5437082c50355142e00e842d00ae14cc2ab8711095a0cd4391850b0d121b642638273080a1f842ba870d0e2a165c213887a8aaf015c299842d030e12fc2ee86cd0aea11cc139860f0db2211425a83348a7706c40fa87ed0f69142e331862d0e4617fc0ea88a68a0f09d42ef81450aea0ec423e449f898e10120c3c533097e09d40c3448184e617741c9405d8de2015c1f0842d0d920174388890509021bd420784170ee61c3436688730b72006423987f704ca) (q (ReplayFast.packedGroup 6 0x15442e0856a809713c402543b58aa21a32012c11b004904fe09f843e804b009403143b189ba1faa1d7c5ab07510eb621182e08753112423643a784ee0a441ee80ca835b05140d643238af2164a178c4bf0ed50bb62d6850e85cf109c23742e58bbe09d43ba857485c311242ce8464835b101c13a85df035a1de2161c4e509250a761ce87bc853304bc42942938a4211fc291428d80a61144074425988b6221a124c5b7049a047442a420d8eea0bd2102c11d08dd07263e0862e835b0f7403a418b831606441308170833b03dc03740c584be031207ec1e3035903e619d834508dd03be20689148167051c17240af8eea174c23e40878b76159a034c3f10b7211ba02cc05901ee10b402b86f7015e0f84034870d05ca1c44077808705560df436c86cd05ba02cc00f83ed0362079c38986e10bbe23fc23d843308621b4438a80f90daa116c38b859b05e21c3a077c05700b203dc034870d05ca1c4421680af07820efc1f086f70dea0fac1f4836901de1b3438986d90bbe09d401184bb0a661c3c2ba81610492121423f85ef0d3a196c18d833f0a1206c40e482e080d302bc02b842d071a0f8c37a831300d102be02b805901ee10b405782e50e2203f404382ab06fa1b6436682dd003e06c40f386e10e1e0bdc14d830f095e0a741d3829881fb016407b80af05ca1c4437b842d0dea0c1407e86d9004612ec19a870f0cb60584124829d0bdd03f621686f5060a016407b80af05ca1c4437b80ef00421c3c1918249095a0a7414640af80ae1bdc02c80f7085a0e34386820d015e021c10286d90e220db4387830f02c212bc12480fd0d9a041436a88d708be0b2407580ab029e21cc2dc85450bde1e020a7c7730b92154c262825d0ae502be02c80f700ae10b4386820d033a1bdc37a814f015e0c141b380170db200e438784b5066a196c39187570d42151414981870e2508362168441088e111436a88cf0e2d0676216808d013a027c36a805d0dd102be02b870d00b203dc1c681f901de0344039810507061b5446b845f0b9a0b2407582ef04b202aa034c05705ee10b41f083e507ce21cc36684c5005a0cb202ec2c101d5016602b870f00b20bdc1c68313085a02bc0a38141025e1c3436686d5012e0f9c223805d033a13143b9829b00d20cb20cec6d9003e10b404b830f10e60e9c2a2875280bb10b41878057071a0c4c017866509a20c8c388887300ba09242a2885a815f1c3c216830f00ae016417b8087040a1b643888161095e0924057837d05560a7414d806f0d9a129c43983a7002e025c30783ed017902be3878059040a1c4412480870db212bc0b086f7085a1c341b680fd0d9a0f9c00f80ae81fb08143888249085a0c3c02b82f7071a0c4c016841705260cb435080c9898a19cc2a28872815f02bc36c8161085a0c3c02b86cd0192119c3458689094e17942a085450a9211cc3898717041a14cc26285c90ad502be37b841f084e067202cc6f70e1e10b437a80590db212d401180af028e04ec097870d0da21b541f183670852111c43040af8dea016436c80230e1e12d40b0842d061e1bdc02b80fd05ca1c441b48249053a19cc33a86a10cc60cd418d83e107d60fa419f86cd0e26142413a85330bbe06c40e485750dba1214057429d885a015c2a085450a9e1c4c37485330eea20ca124c4e709d213b438b86e1058e079c0d540fd8dea016436c80230e1e12d40b086f700ae10b4386814f07c60d9c01c83350e46198c34486a10c5a0a4c0ff818710e6088438a80fd03361b9436e8249029605e20c3c419030d0a4e37b8711058606c40f381f3096d0166387842d061e1bd437b80ef07d6025c0108059028e04ec097870d0da21b541b38429088e0a7423384970d16211419a40598dea1c3c0778021085a025c1f5832301a207e418786f700ae01cc17382e50e2212b419a865b108a198c3078473045601644398545047e19d437484ed0dc205ac14942e786b210b418786f50dee015c38683830986032414e85410a8a1c4c299827310cd0a7633887570d12196c233833d110103262168057071a032214dc38d098a1dcc418429989da056c4074297886214f421a40598eea177c26388ed0aea15041d880590ead088621385af10f506762148715033a1b42102c37f03fe01ca0a7c06f00da07fc1c140ef8d9a03460a080ee8193110422388d70da9021e017857a80bb1c4c3fb871080b3110423c403780ba1bc4364805701ee10b41c6870f06261bdc18780d10db2006c0b080c90e1a021c366823d08261b4407d86d5006e0bdc44a8711120a075425781150e2e15242748059101e1c4c1158468822b116c46740598b42208201bc6d902c2032438680570dee021c3668413085a0c3c07b80370dea12d402c8713030e09d42ef829a80b3015c07b80c90e1a1bdc04386cd047a1b4407d86d5003610b41f483350cb6198c316805902f6238411586e90146201a02cc01b01ee01640dd85ed0dc202343224087803603dc02b810d0da210cc06e80df010e09ec14e82990dca1c5436e824709b600fc0e3814b01a719dc0ba40c980361bdc07b80570236042408a86cd0daa1b44041869901ba036c37283a9086e09ec14c87150dba136c01f81c702960654318872d02ea08ac11780c901461ba2068c057071a0c4c38786c901ee034c38680d10da2043407d86cd0daa) (ReplayFast.packedGroup 6 0x21141cd831f092e125433f80090cd90e6e221846d0d160c2c00180010fba12743364265804211ca0bcc161096a05e2105c20b073e0e6c326420b86b60fcc39d820b0d120e8c3be40c7823a0fc42de83610956243c14e80c70c26248205cc0b904ca0ccc37782510d95099637882510d9902e605c83330df61bbc37f86fd0d960c2c13285bd0a8a0f942218097023a1b5c33b87550d8e12c425586f30cca1c0205cc6f70e1a1c3c37886cd085a0f942de811d01721c4413286d90f7a1bd41b384b1004211c419a4265823a15141f2801f096611cc3e484e4817310b408e830f0b7a025c1f285450baa111c36a84ab06da139413286b50c261e4434080b9040a1b2403c841f08521d1c36847bd823a10b404b82e90cca1b7436481cb003200fc1b787308e7b1ad41cf873c899724640af854b1019128e26584a311151e0e3c183950c81062626681fd0311133e26780310319174e29885d28f770d4c1e540dd8242037210bc537042d128e1ec832e87ff131444440c787fe02fc0638613073a1fd2204c1fb099e06221a4c4c5081215c2172c5dd097e15b20d2c68b0d1221143c784a310b9017e02f888c81ff101c0a280d1019a131c17288b901fe123c2438387112607ec0b882ef034a1472066c031099201dc1a480cc8123024410f47b382d60b8a054c2c1015107260e4817a8f5f00ac09a806e8c9b04741ad864c8f5b07fc3ca427f805e0df413f47a98056050c429439388320e4a23ec38108f9105620a84c50ae9190e2a985c50ad90e5e2dc83f10e360b563df8500843b051c1be8072841f0dfc03940b58c1e190c32980b5017e0b5410e8397041d02a605480ea853b0fc42de874b0fb20a7439d47a3805e0df41e647a18056050c036464d8c9a02fa2bbc4b106be15da3cfc07300da0dfc01c479d83ee1e56016837f00e11d4e3d387528f270df414d478d85ee00bc268471b89d612ac286431b8e3618b41ca866306351e2e203838102860ae23c4c381005607f4038432b899e0caa3c0c4c10f01189e313817c8f0b0e040fe813d00e51e061c6837b0f561d9a3bfc4c105ee124a23ec1430f2e11f23bcc26f0ae91dae2df887a8ecf0bdc418475f86260a3e20b828e8ba7174c2ba475b86fa04f4037475986fe0a6a3a9c02d05ee0cb23a4c11d08da0f1c05e474782460372392c725063d1d060a080ce8423084405f47398f92140235bc6b70a011cde2e3855304c215ca395c3e306e611b2057c431015d1ca6207879e8e3712d438d470b8e16015a384c38d0fdd15761fc855c8cf312c433c46bf84c61afa2d6c12f0b5914261f885088b5f02a42d745578032155a2f1c09d0bc5035e3e280d684cb0f94132447187ca11c2069c14b01a51a3e1b0868e874f10341d346b186be213a2fcc4cd0e1110de18685f885fb0bf421b429b85ee0a6a060c1bd018103fe0a280fe83030f440c042bd897e1ac2092c2bd02490bc626e82f083eb131c447419b83ea066a104c1e9041104560998114842700c410942ab82860aaa2cac5cf0b291c7e1c685868ad302a407a40df8246037a200c40106be150c17f84b1118a15da18bc3f50ad21d6418b471d8042160a38dc2ff02be217a38cc3e70cfa20f423180bc8b87058400f85f68a0314042b443238b860c8a07ec16b01f9031e23780c70d111c4e26e87468db30ccc36c470b81ee044c08f86d1047a1c32384c2770ba214c42ba46f9823e11aa34fc3090d39193634f860e84b7096c32646e98c7a068a361c247017d1afe25f886c8c9b12fc2ee886c85b30b642a582b10c991ae61ab867482fb09040ba849b02f9147e26f81df0a3d1ac626e85d10a49065613e81948d5b1acc422831c8d3f21144404699854e06aa34bc4c704ee0642069c24104fa071406946958ea20c6a347c4eb03a616fc28646838cb60c7a340c01902360f9c239467f8616110c3ab44a389460c7a33dc471063d19de22183630fb919be15681bf0ed9198615885ab0ed9197608f83e50b7a1d7a32ac5550ecd1946014817a8c9f057411a821e8ac712bc2b146378a9211143ab46318ea20cd2315c5ed0c1118a60fe84dd1145148e26085228c3309cc2e482ee8acf16942b3461784a2043c05e4611825203b2305c2510bfb0fb423945f980a213dc33645f18a0e1a122f3c6590029178e02784510b3917660978644865700bc19545d58cf60cdc3ee45af859e03d22d6c2c901d516762fa83ca809300a40244165855a05940d145938eb6159a07cc11f01f1039623780f9067a0392232c3670d0a196c232833d0631161e37c87088b070c1c18f43bf8a5e09cc1df458182b206f40bd441d883a225a2bcc35f00520c7a2bbc02708020c7a2b1c1611239155e41e87c31149146e25f85db0ad6121c28d4309861213ac333453d8b7608e42b3453b8ce61b0a290c5a504a20ad4341413f88f604fc23b450b8be619aa284c5b9074a0e7c2b487ad00d1141e27984490ccd140624b856289cb0f9442e44e18b560dbc08f874e896f13342e28551093309dc435447f8be618721ccc0bd073202d223cc003109911a615a84f5034510f618780970bd910de221835b0cd110d6186816700a217b2219c3a10ad10b9e1b782e6885f09cc1a14125824a03c2210c3fb08d9104e29582450f790efe26383bf0baa0f3c2b644058ba61f7a1dfc4c704e61f821dcc52f076f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9a0d0c0d9071e0ccc38f88730df21b1c38086ff0d961bf4377838103fa01cc3328785061a094403880f70de61b3c00b84b10f920c7438285970c51036602b81a1066603642008363008e0ccc38f887307e21c0436b86ff0d96094c186816109660a8442e88390dde1c1c10486de81b30ccc0d080d90803161c0cdc38b0df50366199871f10e61bf438086d70dfe1b2c00d8253061a058425983f903361bbc0e887bd01b209e404786e70e0e1b4c22b85ae83370ccc37f84b302c20c34129801b008e066c13c85c30e0e023c192c1150da5066e12983330dfe071c0dd86db0dbe0c940cd82090de61c1438385990801068602b862b03420e3a3cfc3ed06a10686199871f10e60fc438086d70dfe1b2c3638253061a058400f81a10d5e1bbc36981ff025e1e7a315c62b0b0d0d4618783508c570e2c21683330df20e3c19988730dde1c0436b86fd0dfe1b2c3638251061a05841fc801f0faa04f409886cf0da601ec027862a8fab0e0419986d70d96007c0b0830d00e601bc0d8803904f2100c15c870680231b2c36b80390de601c40d880108df31c0437e80b30d8d0e6608f81d1049e0e62311c4490a0e188a32fc4eb06c20fbc25688250f35188e34286f88c0f09cc42f455784a2031a280c10b08d90e6625e83988867134c0fa439f87de197c3e3423384660e743a2423387e609443a28501073e08ca1a9c11d0b7a12c418e4317895e1a3a16fc36310850536258858281430fc425985bd049e0c340b0835b062e1f4421985570cf2042c32d884502f20714359841311aa05341ce86230faa181c1a980a10bd90a062db828105bd1cf641482f0834312cc2de811d053a184c05f873d0341217e2a885c900e9217622484f30a861ae22f8c11b10a5119e13984c711ca0cc2231c05102090b86023830d06ca13ac1f788c3106a1ac4391846311e504162f882e0816f0fcc225808f020a02dc1cf846690b7112c027866690b308fc2b24857809e17b2397c82b0fd11abe027808f020a19fa1d1c3f706be018c2ff85e50e4602fc1d188808ac71cbc2b146278296189c3574855895e1fa2397c3650e5d214e0b480950cfd212e08c800c822312b40b081d302210b6e0a182da8c57023c05dc62b0175212627985e68fd305843f4464989e61922180c30110951f261fc88490f9216c213cc4b309e62342086c10d04f223e216ac4ab05aa1432058c7c30bd202c4031415d86ca16ec0eb811902ba1c6a087c849021e2482427c36500360722334c66907860f1c35847bb8a8a0fa433a866310c50d463dd835106aa16723ddc30f094e1eec2f347e180460d6c3f0484d895a0d74275830f0d4e1a7433187c707820ef42f7800b06ad212e1af81d10fdd0a2e1fb8021011e040422686090cb602dc1d1828a906b00743c1431d84a20c723e7c4fb05251e6e08b84250e751cbe397877c864312cc190455d89d61e0a2abc24f086605ea0d0c4b30ab9004e022855700c618f42ff81a10bca004a1ccc37500190c8641a817a82bb155c3534011803e004206cc24d003e02540ae87bc802305ec316883d00220362012c24d0e8e0092009c00f0731003601180130bfe018c006800b0fdd004e01187230e5a004a18bc3ef004616f425e87cf062e0c841ce865e8d5b15442e3856b08ee14bc21f46958a8e1e6a1cac11900420c1c25a824d01b218b441b40d987ee20f433180d9017d044634a83950fdd01a6088842500d10c761fc86ad0c1e184c422831c8d5b0fe405f855d07461ab2399c08f02020e622c9c4b30b2510ce1fa862d0c5e198c18ec7d908660c721ebc01d0b061ccc40d43cf8bba12fc29a83d7079e0b92324c5430bdd13562fa8649043d0bb626a82ec8acb02542a380bb074a15922d8c5290b61212608788f0908f1dd42ef84c70ae9004600883988ab7156c286469580461a523fbc01f0fee05ea41cc01f008a06ec48680248e8b0fe43a2483782c207440bd48358c5a18bc41e87d90ab920ce3398638905b093c40740e587f612c42de81d101c91ed600e86010f6a20b2417c2b3034520b630088450d22003418c4827860e12d40b0880e8f6b0d043da469589760c1c34a8562903b044c469481b820e22b2361c07d0d85113600c808f08990a8608c801902c212cc3de81d10541204600c84ab02c2094c0ea85938b2612740e44805849a158a3eac3fb085710ac2c141a580461f52072c24f06de047c01481a501c91fee08288b08fef155c31646698616005432c83c50cd11d5627583ed0a8a09442dd80870eaa1acc1a587fa8feb12ac2a285bb10291fce1b983e30c8118c625e86308c0716d408986028fd7044c3f547ef8046217a3dfc1170f7d18c601183e90c6205ea175c5ef0d3a0baa3f6c5a91041010602080d283db07340f647eb807a1ed2043c545010d1cc608c87308ea31d4432847e983aa05ea3f0c3e30fa11f7e182889e8faf0fac19a47cb8f9611ca3eac161096a21d43e8c4b50b0503ce07984728f8f12b42c147c1897e190a2e0c5c10aa615b23dfc36d08521daa301c0650c0608523dec1d101e621023bec04703ae018a3a3c3f3023a17fc30285e50e9602fc1cf82048d6b0fcc1cc867f0c260d4c3f4467f8c560e62238c5490b5611143ee443d87d6008404b830b0c1e1824422871d092e126c3ab835308790e6e1f1835b08860c2c236868b0d0a) (q (ReplayFast.packedGroup 6 0x5c2084c52b04fa1ada05bc5bd066608ac11c824510e21b8c03cc0a7019601e404086cf00760a0c0b2404980621e9c0fd8271019a04dc384403580220e4402b83330de61bfc25980350dde093c02486c706fe00b43ca82ab00de06c40f586fd01ee04a436f829d11fa1b4a024c39100ae0ccc00886f3006a1bbc12786ff096605843d384c1061a064c02381d1003618b4312862f04f21f0c31a870700921bf4116837b0b96115c36982b908ee206c09c834d087e1c4c27d8089905e1b7a024c11f053900d619986ff02c21e9c18687ad0d8e011c00d80350dfa0514205403589660ccc1b1885d0e0e22bc10486d30dbe042422584f7107d00461c880570666012425f80890dde02dc3658011006a07f408686fd0702176c3ba8785024e228c21f8487031d04361c8805706660ba436d83f7004212fc37f8307062a0be41ad811d021a082c2db87050d4a0bc4371814904fa01f410883a10c99043625f839100ae0ccc37f822b048608dc371887102a614d435281890c861c140b587070846118c36f40358722015c19980890dde02dc00882e90db61b2c0108049097e0c5417c86ff0d8e00d402381cb02320e8c1158243046e1b8c43881530a6a07d42aa810d032100461c8805706661b2c37f83150dae00e40b08395096a093436381b50dfa0e040ce8010816f012425f839100ae0ccc05b86d703b61b1c0fe802b00da1a5c09a8153091e022c1d341db8722015c19980890dde012405b86d7096e1c1c20684bf04ee1fe4382859f05d21b6c14286ff09e60c1c1af804701421bf411685db041a1b4c35f8535020e115437382d90dc502862cf80a0816f0124206839100ae0ccc04486ef097e02dc36380bb036a1bf41c085db028611ec16d807307aa144428d41b58722015c19986ff096a008c0b0830707de0d6c3e886630c5a1fbc0bc81b1038a052449286da817708ac12082350dc6195443840b78722015c19980890dde012437f830706be011c0e8826f10e21afc2cb85d10b8a176c38287070dfa02862118622811301241c8805706661bfc18383150a0604942ee86e301421b2c01083f7017607ec13983bf0e0a022402a86f906b6108c05b88450b06126c0da86e7012a08c42fa86af00a21b4c36f812f107506d6281833300aa1be41df87050bba12fc37f87b311721b7c1e88051086e041422587070b5a1b4a05bc3330c1e1a2c05b83ad0da61c1c09782c90c31022613981fb006a0cc4247848b108e0e1404440bb86661b2c0108307062a140c36b803902c2091c05d86c70df207fc357806d033f04bc36940bb848e12d40b0807d07ee0084183833306be011c2bc828b0fde02ec42286d30376023430786df0d8603dc32240a180ae0ccc09286e30bba12fc37f8315081a096c13a88970dce15d442f854107ba123c2438707033e1ec427980170db6028436b81fb01a203fc1c288a2814305a418384b5045e052c2f7862502f101261c8805706661bfc1838503002621cc1fa84b100921bbc05086d705d21b6c0da86c70f1207f401586fd00da0d6c2de80f7025204d436986cf009e112c212879b08561a2c3428003086e19b43bb80e90dbe139c34c41b5860e0ccc00e835f008e072c18f83d70e461b4c2ff822d00c6047c37e40a18722015c1998503002621cc1fa80490dde1bfc25880ad060e0e2c0b08023049e028418086fd0d8e0e040a1878b00e61c1c0d8827880930ccc37f84b1060e140c024805501a21be436b835b02c2008c3e8865b0c921c1c45782090541012619986ff09620c1c18a86c7003a0d7c023831f0cb618d402486d703f6076c13886db04661bf40a285e105de0a9c17d86df02ce13dc0da81a285f70ccc3d982090dce1c1c0b4864884670ccc36380470dfe118428383850e0e08cc45782a18dbe1b4c27b885a809312c400e830706be0c7c39185ff0cb6011c19981610bda192438388af04121b4c36f84f70092038c358426f86be0bfc25a802902be08d418d865082cb0fc421281170c2a1e6a029c63500a60592134c535049709bc10642338b9a1f3a0cdc2630ab1064e00d824f096620da0bac62502e9049e26e8884824b09a41e7410d8a2e15b206cc4e30925004e02b80d90336049c1c7836306661c7c43987010dfe1b2c00c811b00261bbc2de82510465004e19982e90db61b2c08d80190dfe0c34261871f06c6011c02a81fb002608ac125823f05421b8c373803502a61ecc20486df02ae13dc0da80b10eca18f4220844b03461b4c15385688027046c00c830d07e20d8c023833310a61b9c3d986df09ee059c0da80130eca1abc086819308821b4c36781250dd5049e1c7819b008e0ccc06c871f10e61c0437f86cb0dfa0ba4186801907f21b6c17d86ef04a204640e588530dce049c420867f0c26055c0b384a50fb21b7c0f281a909f61c1c24d8566824f1c7c1fc808d011e1b4c22c80f501da0b2c16781270dbe1c1c367807b0a410bee19986ff061a130c365805503f60a2437980350aee211415084b103410a86115824b0fce0642144c5e108060dec17d83b109120a2409f41a18e3e0fe400c860f0d661ccc2b286d311221b9a0cdc0d903420a840cd431d817221ca0cdc5870666066a150c3330e3e21cc1f886c70e021bfc3658665061a1bcc1ad802109620c7c1a988450dde183c34586b3016e1b4c09780a910b2) (ReplayFast.packedGroup 6 0xaac365409183a6093c0b0839100ae13ac199830d0b7612ac1f88361018e0c5c1cb882300c21b2c353869d073a151c000879106ae216c39d887108821b4c07b80a701d9012e1578090806b02dc25580110722015c186833309d61bbc05f80cd0d960fe401a804b0d8e07e40a3827f0af601cc379801706b21c7432d80e30b421c1c08a86d3009e023c034843510e21ecc36f40e387f212ac0fc8011006a051c03983590722015c199827f0de61c7439186a10af6005c275830d0aba141426982070db606dc36f87b30dce08fc33c404b89d60ccc18684ab008e006403488710f66012c27f85a10b2a1c1a034c09502d2151c2f3404b86661ecc44884ff0dbe1b4c2ca804b08aa1c1a01ac3f90722015c2758333061a12ac37e8361006a1b1c0fc80b10de600bc2bd813b025e1b3c369806910b61a12058c3330dfa0c3418a871d0706196c039885b033d00d62dc839100ae0d842558019023602c428480348163006402385b906c20ccc186823f10e21ecc36f8167038602c4353871a819b0e4402b8333002209c406886c701c61bf41168407028a1b4c06686f3070e0fd4358844108aa11ec2e7870681c70d94023827106660fc42dc80d70d6219b4379868b0f4e11b406fc0f70199035e199844b0892037a05fc0b70722015c2758333061a12ac00886d702c202fc365801f04a6035c37e80e30d8e051c16e81b103ce09e440784ff0e0e151c2ca887081c7094c00f84ab0e5e068206bc25307f2007c0b0839100ae13ac199830d09560d842dc86af10221a4c36986c70a8e04bc0548870817f058405b839100ae13ac199830d095602fc37980d70dfa0aac11686c70da60d940ea801b01c618b435386750ab61fa2071c0470f860d5c2f480e300c5035e0b084eb06660c3425583610b72035c3638141005a01b40d8871b102a1a742a1885b01bf1c1c45786d281af16e41b0816109d60ccc18684ab008e075442e871b0e0e1a74457885b0da502fe0b080b70722015c2758333061a12ac18a83f506ba008c3e883110cb619242f787070a8e22bc43886d307be216c37e40b7802202d638883330e0102860e984ab0b761ff425585bb049e1fc4030407d8956151c29e40618b76093c2c9403587e21d1405f839d0e7100962838685075d004e00e814c802321a41c880570666140c0088035002612fc37f86f30d960c343b980610dde009433286c70032011c08c807d0dfa176c45c86e7046e214a03ec0350722015c19986cb00c21bbc00886f3004a19943638119008e006417486db0396140c00987730dfe0c3425f836305be17ec30085070e0e17142a883b5117215cc37186e7045601f413e80b4804b0e4402b833300c21bbc28180350026004437987730dfe0c3436586d7003e0934012837f016e1bf42ed80a10dce035c429804f00a21b4c36f813103d60b7206bc0f7020611ec22c86d2816f00441c8805706661bcc012837f00c21bbc01a86cb0dae093400f86ff02c20c342818013097e047435786d3016e0284373809510a60d3c02886b50dbe16ac0f580e70e0d02de1f9811d08c2093419983910b2e1744382843908461cec344874b0bca195c36188f104921b8c36786db053e037a050c3910a0600d400985550022015c19986f3004a0dfc36586d7003e018437787730dfe12fc2b9856b04ae149c24386e30a4a01f40d881f70c4e1b6a012c39100ae0ccc03086ef006a1b2c36b824d003e140c00980110de61dcc37f830d097e1b1c01980470232214c4388555004a1bf42ed837b0ad612341e6402583a20ccc1b180250b2e16dc03cc56b0a5e1c12030c39100ae0ccc37f830d006a1b2c00886f30a06004c25f81250bba1b8c02486e700c208c436b866503f61b1c1448019008e17c437e40618722015c1998503006a004c09286e30dfe0c3436580110de6058400f824700c21b1c37c81ff06fe1abc0cf807280c300d41c8805706661b2c2818013024a1b8c123801f00221bcc2ee80490dce1dcc37f830d008e214c07b811b08161bf2024c25d0aaa0ffa01ac0110722015c19986ff0de60c3426087a7006a21cc02486ef00c21b5c25b82770cca00c438387f90d8e1c1402380790dfa176c1bd84a280f30d8c05040618f4e130419980bb00c21b1c3ce837f005a1e5415586db00de0cbc1e681eb0dfa03dc094813507b2123436f86d30d9e15c42b580510566112c14182630b2e1dbc04d86e680c30ccc37f80470036074403086fd045a176c36986bf020e1b9c06b809b055e17fc30e80e90696206a030c04706661bfc1868363023e0b7c2fd86010a0e194c38385c501de14d429786e305021c12024c7a709820ccc37f830d024a177412d8275083a1eb402486e30dce217c2ba83d90d8e1b5c0b4822f0e0e123c243848d008e006c3d88895064e1b6c37e8359038e052c2838174806b00441c8805706661bcc3d384c10dfe00d436b82e90cca00c436d86c700921bbc0e580790dfa08b41bd86d3065e0f3408383db09220184115825f04d61b9c37181690a8e026c157827d0c8d018608381cb008e00c4199863b0322133c09c81e502ae1b3c36f803b09ee0acc0d1863d0f86188402d8061069611e203cc39100ae0ccc00886f3006a1b5c33286c705d21b6c02486ef039600c43d384c10dfe0fc408f85bd016e0424371815304d6133c0c881e500f2))) (q (ReplayFast.packedGroup 6 0x16fc08e807f01121bcc3b980250d8e022c34586850d461c9c10a850d09a6125c10386db00fa1c1429783b70e0e13f42248589086e0a9c15886df01fa21c2045c333006a11bc1d48423014d009601a839100ae0ccc05b805309d60c341b080790dde16fc03f80890de61dcc08e83f30092011c00c877d004a1d1c3838243076a1b8a044c021095a1e0a03fc0b70722015c19980790dde16fc1b0805307e613ac01a8049098e06c40eb81cd0d8e1b6c1038151032e134c271827b0e0a108c102868b0d0e1a8c35d85050afe12b429686f30dc600bc3ff40798722015c18680b709d60ccc02980350092131c13983bf0e0a01e43ba884711ee01fc2ef8607091e14d4243854107aa0f74438813f0e0e119c371816906b2166c00b82310112205425686f304fe1b1c023885301ee040407086d2811306c40cc86db09ae073c40986c7095a09fc37940798722015c199803500920efc382830d016e13ac02980110dfa0fcc1b084230b6602243798021095a01e40d8864081130ccc1df8705061a1dcc3038707020a011c02780510d8e1b4c36f802f053101e61c8805706661bf41b083f309d6008425680b1073e046c3634053806a012426380b70722015c19986cb081a09dc029822d080a1b4c38280790dde16d4044808b0de600c40c0863b0d82032c09c847501a9022e027830d09d60ccc256835d0aba143400286a7102a0d5c2a084550932171c38340898362075c3d086c680f3177c07f4053806a01241c8805706661b2c13b80b700221bf402980790dde02243798031030218ec360838900d604d438440898722015c19986fd0b7e0d8418684eb062a12b432f8383106a1b3c3d786c680f30e4402b80b706c200d413b840d061a0ccc1df860701a2035c38287070d8e108c2d980470a0e041434283ef08d6037c37940538722015c19986cb009202dc01a81b100a61bbc0eb81cd0d8e1b6c01581510d2d014e1c88057016e0d8401a840d061a0ccc1df860701a21c1438386c70846011c0e781050db60fbc10986f2809302dc1c88091095e01240e98053049a015c0b0801f066613ac186817b101e18bc2a086a90d1e1bf403c8365069e1b1c2e1808d011e1b4c09880e080f300d43ba839100ae0ccc05b84af011602fc37985970b6a131403c40538092024405b80350722014c3658057081a022437e80a10de60d7404540a1845a1b4c20684c5055602ec363801b020e158a045c39100ae0c3405b84eb03a612bc01a802302221e0c11582350b2e017c2aa887081130e4402b830d016e13ac01a840d02c2074c25785bf06c20c5c353869d0cc6216c36980a501121bcc26280bb0392213c00086c706ae1104308408980460fbc3e84049816e024425780350722022c05680530dde015c0b0801f09d60c34024807f10e208ec04a8089099617dc383804f064902260d881d50d8e051c16e40498722015c18680b709d6007c0b080ad006a004437e83f306c2012404484c50ee602842d385b3014f1c1c1dc8704814312bc0e488150456091c2a083490a6a1b8a044c39100ae1bf41b0830d09d612bc379803907061f44170865b0d8e216c0cf806e80931bf41b084eb095e06c40ea81bd01121b1c36f84fd0162172416386f3034e01240b740918db21b5a045c0b7006a0e44257808b0eea014c377807f0bbe21c40af86cb00ae06b413a822d09d60c3400b805f0da61504027809b0bcd022e02986ef0d9600d420680b7095e00441c8827510be1bf4383805709fa0c340b084e90892169c1b080890a1a208c353869d0a960d5c42d8871008e1b4c363812f015102260d881bd0dbe02060d481ab057e05ba029c39100a501f61f9842309ae1edc102407b82a2036201ac391006a01de37f80538666015a01ac87300a600d2030c1d3014212840304053816e16ec1c880570666024436b807d00a61b2c1fc825102ba1b1c03b835906ba1bcc017875b00e201bc36781b103de078c098807b021e1b6c36f86d30bca0a0c159880080ef0e4402b833304a20fe40ae86c709d616ec25580770db6073438d82d50d4e0e942958529107a1b8c382810f0d9e04f4151828680ef0e4402b83330b76081c26984e30a0a1c14350878f0b61014e03e839100ae0ccc05b805306ba0d9437982ab0d8d014e1c88057066601f411686d3080e02dc04886d709d616ec03b86c700560aac0a186f300da23040d881e30dce157c02986de80ef0e4402b833300fa08b4369804f080e02dc04886d709d60c342dd84ab03ae041c41a871b0de61a9c34e86a3099200c43e186350ca6018c40f800510e2029c12f8077019604e40458153031a05ac044407d8722015c19980b701221b5c275830d0b7612ac00886fd07e20d842ab86cb018e1b1c01580cd0e361a9c350869d0f221e3c42d879b082601f436986cf0dc621c409480810189033601583330dfa06c40e681c100e201b436d86df070603dc09a812902a2132438486d30fa608ac027844b0d2a1b9a063c39100ae0ccc2ab86cb06c20fc4275830d0b76011c0eb871b0d4e1a743c8835710b61e6c22086d311921b3a048c39100ae13ac199830d0b7612ac0b0824f03a6213c36380910dfa02fc1a7835d0de60aac365801f0b860c8413c8069011a023c07b870710e2096436940bf8722015c19981d302c213ac42786c7061a0724088801f0de6) (q (ReplayFast.packedGroup 6 0xe3c263811b02ae05ac0c888710a9e04dc24f809f017e02ac06b83eb0042110c2f1859d0196011c2ec80d082370784029815d01b2035418283bb0352069c27382a7057e0b141638871019602ec04f854d08a2156426383bb071e23dc21780d70b2e0f8c40b40d983920344264815d07760e3c0c8875f026a0c3c0e780bf01ae046c0bf818310e61dcc14d853306b207342cb81e501b208ac2ba4183817e035c08d815d07ce025c1dd80b900a6082433b85a3017505fe0e480d102ba0eec1c7875f017e04d406b811b016a0e241bc829b039a16e4439413582ba0eec1c782f7062613243c0840f065a04d44398533030606140bf81a9034e13f42c8858f0ad504d6264815d07760e3c20780e30f0202d40c881cf039203443af80bf0032025c1f684ab03de076c438816906a2014c37881d70269076e0b581da83df05741dd838f0f0202d40c884ab0992103c071875f017e025c18781b103c204d43aa80b083b706a40d382cd09f907360ae84c9077606440e781c901a20e3c3af80bf0032073406b8781016a076c43983ed09561f2c128823f01621ecc43841db899205741dd8313071e0bdc207832d0f0202d40c881cf0ebe02fc04b81c901a2127c05881d7030608ac0c2817f04c2069c43882a702d21db20c1c533081e1e0417b84150ae2037c2e384fd0ab205ac0d481d903060b0a0e7c3bb071e15042a2854f10e621c43b9853304c215c20e6c15d07760e3c3af80bf07ce118404b8191061e072406884c90fba19dc2208447088a014c06580bb01720b4443980f5053614cc055838904c2190a0e4c15d07760e3c0f1802f00da01c407b835906fa0dfc06b80b503220c4c3af81c9061e1e3405f805310e6025c1f384430b7215143ee41c982ba0eec1c7831305ee02e42688872836b0fb41f280bf0556035a03fc27700fd04d605a835900a61bc409a86a10f1e05741dd838f03220c4c14780bf010f0fb41288086826b014c37885bb09921bdc0ae83bb071e0bb428780cf09b202dc17b8134831306440ae8305062a0d6402986f10dee0eec1c7818901a20e141c3801d036a1c2c047887307d212c4355803d047a031a0c4c15d060a0c541ac80530de21bdc1dd838f00da06c40fe81e303de02d41c180cd016e12b4276816703da1fd435088730ce614cc26385410311071e0ae83bb071e093c12088730f0e0312050c15d07760e3c1278241046a21cc062887108320214050415b8702056a0dbc04f013a114428541b5836207440e581ad812206862be80b681b3057404b83bb03220c3c1c7878101ae0f9c06c80d10d02182431b80bb09f606ac0d482d102ae113406540d982ba0eec1c7878101ae0f9c17b8097015a0c4c0c8875901b220244398091002e151425980b902c20d44029419f82ba0eec1c780ad05a607440e980d1016a0dfc3c0829b063906760b0819082bb10b4199815d0df5065e182875708c9064637f83330e1d05c60118170831f007c0ac811d037203ca0c6c1d1049a0fac42540f986d61ee41f180f881ff03fc39084728313106c148418184a616020bcc5bd06ea1d74210417584a61fea0b8c1590bd9059608182b701d10576008871e82b704c40394153808e007403141518e0e1694381414d90060cba0a2c537097e10643bc413f8a6e092a09ec53704da083209dc2b10e9d04de13a84190a66237c1c941358a7201ea093c3e70e91021e2558086824b008c4134111803620da087c3650ef904361f187de82130dac3da4105871a1ca2047c4cd011d012e11b804a82030fec1cc40ff80421f5a077c01f1009039e011817881c70e343b34079805a01e2070c4c30d49037e20885d281b30dfc19540d78dfa0ccc38640d58de60ccc37a40d18d8e0ccc36440cf8e0a0ccc38a40cd8dbe0ccc37040cb8da60ccc36a40c78d9e0ccc36840c58dc60ccc37240a981521baa05fc6cb06661b32058c0b10ddd02ee38383330e2d02de36d83330db902c619986f081530ccc37640a7883217e2052c5d7086211f203bc26300ed02861318480812b176c208856a811f09dc2ed8392811716ac465408981061f8a03fc083026a033a03ec5bb09ca0db43e64079810a105c133874080ef154c2b7405786d60d1a029c2d300b200da024c15b009100d629f8034809313dc407403589be05543bf402588a2024a008c869072201dc05b803507220124263805300ae0ccc03c86ef00221bf43ba807f004a0d641ae8365069e0d2c37986c7005e1e8c037875b00e2120c24680f702621b3c0f781e307b21b4c36d86df0692023c14182b304561dba012c035016e0124263839100ae0ccc03c86ef00221bf43ba807f00a6009403e86f280ff16d42d480a680fb015c199807d0eea131c03f86c7005e1e8c1be875b091a1224038806f09061b3c10381e301ee04c41e983d90db61b7c36986ad06920a0c02882b3011e1c1c11584550edd01fe18684eb0666011c08c80190eca018c22085fb0c0a18d4354850d093617b4226808d012a1b4c07a8871054e0b2c0d186de80fb06c40eb86c7005e0df40384025806a0e4402b833300221bf43ba80790dde0c3405b84eb00a601242638021095a0fdc3e387230d42009404484ef0b6a029a012c1d7039a1b1c36d820709a6138c28285b50e0900461c88057066601e4377830d016e13ac02980350092131c00883f306c2) (ReplayFast.packedGroup 6 0x131c2748549095a13f4299811710e209842b8813301fa205c2c4800f0a7503f615382b501fa0332099c44108a604c4078822501d9045e2a483bb0436027c0b482b10ab220641158570821b047408b80bf026a031a085c1590be5039e048802302ba0f8c18283150322039c0808161016206c402984430fc204cc32d884501a2042c086809d10ad04361dd838f025e01b401c8187039a21cc4388545013e0f2a085c35b02ba0c1418a8461016a0e0c275807310b604ba080c15d0322039c05880530fc2196c1ad8443096a0f8c18781610fde08ac08080b509d60c243f9885b039217bc02885970b4e03442a780cd017604bc43881e7059a0bba080c15d07c60eec0c88161096a039c058805306b60c3c3f7822b0fc2198c3168845071e040405f81fb012e21cc1a885410a660b92080c30f07760e3c0c388730a8a08bc47081cd10e1039e0ae83bb032212d41f1830f02c20e3c230810101a2042c3f0835b108a1c8c331868b0d4218b418b80b501ce06943f7827d029208ac1278241046a02fc43980c510e2106429984bf010a085c0a286430ae2165c22f8223049209ba073c1b1038a02dc26f81990292055407382410189042e0ae8191096a0f8c37b83350cc618b408581b103a6071438886dd09be06640a4815510ee039a085c15d07c60eec0c884b50dee0cd4331862d108a1a2c1b3830f02c20e3c3f7827d049e08d405f887310e214cc08680f702160282086c15d07760e3c20c86f706ce0f8c04580dd017607bc388410182ba0eec0c884b507c60c3c1c7811b021a060c08f81d10202196c39180bf0f32003443986370bfe037411582350a6602ec0a9871105331f04438428f8266057422183bb0666011c1858363051e064402e8313016206b408f86f305be1d941f185ff092a1c8c2c1428f82ba0eec199840100320074133c0bf039f1d7c06a4179823e04cc0ae84430776011c185836303220c4c0bc81ad0122058400d82df0eca17ec27384f309ee17b405d80cd013a096c0d541ad82ba0eec199840108860c2c26480d9051e073c06680bf086e0f9c04b83ca82f305740c8811f0266110c199804708c201543798385073600740bc85b70b7e21cc06782bd016904ce0d881330162075c0e881cb035a02d2099c299019a06c40ae84430776011c185836303220174040809109ce058400d81d50cd606dc05a85f304ce08240468132853306ec0df8091052b0174058413381d603d4099845e85171a7418b4289861a2122117c3e5045d0a1e046809d0252201a142c3c90bed026e04d80fb10150a0627a883308d109f6126817a84f7006c0dd827484f30acc13ac5e90dd103fe01080fe84e70acc3b1427187ce047423941378562193a065c1370195028605080ca839b0734065415b82b6032a137c611019509b62ec80ca84b309640654115822a032a135c6450195099e16280ca8247048c06541338266032a12ec2cf019503b607680ca81eb03d406540f181e2032a075c0eb0195048609080ca84b70b4406542578596032a097c12f019508b6127822c84a71fac39f87be8497047c1d940a38146032a124c4470a0108f646b80ca827304e411e40ff82060fac07f41318262032a083c09d0086041c3b841818972007c0c0424784a60fb42fe87f70c1e002c16b423f823e16dc173423b8b920d0a11cc5c7068508ce00e885084630fa433d422f813a111c1e5412d825a032a116c1b902b218c2109c09f055a058c26a4211808a06fc03141298252032a105c3e9097a1fba103c45b0195081618584eb095e062c335412b8256032a0fdc4b302c2151404b801f0f3d07d625784eb02c2006c1b2804703161a7c28641ef8b8a01da0e4c047003a19a20c5c3bd078e0f141a84185887a0fac1324183823e074412683fd001905fe19b83450e6104d620c807e81bb16fc1b980110b0e0644256815d07c60c0c18f88450d161dac395841f0886111c06586f70ed2031c04180dc8113106420f84270852033c04480c682370dac1af86f680bb0574029830b07760e3c0c88183026a032c0bf805d10e6131c08d849f030a033406b8051026e02fc04b83e7031607242ce4137826e073616081cc831705741dd8191019a13dc02884c706260c2c04b83e70b3a19c400b80210cd6062c06a83590fc9073609582948307055c0b38169019a0b8c438413582ba014c228804f07760644185838f026a21cc08d849f019a035c27b8185030602fc0c3875f016a03541ae84ad0d71060e0ae805308a20274027830b07ce16740c181c9803207e40684185898e05741dd838f0a82152421785c90175060e0ae8451013a013c18586710b3a19ac00b801906b201c4068413582ba014c228809d009e06441858545026a02fc1f683cb0b3a005c00c802101a203540e481f9019a01c41ac8436826b05741dd81910a8a014c228809d009e0c2c1c7875f01aa0fa425883cb0b3a129c00b801d09ee034406681e3028201b202ec15d032205fc0c18135011a025c04f80bf10e204ac02e418382ae059c06681e108b905fe029815d0886113c06b8115017504d60ae83bb03221514189805306160e3c09a80d5099203643af80cd017e014427b83ed0b3a19c400b866b06b2053209ac15d0a8a014c18583e9096219f433a835109ee005c00e80cd0532034208dc05302ba036406a83050776)))) (q (q (ReplayFast.packedGroup 6 0x18940668435008102ae1dd8191071e09341278235048202fc4398871018a1e5c2998269016a02843f680ba8143171c03b404d82ba0eec0b98191096a05841c7802301ce035c182804903621fbc0bd80a507c20f0c1f5862d0c5e17dc05f86630f861aa41aa813910f21bdc06382f306820cfc40e80d103d6077405a80b7042a034c2da80c5052e033a020c1b10046040406b815d0776064425a817300a602c437b838f060a033411688730eea14cc02080d10406063402284bf012a0bd405f85410456098c109887080831bdc02980b102ba08b443981b10046040406b83bb032205841c7830500d2009409c80c7008202d427680a50142013404940a5896a058401183050fde0f04407404183ee029409f80b7019e031426d80408093039c06b809102ba06440b08023062a0d6408d80d100d201cc03780390092016437b80b106d20cec19c80b503ee07ac05b80cd01a608b4062826910e5012618a811b01a20d6407380d700d201bc01c8073036202440ae8191096a05840118305069e0d341ae80b5016607ac05880cd0126028414280488127027413c407f8166035a034c14702860094058401582ba035c1f18025060a0c540c880e70056005443985bd0a8a01a407b81290736027422385d50ded01a6036806f03fa0e0a012c15d07760b4c01280d701ce005418e402582ba02fc1f58021060a0eec1c78025017601fc049824d04a2090c0488873018a01a409e800b015d024e22980930a92064203fc025017e04c403f8091049a02aa03fc13102ba0c1403f806900da002c0fe80af816a02bc0c840ab82ba02fc1f58305062a024401c806d00de06c41ac8381016a12ec0ce87ee804b02fc0ae83bb00960094098820703060542025c24d04a208dc048887301fa21c2012c0bf020605741f58021012e11cc3048227004a21c402582af0122193c2a78190804b0644010815d07d6040c239860f012e0c1401284a5092e17d407f804f0ded00960ae83eb00420c1401286f701fe12d424d81230121012e05f815d0776086c11b80ab02a2040c2398609044e06440b480eb00950546098820701d9048e0ae83eb0042025c07e8873096209441a886f701fe04c4103825d01e103f626387750e6d03ae1dd838f0a82153c2a2887110e60984263823880ff05740108097060a01a4005807f017605741f583bb0322152405780b5098603ac3c280f50bd6031c43986130c2d02be0ae80bb0a920fac2d484e901fa12b443982510d2501fe03480bb02ba0fac010830507760e3c0d881e300ce07f406680af016a014408b86f706d2048c0c84069817605741f58021012e0c141dd838f00fe02bc034815103c6033415a811704ea056e0b3819082a301cc1ac8381016a064409ac4e9024712b4320406983620574182802107d602ec03f8073070202d40e080cd0322076c27480fd095a21c4034887280ff057404b813108a6059430f861d0bea19c4252819080f7000400b80bb0012057415a807b01a201fc0d881c100da01c405a835906fe0e0407580d501ae00842d583e3017e186c094407f82ba0eec08b82b5000a000400b838f05a6068c31c872d00fe1bdc0c883130a920a04254812301aa0bdc3a980e1101202fc04880ef0169048e0ae85490962054443940e186260e3c17b87530f1a1e8c18e407f8c7a188431f8001002e0574227835706b201bc07b8479026204a406b80bf05fa0d8400f80d5016a1994048407b817605741dd8117056a00140008009071e09ec00e801904ce024200ac29500fe165c18283e3098e0eec1c785bf0b5616dc05a80bb019e07f429880a7017e025c01082bd09ba06441ac887d0a3a03342738167002a1bdc08682710c1e18cc422831905e60d0419f80e100f60bc406280b7029206cc0ca410d845608dc2e08870802b0c1402882fd002901fe14a830507c60eec1c7810d03220e6c03f86f70d9a0d9c04b8471017604d4220844702b61da4063812301da060e078825d0155056e01083bb071e14cc1f1868b0d1221142f288c304ca02d41158237053104d61dd838f021a06441cd807f0d9a008404b86f706ce0c141f1813508da125c392407f80560eec1c7841900fe031c13b8287021a0c141f184c707361bdc299839306ce1da414884710d12150405d86710b161634223812901e1043608e810d005602fa0aac3bb071e14cc04f809710e202fc13187c0826b0f8c1dd8135071d054625a809100ba02c425680b503fa12a40ae830f07760e3c2c2800901d603d406b85ab07c604d62ea8197002e043207ac38f0a66025410682610ab103ae0ae844508a6056c06b40af8b4a167c2d48873019e02d41c080ae801305741dd80bb011a027404f809710e202fc07582a704ae002408b80cc81d703ac07a812d08bd045e27a81908013057404e8097017e073405883c3079202ec08b80d10012035c08f85ab09c21d3c1b186f68013045c068815d013a025c05f81cd01620f241e38003001e002404683bb071e02ec09c812d018e03ac0898257019a06fc0d1863d0c7e1f0c362869100c616240a883590b3e04ce05780ce822f057404e8097017e073405883c9078e003c004808d07760e3c05d812904de03ac22f8257019a045c0d1863f0d8a16242cf85a9019e029405a4117836207040ad80b481fb02ec2d4815d060a1dd41dd838f0a06) (q (ReplayFast.packedGroup 6 0x1c63fa8872800701ec06b801b01a2008c06a801700e20dfc05a815d003e02fc0368129088e050405883bb071e105c003800305ee0c4c0c8832d095e13144398545049e1e9203dc07b0122006c011801f01a2035415580be80f7036406a8021003a02fc3d480d08003005c07a80d1000203f41be80d5004601a4048807b00d903f600080f501a2005c038806f00f6050c048801f017d000607a80d1002e05741dd838f002a035400080b509820dfc189814c8003070400280f501a2005406a80d7000e005c0ae83bb071e0bdc189819109da000437b836d0fea10ec439400182ba0eec0c88313000e00041b08443035a199c145809080f7001c03d800501ea034407e81b1002e05740fe80b501fe0354012801500d201bc1ac8189032213c407584ad102903fe07a80d105a603860ae83bb0992038207ec15d07760e3c06f80910046007c06a80bf0556035c2df85bd016a03e63ac887281bf0b4c0ae83bb071e07f405a85bb0b6a16fc43980cf01ae131c06f8277004a038406a40f58036024400e80d5003202fc0ae83bb0ebe0e3a049c30b0126081c09681bf008e03b4078808d054e17b413a85fb069a0842049c1bf008e0c2c04e845101260d3413940dd8362057404880dd0556050c06a8073060a008c0248381016a06440e981bd02c202c40668059010213ac27e80e5836e045206ec09101a2074400d81bb03aa02c401b80cd016a011c104819d0322034e00480bb02ba15240548288814f06c402e80b10f42029c06840af82ba0eec1c782ab0ebe0344056c01b012102a60ae83bb071e026406a87810ebe02d4257809080bf057418780bb0a9200241dd838f00be034405480d50f0202d4274804b0bce011c01b40a980be034400480bb02ba046c05480b509d2012c0e480368153017c068811b02ba02ec2a4800907760e3c0548091015a21cc25f8533012902b618783e904160d4412780368153046c0ae83bb071e04e4063830f00ba023c058887302260fa41a886ab007a1bda04cc4a9095a12c425a80b510e603d4048405f855603543cb815d061e02ec2a4800907760264058805d00b202cc048804906a213cc0db80b5024a20841f481cd0456165c439855900bd026615580d50286002405d815d009602d41c08073008207f4048408982ba0eec1c784bf0a660224068875901aa009404a8014811305741dd838f0a6612fc05d85490012003405f809501ae16ac222811f01320e4c01380d505ee0a6c3af83590a321454048817909261bdc0a480890e9a05da013c11b004d026611582630cc221c204ac41905ea066c04a404b861e152427485a905d6179c410834f0ded00460088587083214cc2a980a10ae2035c26280e701a900a60ae80d5060612ec014837700960c7c1e0809902c2072204cc15d060612ec04c81611019012e06a86630c5a012c04cc15d060612ec014837703aa0154080803702c2215405580d680971c8c06a802906ee05740238161040900360ae800d01aa02640668045012e00641dd838f0232064418781670bea17b430785fb04220d6414d860b10e500360068091009606c4053c1d70396068405a404b801a024408d802701ae057418283eb00320eec1c78191014e08ac128804b10e602ec3ba8533098e0bd42ba80b50b2e04d2053c11b07d6025c00c81191082061430781090ded003608d815d07d6046412681d1001a12d40c8409982ba025c00c83bb071e046405682d301b2024412681d10132035c1f382710c1e184c300882b0e960b7c37b836f02fe1a4411f80b905ee1dac00580cf10e61cf405a409981b202440e88055015a00cc0ae83bb071e046404c80a706b20bdc08240a7808e057418581d1012e006408c80630bf606742f6409982ba0eec1c7840f00321bdc3c082f703220c4c05a84af065a0dc412384c510e5022e022830502361d8411940858a6610641c9807704561a6c4384027810a165c2de85bf0b5616dc439815d016a02ec06783bb07c6009c1c780bf028a029c2988419018a024403b8241005207444388191096a218c0af8750810b057400e83bb004e064418180bf01160e3c1f1811f013221cc25880e5063e08c404888450456091434580c504421da4042877b019e0a8c063408b823e022c37b409987c6047c0c88027017e037405a809910c62204048833d068218340d881cb0341026608f80dd016a0eec1c783e3108a1c8c34585ff01f208fc04880a7019d022e0c8839b02b9009e08f8027011621cc05781908117009c08f83e307760e3c04585bf0b5616dc05a80bb019e12fc298810d03220c0c06988710132153c05e87190c1e182432588450eae0c7c220849b043e0a9c15482ad0152033427d832281a714c43e0826101cd022e0c88027023e01541f1831508c20c0c0458863063e02442548495095a126c24b80b501fa034c4388099027619bc05d80cd0b8a13ec0f283850525034e1f18303004e022c18f84ad016a218c04883bb071e14cc08f82610f82034a07ec3bb071e14cc115823710e2190c069c0bb012e11c2045c3bb071e14cc08f88450e46183c34586a10116049c05d822b049a08dc121809110e2031426386430aa602d434681d7042a0eac21940af860616f412884b10461013627680b4808305cc0d8802302ba0124073830501ae06440b084b501561fbc0bd804d0786) (ReplayFast.packedGroup 6 0x180414188730ca61af201ec0370dee02440ae819102c20c3c068801d03a2006c07b8003000e06ac0d482a702de0b3412b80bb0012114c083833b0ec500de048819102c2034400e800d017e000c0038047006e06ac0d4817902de035c16680d2806f011c0ae83bb0626003405f81d10036000c1c7804101aa0bdc2608781082e0cb441880d70186146432e839310e500760688091000e02c401b801d016a07a4040401d808e006c07b800302ba07541b28063032217ec0b084af03160c2200dc003000e05740c8830f003602c402e8053010202440f381e902c2034405a804709d60d940db820504d602342f9401b8006006c068801d017e009406a80d9012200e405a81eb041d00e6126815d077606441c780ef0c5a18bc41e87d904e2021c03280d6803b006c068815d077606441898003071e00a400e80d501b20bdc3a982ab005a024440484c501ae02d443983e500c1007600d80d1032200540158381016a12b43d4801d0322000c003809102c2010402f8033835606a4166816e805701bc039802b00820242014c35900de00ac016804901a9006e0ae83bb071e003405f801b082e00a41ac80e3098202d41b282188053006c06c809103a2003405f800302ba0eec1c780290bfe1a2401980d70f0204e405a80c702261fac08786f68067074400680bf02ba0eec1c7811f0f720b7c37b803d049600fc06385b7016e020c06d82a5019d00a60ae83bb0322006c06c809102c20e3c00680bf082e015418780030e5a1f140c9887305361314299807500520e2401980bb0012117c09b85f310e2010c05180ec806705741dd838f0a6606440488161061e000c00385c502aa01dc2f9816f0086096c0d7402983a205741dd819102c20c3c1c78781016a12bc05588548037003405f815d07760644001838f01aa046c01380d70272031c089800b016a007400d86f702a617fc391872d002621cc299808f041a024411584b50221004e1f48012803b029c06e401b801a02fc0ae83bb071e035401380d70272031c01e80030322002c05a811302360c3c40e85ff0e5a006c24d8099020e081c12d80f08037046c0ae83bb03220c3c1c786ab07d221cc299808f097e176c04880850129002e00680bf02ba0eec1c780d5004e035c09c80c702261e5c08d8055061e140c25681d7070e002c37b803d00ae1aac19f83e90c0604cc439400b895a0c3c2758047109a1d9428684410fb5000e00b800500f6035c00580d501b2024400d801f0006034405f81b103ce07ac0ee80b1016a02dc00e81c702ba0eec1c7831303221d4c03484af098a127427588730dee136403e401d82ba0eec1c7800b01aa0364048801f017e105c00d80d10006005c03583130905002e00b8021003a008c05f80d10122078c01440078016005c00380030122036406a8021003a02fc068802980da02a40a080b0801700a40d8800b0122139c0ae83bb071e0c4c0c8830f02c200e406a803303ce02c402c807100cb1e4c4394039812205840ae8049008212d4058805303ce0724068402980160244273815d007203440c88033061e058406a8029009212d405a87bb039213ec439803703a20222019c0d100160244273815d07760c4c0c8830f02c201940588037008e028401988730a8a07ec2f380bf011a0274095826a806702440ae83bb03220584187838f05ee0c4c14d84c50ee60d6419681b7019600ca050c15d07760e3c17b8091095212bc25980b510e61dcc2b04065801602440ae83bb0322058418780d109ce0e3c00681d1017e105c02c887305361314299807500ca12bc05a84fb0a2615ac0cd839280cb05742738191061e058406881d100b221cc032880e80eb15042a7857104c621c2032c35901a2003405f81d102ba0eec0c88161061e0e3c11580ab0726144c1c440598a8a12cc416403980160244273815d07760e3c01c80d500ca0c4c0c88059016201c40e980b509821d643a9831c80b3002c048815d077600e406a819102c20c3c1c7805900ea21cc2a284b3036a178c1a8808d04d901d63ac84fd029e0b1c0b781a680e3058406b815d07760e3c1698069017e02e41f3811d049a21cc0798759095e02d2034c15d061e0eec1c782f7082e00b43a98483101213141ac80710169019601c80d500160244273821d055602c405f824d033e0df43d5815d07760e3c0c8879301c60c3c0b0887309521514407403980160244273815d07760e3c18a8305009206440738161096a035c3dd806910e601b43ba85330072037402f80a1014a171c0b7822b00ea16440d3400b81b20354032800b052a02a601287a10029002e06c80d502ba0eec1c780d10236064402e80b1001a009c05f80d70272029c063811301ea02d427d808f015221cc02f83e900161cd42c140f581a2036406a84e700ca0174058802701ae05741dd838f001a02fc09c80c7014e064408d83050a0612b40ed84fd10e203ac0b485ef039217ec40e86f680cb036406a81b103c607840f281d901a202c405b802701ae05741dd838f001a02fc09c80c70226046c01d80650c0a1aa42ff8723016a0c14273819109fa12b407587c703da19641de86f700161d92003c007012203640f180d5003a0342003c007000a005c27381b102ba0eec1c7801b0046007c06880d5017e079c0f58417016202d417b831303220ca41968359098a))) (q (ReplayFast.packedGroup 6 0x9fc0a38091003e05642f981b70cd6110411e400b801e001c0ae8005017e025c00180cd000202c402980510616110c005866b0122007c085400f801a035400080b100a6000c06684e709f213c405d80b50b9a07fc1bf8522801b0004058800d01ae0174073400d82ba001405f83eb0042001c04b8003019a0004058805300a20c2c05980b5001602440b884bb0d05002e0008294800f00040588053000e03541ae835b00fe02d2003c15d000a02fc04b8003019a0004058805300a20c2c1dd838f000e03dc0a3812f01ae0f9c1b080b50cca1304048801f02b2178c2f985f50a821874307828d017a05d415d822b10e608ec05d400786b2057400280bf012e000c06680010162014c028830b07760e3c0378073002e00bc0ff8091016a05641b085e901ae18b40c08064800b0004058800701aa00141ac800b01a2050412a400b800a05741dd838f000e035400080b100a60d941b18009816a1e0406b4005800e035400080b100a6057400480d70886001400580d1051e000c066809102b20004058805300a2057418583bb0626064427b80a10cd60d5c33a83c90be5002e00280010162014c0ae800901ae110c00380d500060334028830b07760e3c0a0802d00f201bc03680c506fe07e40f980b5012202dc278814b0322199c31280c0800b0004058805302ba002406b8443000e035400180cd00a20c2c1dd838f002e001400580d1028201bc036837f03f202d404884f1062606443358753095e0322005c0010162014c14780ac8013001c06a80af000e035415580d102ba0eec1c78139018e00040588003019a014c028830b001203ec228800d0f0202d2004c003019a0004058805300a2057418581cd022a21c405d800902c6003a003c00b01a2046c003400f822e113c285400d838613c43b2400b800202c40a08029000f000c06680010162014c028815d0616064402e80e702ce13dc04880d7004603940694001800603340ae8007012206e40ac800b01a200040068143055600a406a830500560e040c880b5096a13b405580a4801b002c068801501aa002c0688001005a000c0668007012205640dc815d07760e3c17b8313032201a4404804c8003002c0688003019a001c04881b9000205741dd80bf004a093406a800d01ae0f9c0c7831303221254038400d8016034401280d5017e001c0488003019a00040ae83bb071e1e0401c80b4801705741dd838f001a02fc005811f0226035c09c80c68017057400180cd0002001c0488159008a003405f819102da0c3c005801103720844348811b0dee003c06a4011861e17ec2ff85ed0e5a023404f809d032621c4439826304ba154c114400f80060334022815d07760644187800b001a02fc003809102b200041c7801102f2003a008c15d07760e3c0c88003019a00040038091061e05640dc84f700b221cc29980450016015416982010406137c01a81550efe031421a81490c4a05f2007c0d70272024c08980c68017000c0668007012205640dc8001001d001e003800b01a1001e00382d30152038406a400b82ba0eec1c7800d017e073c00680bf000603340df800102ba0eec1c783150236009c06b8139018e044c11985ff0e46004409681910026002c439808f016900460df809d02b6022a003c003019a00040ae83bb071e06c40c88167002203440068007017e1c2c3af80d5004e022c06b808d013e002404e8871025a0962008c003019a05740c88167061e06c400082d303fa02d427680e101aa0094256801d01be00540a1802901d62052003c003019a01440ae830b036200041dd838f001a0a3c05f80d70272031c08980070126003e05d8009056a045c13a4007801a02fc0ae83bb071e0a3c06b8139018e044c00180cd00a20c2c0d88001001e058c438825f000e04b4051880701da096401884410176035408b811b0ec9001e00680bf02ba0eec1c7828f01ae04e406381130006033402881b100020acc228828d0ec6187c1b28601016a016c0f8803b016d000e0ae83bb071e001c001801b01ee004406c80d5060a00cc05880370362078c0f281d901a202d405b811b004e003406b80bf027204b4063809d103600ec2ff81070e46055c0d782a70ec60ef43e38190806f00cc058815d0022036406a83050036000c00383bb071e06a4054815702d60344438811b004e003406b80bf027204b405380c70086026a019c05d0023006c07b8003000e057400880330162014c0f3812f061606ac0d4809d009e1144153815708fe03a2019c011006602d401f800703d606ac1538091033a06a40c8816f007a0b3401b81c5016e137c28f8485033100fe1bf8381002a035201ec15d077606441c784b5096603e406a40378176006c07b8003011221cc12785a50e8605ea019c0910006001c0e9819102c212bc00e803302ba0eec18980110122006c001806700d6010406a803909061e9c05f401d82ba02ec004804a802300dc05a80d1003a003405f809103a2006c001815d03220c3c0b084af007a0274021804b0bee02ec115824f046a21cc0088870807b003405f81d102ba048409680c701ae0de42df825303ea1bda01bc0d1003a003405f809103a2006c001815d07760e3c1898191061e058401b86f7007a077c02080b701aa00fc17b84c10f02105c083832d1062035c09080c306b214643dc80c70726) (q (ReplayFast.packedGroup 2 0xc08d836506c6002406a4003800202c40298003019a001427b8190800b001405f800701a200640ae80970006033400080b100a6002c02e80908017014418583bb02b206ec2f981b70bfe19ac031844101ee08f2003c15d000a02fc04b8003019a0004058805300a20c2c1dd8007001a0354007800b01ae) (ReplayFast.packedGroup 0 0x5741dd838f000202c4029800701a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23824 : (runProg 6 (evenMask 217) (s23824,get4 s23824 0) p23824).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [37, 4] (by decide))
  have Z1916 := (m.upC 36 1 [38, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4182 := (m.outerC [1, 37, 55] (by decide))
  have Z4183 := (m.outerC [1, 37, 59] (by decide))
  have Z4184 := (m.outerC [1, 37, 61] (by decide))
  have Z4185 := (m.outerC [1, 37, 62] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4192 := (m.outerC [1, 38, 59] (by decide))
  have Z4193 := (m.outerC [1, 38, 61] (by decide))
  have Z4194 := (m.outerC [1, 38, 62] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z4884 := (m.outerC [11, 38, 50] (by decide))
  have Z6049 := (m.outerC [35, 38, 50] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u37 := Z1890
  have u101 := Z1891
  have u102 := (R u101 (R u69 Z1912 69) 101)
  have u103 := (R u101 (R u69 Z1916 69) 101)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u97 := Z3894
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u85 := (R u101 (R u69 (R u65 Z239 65) 69) 101)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s23824 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z1248,Z2243,Z3395⟩,⟨Z497,Z1532,(R u114 (R u113 Z2550 113) 114),Z3722⟩,⟨Z782,(R u3 Z1791 3),(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z4182 u2 2) u66 66) u102 102)⟩,⟨Z1026,Z2076,Z3198,Z1026⟩⟩,⟨⟨(R u3 Z150 3),Z1386,Z2340,Z3465⟩,⟨(R Z535 u9 9),Z1563,(R u49 Z2588 49),Z3828⟩,⟨Z804,Z1863,Z2890,Z804⟩,⟨Z1171,(R u41 Z2125 41),Z3269,Z1171⟩⟩,⟨⟨Z267,Z1424,Z2382,Z3564⟩,⟨Z605,Z1604,(R u114 Z2666 114),Z3881⟩,⟨Z820,(R u37 Z1931 37),Z2999,Z820⟩,⟨Z1210,(R u41 Z2173 41),Z3291,Z1210⟩⟩,⟨⟨Z377,Z1448,Z2435,Z3656⟩,⟨(R (R Z722 u70 70) u77 77),Z1652,Z2775,(R (R (R Z4101 u2 2) u66 66) u103 103)⟩,⟨(R u3 Z946 3),Z2038,Z3074,(R u3 Z946 3)⟩,⟨Z1232,Z2223,Z3310,Z1232⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R Z1304 u73 73) u81 81) u121 121),Z2257,Z3432⟩,⟨(R (R Z509 u66 66) u73 73),Z1537,(R u114 (R u113 Z2554 113) 114),Z3760⟩,⟨Z786,Z1801,Z2863,(R (R (R Z4186 u2 2) u66 66) u103 103)⟩,⟨Z1037,(R (R Z2080 u102 102) u103 103),Z3236,Z1037⟩⟩,⟨⟨Z160,Z1411,Z2344,Z3510⟩,⟨Z557,Z1573,Z2628,Z3832⟩,⟨Z808,Z1885,Z2958,Z808⟩,⟨(R (R Z1197 u71 71) u85 85),(R u105 Z2144 105),Z3273,(R (R Z1197 u71 71) u85 85)⟩⟩,⟨⟨Z308,Z1428,Z2390,Z3577⟩,⟨Z614,Z1608,(R u114 Z2670 114),(R (R (R Z3990 u2 2) u66 66) u103 103)⟩,⟨Z883,Z1950,Z3016,Z883⟩,⟨Z1214,(R u41 Z2186 41),Z3297,Z1214⟩⟩,⟨⟨Z397,Z1452,Z2458,Z3679⟩,⟨Z749,Z1673,Z2792,(R (R (R Z4130 u2 2) u66 66) u103 103)⟩,⟨(R u3 Z956 3),Z2042,Z3078,(R u3 Z956 3)⟩,⟨Z1236,Z2231,Z3337,Z1236⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z1333,Z2261,Z3437⟩,⟨Z518,Z1550,(R u114 (R u113 Z2558 113) 114),Z3764⟩,⟨Z790,(R (R (R (R Z1833 u67 67) u97 97) u103 103) u115 115),Z2870,(R (R (R Z4191 u2 2) u66 66) u103 103)⟩,⟨Z1041,Z2117,Z3255,Z1041⟩⟩,⟨⟨Z187,Z1416,Z2367,Z3530⟩,⟨Z571,Z1579,Z2636,Z3861⟩,⟨Z812,Z1889,Z2984,Z812⟩,⟨Z1201,(R u105 Z2149 105),Z3277,Z1201⟩⟩,⟨⟨(R u3 Z319 3),Z1432,Z2400,Z3616⟩,⟨Z621,Z1618,Z2674,(R (R (R Z4031 u2 2) u66 66) u103 103)⟩,⟨(R u114 Z922 114),(R u37 Z1991 37),Z3031,(R u114 Z922 114)⟩,⟨Z1218,(R u105 Z2200 105),Z3301,Z1218⟩⟩,⟨⟨(R (R Z402 u70 70) u71 71),Z1456,Z2475,Z3686⟩,⟨(R (R Z774 u71 71) u77 77),Z1677,Z2797,(R (R (R Z4155 u2 2) u66 66) u103 103)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2046,Z3102,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1240,Z2235,Z3342,Z1240⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z1359,Z2265,Z3456⟩,⟨Z522,Z1559,(R u49 Z2578 49),Z3791⟩,⟨Z794,Z1859,Z2886,(R (R Z4674 u103 103) u115 115)⟩,⟨(R (R Z1144 u70 70) u85 85),(R u41 Z2121 41),Z3265,(R (R Z1144 u70 70) u85 85)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1420,(R (R Z2376 u102 102) u109 109),Z3539⟩,⟨Z588,Z1591,Z2646,Z3866⟩,⟨Z816,(R u37 Z1927 37),(R u114 Z2989 114),Z816⟩,⟨Z1206,Z2169,Z3281,Z1206⟩⟩,⟨⟨Z361,Z1444,Z2415,Z3620⟩,⟨Z716,Z1648,Z2750,(R (R (R Z4068 u2 2) u66 66) u103 103)⟩,⟨(R u3 Z942 3),Z2030,(R (R Z3051 u115 115) u121 121),(R u3 Z942 3)⟩,⟨Z1228,(R u105 Z2210 105),Z3305,Z1228⟩⟩,⟨⟨Z459,(R (R Z1518 u77 77) u85 85),Z2484,Z3713⟩,⟨Z778,(R (R (R Z1779 u66 66) u97 97) u102 102),Z2807,(R (R (R Z4177 u2 2) u66 66) u102 102)⟩,⟨Z1013,Z2050,Z3135,Z1013⟩,⟨Z1244,Z2239,Z3349,Z1244⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z1252,Z2254,Z3397⟩,⟨Z498,Z1533,(R u114 (R u113 Z2551 113) 114),Z3724⟩,⟨Z783,Z1792,Z2840,(R (R (R Z4183 u2 2) u66 66) u102 102)⟩,⟨Z1027,(R (R Z2077 u102 102) u103 103),Z3210,Z1027⟩⟩,⟨⟨(R u3 Z151 3),Z1402,Z2341,Z3488⟩,⟨Z544,Z1564,(R u49 Z2589 49),Z3829⟩,⟨Z805,Z1876,Z2891,Z805⟩,⟨Z1173,(R u41 Z2126 41),Z3270,Z1173⟩⟩,⟨⟨(R u3 Z305 3),Z1425,Z2387,Z3568⟩,⟨Z608,Z1605,(R u114 Z2667 114),Z3883⟩,⟨Z821,(R u37 Z1932 37),Z3004,Z821⟩,⟨Z1211,(R u41 Z2174 41),Z3292,Z1211⟩⟩,⟨⟨Z378,Z1449,Z2445,Z3658⟩,⟨Z731,Z1655,(R u114 Z2778 114),(R (R (R Z4115 u2 2) u66 66) u102 102)⟩,⟨(R u3 Z953 3),Z2039,Z3075,(R u3 Z953 3)⟩,⟨Z1233,Z2228,Z3331,Z1233⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R Z1306 u73 73) u81 81) u121 121),Z2258,Z3433⟩,⟨(R (R Z510 u66 66) u73 73),Z1539,(R u114 (R u113 Z2555 113) 114),Z3761⟩,⟨Z787,(R u3 Z1802 3),Z2864,(R (R (R Z4187 u2 2) u66 66) u103 103)⟩,⟨Z1038,(R u41 Z2085 41),Z3243,Z1038⟩⟩,⟨⟨Z184,Z1413,Z2346,Z3512⟩,⟨(R (R Z562 u67 67) u73 73),Z1574,Z2633,Z3858⟩,⟨Z809,Z1886,Z2962,Z809⟩,⟨(R (R Z1198 u71 71) u85 85),(R u105 Z2145 105),Z3274,(R (R Z1198 u71 71) u85 85)⟩⟩,⟨⟨Z310,Z1429,Z2391,Z3578⟩,⟨Z615,Z1615,Z2671,(R (R (R Z4010 u2 2) u66 66) u102 102)⟩,⟨Z894,(R u37 Z1979 37),Z3017,Z894⟩,⟨Z1215,Z2195,Z3298,Z1215⟩⟩,⟨⟨Z399,Z1453,Z2459,Z3680⟩,⟨(R (R Z771 u71 71) u77 77),Z1674,Z2793,(R (R (R Z4142 u2 2) u66 66) u102 102)⟩,⟨Z967,Z2043,Z3099,Z967⟩,⟨Z1237,Z2232,Z3339,Z1237⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z1347,Z2262,Z3439⟩,⟨Z519,Z1556,(R u114 Z2574 114),Z3784⟩,⟨Z791,(R (R (R (R Z1836 u67 67) u97 97) u103 103) u115 115),Z2874,(R (R (R Z4192 u2 2) u66 66) u103 103)⟩,⟨Z1044,(R u41 Z2118 41),Z3261,Z1044⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1417,Z2368,Z3531⟩,⟨Z584,Z1580,Z2637,Z3862⟩,⟨Z813,(R u37 Z1892 37),(R u114 Z2986 114),Z813⟩,⟨Z1203,(R u105 Z2150 105),Z3278,Z1203⟩⟩,⟨⟨Z320,Z1433,Z2401,Z3617⟩,⟨Z695,Z1625,Z2734,(R (R (R Z4049 u2 2) u66 66) u102 102)⟩,⟨(R u114 Z924 114),(R u37 Z1992 37),Z3032,(R u114 Z924 114)⟩,⟨Z1219,(R u105 Z2207 105),Z3302,Z1219⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z1457,Z2476,Z3688⟩,⟨(R Z775 u71 71),Z1731,Z2804,(R (R (R Z4165 u2 2) u66 66) u102 102)⟩,⟨Z989,Z2047,Z3103,Z989⟩,⟨Z1241,Z2236,Z3343,Z1241⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z1360,Z2268,Z3460⟩,⟨(R u3 Z529 3),Z1560,(R u49 Z2579 49),Z3792⟩,⟨Z795,Z1860,Z2887,(R (R Z4884 u103 103) u115 115)⟩,⟨(R (R Z1145 u70 70) u85 85),(R u41 Z2122 41),Z3266,(R (R Z1145 u70 70) u85 85)⟩⟩,⟨⟨Z261,Z1421,(R (R Z2377 u102 102) u109 109),Z3540⟩,⟨Z589,Z1592,Z2647,Z3874⟩,⟨Z817,(R u37 Z1928 37),(R u114 Z2990 114),Z817⟩,⟨Z1207,Z2170,Z3282,Z1207⟩⟩,⟨⟨Z374,Z1445,Z2418,Z3652⟩,⟨(R (R Z718 u70 70) u77 77),Z1649,Z2754,(R (R (R Z4084 u2 2) u66 66) u102 102)⟩,⟨Z943,Z2035,Z3059,Z943⟩,⟨Z1229,(R u105 Z2211 105),Z3307,Z1229⟩⟩,⟨⟨Z472,Z1519,Z2486,Z3716⟩,⟨Z779,Z1784,Z2822,(R (R (R Z4178 u2 2) u66 66) u102 102)⟩,⟨Z1014,Z2073,(R (R (R Z3152 u109 109) u117 117) u121 121),Z1014⟩,⟨Z1245,Z2240,Z3392,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z1255,Z2255,Z3399⟩,⟨Z501,Z1534,(R u114 (R u113 Z2552 113) 114),Z3758⟩,⟨Z784,(R u3 Z1793 3),Z2861,(R (R (R Z4184 u2 2) u66 66) u102 102)⟩,⟨Z1032,(R (R Z2078 u102 102) u103 103),Z3211,Z1032⟩⟩,⟨⟨Z158,Z1405,Z2342,Z3508⟩,⟨Z545,Z1565,(R u49 Z2590 49),Z3830⟩,⟨Z806,Z1882,Z2892,Z806⟩,⟨Z1192,(R u41 Z2127 41),Z3271,Z1192⟩⟩,⟨⟨(R u3 Z306 3),Z1426,Z2388,Z3572⟩,⟨Z612,Z1606,(R u114 Z2668 114),Z3886⟩,⟨Z822,(R u37 Z1933 37),Z3007,Z822⟩,⟨Z1212,(R u41 Z2182 41),Z3295,Z1212⟩⟩,⟨⟨Z379,Z1450,Z2456,Z3672⟩,⟨Z733,Z1657,(R (R Z2784 u102 102) u117 117),(R (R (R Z4116 u2 2) u66 66) u103 103)⟩,⟨Z954,Z2040,Z3076,Z954⟩,⟨Z1234,Z2229,Z3333,Z1234⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z1321,Z2259,Z3434⟩,⟨Z512,Z1546,(R u114 (R u113 Z2556 113) 114),Z3762⟩,⟨Z788,(R u3 Z1803 3),Z2865,(R (R (R Z4188 u2 2) u66 66) u103 103)⟩,⟨Z1039,(R u105 Z2101 105),Z3244,Z1039⟩⟩,⟨⟨Z185,Z1414,Z2347,Z3514⟩,⟨Z565,Z1577,Z2634,Z3859⟩,⟨Z810,Z1887,Z2965,Z810⟩,⟨(R Z1199 u71 71),(R u105 Z2146 105),Z3275,(R Z1199 u71 71)⟩⟩,⟨⟨(R u3 Z317 3),Z1430,Z2392,Z3614⟩,⟨Z616,Z1616,Z2672,(R (R (R Z4011 u2 2) u66 66) u103 103)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u37 Z1980 37),Z3018,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1216,(R u105 Z2198 105),Z3299,Z1216⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z1454,Z2460,Z3683⟩,⟨(R (R Z772 u71 71) u77 77),Z1675,Z2794,(R (R (R Z4143 u2 2) u66 66) u103 103)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2044,Z3100,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1238,Z2233,Z3340,Z1238⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z1355,Z2263,Z3452⟩,⟨(R u3 Z520 3),Z1557,(R u49 Z2576 49),Z3787⟩,⟨Z792,Z1837,Z2880,(R (R (R Z4193 u2 2) u66 66) u103 103)⟩,⟨Z1121,(R u41 Z2119 41),Z3262,Z1121⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1418,Z2371,Z3536⟩,⟨Z586,Z1581,Z2638,Z3863⟩,⟨Z814,(R u37 Z1925 37),(R u114 Z2987 114),Z814⟩,⟨Z1204,(R u105 Z2152 105),Z3279,Z1204⟩⟩,⟨⟨Z353,Z1440,Z2402,Z3618⟩,⟨Z697,Z1646,Z2748,(R (R (R Z4050 u2 2) u66 66) u103 103)⟩,⟨(R u114 Z927 114),(R u37 Z1993 37),Z3035,(R u114 Z927 114)⟩,⟨Z1220,(R u105 Z2208 105),Z3303,Z1220⟩⟩,⟨⟨(R Z404 u71 71),Z1458,Z2481,Z3707⟩,⟨(R (R Z776 u71 71) u77 77),Z1742,Z2805,(R (R (R Z4166 u2 2) u66 66) u103 103)⟩,⟨Z1010,Z2048,Z3104,Z1010⟩,⟨Z1242,Z2237,Z3345,Z1242⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z1372,Z2269,Z3463⟩,⟨(R u3 Z530 3),Z1561,(R u49 Z2586 49),Z3826⟩,⟨Z796,Z1861,Z2888,(R (R Z6049 u103 103) u115 115)⟩,⟨(R (R Z1146 u70 70) u85 85),(R u41 Z2123 41),Z3267,(R (R Z1146 u70 70) u85 85)⟩⟩,⟨⟨Z262,Z1422,(R (R Z2379 u102 102) u109 109),Z3542⟩,⟨Z590,Z1601,Z2648,Z3875⟩,⟨Z818,(R u37 Z1929 37),Z2991,Z818⟩,⟨Z1208,(R u41 Z2171 41),Z3283,Z1208⟩⟩,⟨⟨Z375,Z1446,Z2427,Z3653⟩,⟨(R (R Z719 u70 70) u77 77),Z1650,(R u114 Z2771 114),(R (R (R Z4085 u2 2) u66 66) u103 103)⟩,⟨(R u3 Z944 3),Z2036,Z3067,(R u3 Z944 3)⟩,⟨Z1230,(R u105 Z2212 105),Z3308,Z1230⟩⟩,⟨⟨Z475,Z1530,Z2487,Z3719⟩,⟨Z780,Z1789,(R (R (R Z2834 u103 103) u115 115) u117 117),(R (R (R Z4179 u2 2) u66 66) u102 102)⟩,⟨Z1015,Z2074,Z3180,Z1015⟩,⟨Z1246,Z2241,Z3393,Z1246⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z1281,Z2256,Z3422⟩,⟨Z504,Z1535,(R u114 (R u113 Z2553 113) 114),Z3759⟩,⟨Z785,(R u3 Z1794 3),Z2862,(R (R (R Z4185 u2 2) u66 66) u102 102)⟩,⟨Z1036,(R (R Z2079 u102 102) u103 103),Z3221,Z1036⟩⟩,⟨⟨Z159,Z1408,Z2343,Z3509⟩,⟨Z548,Z1572,Z2600,Z3831⟩,⟨Z807,Z1884,Z2946,Z807⟩,⟨(R (R Z1195 u71 71) u85 85),Z2143,Z3272,(R (R Z1195 u71 71) u85 85)⟩⟩,⟨⟨(R u3 Z307 3),Z1427,Z2389,Z3575⟩,⟨Z613,Z1607,(R u114 Z2669 114),(R (R (R Z3989 u2 2) u66 66) u102 102)⟩,⟨Z823,(R u37 Z1934 37),Z3008,Z823⟩,⟨Z1213,(R u41 Z2183 41),Z3296,Z1213⟩⟩,⟨⟨Z396,Z1451,Z2457,Z3674⟩,⟨Z734,Z1672,Z2787,(R (R (R Z4129 u2 2) u66 66) u102 102)⟩,⟨(R u3 Z955 3),Z2041,Z3077,(R u3 Z955 3)⟩,⟨Z1235,Z2230,Z3335,Z1235⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z1330,Z2260,Z3436⟩,⟨(R u3 Z517 3),Z1548,(R u114 (R u113 Z2557 113) 114),Z3763⟩,⟨Z789,(R u3 Z1804 3),Z2866,(R (R (R (R Z4190 u2 2) u66 66) u103 103) u115 115)⟩,⟨Z1040,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3246,Z1040⟩⟩,⟨⟨Z186,Z1415,Z2349,Z3515⟩,⟨Z568,Z1578,Z2635,Z3860⟩,⟨Z811,Z1888,(R u114 Z2983 114),Z811⟩,⟨(R (R Z1200 u71 71) u85 85),(R u105 Z2147 105),Z3276,(R (R Z1200 u71 71) u85 85)⟩⟩,⟨⟨(R u3 Z318 3),Z1431,Z2399,Z3615⟩,⟨Z617,Z1617,Z2673,(R (R (R Z4030 u2 2) u66 66) u102 102)⟩,⟨Z920,(R u37 Z1981 37),Z3019,Z920⟩,⟨Z1217,(R u105 Z2199 105),Z3300,Z1217⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z1455,Z2461,Z3684⟩,⟨(R Z773 u77 77),Z1676,Z2795,(R (R (R Z4154 u2 2) u66 66) u102 102)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2045,Z3101,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1239,Z2234,Z3341,Z1239⟩⟩⟩,⟨⟨⟨Z141,Z1357,Z2264,Z3455⟩,⟨(R u3 Z521 3),Z1558,(R u49 Z2577 49),Z3789⟩,⟨Z793,Z1858,Z2881,(R (R (R Z4194 u2 2) u66 66) u103 103)⟩,⟨(R (R Z1142 u70 70) u85 85),(R u41 Z2120 41),Z3264,(R (R Z1142 u70 70) u85 85)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1419,Z2374,Z3538⟩,⟨Z587,Z1582,Z2645,Z3864⟩,⟨Z815,(R u37 Z1926 37),Z2988,Z815⟩,⟨Z1205,(R u105 Z2153 105),Z3280,Z1205⟩⟩,⟨⟨Z355,Z1443,Z2414,Z3619⟩,⟨Z710,Z1647,Z2749,(R (R (R Z4067 u2 2) u66 66) u102 102)⟩,⟨Z936,Z2002,Z3044,Z936⟩,⟨Z1221,(R u105 Z2209 105),Z3304,Z1221⟩⟩,⟨⟨(R Z405 u70 70),Z1459,Z2482,Z3708⟩,⟨Z777,(R u114 Z1771 114),Z2806,(R (R (R (R Z4176 u2 2) u66 66) u102 102) u103 103)⟩,⟨Z1012,Z2049,Z3109,Z1012⟩,⟨Z1243,Z2238,Z3347,Z1243⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z1385,Z2329,Z3464⟩,⟨(R u3 Z532 3),Z1562,(R u49 Z2587 49),Z3827⟩,⟨Z797,Z1862,Z2889,Z797⟩,⟨(R Z1147 u70 70),(R u41 Z2124 41),Z3268,(R Z1147 u70 70)⟩⟩,⟨⟨Z263,Z1423,(R (R Z2380 u102 102) u109 109),Z3543⟩,⟨Z591,Z1603,(R u114 Z2665 114),Z3880⟩,⟨Z819,(R u37 Z1930 37),(R u114 Z2992 114),Z819⟩,⟨Z1209,(R u41 Z2172 41),Z3284,Z1209⟩⟩,⟨⟨Z376,Z1447,(R (R Z2429 u103 103) u109 109),Z3654⟩,⟨(R (R Z721 u70 70) u77 77),Z1651,(R u114 Z2773 114),(R (R (R Z4100 u2 2) u66 66) u102 102)⟩,⟨Z945,Z2037,Z3073,Z945⟩,⟨Z1231,Z2221,Z3309,Z1231⟩⟩,⟨⟨Z478,Z1531,(R u114 (R u113 Z2549 113) 114),Z3721⟩,⟨Z781,Z1790,(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R (R Z4181 u2 2) u66 66) u102 102) u115 115)⟩,⟨Z1023,Z2075,Z3184,Z1023⟩,⟨Z1247,Z2242,Z3394,Z1247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23824 ok23824)
