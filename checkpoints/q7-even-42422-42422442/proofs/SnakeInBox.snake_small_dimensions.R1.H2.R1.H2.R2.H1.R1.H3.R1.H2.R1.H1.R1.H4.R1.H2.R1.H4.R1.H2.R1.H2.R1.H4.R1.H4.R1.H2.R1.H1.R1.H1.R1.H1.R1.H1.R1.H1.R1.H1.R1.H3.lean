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
private def s45821 : Store4 := (node (node (node (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (lf 35737416622121) (lf 7969930299079227113608) (lf 132506789388457)) (node (node (lf 46731190509573) (lf 3416479) (lf 46731190509573) (lf 46731190509573)) (lf 105015777091763) (lf 14832836821) (lf 9445818463007429755056)) (node (node (lf 122058542678175) (lf 14227767374) (lf 122058542678175) (lf 122058542678175)) (lf 68723570860085) (lf 136904298930329) (lf 17047716091)) (node (lf 1368103) (lf 140200551833759) (lf 7852630117) (lf 141304224751841))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 40133852209157) (lf 40133852209157)) (lf 97318524526761) (lf 6376005711) (lf 62129722466349)) (node (node (lf 118208171548823) (lf 92364211552260) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136281) (lf 6376054855) (lf 136905641205973)) (node (node (lf 53328528777241) (lf 1035937872303734856) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 139103053717661) (lf 9445872513900345000124)) (node (lf 89464347826477860678582308) (lf 106115691389105) (lf 9003074085041038983332) (lf 3490053))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 42334217707533) (lf 42334217707533)) (lf 106114751733905) (lf 62127843434513) (lf 62129856897071)) (node (node (lf 101715094446217) (lf 10201186328) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719513) (lf 16577650839) (lf 69826975162455)) (node (lf 123705863954577) (lf 9298023808194401632412) (lf 140202833862871) (lf 2105473)) (node (lf 59926672416805) (lf 46734412161093) (lf 16577847527) (lf 3522841))) (node (node (node (lf 114909770817673) (lf 3375473) (lf 114909770817673) (lf 114909770817673)) (lf 93091568025198314593222676) (lf 131955422724240) (lf 1974385)) (node (node (lf 85837127663781805736280076) (lf 12482871354) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9150449853405433594024) (lf 53332287234073) (lf 70926621122617)) (node (lf 55528357437477) (lf 69823216672799) (lf 141302345474257) (lf 70926889394241)) (node (lf 61026049810471) (lf 56630151028807) (lf 62129454227497) (lf 3440941)))) (node (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (lf 62126769446959) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (lf 9076626847213796245654) (lf 14832804037) (lf 68727597867061)) (node (node (lf 18144022470681) (lf 15435874382) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311925) (lf 68725987057749) (lf 70926889558109)) (node (lf 56628540203047) (lf 9371806279240076607646) (lf 7852564517) (lf 141304224555201))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 7449731143) (lf 68726792233005)) (node (node (lf 117659959279767) (lf 102259816349700) (lf 117659959279767) (lf 117659959279767)) (lf 31339638497305) (lf 5839052823) (lf 139104664461493)) (node (node (lf 35736342700049) (lf 1080981565829988430) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021021) (lf 138553297895580) (lf 115457138711704186634747966)) (node (lf 89464347826477860678565896) (lf 106115557171377) (lf 7047274567) (lf 3383707))) (node (node (node (lf 25840603766799) (lf 3260771) (lf 25840603766799) (lf 25840603766799)) (lf 7084346957107568115856) (lf 62128917192781) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 10603823134) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 66526963769431) (lf 140204444672231)) (node (lf 123705863938201) (lf 35738356244527) (lf 139653010940118) (lf 70927023841345)) (node (lf 90673421238059478307651620) (lf 46734143692805) (lf 16577781927) (lf 3473693))) (node (node (node (lf 114359947894920) (lf 3482023) (lf 114359947894920) (lf 114359947894920)) (lf 134702322573461) (lf 1753300) (lf 111225898279995991999184944)) (node (node (lf 103364831715476) (lf 13422395464) (lf 103364831715476) (lf 103364831715476)) (lf 34638576050203) (lf 136904298930391) (lf 113643491687329514818043960)) (node (lf 29140078338053) (lf 140200686117051) (lf 9445746397716005191840) (lf 70926084087873)) (node (lf 131404458762415) (lf 14362935495) (lf 66528037642313) (lf 3359023)))) (node (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (lf 62125695672361) (lf 7315529805) (lf 9150666052579047833768)) (node (node (lf 116560313385109) (lf 3473791) (lf 116560313385109) (lf 116560313385109)) (lf 31339772813353) (lf 14295802005) (lf 68727329300565)) (node (node (lf 18144022437905) (lf 17046683726) (lf 18144022437905) (lf 18144022437905)) (lf 33538661785629) (lf 68725987057693) (lf 141304224768237)) (node (lf 127005875364007) (lf 70922862567473) (lf 15638241477) (lf 141303419248833))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 7449731087) (lf 139104127590573)) (node (node (lf 48932092911641) (lf 117653516173316) (lf 48932092911641) (lf 48932092911641)) (lf 66524816023593) (lf 14564384967) (lf 1135041811574325428)) (node (lf 88521357631641) (lf 106115557073053) (lf 53332690001951) (lf 141304358985919)) (node (lf 6789194545579406164104) (lf 141300197695649) (lf 7986798663) (lf 3457297))) (node (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 12215287987) (lf 62127843385361) (lf 140203907735783)) (node (node (lf 7969822190145161560200) (lf 11543347244) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 66526426882073) (lf 136905775440055)) (node (lf 106113677861009) (lf 35738356211743) (lf 106390194929471084095537232) (lf 70927023743073)) (node (lf 130304812916909) (lf 55530505150469) (lf 66528037642343) (lf 3375401))) (node (node (node (lf 936845490254913672) (lf 3375481) (lf 936845490254913672) (lf 936845490254913672)) (lf 9002857885867424759972) (lf 7852466261) (lf 111225898279994892218925104)) (node (node (lf 990895282853224596) (lf 14362001484) (lf 990895282853224596) (lf 990895282853224596)) (lf 137451705688242) (lf 136903762043033) (lf 9445854497302812360888)) (node (lf 99517413531813) (lf 106115691307167) (lf 23757373540) (lf 141304359002305)) (node (lf 130854635831471) (lf 57730333745161) (lf 136905372803303) (lf 3424565)))) (node (node (node (node (lf 13745036271621) (lf 3440973) (lf 13745036271621) (lf 13745036271621)) (lf 35737416572945) (lf 6241755149) (lf 62129722662989)) (node (node (lf 47830836387863) (lf 638980) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 6376071255) (lf 13724936101521842143284)) (node (node (lf 53328528793617) (lf 819754093462863924) (lf 53328528793617) (lf 53328528793617)) (lf 106115557187757) (lf 68725718491165) (lf 141304224653533)) (node (lf 1384489) (lf 96718788228421268288176160) (lf 15906676901) (lf 3424517))) (node (node (node (lf 109962438312073) (lf 3473751) (lf 109962438312073) (lf 109962438312073)) (lf 132503030833321) (lf 62127843434569) (lf 138554371768492)) (node (node (lf 84628054252196339615170568) (lf 139646433083396) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107974313) (lf 16577716439) (lf 69827109511223)) (node (lf 88521357598865) (lf 139100905971885) (lf 69825364418639) (lf 140204310257855)) (node (lf 8560118009301034123400) (lf 9445602264933595545760) (lf 16040927463) (lf 3408153))) (node (node (node (lf 82209907429036952849072140) (lf 3457383) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 64325255864341) (lf 132505178546321) (lf 139654084813030)) (node (node (lf 51131384569877) (lf 12080218164) (lf 51131384569877) (lf 51131384569877)) (lf 136902151184553) (lf 66526426865737) (lf 135805189939383)) (node (lf 8264866511433774596240) (lf 69823350956063) (lf 106390194929471083827036192) (lf 70926889590881)) (node (lf 129754989985965) (lf 15302459589) (lf 66527500754985) (lf 3506473))) (node (node (node (lf 29138736029701) (lf 3473785) (lf 29138736029701) (lf 29138736029701)) (lf 93694038668630720082395158) (lf 6241820693) (lf 9445818464107210014896)) (node (node (lf 86441664369572614550765582) (lf 16107044940) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738222026781) (lf 136903762026697) (lf 9445854496202495295672)) (node (lf 98967590600869) (lf 140200551866551) (lf 7315726437) (lf 141304358904033)) (node (lf 26941189365801) (lf 99135754527523827993837576) (lf 136904835915945) (lf 3359031))))) (node (node (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (lf 26941189333009) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 46732801122309) (lf 3441021) (lf 46732801122309) (lf 46732801122309)) (lf 135801968418983) (lf 14564368581) (lf 2007157)) (node (node (lf 999903581619609750) (lf 14362001486) (lf 999903581619609750) (lf 999903581619609750)) (lf 68723570860061) (lf 9150593986187843141784) (lf 16913490106)) (node (lf 30239724216359) (lf 140200551768223) (lf 7315693637) (lf 141304224751809))) (node (node (node (lf 40134925950981) (lf 3440975) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783085) (lf 7449747535) (lf 68726792429645)) (node (node (lf 118209782161559) (lf 94563234840580) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542185) (lf 7986733143) (lf 136905641205941)) (node (node (lf 35736342732817) (lf 117653516173388) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021045) (lf 138553499295956) (lf 9445872510601273245884)) (node (lf 89464347790445215167578120) (lf 106115691389089) (lf 1892455) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 3490145) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607913) (lf 53331750395977) (lf 69826572574799)) (node (node (lf 101715631349897) (lf 10469605404) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184567) (lf 9076798002144061472918) (lf 69826975162423)) (node (lf 123708011454623) (lf 9298010295745849426076) (lf 123710025162911) (lf 70927023841401)) (node (lf 33538393350157) (lf 55530505183301) (lf 16040911047) (lf 3375389))) (node (node (node (lf 114910844559497) (lf 3408241) (lf 114910844559497) (lf 114910844559497)) (lf 101716973740181) (lf 131956429430928) (lf 70926084186161)) (node (node (lf 85837127663781805736230924) (lf 12482887738) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9150418326558640242840) (lf 66526963769369) (lf 113643749955258445950943320)) (node (lf 29139809902597) (lf 106115691405495) (lf 141302345375905) (lf 70926621089889)) (node (lf 61027123585067) (lf 56630687899719) (lf 66527500738633) (lf 3457325)))) (node (node (node (node (lf 2483134469) (lf 3375433) (lf 2483134469) (lf 2483134469)) (lf 62125695688721) (lf 647245) (lf 136905372803241)) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651826838) (lf 16443482325) (lf 66528306045013)) (node (node (lf 18144022470673) (lf 16107044942) (lf 18144022470673) (lf 18144022470673)) (lf 35738221912093) (lf 53332555767837) (lf 114852675792889672658419772)) (node (lf 100617059377319) (lf 1581121) (lf 107598678076773038304034852) (lf 141303956250849))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 5302181903) (lf 139104396091621)) (node (node (lf 1253401) (lf 105558351282180) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 7986667543) (lf 139104664330421)) (node (lf 53328528744465) (lf 106115557138605) (lf 1826911) (lf 115457138711704186634616894)) (node (lf 101716168335525) (lf 106115557171361) (lf 7047274535) (lf 3375377))) (node (node (node (lf 43432789811215) (lf 3391845) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 7969822190145161576596) (lf 10603839518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 53332287348761) (lf 140204444672215)) (node (lf 106113677893777) (lf 35738356244511) (lf 139652943757470) (lf 70927023808625)) (node (lf 90673421184014633310388236) (lf 55530236715013) (lf 15503777959) (lf 3490077))) (node (node (node (lf 114361021636744) (lf 3506545) (lf 114361021636744) (lf 114361021636744)) (lf 103916265447573) (lf 1744981) (lf 111225344864161882050265136)) (node (node (lf 120957017759892) (lf 13422411848) (lf 120957017759892) (lf 120957017759892)) (lf 104466222637234) (lf 123709622509721) (lf 113643749955258445145505848)) (node (lf 55528894341157) (lf 106115691372719) (lf 9445746397715736690848) (lf 141304359002361)) (node (lf 131404458746023) (lf 15436677319) (lf 66528037642281) (lf 3457327)))) (node (node (node (node (lf 4630814725) (lf 3490121) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 5436448781) (lf 9150666052578913616040)) (node (node (lf 116560313417877) (lf 3506559) (lf 116560313417877) (lf 116560313417877)) (lf 31339772813337) (lf 16443416725) (lf 68727329300533)) (node (node (lf 35736342749209) (lf 963849490866487312) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 68725718556749) (lf 141304224768221)) (node (lf 100067236446375) (lf 96716463925156082222497824) (lf 15638241445) (lf 9482770506746634698944))) (node (node (node (lf 92369178460297) (lf 3539285) (lf 92369178460297) (lf 92369178460297)) (lf 132503030849681) (lf 100949364644900102929432590) (lf 138554573168868)) (node (node (lf 84626873552489231146975240) (lf 125351037091844) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023577) (lf 16577667287) (lf 2023543)) (node (lf 88521357631633) (lf 139101174472877) (lf 69825498701903) (lf 140204578889967)) (node (lf 8560118009301034123428) (lf 141300197630113) (lf 7986798631) (lf 3490065))) (node (node (node (lf 82208726765350394861289480) (lf 3539301) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12483723443) (lf 62128917192721) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 11543363628) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 53332287332425) (lf 136905775308983)) (node (lf 123705863905425) (lf 69823350956087) (lf 106389051217826615441096736) (lf 70927023743041)) (node (lf 130304812884133) (lf 55531042021381) (lf 62129454243913) (lf 3408169))) (node (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 9002839869819446395028) (lf 5973385237) (lf 141303419363537)) (node (node (lf 34636831121431) (lf 15033172044) (lf 34636831121431) (lf 34636831121431)) (lf 1548349) (lf 123709622493385) (lf 9445854497302812229816)) (node (lf 125905692598437) (lf 140200686117039) (lf 1892581) (lf 141304358969585)) (node (lf 1071961176731410598) (lf 99135754527527676485877828) (lf 132506789404873) (lf 3473717)))) (node (node (node (node (lf 22541129293829) (lf 3457357) (lf 22541129293829) (lf 22541129293829)) (lf 62126769446953) (lf 7315496973) (lf 62129722662957)) (node (node (lf 47832447000599) (lf 79170071822340) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 5973401671) (lf 139104933028069)) (node (node (lf 53330676293663) (lf 109956397891656) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 139103322218709) (lf 141304224653501)) (node (lf 31339370061863) (lf 96718788228421268019740704) (lf 16443547845) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 3375457) (lf 15944059559941) (lf 15944059559941)) (lf 106114751766673) (lf 44535523123217) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 9664299024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974297) (lf 14967038103) (lf 66528440279127)) (node (lf 106113677910169) (lf 139100905971869) (lf 52232641437727) (lf 140203773386943)) (node (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 16577798375) (lf 3424537))) (node (node (node (lf 82209907429036952849072136) (lf 3506535) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 64325524299813) (lf 132506252353681) (lf 131957436235950)) (node (node (lf 51131384569869) (lf 12080234548) (lf 51131384569869) (lf 51131384569869)) (lf 136902151184537) (lf 48933972287513) (lf 1144050110474928310)) (node (lf 1351717) (lf 34638576148511) (lf 106390194929469984315408416) (lf 70926889590849)) (node (lf 129754989961380) (lf 15302557893) (lf 57731273269289) (lf 3522857))) (node (node (node (lf 46730922074117) (lf 3506553) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730989123407855654) (lf 7852433477) (lf 8892402629997261095088)) (node (node (lf 122608365592727) (lf 16643981388) (lf 122608365592727) (lf 122608365592727)) (lf 68723839311931) (lf 119311307448473) (lf 2056315)) (node (lf 125355869667493) (lf 105015911243935) (lf 7852597349) (lf 141304358904001)) (node (lf 35737416622125) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3424567))))) (node (node (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (lf 135801968418967) (lf 16443449557) (lf 68727597867109)) (node (node (lf 122058542669974) (lf 15033172046) (lf 122058542669974) (lf 122058542669974)) (lf 35738221977645) (lf 1810525) (lf 17047707834)) (node (lf 56628003282983) (lf 7084410014100092207262) (lf 7315693605) (lf 141304224686305))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526737) (lf 5436465167) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 95662746484740) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 6376054807) (lf 136905641074869)) (node (node (lf 53328528777233) (lf 1008923970718318670) (lf 53328528777233) (lf 53328528777233)) (lf 103916399599773) (lf 123160135106716) (lf 69827243663423)) (node (lf 89464347826474012186542088) (lf 141300197744817) (lf 7449944167) (lf 3522821))) (node (node (node (lf 42333143932933) (lf 3514795) (lf 42333143932933) (lf 42333143932933)) (lf 132503030800529) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 119307817394313) (lf 10469621788) (lf 119307817394313) (lf 119307817394313)) (lf 101717107875993) (lf 1777753) (lf 69826975031351)) (node (lf 88521223381137) (lf 1564735) (lf 140202833862815) (lf 70927023841393)) (node (lf 59926672416781) (lf 42336097181701) (lf 16040911015) (lf 3391773))) (node (node (node (lf 114910844690577) (lf 3441009) (lf 114910844690577) (lf 114910844690577)) (lf 103915996995733) (lf 712789) (lf 70926084153393)) (node (node (lf 121506840682645) (lf 12885524544) (lf 121506840682645) (lf 121506840682645)) (lf 9150449853405433495704) (lf 66526426767385) (lf 113643749955258445950943288)) (node (lf 55528894308389) (lf 106115691405487) (lf 9445746397716005191888) (lf 70926621089857)) (node (lf 91276186993368266130636814) (lf 56630687948871) (lf 66527500738601) (lf 3506477)))) (node (node (node (node (lf 4630618117) (lf 3408201) (lf 4630618117) (lf 4630618117)) (lf 35737416605737) (lf 5436448837) (lf 136904835670185)) (node (node (lf 98966516727957) (lf 3383707) (lf 98966516727957) (lf 98966516727957)) (lf 1515577) (lf 14832803989) (lf 66528306044981)) (node (node (lf 35736342749213) (lf 16643981390) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311917) (lf 68725987057741) (lf 114852675792889672121417788)) (node (lf 127005338443943) (lf 35738356228145) (lf 15906709733) (lf 141303956250817))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 7449862223) (lf 132507057823917)) (node (node (lf 31338296188951) (lf 109956397858820) (lf 31338296188951) (lf 31338296188951)) (lf 66524279119897) (lf 103367511432038939215052822) (lf 134705544077493)) (node (lf 53330676293657) (lf 106115557138589) (lf 53332690001999) (lf 115457138711704186097745982)) (node (lf 101716705222821) (lf 106115557105825) (lf 7449927751) (lf 3408145))) (node (node (node (lf 43433863553039) (lf 3424613) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 62127843418129) (lf 61029808201775)) (node (node (lf 7969822186296669536392) (lf 11274911784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 66526426882121) (lf 140204444672183)) (node (lf 123705863938193) (lf 69823350956091) (lf 1843297) (lf 70927023808609)) (node (lf 90673421238059478307651596) (lf 55531042086981) (lf 9076870068535266164902) (lf 3522845))) (node (node (node (lf 114361021759633) (lf 3539313) (lf 114361021759633) (lf 114361021759633)) (lf 101716973625493) (lf 6241853525) (lf 111225898279995991998988336)) (node (node (lf 120958896832669) (lf 639052) (lf 120958896832669) (lf 120958896832669)) (lf 137451705696443) (lf 136903762043081) (lf 113643749955257345633878072)) (node (lf 55528357404677) (lf 106115691372703) (lf 9445746396616225063072) (lf 141304359002353)) (node (lf 104465417232550) (lf 15436792007) (lf 62129453998121) (lf 3375413)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539273) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62126769446957) (lf 6241755205) (lf 1941613)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 9003002018649834291348) (lf 68727329169461)) (node (node (lf 53328528793625) (lf 1035907085978157072) (lf 53328528793625) (lf 53328528793625)) (lf 68723570745373) (lf 51132995575837) (lf 139105067245789)) (node (lf 126456052383911) (lf 96718788228421268288241712) (lf 16443613413) (lf 3391749))) (node (node (node (lf 109961364504713) (lf 3359063) (lf 109961364504713) (lf 109961364504713)) (lf 106114751766697) (lf 1712209) (lf 131957302001836)) (node (node (lf 84628054144109948558278664) (lf 131948912164868) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279021593) (lf 14564384919) (lf 69827109511271)) (node (lf 106113677910173) (lf 139101174472861) (lf 53332689936415) (lf 140204578824415)) (node (lf 8560081976655523119240) (lf 7121298999747529801888) (lf 6912794663) (lf 3522833))) (node (node (node (lf 82209907356971112272592904) (lf 3359079) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12483739827) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 1286173) (lf 11677564974) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 66526963769429) (lf 140204310323415)) (node (lf 123708011454617) (lf 35738356146207) (lf 106390194929471084095537184) (lf 70927023611969)) (node (lf 103365905588388) (lf 125908377215173) (lf 62129454243881) (lf 3424553))) (node (node (node (lf 15944596496389) (lf 3424633) (lf 15944596496389) (lf 15944596496389)) (lf 9002857885867424645268) (lf 6241820741) (lf 141303419117745)) (node (node (lf 34636696870927) (lf 15301640268) (lf 34636696870927) (lf 34636696870927)) (lf 35738222026805) (lf 136904298930389) (lf 9187586568371679461560)) (node (lf 125906229469349) (lf 140200686117023) (lf 1884388) (lf 141304358969569)) (node (lf 130854635823270) (lf 99135164195684672269221896) (lf 132506789404841) (lf 3506485)))) (node (node (node (node (lf 40133315338245) (lf 3490125) (lf 40133315338245) (lf 40133315338245)) (lf 62125695639569) (lf 100344827939109294114897932) (lf 68727060930637)) (node (node (lf 47832447049751) (lf 85767141687300) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 7986683991) (lf 139104933028053)) (node (node (lf 18143888220177) (lf 963880277192065096) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472891) (lf 123709890928797) (lf 139104664395965)) (node (lf 31339370061861) (lf 96718788228420168508112928) (lf 16443547813) (lf 3457285))) (node (node (node (lf 24740152582149) (lf 3408225) (lf 24740152582149) (lf 24740152582149)) (lf 132504104607917) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 84628054252200188107194376) (lf 9664315408) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614297269) (lf 16577650887) (lf 66528440279095)) (node (lf 123705863954585) (lf 139100905906333) (lf 69825364418591) (lf 9445881521099734106334)) (node (lf 32438747504683) (lf 9445602263833815416992) (lf 15638257863) (lf 3473689))) (node (node (node (lf 82209907429036952849055752) (lf 3539303) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 93089501971846011145191444) (lf 131956429430984) (lf 139654084812974)) (node (node (lf 85835946946058649289785356) (lf 12214435894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136901614182553) (lf 66526426865689) (lf 2039929)) (node (lf 29140078370853) (lf 34638307647519) (lf 141302345490641) (lf 70926889525345)) (node (lf 1062952877965025444) (lf 1630279) (lf 66528037642341) (lf 3375405))) (node (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730989123407855638) (lf 7852433429) (lf 9445818464107209818288)) (node (node (lf 104464343359638) (lf 16912449612) (lf 104464343359638) (lf 104464343359638)) (lf 33539064504365) (lf 136903762026649) (lf 69827377979451)) (node (lf 125356406538405) (lf 105015642808479) (lf 7047258181) (lf 141304358772929)) (node (lf 26941189365777) (lf 99135754527527676485861384) (lf 136905372803301) (lf 3375425))))) (node (node (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 117108525703317) (lf 3506557) (lf 117108525703317) (lf 117108525703317)) (lf 135802505322647) (lf 14564368533) (lf 68727597867093)) (node (node (lf 1318945) (lf 15301640270) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 53332555767885) (lf 2072701)) (node (lf 56628540153895) (lf 9371810785588751483038) (lf 7852564549) (lf 141304224686273))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 6375989319) (lf 59930162339885)) (node (node (lf 117659959230615) (lf 98961281417220) (lf 117659959230615) (lf 117659959230615)) (lf 66524816023605) (lf 7986667591) (lf 139104664461525)) (node (node (lf 53330676293661) (lf 1026938369496236110) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021037) (lf 138553499295900) (lf 115457138711704186634747998)) (node (lf 89464347826477860678582280) (lf 141300197744801) (lf 7986815079) (lf 3547567))) (node (node (node (lf 42334217674757) (lf 3539297) (lf 42334217674757) (lf 42334217674757)) (lf 132504104607889) (lf 44535388905489) (lf 62129856700463)) (node (node (lf 6789122479188201341064) (lf 126454307012636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 53332287348809) (lf 65427854778423)) (node (lf 106113677893785) (lf 35738356244535) (lf 140202699579551) (lf 70927023841377)) (node (lf 90671650296583557193433100) (lf 55531042054213) (lf 16577781959) (lf 3440925))) (node (node (node (lf 96767761850504) (lf 3457393) (lf 96767761850504) (lf 96767761850504)) (lf 134702322573477) (lf 1761493) (lf 111225898279995991999184976)) (node (node (lf 121508719730837) (lf 12885540928) (lf 121508719730837) (lf 121508719730837)) (lf 9150449853405299277976) (lf 123709622509769) (lf 113643749955258445950812216)) (node (lf 55528088969221) (lf 106115691405471) (lf 8302034753247350751392) (lf 70926620958785)) (node (lf 91277957943850287122137102) (lf 127008023060679) (lf 57731139051561) (lf 3522861)))) (node (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (lf 26941055115281) (lf 6241787981) (lf 8855486620552901755048)) (node (node (lf 116558702772373) (lf 3441023) (lf 116558702772373) (lf 116558702772373)) (lf 35737953558581) (lf 16443416773) (lf 66528305913909)) (node (node (lf 53328528793629) (lf 16912449614) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 53332555702301) (lf 114852675792886373586534460)) (node (lf 127005875314855) (lf 35738356162593) (lf 16443580645) (lf 141303956119745))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783057) (lf 6375989263) (lf 139104396091565)) (node (node (lf 31338296188949) (lf 5235113988) (lf 31338296188949) (lf 31338296188949)) (lf 35737953443865) (lf 14967054551) (lf 1135043461982748884)) (node (lf 53330676293649) (lf 139101174472885) (lf 69825498701911) (lf 115457138711701987074490430)) (node (lf 101716168319113) (lf 106115288670369) (lf 7449927719) (lf 3440913))) (node (node (node (lf 43433863667727) (lf 3457381) (lf 43433863667727) (lf 43433863667727)) (lf 102816619602099) (lf 62128917192777) (lf 69826438094895)) (node (node (lf 7969822190145161576584) (lf 11274928168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 48934106505241) (lf 136905775440087)) (node (lf 123708011454621) (lf 35738356211759) (lf 70925010313249) (lf 70927023808577)) (node (lf 90673421238059478307602444) (lf 46734412128261) (lf 1908841) (lf 3359007))) (node (node (node (lf 936845490254913672) (lf 3277173) (lf 936845490254913672) (lf 936845490254913672)) (lf 134702591025317) (lf 5973385285) (lf 111225898279995991730552880)) (node (node (lf 120958896808084) (lf 14227767372) (lf 120958896808084) (lf 120958896808084)) (lf 137451571470514) (lf 119311441666201) (lf 9445854497302812360920)) (node (lf 55528894275589) (lf 140200686117047) (lf 843877) (lf 141304359002337)) (node (lf 130853696299174) (lf 1646665) (lf 66527500509225) (lf 3391797)))) (node (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 7315628109) (lf 68727060930661)) (node (node (lf 30238650343447) (lf 622596) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 1761367) (lf 64328208916533)) (node (node (lf 35736342749201) (lf 1026913080728731688) (lf 35736342749201) (lf 35736342749201)) (lf 106115557187765) (lf 68725718556701) (lf 139105067180253)) (node (lf 126456052433063) (lf 96718788228421268288241696) (lf 15906676933) (lf 3416479))) (node (node (node (lf 109962438246537) (lf 3424599) (lf 109962438246537) (lf 109962438246537)) (lf 97318390276241) (lf 53331750412361) (lf 138554573168812)) (node (node (lf 84628054252200188107210772) (lf 138546787237892) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719541) (lf 14967038151) (lf 69827109511255)) (node (lf 123705863954589) (lf 103915996946589) (lf 69825498701855) (lf 140204578693311)) (node (lf 8560118005452542083208) (lf 9445602264933595545776) (lf 108203214782563847118569510) (lf 3375385))) (node (node (node (lf 82209907429028706310520840) (lf 3424615) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1482805) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 51129505521685) (lf 11677581358) (lf 51129505521685) (lf 51129505521685)) (lf 106115288604825) (lf 53332287332377) (lf 140204310192311)) (node (lf 123708011454609) (lf 69823350956079) (lf 106390194929471084095471648) (lf 70926889590897)) (node (lf 129754184655012) (lf 14228717765) (lf 66527500755017) (lf 3457321))) (node (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (lf 65424633159703) (lf 7852499029) (lf 9445818464107210014928)) (node (node (lf 86441664234464075638292494) (lf 15435874380) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738222026797) (lf 123709622493337) (lf 9445854497302006923448)) (node (lf 125906229502117) (lf 105015911309487) (lf 1876069) (lf 141304358969537)) (node (lf 1450033) (lf 99135754491495030974873608) (lf 136904835915977) (lf 3522869)))) (node (node (node (node (lf 22541666164741) (lf 3539277) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 5436465223) (lf 68727060930605)) (node (node (lf 100615985504407) (lf 86866653331460) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136297) (lf 5973401623) (lf 139104933028021)) (node (node (lf 35736342732825) (lf 1026930672914776136) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665325) (lf 139103322218653) (lf 9445872513900345131228)) (node (lf 89462576903014139050622984) (lf 106115691421881) (lf 15369543845) (lf 3482023))) (node (node (node (lf 42332338626565) (lf 3440993) (lf 42332338626565) (lf 42332338626565)) (lf 132503030833297) (lf 53331750412305) (lf 62129856897103)) (node (node (lf 101715631349911) (lf 10201169944) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719529) (lf 14430036119) (lf 66528440148023)) (node (lf 106113677910161) (lf 7084401006900703232156) (lf 69825364353055) (lf 9445881518900173848766)) (node (lf 1417261) (lf 1613893) (lf 15638257831) (lf 3490073))) (node (node (node (lf 97317584773257) (lf 3285391) (lf 97317584773257) (lf 97317584773257)) (lf 93091568007182266614972436) (lf 123159329702032) (lf 139654017630382)) (node (node (lf 85837127537679366701088780) (lf 12214452278) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 7084382990303170461848) (lf 66526963769417) (lf 70926621139061)) (node (lf 24741763391493) (lf 69823216672815) (lf 123710025113761) (lf 70926889525313)) (node (lf 26941189316623) (lf 47834058006599) (lf 62129454227529) (lf 3391789))) (node (node (node (lf 29139004465157) (lf 3391869) (lf 29139004465157) (lf 29139004465157)) (lf 93696104730989123407757334) (lf 102762974726248130400518164) (lf 9445818464106941382832)) (node (node (lf 122056529404054) (lf 17046683724) (lf 122056529404054) (lf 122056529404054)) (lf 33539064504349) (lf 123709622395033) (lf 140204713140411)) (node (lf 125356406571173) (lf 140200551833775) (lf 7047258149) (lf 141304224751857)) (node (lf 62125695688749) (lf 8560262142083443769540) (lf 132506789388489) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p45821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cee3f481e69673025c5044b3787da0ffa59ac39b12d325a43dd4b33926e02ca590cb2104c11fbe51887ee966310743d68b2f9102205a596c94910e12cae3388b0d8b162c344314b2982ba0c1413049fd93fa1f52593c7810de5275e4eb81e6964b0fdc591c9ff0cdd2c863f788810fa52c7e07187c5072d2c763f581e696371af414d86e496331cbc574839495b72b6c37247d790d21f5a58bc801162b1e6c3ea8b13834e00140d0488b91161cba588c7a910aa16da57ac5b715ea199a501c4110cdd222e501888a86f70dec07e4b0f8352162c3e98b0d9102212a585c26113a327441ca4b0980b2000402d4b0786a20a6c1cd4b058e821bba581c7810a3e15b2580c24d05ea097413e8a8d0fd91ece3d981a90f461f6257fc78f05b61bca57ec70f0f5a21fe440887e95f7280c4104af98ce229342ab49d98732276407c4a09941209fa447c877111d2bde2db866f15eb280c42a4af3834e2bc62db8aef8fa2223442a4aed92b60172575c72f15d325243fe4a898faa2a240e74ae78c5a19ea572c6eb15c7128c2ac4ae190020e5256fc2d302e206ea56ec7770df12b6e43c8ad9949619ba56bca870dd9281616e8a0495ab1a8c37c4ad38b661baa568c23700d52b3e5438996959b1b4c37a4acb848a06e2564c79b0f752a0e2dc81ee94032a0c5004ac78f0e1a02562c9870ab12b0e445872e95831a9437a4abf846e234a55ec2dd01992aee36586f695731d043a9856b0a82244255bc1a10b5e19ba55ac7c507392ace34e84949563259c2ac4995932a1bb2557c2ad11b52ab61848260955716fc0d84aa9829a2312553c36b05152a96425858a9547063446a4aa18f062a7e34d86f8953b173447b47dd8fba1f3a54dc30911f92a6630d81ca952f299c47b4a95930e156a309c88d1075184630985730c211f7e3ef8a939102218a548c4c90ab12a3e4388a8d911a1fe250ec5f314391fa63f487d08fbb22343ee4a8b8fe22a2643b87e090571e5c415847e950f1e9c43e49ef89d627ba542c51f0e452a0e2788a8189fa11a253fc18b11bd29f6186890e94f70b740674a79873626543724a778806102425883ec8f971e8c3e54a7593b20e5a539c6ed146a156a538c0970d7a02dc537c6eb0f7e211443d4a6d8bf6181c2ba4a6b8f6621144354a69814623723e1c7e90f85299e2b988f48ff721dc3fd4a65898a130a531c7a30f6529863da8a5f90da19ba52eca0b10c9296e3f487aa94b327843db47b18f5e1ec43cd879f10ea210452245f98bf218142ba4a578ece1bb252ac6050375294e3378a519496200a527c55b0ce229364208a4b90d2219a524c2c7031e17e40db4a478bee180c2ba4a4589aa1d8c2ad84770dd91fae3cf87ea948721c43f4c88d0fd122563d38894948305444f24771865e1dc41db4a3f946e156251ec50b14771bb423f8a3990e622044154a378dd628d6505883e946721fc518c88110e528be27384f308d128b611281f0945713bc27d84688327064c2e64a298ce221b63d3886c944f22344384a2194421002512c4010b22101a511c32b04e92886203859107b5287e23886ea8b7b100420485bd07d928762ff857494370d443b4839a943308bc0334a178d7a1baa50ac4eb09ee11a24ebc9d70fd1284e2ad8a11900a283e4228842941b26543754a0b90ee21d2504c39b140f275c3fc497581a212d406347c592ea1f12502c153019d28060448a00940722344304a0185aa034249bc9370fad27fe40789fd90ee21924fdc33b0d3e1c8a4fcc1370a8a15a24fbc5f50c0215d24fac5f10bfa15d24f9c243037127c62fd8403080e120c1ed49ef8efa27b62a0856893d70cdc0ea49e98d5a279e0ba827493cb13c416d80ce93c71ec4434880293c322343e749df89ea13a423449dd89da13e423449db813a0d4407c839b13b31f3c4ebc88d0ff9275636485f70ded274e0938307072e09844e8c7ff139f22043f749cd8c0a272e35186f493931bd42ce81b6938f016c4e2c4330f56223441049c38d4a1e3c27a86f29383256c02a49bf80aa256c1fd49bd80a6109402e49bb829e03c24dcc52d087e26de2ac896700b526d6158801b035126ce0d4896b073924d649a846893631f5c4d7c86910f126b610d89309357084c02e81cf0f5a26a644087de934f00f44d2c05d134700543d689a191021e524cfc835095926763f0899b92a206a24ccc18f0371265e14d86bf0dd526564b4887493271bac25688711323223441a498f831e06da4c6c3f913171f644c4c8451025252e4a5872e930f1e9c4234985847205c40ee49838ca226063b6867692ff21a43d8497d8f8a220441e497b80760152497c1fb125e25e61cc89778fbe25d644087fe92e71c8c38f8677064619443824971865e1e1c391496f8616073a4b6c075017925ae3ea896990ee20024a0c5331281259e3d88869108125962aa84210ab5258e09382b1073925863c2856c92bf10ec4aec05b07ee256e407895990ee1eba4abc3e70be60ffa4aac1a312a71ebc4a8c8770fa9253e3d6894d91021f124a5c83b1293223444547e38f3e1f8a4a3c7e310d21f224a2c55512871eec43b883e9283156449fc3fd127b20fc49dc877101d19f634085b90cf924d634589349273204449bc8690f7924d6233840b11dd24ce10a89318ce2108c334492f85ee07260de81c8925b0824495c6470cdd) (q (ReplayFast.packedGroup 6 0x31261688092988f028c16280ce96cb05d40494847908e2d9405e4bd5858e2f52622c5990ae9310e22d806c98831a6c2d04c3f90060e4a61ec7d7108130ee050813b183d30562a18143014a305261cc33701dd30de02d841300a530d64fb868095af2b5c3e04c338a86050c2b54c318e1a22264048888985f1acc2614c2d8a8604dc2b44c2b8f1a1a02614c7d30351309e02e8c25801606a2605c6d718151cb61cd8ae90e590e1e11a838698470b6c3c689f50ded30860a380850195307e2a3810386ea040a60ec8030735306e2a089df098530661a9874f0d720e6c574872a982f27dc12181b2982b0db40814c138d461682433c8670cdd304600480bc981f04cc07f4c0d93be1bda605c4eb0a82130a3f8c8770fe130262808568980f0cc40764645841619143374c0585b62f7a235c2c908d5300e1a9828f072d3006221812717dd2ffe22383c316632cc402e4bfd8f1627d43404a318c6228c25fdc845108615424cfc88d133d2fe62978ab097ef1dcc5fac6550cf12fce1978274892f125c2344bf185e6076a5f7c5570932156a52dcb0914b6079a5f5c3fd17d3126c1fb4be393ee08e40dd4bdd88a201725e9c01d08a200ec5e6cbe300b92d2618580e2929f2bb41fd484b8d5a16823cfc5c9036d11ae36886f6879b06e42e2867e84cb09945e6438782e206ca1bcc68b07a6178c26c8447003a2d241fe42f98ec22eaa133c70f083a1e7c442426597a62f742ba828d04ca2f9c3678bdf0dee1bc425784b509da12c417c840b11820abc14c82a5119e2f9413388da85f30a3437888bf055e0a6415288cd17ca2364133c18f05121a7c2e6828b049e099c1bc8653070e29240d980ff00be00d2132c28d05660a6c15382b110962f942e286510ca61704132889711da22fc46c88cd11fe23540518acb0e9e0a2414588bb049e0e1c103804d11c20be407f852b095e150c06788f3002e10fc26a812f136d0be60838131027a230c479803b01020be4285843f04d301644a780e284cb102c44c840b1182236c467891111ae028c565874f06ae0a2414588bd049e0e1c01f820711c61c145f48265026204f446289050a2a0be422584d50ab628441cc4265879a102c23580ff095e150c0658905010a09a4132844b09aa2eac2928721121d2fa6083812f01fe150c4824be791f6102c486484b851a0acc14d868b05622f9436c8be708160f345f588c1119e028c0c785cd15960f741f384b7117a23ac01f801d088e178c26c83f9101e203443b88810f5e212c5f481f7045a015c02e88d70092041c5f6c0ff11952fae205889897cf225c36c868b07a623b445f88cd031e17341f388e90bc613645f388bb159700ac5654be7887600741fe880f101a21dc44087af10962f9c5f4c679036618540ad858a97cf07dc116823911aa2344026803d00ad2f9646f840b11b92f8e4ad83fc97c3220440b841c97bf1b3c5e74bdd91ca102c4734bdb89d613bc22f4bd98dee13a4276845e97af1b3c2ba4bd58da61bda5e9c8f50816241a5e8c6d3179f13c437b4bcd88d611a21bcc6510e7e1cf41bc8702929714bc4a585589797278c5844bc9816e000c05d483592ce0172309c4ad0ab2184c41a4bc787f6001c1f94bc58aaa223e2078558906f12b4397888f106d2f0e3a586ea97171d2c3334afb809a082c2198afb0cdd289e04c8025095a0fec5c5883490ab16dc3758a2710a92f0649c80ba95df16dc57781a4977f044c04c8bb8951f09fc54786ea977b052c0384bbb927a154a5dcc0bb132312b44c887b6976f003c00980b9176b24e41fc4bb3834e2ec64c583fa935f1d9c375464b8c961cba433c867135e1baa527c61d0a1a293a526ca4d0ab52c8e59183fa975f0d141ca4bad841a0c341ce4bab8a1a188c5c0855a975319c45288394974f08ac033492f8efe1bc217bc2f7125d2e9609782190ab228441cd4ba393fa06a23fcc647125a1ea62bc866c84f30bd412683950ffa1ea43fc8279095609ea4bbc977039d2e861a781830402067c5cfc96b07252e7602689c6973725a405d4b99835224dc05e4b978d7e2e56375857b0dcd2e462f28b90972707dc3384b918d1a0aac3764b8f8e1e21fc41e47bb96e602e23cdc79b0f7602ea5c6c1210a2215525c5c88d101528c619981dc902b28c442547a78f4e20525c4c261170f162c3f9884f90d2213a5c2c0bd170701744acc9590f752dde5bb80bc9703210440dc41d0f3f1e7c40d49a1802a26844064b7f907a156a5bec35307252dee1a7839296f3090c1de4b7792720ff23e7c32f07791efe3f782608f471edc3df87a90f461f3c43d80f909461b9a5bac15700df09040374b7384c22dc64e787b896df24e405e4797931a06a23cac7970f2a00525b6c1f700d9204e3d1881307f12dae434881096d317945b14b35966a02f2561c7a915852d9e00a89a10fa521f643e80bb16cb1e9c3e04b638d1a1ba25b0c6e10ce12cfe59f80ba96bf04a405d4b5d8576032a597c41d165e1f4a5adc21903512d6642287be96af1adc5aac6850dc52d4e3a986430cdd2d46105804900b52d3e1fd857d07e92d3600a89a10f712d2e20e8b2f10192d263718b47935e20425a2c7d703512d0e4c581a89683177c1e184450c3219c4432879b101e21d41f984a70dd51f763ee81ce967f24dc0d44b33803e01e459981a8967b1d4c1ac8aeb0735) (ReplayFast.packedGroup 6 0x217619680e890af156c2a881070a56215c5f384f10d9e308c473811b10b7232c42cc0a101fd215e345882b0dda01cc146897490a712cc25e840490a306dc0dd8229032d211627580a3019d20e61b785410dae1cfa2b8c85f0ae1202640488388b1720242c548279012209a3d2c8090f4920b6422882c88672114219441d908a10723d0c8450f4116de43485b6904321a4410484d90d2314a418c877106120a643b8828904721dc411479990ee1e62424c88115492076446881c8b6f21642db483990ba16da419c85b0b6d20c642b85b68b17214c2c5482f90a2162a414c84d0b1515c64248570895b20e4256447f905211fa416c83108fd209e419847e904b20bc23f4823905a11fa219c827086520864128432903f208c219481d904210ca20ec81d0839206640c841c8f4b207c20e40158f4a00523d0c7a100291e663cc8014944f133c51349458132251213cc34704f1293e2248a4e94e3110457d4a3985522cca519c3471601286e2668b4080e313740384a058bae316a4f8c50f180127363658c1a93870a5c5d047f984121fe24dac11b1435258e3b38962925308644da49278ae627c2492c2a31651248e0158a0480fb00c403e41dd846a07721c3c2cb070d24861668c20922b028c60548b984762ef2457c2d31399213e16789c2902f11fc2c5884f105d01c634782ad00e228e4376406f80de2404303891f08d220444698905102e090c4f981bb02b616740ba859f0e32210c46088af17ce27740d848af89aa22bc44c807b117a235c47688db008207f40958019055a2e1245ac959017922be26a818b17ca0a8444c807b117a23b4020812b00320f3c454cb4d0179226e1b880fc908713bc0674817920a181c48f88d3102221d42b9846314ee0efc2cf859b037606dc0fb8229032e01f4460890b102e2f9c4ee8acc902f1d8c26e8817117a23b4020812b0032141c41ac8350ab5205e45a88a5113622bc31086410ba20104283841d102e19a2408c24100cd1e762cc81ba8e3312d425f84048687256402d407d89de311a037c06f00fa0d0c38c82430aea27dc0dc85c517ce019c3c6837988be19fa1a1c90100fa23ac037824309b20de416b82cb118215d44fb806708be0d0c340867f0b8a19440da817f0c5e22641e488ed120e22f44828911121e00fc095874d17550d0e48082bf06850de6480807d11d601bc121857513ee019c0dc845f031e171433f834397ca1d043bd889911da241c45e89110d720de203ec06f00fa0d0c38cc2d917cd0d0e3008243037616645f380670f1a117c34041b18f1a1be203ec90111d621d403786010486175c03e828d05ae0afc5f280670d7a117c48281b10e821d6434082f18c56243a0d8c8c109b21bac43c8869102222641e4802107f901f648088eb10ea175c26c806f0c0215cc121891f036206ec0ad81750b32019c22f867b186a1d043bd87870e02197c291818b03d62f9412883b505e20bcc1a180eb00e601f41e488ed117a234c46d8047003a285c00a879d10f101f645388b9116e22bc45188a90d1e285c31486fd14661c2a038c68f00fa11fa037c9010e32242c22e806f00e223ac48288c11246134c44c83c9004223b448388bd07fa141c30c803f169501be03788eb120a21d42e9884290eb15cc484484389a615cc490828d057e0b6464a8be517ce23046488763046a05cc0ea81b503ae0e7c0cb861503e218ec333886b10ca211443b884310ea1bac52286bd02562452490c4d3192a230448f8c8d11320f2401088ed117a0ff401f812b15d9247e11a817303752476645866692271a6c37841b18362164c0dc48b1854229c238cc90b12422404038857311620b5c4ba89130e3224745f384f117be1b3c3a086f50d06247c47589238bbe241a48fcc8d1132234c47588ed120e18840b683c91655247648f8c908e3308d438c81ba9227248448080710ae622c416b89750b9e17e42df8be7192208d40d8871982e2024c19883bd03b203b438c86329163119449488b1124a24744898923124e0f24269801d007e141c30c85df191d2486038890108d2242c2ba82d7192a325c0dd81b7045208d40cb8921014627945f34c9785ae16740b9892117ce13c44f284c10de9248664885e90ba2248264ac5cf0bf2164c2c68be71922324e11a81d69923323444c890511a622f447588ed0ec6188402083c90a0e2a4e20e8671102f2a4c40b4c8f96960ff2646c8d3042e22f2645c86b13120ff2038c24108ba01c20eec1710656077248fc5e90bba247a622c24313ee27cc3c881bb0cfe1a042e28c449913213c2c54a17852a285a555caab0375321e0b181a4990b1ddc36d4c8380920162640c07f01c531fe4a1855298fb2d644354c7b845206340dc4c7994d6017263bc4cb00ea143c05a84a50aa531d628c80e298e7040407f836d014d31c65c180ba98df0dd4080480f868a1cfa3eacc6d00ae1ebc43b87d5101e06a400983fc98db002c00681a913160ff2635c6170ce131a600880091799319e369828a98cb2e0c6254c638fbe073a630c4ff08aa159a62fc23700cd29d653a80f8928b132c2988945017531765a68c4a8f3b21a43ce4815902a162a62dc4cd0d760f8c3758b47178d3166297855898af24e41fd4c558d8a252a629c79d0029314617981ce989f0bcc077498f8572263a626c9e30739312e05e849f0165))) (q (ReplayFast.packedGroup 6 0x243c4628785195a328c4674cad803a24041e4846913ee32ac42680150f7a162c2f18be713be1b3c5ea8c2d0dee237c465828d05b20b7447388c10252025c05d4cab82da05bc4698c8b11b532a601f801d15a201cc03d80810106230446288db09d6052442f80c901d603a406888e70142147c19b82d11196243c46988cf022e18941078bfe994f0ff42d483f4994b1e643f081ce9553043c480846907b6116c55484e712af255c2ba4ca187ce0ffa64dca1d08112aa648388eb0792326c5548017194211e447688cf0832105c651c1670bce327a650c8eb1552326c22d88ed119e00e42f38153159a01b43138c9d847e234a554c45b193a23b403485151551327e3d0882e993b326c22d806b11da233c11f85e711a6189c5664c9b88b6091403588ed00da005c015814d1182231403d8515008a2b4264cc33d0a45325e1b8865303e13256083811501fe227a648c1d703aa0ce43194c8f943a11642014c8b847227aa62dc0410c4e2f82629c36d0209311e0c789f2984308ec0364c1b828a302e19b80e8980308d419881d497cb06340f74ba182e20752459c0eb01d20cec29148a3914222cc5d0884902b605844518337047e07525d0c8b30c2a188c31388b7114608fc57dc1d903ae0ce40be487785ba2f7a087c901120a0f6c234810f0aea241c44c88ed07a62bec00b8ba1119e059c5f288770d061a2c23e857b0d2e1a445f388db121e27742fb86cf0dea1bbc16782d50efe239c4608b4112152f9600b88ed11320f9c26284d509ae11cc5f388c10bee1b3c01683ff117a118c01f8c230f2a239c3d68bbd825e086402e4877913224044768afb1742233c0b380170a0e0f4c23483e70be621dc460803300f62c04412841b191217842f2890b17ce116454ac9dd07fd21de4768ba1119e005c28383d307ce00b427788bd07fe00fc2318ad100e6020404188c511b6217c473812f043201743d687b510ee2a52594c2b116512e8600b850707a600c401788c1117a135c03d803f15a216042c48b998f322062568c3d315a12bee48088ed0a0e226423483e715f6233c5d08b990d162f9c4ee85f708092e8626284d5080a17dc5f34b9982ce24041e9846907ce17cc20289dd09de2f9c46085e500f6007c56f841b160117ce48083d30b9e17cc4858619105220640048ade95f72404476850711320f4c23483e714da249c306840517ce1314277868b118201ec57d88bd08b2242c30c85dd15bd2bee283812b007e2bea5a0c2af043604b45cc4b33843606a2594c9291362295a580c84d10490396072852495f701ec00c882b104a1eb43dc884d15db017405e815b03ee0a340dd460d93ba18342024adf87a6209440d800b19112b46412884d0b0a206a087c10f0ae92b361e488b907fa2034415800f109122e60008005083a20ba443c93d07e9215e3bf86f8821f2b34087890111d624142698469120e226447683c70a0e215c485845d0bbe18644438be1101a20f41fe801d004222f44608069020e05442ad876911cd221e01f8047117a2b444694857920224144768507120e0f1c44c84d313ee22e4443885707fa00740108001000622f44608825104e091440d87cd00ce18543138107028a234c46281d9122f0bcc07148579132203449d8b6b105620fc43c807b10ae2302443c901120e27dc45c83c711da226448284d30bc615e42bf8be7122e23040108886922f241c2f18be70d9e24044fb8507078e226426982dd09e22f7c37a87410efe1ac44878917117a00fc5764917848a019c56f810711a6011c5d54887920223b42838899118201ec413882d002a221c01f8045008e22f446288d3048a2b7c48b809103b203bc3178522959b043c48088eb120a134c23480170aea241c44c88ed078e141c566890b0bbe18641fe880d17c2002401f8045008e20ac45e88c511a61a5c11b88db13d705c44f54acd920223b428383c71132005c26989f711722b3401588bd007e2bb41fe880d10562f8404080830c2a189c46288db11a60cdc4c24aed93ee178c2bc8be717c20b7436784f1107a2f7c611874111ce04bc2ad4acd920223b428383c71132005c26988c1006a01ec122882b105a208c406888707fa15e440c8045008e2314469891703b2075431781710a4624be04880ee922f0bcc19e8331121e239c3b0870e91731a0c34586970d222f9c46d890f0d9e0b4c49748818b022f82087c90111d6241426984691102005c2ba8907113223b44678039006e0f1c28381670bce0ff4406893b107e043c485861910922f8434b8691008a236c48788c5010a0cec29bc14501d1043e43b855b0aa2041c29588591196046c087853711ce231448882470ef61b54328873f0e7a0da4381833501d203041de4881920223ac44089170cc211742698907113223b446783c70c32141c011816707fa20344c48be10fb200fc0228047117a2314469806900d622e40a281f711ce230415781a8954b1a0c37749178bda177c48b488d830e069a440c90111d611a42ba890b120a241c44c88ed119e134c2f383c70a0e008c0b383fd101a24ec5b5883f10f2215c460807b10561e5434b8691007e011402388db121e22f446288d3067618bc11f81d890af215c43bc74110ee2f9c4fa84f10d9e2f7c37782d50d06236c041882a90ef1d9c34588e7105621a603980810106231446d885f828e) (q (ReplayFast.packedGroup 6 0x18b40eb479d84861e7461a4ced856a2f9a1e0c3c1194d29ce26a8a72996b156c656c93d194d223614e888c96cb17f412282dd03762d940664c9582ea16822d8c5d709a61ef43e08b6b150e295c4d7847b0b620fe2539c47508f629ca609c24718552a962eb8841107e2dac50583f30b621baa4adc76709aa11e423e855b146a295a48bc175182522864ad8ca68be720b443d86e8821f24042ba83db021e10d4234890719da23b420784110826103445089051132245c485844511d60f9c2738a9508020ffc5f38017005a173c34588c100f617ca48bc8ed120e15d445588eb122e23040a9806900da005c01581f7048e233c47381670bce2a945f3868b05622c3a552c4eb0aea1b3c2f8878b154a32d248bc4db00f6008464a8be70d16178c5808823195a056c0b3816f0f8e234c46788db047e27ac03681d5118a041c48b4c958d9e277c2f8878b0dee1bbc3418b0102ce05bc46782d311b522ae1f388a389ce30b2450c10f11da1034209840f19da241c48084690aea0f6c21a84490886242c4758a1d07ce323c54a83ff002e00bc0168be7098a12d425788c10d16228403d88cf02ce2c02450c68b192a22842f282b500ee227467788ab19821d9c43980711146229a677c247029601b203bc07719c2333a676c4690aea0f6c0878ce9120a33ac47583e709ce30b448588ed089a22f2675c8ed088e22f2674c8ed089622f254ac5f71529339e0af8c298f2a30a2672c61b02da20ba671c9b10351338641587b899bf13746674cdd93be332a66dc01f0179336601082b316ed2bfe27586cf15fd335e5b583fc99ab0dbc1dc4cd3835216143384cd1866a0cb43584ccf80ee02f2666c5eb0ec6199a5c5c5eb1715332e16c878f0ded3326094803d04262e12663c96700a933161fe8b4714ad330e2858b7f90562dfa660c2b114ad21de3ca87ad00ad0fc62fc8876821f226448083f108f611f423b84710d0611a40878575120e23b434585810af61a5c348858917ce236c48789df0d9e1e0437986ef051a0b3c16a82d30bee17c447388c1119e23ac485821b004231b45cc4cbf8d6a1baa65ec04702be1e523ccc7990f8d32ee16e86f8996f0f9c2024a838b7e2a0a659c3e718590fc61f88898993f29b4018840496b70214074455f866e076a1f8c55f098a240423483db021e15d45ad88bd07e223ac1f3845708020ffc01685f7118213745f343f196b622f44768907021e24042af846d08de13645f38cb3193e0fc445c4c9f821e241c4768b5b117a157c48084d917ce32cc26d88c102a615d42378473098a11a465a890b0bbe17cc0058045008e23144698c9f0056317a64fcc1b120e21244318153119e05f464f8cbb196d306e0428c1a997707dc11d80630ce2239c5818cb98ebe243a65bc1d703aa0cf43194c9f82a6019c0fb823b161e239c1468297108a237a2f9c8ed195a327c469815b02ce05bc46785f311b532d636781530f1617c422d8c2317be099403682dd03ee233c0b385e7161d32ce30a86190c4e242c469845b047e2ff25adc8ed120e15d408789010abe11b42378473098a11a41ed803f16b623ac1f38c2d121618645f088190f5a32cc00b88b90b9e1012659c8ed007e1e640ad816702da05bc46788d311b629b4648840503ee08d4018805d11ce04a44604b5b91da00fc4838575021e2404236846f08e611a426d84d9003a23045f38b5b17c22064431879902b6059c0b6816f0afe233c46988db0bf20b745ef87410f16242c5c98c9096b7240423486cf11da00fc2378473098a18642bc858512161e543c585f118461f4c5ef88e704ca0b745ad88ce996325fc02e460988aa1e2c3048676995f083c0d14cad82da189c64f455f8abe2262654c54310b130b622a8a1d07fd2f6619d80ec959b0cf465481d492af08e431781d69053147c2fdc33d01dd17ce11b8c908abf043c480846907b6255c2f985751216241c47688bd07a6186401f8acd11d6139c1f385fb07fe101400b88290a0a11e42898515121e23142af85e10bba15fc4678be7109a00c4367878117aa1ef44608bd9185a237c14688cb15a3025c05c455f802e0f9c2738c9f02ce05b40b788cf11a6236c01889eb067a23040fb823501da239c083855f00ba1ebc3da8ac910da02d433880950ea6130c36a89109053005c30c882915a2178403d88cf006223022fdc03f07a6173c2fd8829119e11e40b3801b193d2b3601f861907a6177c00e8acd07fa141423c85130a2a24ec64f890f118a1ebc0b3816d02de233c46988db13d60cf4654c1f701da041c02e4c498f7e2c6a56fc84318920322414c3d315be206400788288be7255c087890108d20f6c2ba890b120e23b41e98619195223ac273845707ce10041ff8017005e00b42e788cf1182059c03d85f3105e10643d04ca98c320f4c2ef8acd0a0a144c28a8419121e23140a680ed05e60cec19a833d11b6239c469816f042a328e2c587e7039d2aa63b286ec92af043c23483db1552139c22a895695532aa4087890108d223ac65180170aea241c47688bd006e00d401f8ca90a0a11e42898515082e243c4628785195932a6275803f15a201cc0408083118a236c0a4885f05a203ac07488e70196147c19b80a1121e234c46586250426045c5ff4ca392020f24554810f08d215d448388ed117a007401f8ca90a0a11e42898515082e) (ReplayFast.packedGroup 6 0x7642cc81d4984324040878899120a23b402888bd118216c4609890b089201ec26b850708d21ee441e8c21020e045409088cb118a34bc291833501d202446848be70ec6154429580ff012a029405c82a111bd34264ee8603059e2a82610c83d0f7202f42ad828d0ec61d745f3890f13ba180c5504c13920201ec26b8507079e347c50e8459119e007c60988e7025a0abc05e87b90f8232f44c388d30c5a08fc0eb868102b61d043ca84130ab5304e68f88cf003e1164480807b079e091c677806d0a4a2314083804518262f9c15a80770d061a3c34388db121e18ac4b84c13803e116460985951aa516c644c890100f6043c43a890509ae23b428383cf00a222f447584430042329c406893b107e16c4485845d1842239c09687690ab5308667d8045008e2314469814b184133ee5f087950c2a18840ad88d30476075a2d8c901021e226443a890511da141c1e784d700f623ac2218021194e2034415868316d61ef449d883f07ae014445e8c2b11ce04b42ad80bd0b621d8415282af17ce243c46d88cf0bfa18ac64a4c2b848e01bc0228047118a234c1988b498c5a0762037cbe10f2a18540ad8d010b42234c300815f119d0146482805100dd268e18780e288ff033c0668147012501be6aa8899021e240423488ed19d230ac03788e708fe005c001801b119e268c5f384d50ece043c303812f007e240428383cf08d2156c5bf8d43108220f4347890f12fe206c4a688db0c2a0b440ba81bb03ee01645a4890b0c42234c19c81da9693043c30381bb036e15cc5f1822d11a6235c0cb804900fa232c09889219692231223fc10f113201bc4738c2b120223b428383cf19d211a46aa89210f9211fc23984d517ce33ec46789a39a32268c2314cfb825e00fc10c8bbd16621eb430a8795197a056c0b188d311b6076c179833716b7038c46249a38c0613bc2b9803105ba34646918d25036e08b433a8bd5032d11fe4908841025e00fc2838d570ab6242c3b38a1d08fe2f9a490c12f007e141c1e7897f038201745de8081010607dc10988cf118a236c4f588d288ff04bc277803f0a0e0f3c23f8d5b05aa0b7446d88cf02c6268c5de447f825e13bc039808311b60b5435186f90dea1d04260855b019a2104018897f177a233a037cc2b1132043c476803f1202141c1e78ce908d2355423f80170036233c16b86071a12247c03781f7048608a446981070276242c46b862111962f8402487ad161111fe48084691aaa30ac2778899021e23b401f8507079e33a443a847f09aa2f9c16d86031542243c490890b08c618743ae8d1917c2233c10e88630baa19c2490c899021e355416d8aa1121e240443488ed079e1e3467d86f9119e16742ca86a31a02236c469815d0c522e6223fc90110d211a42778507079e34dc5f38b5b020e046409288cb118a028444d8c1f10b203f449088d7122214ac1a288db0e9a1ad4325868f129211fa5adc90110d2141c1e781c1108220942ad86830d1e1a1c3b188db121e242c197862b12e214940a38b5a9a6f13bc16d86031ab6041c08c88cb10b234dc25c8c2308c5356e28383cf03822104412855b0d061d0437c4c2b9132043c476803f1202141c1e78ce91aaa21d4475845f09a60074653880d12762f843d7883f0c2a30ac473812f177a01742ad8d57119e07dc3a08c35121530ae01f89010a0e0f3c4068be108d230ac5f388691a9e20ac08381250d1e231446d8d59810a22ca615c61509e20b6c615890b0c421874469890f06662a842c981da985713c42b985fd18561e3461182311a5a19da6abc769043e20d26aac901021e21d444c890511da33a445e88c1079e141c095801909ae01ec6a783c111d607043de8841104a02f42ad8683051a1d043708be713ba180c37c41c1807e25fc40d81c11099354e3c689dd0df20a3416780bd1aa3236c3de81631099353e01f880d12762f843ca87af038318540ad805d03ee07040eb88d294f713c453d4b83817a002c5c14d4d8a1600ec41a4a2994521f6a6a5c9ff0cd53526284868710551f3e0a882cd0f0e1f3a3ccc0e302be1e622d8c4d3056616c405e4d47926e069a17bc34905ed3516024820300b5335e66b882494e729cc6a1c5090d0e2dfa6a0c185034534fe0ba81ba9a7b00f44264c2b8bfa30aa69dc8470ab134de69c80ff097e130469b4d39896e12e469bccfd07fd34d60368067005a1172699c02d00d134c619a824719de1e1c03383bd08b20b2c01c4d2f81da03ac19680909a5b1b2c32f4d2b8c4219aa032c02d1a52210c0a280651a0a12f45104d298c0634a2520c02d0c060b6c5208d29898233f438c4d058c061bd42cd86a31a09341e30384ef1a0e06ea489c4b31225349e16c8241005e2774692c1bb1a47167c2ce88530de92d96015824509e20b745b281bb0982167468a4d2182ea1aa431585a09a3f091422c802f00d534761e088ea9a3701043108b309a33180c27780311a2f1024510859b097a345616e86f49a2708e46874d118c5a343e0b981d690af1a6c42b4d0d82e62f8a685ca870dd1342616b810f09de00c403781bb028e341e2cf81751a0b024c38c80cc9a07051c0764d01847a075a67fc4bd19fb166c37a4cfb8bf213c416d85730f1a090c5ea86f90b3a16544288c350062117a67cc1f7191a0cac0ea4cf78fb2069a67ac6d3115d33ce0b98a3099e3)))) (q (q (ReplayFast.packedGroup 6 0x360c2b3856b17ce14143c284dd121e336c6c28ce0959b01ec476803f079e33ac26d83c1101a24ec6a78cbd0f2a1ebc28285130a2a234c0ad890f159a231242dc8991202043c460807b117a23b401f83cf10ea01444fb8aed11d6139c42d845511ce023c6be8d7f0f7a1ee44bf805d081e358c4878d85105613745f38d878f16360c2b5859b096e35e26c2c6830d0e360c5f34d6393ee15cc3158785186a19dc6b1856a9b071e2c3778d81897215aa6bfc0bd016613745f3878b17aa15ac46f8543012e232a6bec1f70426344668888d295db230403d88ed007e0f3c1f78ceb09b600d41e0880d12762dac3ca87af0f7a2bb26b2c07b09b6336c3de87d716d60f2426d85db1aca069a6bdc57313be2ff42fe878b044e19dc32f85410d96159437785050d0620aa6bcc9df0c060ffa6bbc9df0f1e0b0c3698d758dee163e2c786f29a33145c07147e98c7a2c920f2c7e903c934160a4860709d6346416e8d050ac635ce37c859b10a535c616e8d2914f532a609e8ca89a3b18c40ed4cf780a2115c22d8d1d11d6242c4c485d3043633da6b7c445078134760288901086a115c68e4d6d8a8603fa6b5ca251ad3166c25e86ee8fd31fa40d34d6792d60e52569c7bd0f821f5c5438ad3034d35962da83f89ac708b42a0865e9ac31e44273885b1aba053c31585970a5230b425b85649abf16cc3744d5d848630d2699c4571a65356e0ab8d37045e01b422d8d55032a24541b5865903e135560f781ed06e6196269bc02b1021349619981da996b0b5c2b980310c0e01f442188510b3e1c62610c36b03d92d960aa84eb0ae61e4422a8a1d0ad612dc2a08c2d0b2e19dc3408ad58462197a520c2cf15a928a6273879108aa15ac25b8a24936b147c69748b38f1e1be242dc60709ce1e4422a82430d0215ac2cb84b707fd1c4e26d8ca68b63011c10a862117c2218c283c6710b4a19b2277c2d70c0e247a038c1cf0f4a1f9a032c4d31969014648288ed16ca242c224810f113216c4473890110ea24145b2890b0ed211a40388a4109de28a4002800100a222f445988ed0a0e0f3c61087c90fe6200c420885b08e213545f386031a4a233c10d8d3700ca0a3416a82c911b6237c1288261136a0bcc184830705ea232c48788c511c604e442c869b01da0bbc25c87130ddd34de69a8107028a231407182f3061e0c2c48788d3192b18c40ec4c218fae292c40d86150c42234c4f388cf04361754337863b0b5e18f432081a11222235c14b822503e20dfc46f4b65920211a40388a4109de22645148001002e043c02888bd116616c4473890511da141c68f8459119e01a40358107028a04e40fb8233047e231446588d711a60d5418580e3129a1ffc1c98963051a01945f34a41913228a400080170b62239c0388901120a23b428383cf08d2014445e88eb09a6110c01188cf1482242c22e876900d6216c11b884111a6188440d4a41821e2264514890111d6008c46788ed120a110c26983d7002e014445e8071116616c44738507079e11a412289f700ce041c0a28b6517ce1d9c6a18b7f121e1a0c347862b192a236a514c8991202014445e8071116616c4473890511da141c1e78a411842242c224810f113216c4473890110ea241402888bd11da0f3c283807111662904610890b0ed200b469b8d230836002c0228047118a234c0a28c1b1a6a317c46d81f7119e0a8c2ea8a29035134de08788990b62239c4808875120a014445e88ed079e141c03888b314823084485876908d21f4c41e886310b613545f38d25119e086c2ea86710cde185431085af0c82234c0d188d71a4f056c11281d69a4b180c277802d05ba01946924d2397c21e5430a861d0c42056c48788d303ae076c11b8339119e30ae0b188da984300b468f8459119e01a40358107028a08fc46288d3008a1e66185879894832264480810f00a222f403888b30b62239c43a890511da141c1e7846907ae23ac2698443194e203449d882b107e2904485876910b7156c2a88107023614ac42d4a418d060f3c5208045008e2314469862d047e306c0ec88db067a1a544874a4197c21e5430a815b0b4218044678cbd11a608fc0eb48b3920201cc0408083118a236c0a288b28b6301c4480810f113221d448288ed0a0e0f3c02888bd02a234242d88017102201a403388cf086a07dc123822f0476242c46b88d30baa19043108be110c619aa2d8c10f1132240402888bd11da3424038815110d221d44828507079e11a42d8802d09de204403480671482233c21a845903ee08bc11d8be71216235c46985d119f60614609c15f0fa6068a2d8c10f1132240402888bd11da3424038886910ea241428383cf07ae23ac2698443194e20344158cfb0d0630ac48540719202043c44c890511da141c1e7846900a222f446084d700f616c4609890b089201c4473812d0ed2156c420883f1592023c05e8cdb0002233c40d86150c42234c4f3c173046e075a047c2a505320abc15988db11be233c5f386d313ba22ba038c901021e226443a890511da014445e88c10b62304c485844900f6135c28383cf08d2308400b801f119e181c4088d27020e052c5f3808f0ba21d8c6a1807116fe243c46d8683065e0b2c4f34c21821e22644808051117a23b46848905118216c4609890b089201ec28383cf19f63082684c045008e2314469823b0662) (q (ReplayFast.packedGroup 6 0x39e0878899117a01bc4738aed00a207a465488cb022e15cc48484eb12022d944758455196a2f9c07388cf0562176456f89110e9e1ad41ac8a79073611c45064adf8a821de42b54a798d6a0d6453c40e79202043c02881e909d6226465488cb117a01bc473811715da2d944758cb517ce287422a8bed11da00fc1e78d63006201f44878c9b144a237c3ad859f0b2e12dc25f8b0718c2033c0648adf10060b44073884d11b6076c0b488d2996b115450e8d8697db226402881e91952232c45e806f11ce045c476803f09d6043c480807308f20204007808308fa231446d80e905e60cec19b8321121e234c4718629039e0d2c3f389a911121ffc38783930e821d6c146856b1a722f9a5b2c8bd11da00fc48083cf021e15cc48483ef19d6216c1eb805d08e611b426c87ad16622f9c3ca86150bfa056c2d0869b0d46243c46d862902c6234c467823903ad2bb610c8d7d119d01be44c88bd11da07a4028810f120201bc4858aed003a006c4758cb5119d2bb645e844d16fa21a401f83cf1952232c2b9890909d62bb45b288eb196a233c10e85d517da2f9c68c810b118a34b448783351a5f147c0764d2d8c3a1d5c5494d19889a00fc02e8b311a361eb430a861d11a61e54487815b1a492fb616d86030f1e290455088db121e058c30e8b9896cb0fbc6b7846109b222845f34aed889a00fc4068d4f17c21e5408586150c3a18840ad88c5121e234c19a81da914313ac16d878f114215aa037c901113223b45be81e910d222f401f83cf021e15cc484805116ca0f5c4758ceb003a2bb45f384d900dd2df628285130a2a2de648788c516b70cd40764aed8f2213ac16d8c230bfa12e42608aa10ad22794065852901ce2de401b4acd861e3462450c4b91ae9216e450805c8acf0ff412dcb470dd907a644c81e9117a006446041e991320144087890110ea22f447688c1079e00fc03d8567020e07a44678033159a23ac273825b08da13745f3860310b6239c10c89211216113468d805d1662234c3d686150c3a1e54487815b02c629f60ed833911b5248630184e708aa326c3c58d6a90b71e3c4908a411aa1096e0838899120201ec01f83cf00a2043c12d88e7011e086466d87bd0f7225fc4268cbd00ba056c0b188d3086a103c22688db1056242c3168d7b03b62f9c19c8687121d096e02884e7020e2264480807b007e0f3c087814f118a145412d890b089a07043de8a29017a2f9c3018d8884b72264480807b079e01440878573143a115453b859f0b36165c6a98d0117ce234c15a8cdf197a1ee20f4c567020e2264480810f118201ec45e88ed007e0f3c02881e91216113442d88eb09ce181c12d846d09ba07045f387bd0f922d6c490c107028635dc6c488cb11be025c059425b889a041c44c890100f600fc0878d8b089a041c01f8901079e01440a78d83118a017428a87ad1a362cc43ca88d30c2a056c64941e98ace041c44c8901021e230403d88bd11da00fc1e7887500a227dc57688eb09ce11546b088e7011e35f412d846d09ba2f9c3c58bd511be07a405987bd0f722b244bf884d129a2004029815b1242232c2a181370aca231429480e312ae26d618588d29243043c6be805106a201241c988d705e608b40ea8bfd11a618ac53e41e98f1611542738573012a025c4658543026e04142b285290c561a6c3048bfd0dde07a4696425b821e22646be890113ee041c03d803f079e014405e87bd0f722b244bf884d129a200402e805302b6103c415825b17ce1a1c487862b0f0a255c61a88d3045a235c02488cb026e248212dc6830f162f5437c86ef11be0b4c36588db1222096c5be45679132240408788c100f622f4476803f079e21d40288567121611346bf88eb09ce26d45f688cf0baa087402e87ad0f5e1e54564895102c6223446d88df14522f9c30186a30da60af437a4a2989ba0ad405e49b5889a226401f8901079e230402881290222047451488e7119623144318543020226d41b88375121e235c488861d041619043a2866c97db043c44c89010ace242c6bf88eb0c0e014427388bd11da1134460807b007e0f3c697846d09ba07045f387bd0f922fb45adc8e7043e346c59888d30c2a18740b981db121e0bcc19e8b5a97db35dc6658d8911be12e426080b3012e2fb2697c10f113224042b3890b1afe23ac45e88ed089a230403d803f1a5e362e473821f011e2e12697c10f113224042b3890b1afe23ac303805109ce22f4476844d118201ec01f83cf1b0601743d78ac9017a36245f382ad11b6362c28285151a5e23126c5c44d00ba1eb45f08d1b0c2a07744694d898f1e35dc5208d8591be0a4c46d4d83821e24040fb8c8d02e633cc0eb8cf9121e185446d851310361a544124d7f9202043c45e88ed089a00fc1e788c110ea136c653880d14522b3442d88ce9453113446080510252047447388c5136a34bc48785050c3a2f8242dc901118201ec47683cf021e22f401f844d10ea136c653880d0f2a056c49d87af00ba2bb40fb8c8d0b1a075a2b3c8991202043c460807b117a23b401f83cf10ea01442b381290222047447388cb118a1e442a18d2f01fe141425a8c33086a11541eb88eb09b601be653880d10561a0c03745679132240408788c100f623b41e788bd10ea014442d88cf00662b3447584e71452287422a8c9b144a239c2cd84b7011e) (ReplayFast.packedGroup 6 0x19ac4358863083a26a42828515039e231417980ec83d322640f488e711da043c2b9890900de01444808513119e21a46548d3311d60fac2ed87070782242c2228a1f11a629e436b8a7d044a235c32d86410cd21d043b287530ebe2f9c488890f0d96150448a873d0e7e1bfc1c24a7d89d615cc55c8a7c8daf11142ed83cf10d6219436b898912a2002c1fb85b503452ae6484863b0c7a190448888d7122a06540f74a7d8cd219ac3a087650ea61d7c30a8be71222243c0eb86cb0d36164c37746d7888a0f3c435886313121b5c6914a798102020c4628c1b11b5287e22283cf008e18840af8a1f197a2e6440686d6943f111423c8473103224ec6b743c19202043c2b98051113201bc0f488e70a26233c383890910d234cc47585db11da0f3c22d806d047e08cc46988d7008e057c0c281a30fb21f4c4c487a1135201cc2398081078223142088c5101d11c1e0fb821b0e0d21a644c8513119e07a4473890111da0f3c0878573121201bc02888c10b5a01ec15781f710d201a401c84e7143e242c2ea8ab91406235c11288d3008e339a501c5d5030a19040d389fd0cd3280c3344a1f80a2144c037886900d200e427385ad03ee226446781e911ce2304157890100f623b41e7810f0ae6242411f8cb511a62f9c023815f141b1764614486980a201bc28985ad03ee226446781e911ce2304157890100f623b41e7810f0ae6242421a845708b623ac48584db0bb61c4c67b8c6d101a24ec2d78d2310ca1dbe20b866a8a27240444c88ed079e043c2b9890900de014428988c11a6600ac475806900ce10d422d81f7046e08ac48588d311ae174c02386210c8219ac4358989083a1b5e2368d6e8a27240444c88ed079e043c2b9890900de1b5c289806d00d208dc1158245005e234c46b890b11d6188432085d3088a352c38945138dae2264480807b03d2239c47683cf021e15cc484806f00a210d422b845b11d6242c2e98713101a24ec432876f11a6011c69187950a0a144c28a8169121e23145ec88da8edf279c30a8631197219c236bc899120201ec0f488e711da0f3c0878573121201bc02881f700ce01b4017843508b623ac389890b101a085443f88d313ce05cc0ea86150c620bcc48785130ebe1c3c6918695008a236c4f588c483d301bc44c805103d2005c4088069119e115c01188ea83d3240408788990ae601440378921121623b46848b7d079e24240f488cf0dae34cc43488eb07d6176c6ad88d7030a1dbc222864119f61f4c43181a30cd6056c0af861d11a6243c11d8a309243091c621476f83ee0814383c06d08b6242a36bc89903d2233c48088ed079e043c2b9890900de0144460807b0b5a07dc123822f0476242c46b88d30baa061465e8c128b5b019c0368457007107a6087889911da01bc684890116fa0f3c2b9890900a234dc4088241118200bc036807b11d610d422d8713121633ec40641c18ae6277c3c585fd17fa2b7c33b80c38466197a037c89900a2043c2b9890103d213ac48488ed117a0f3c01f806f020e05540a488e7118a145404080c31216113410f85ad11d6070400b801b119e34145f387650ba216c454988d30c2a05cc0eb81db04420bcc46b80e30c822b643e441c1889a00fc68d8b3100ba070446986150f5a1f243ca80e302b62fc22d6c44d0102145401f83cf0ae6242400e885b1662136430a861d17ce1dbc48788cf0d361e0416e86050df1030e44c890103d201440378149118a0204476851502aa239c08388bd007e32a446584eb021e15cc57685ad002e001400e801b11d6233c50e84550186288453b8be7096e167c2cb86d7121e1e144ab868111a608b418588d701c601243e4897f0fc6016420881ce8daf231448087070eb62b341878529129a15943ff877907320d6448845ad821e226445e805103d201bc0aa88e715da24040a488c5010223b428a8107007e0f3c65488cb0ae624245b288eb143a11540618be70b5a243c3c286d70c56233c15885d91852056c0af816314fa234a3b7c03f00ba07043d687c90f2a32f4071815b17e2234a36bcaed11da15cc0188a770b3e165c4ab868111a608b418588d701c601243e4897f186d16b60408515007e0f3c343875b159a0c3c3e487cd03822224208870e8187287427589210f16030c37b86f901cf12f42cd8c2c80df226402881e91952232c45e810f0ae62424275890100de239c08b80e71216087c2d6801d003623ac4678a0d00fa2f9c46f87650ba20a6c35e8b071002282c50f8b1a8b5b226403788e7117a2404087857301ce242c10f88ed089a01440f48ca91196045c01f83cf121201743d687b512fe21b440185ad14f21e546308be70eca1744338866f160e187431d863d0c82237c487891111ae15043b786d706fe1cfa630c573121213ac3018a0d119e17540b188db05aa1a8c605c6f90e821e045f6c671155b18744874a79889a0f3c03984790102020c68d88c511b6302c4694a0d806235c22d6c899117a23b4480810f0ae6039c485844d00de239c10f803f00a207a465488cb022e01743da886d0f5e24ec1e7890909d623ac23085d307ee16b455c866e81cf226402881e91952232c45e806f11ce045c275810f12022bb40738017000a000c00e801b11d6233c22a8cb51ac601f45128be7121e237c25f86870eb60a6c58380cf10020b443f88aad11b5))) (q (ReplayFast.packedGroup 6 0x3624374868d0d0a236c197890e9b131afc6c44d8b8dd62e5c6c4c6b711be0dbc4884c47920623ac26688bd003a230401a80bb1202026c46d88df0596311a51fc8eb099a241422f8a3f0e9a1d0448886510cfd35ee1e788eb1206362426784c71182241416d878f02aa35ec2308d6f0ada16ec24586f29b1315cc48388ed11d60f1445e801d19d600fc6c4890b0c32177c1fe893b0f5e219402e81f7043a082c46788d70bf20b640c681ef0c76170433387410ded36261e78573120e23b447583c5117a0074675803f1afe233c2f3816707fa20344c487950fb231a40d281f70406361e0c088d71b07194c0f74d7f93ea1e3412182d90dee17042e4867f13e6117c6bd80349afb146c2b64d7b82aa1e3c16d846701f727d436b846b0926122c06580d10ad202a401b80fb04860eea6b8c68d109135be16d878f02aa1be4245856c914b07dc10588a506e206340f64d6b830e2c426b1c5f91419358635085fd05b606c26adc2d90f1a251a6a9c03b0f2935462c386e89a9f1d645d5450391ce0f3c4768481090e13144818899117a00fc28184f309f6277448288c117ce33a400c8d390f7a1ee43e0897f130e2a1c02e81f71a962fbc6a787631215353e48183cf09e6241426284870902352c2a985311196119c29584fb18e604d446289dd17ce2fbc3ac890f0e8225344608485143a353c2ba862b12e21c8c46d82f300f2038a6a5c50f0a1a23146a5890e9a9f0f3c2408487098a240c2b9890707a22b8c3a0874d0eb2244448786510cf218545f0850f118a352e19a80ee9a7302ec05e809900ea232c4628cb1826a03aa281c3cf11da226445e803f098a240c4758ceb078a140c4858cb1118213dc27e890517ce1d8c2f48a3e996322f400e83cf090a121c26289031962087464688cf1886236c03c80bd0f7a2dac4268ca702de348e4848ae58ae6241a281c3cf11da226447583c5117a0074675803f090a120426289031a462f9c57285751212281442d8ca70e822dac3de8503118213dc482845f0eb2243c3158d5d0e46233c1998d1b841e234a572c3cf1a462f9c476889911d60f1445e801d19d600fc26289030ae6241c2f183fd12762dac3d787bd00ba07dc28188c109ee241422f8ae50e821d343ac867d1222243c328862f0cfe234c4fb8d1a8a070f3c2408487098a240c23380ab017602f4281809900ea232c462814301d5348e1e7889911d633ac47688bd007e1214262890313be13f43c689f508be230401a8cb103ee19fc3408d050aea18b42cc88d30782346e10788ce9a0b1e3432985c111ae1bc410182d9119d33ee32a81f095c72b8c5ca4c7998f219aa4cec15f133a072a51fcae5178e12842538a3e99ef1f5c5b581a900260fe2673c9a9039d32e600d8cb598da253a658c01900ba31c43d784a9159224ec05e801107e9326e3de87c116d6261c64d83f495cb24ec5b5883f10f22b9264dc4a10ab1318663489a49233240405d809b123131464c38a8715c9310e16581711445304e3b185589747017463887b5094a2b125becc710952253a5b7cb8f17dd2d963c28722969b0bcc1ce4b1b8112125236bc9f50dad2c1e01e8c2895db0cec3914ad9830e2bca55ccba30cdd152e2b685650286152a55ac7b300b929e63428a7892070f3c233890294ff1a9453ec6d10de929e63128b0e94ab04a415984e518d202f466c87bd001a32c2529ca530739287e04380d0941b277c3c782d9128f1a8437c490180f2240249fc22903dd240615680bc90d307f402e47998d4a1be2383c1b7037208d40bf4515927e154a289c6f7090a1bc21e7c05108d10f0616c8a5483d32dbc389410f8c061e3c520408f8f2208f4316806f943a1154340405180a2043c480889900de07a4083815702a6053447388c1118a01ec47683cf0a2a0114289808f000a008400f88eb119e347c1e0890b11a6188418581cf128e038a047c51300a201bc0f4814d1132231448088ed008a14541e78153118201ec0ab88e7021e15cc4848107011e233c1578d6511d61c1c3cc88d28e0f115c273814d118a01140ab88e70ae62424083870712161754614815b02c6236c434805f044a289446b84bd14061d043b28be70c061a8c377486983ae075431882f3121e038c3af8ab48e0f18b411f8bfd03ae2f9c0ad8a0c811f014403781e9029a2264462890111da011428a83cf02a6230403d815711ce043c2b98909020e0f04469830b01c61f243e38b6b109a2b240b488db0e0e23ac2738457005e023c303840719be12f44578be68e0f2b2428a84db1ade208c667890b0d060a3415989f717ce277c36bc78b0df10f0611b83c08a2701bc02881e902a6230444c81f70a26005c010806b08ae23aa289c1f700a201bc0f4814d1132231448088ed008a0f3c0a988c100f6055c4738107021e144c46782af041a086c469890b08b618b45fe81d717ce056c5a68cde8a2707dc028806f03d2053444c88c5120223b40228515079e054c460807b02ae239c083810f0782234c10a81fb0616242c46b80e31a3e27dc3e487c711d6213456484db02b6333c146829914fe06ca1e0c51513ce185431686311216243c56687c9103610d4222806b005e23aa0f4c06f1132014408785731202242447683cf03d2005c000800500d2019c21a845708b607dc475890b0046174c46782370456234c46b86210c82) (q (ReplayFast.packedGroup 6 0x87400d81670bc22ad253cc8bd119e006c01f8903079e119c50e8a790aea24241f683d507fe10146168435006624146b08be70d761764571890f0d4e18ac2d0815b156a07dc1078c719b4e234a571c4c90eb214343758a3517dd29e645e88cf003600fc1e78573120e0f440b38c7117ce179457181f7047a08c40d488d311ae1f6453c8a63121e01740298787086a112c02489051196146c0a1856c95c715cc48385e502ce0f441e78a1d003600fc4818d8f1b1a2b8c4828181099206946a787d9121e298c6d38d1b00b931c64678573120e059c1e883cf143a22f400d878d147e2b8c11e88d30c4e31c421a844b1b2a241416d83af006615b4244840898e307dc3c6803f1b562cc4482850508aa36541d7856c95c715cc483816707a20f3c50e801b007e363c6c68d83120a235c101805d1b561ebc2bc899a92330f3c47688bd007e240c2338a6d15c615d448483ed07aa0ffc2028435002e00c44608d3908c628345f384d114de31c40fb891894df025404c809b1196237c1b6814301f9246648184d112121aec48585d10aea22f41058c8d11ae33cc0b98d55121e33e40c5875714de246269cc3cf14da0f5420280311182005c1ff8435120630b448284cb1ab62f9c6cf88d31a72235c0fe805d174631c43d787b50eb212945648987121e24042a986a70c56236c28289709a73240c35d88c10996090c67d89110a5e1d342ac883f1592282c05d86eb0952169469c4cfb86e633ea6cfc62d02e6340269cc8c11206132c12183cf08ce34e40c588df014e026c309852b0a5e14c448888cb06e6041269cc1ef03da19541a28da495c70f3c53688ed117a00fc4818573120e0f446c8890b089a186457181f7046a234c0b68d9917ce17746ce8da11182006402e8b31134a1ebc28280731592134469c4d9d917a242c226803f120a118c3b18dab1526005c28284090922352a6ccc573120e08d4469816d03ee23b44858619117a11341e8803f079e0b646cc88c1003236ac4d2890500f21e3c3cc88da95c7240c1e78d9b17ce2b8c26484d1120a367c4604ae39b362f9c4768573120e242c30c88bd089a0f4448183cf15c624146d68589002e006446082d71b3916262ee8619089a0f4401f805d16621ed4531850510da19c43a08757121e1624672858b11a6056c19981d48b131a0c346858911b6269419780730e46310c31a4dad8ae6241c2ee88bd1206082c64688d7031a07bc0f683870cae0dac46d891111be1a340b7874b102a2e5a571c5dd0ec6362446b820b0ce221ac4328a0f14162b8a6c4c18d03de07b431d8657068a36246d2c94b1221366e45e88ed121611342b9890707a200fc48183cf05b236b448284631b4a132c6cd88c09b5b0b641e78ccb0f1e17246d186f9037206cc46b86a5002e00c40ad820b11b6269403c88c09b4b22f4485844d120a118c6ca87410f062eac4874d918ae6241c1e883cf14da00fc48182431b1e36945f38da911ae36344828d910992353c6d3890e9b23090c2b9890707a20f3c23388d30c4e05b40fe8dab002e006446082d713e606ec0c7817f011236426d5c03f1662269428280731a95363623384551b19152e2e186510a9630b26d4c18d1b05369e317833303b136962b9890712060f3c3c682d90dee365437c89d50b8e1154247869d12221014482890f00621d1c5d584cb1181368e2e085c903dd36862b982d7006205540688491011210140bf85cb036d367e16b80311b3b05540dc80d10b9612442024d9b806206e42e589269b330b640188d9908c61e3c0aa86f9092603426cccd9508120ecc6cbc49101a1365637c86f7091e171c1ff4d93880a12446c8c0d1019a04ec0544d8f88ce10d422589051b1b1e446c5c67f0b8619441ff854b8912152a6c3c033080935ee0d3857f033d28fe3c68a1d0b96172461186ef0066123c202470991da140c4818899117a239c475803f19d600741e28a3f0aea24246238be7099a281442d81f70e12242c3ab821d191a243c67988ce8e1322f447588ed007e33ac1e28a3f188e2f9c48485d71206133435d801d194e2dac43c86e9101a216c0fb8a050aea1c246bd88cf041e234c68081d902b605dc198879511b601fc4624d7b879e23b445e803f11d633ac1e28a3f0aea24244818c4717ce281400e84cd194e20342eb86bb16d621e437487090d061ef4405885b03ee1d041f189f705e235ec2d086790922122431d8d39162223040c082d7182d1c2630a862b17c21c244874d7b82b605d42cf879511b601cc03f84950a3a2312178c741120a117c3ac82f11869321648188eb099a22f400e88c1006a24040dd817511b5311e481890907c615d400e83cf08ce1a84623890b0ba60fdc49d87af00ba07dc10e820b119e235c2fc82d91aaa1be437a818b1909311e1e786a1120635842fe878d1182290437c84cf11b60b646538079119e20340b18794947f23b447583c5117a0074675803f120615cc4838d7b17ce13342f183fd12762dac3d7887900ba07dc51f890b043a082c46788d7031a07b41b98d8b0e96244251fc8ed117a00fc475801d19d6240c26683c50ae6241c2f183fd12761ebc02e81f713121f6451f88cf02ce080c6c381a4947f23b445e803f11d600746758903099a0f142b989070bc60ff449d87af00ba07dc5b588790f7a27dc51f8791188e0b5c0aa83bd0776) (ReplayFast.packedGroup 6 0xde21c3c17714450de6107894e85e3096445e83cf0aea0a34481846706f20fb447682f10c0e0f541ff8405002e00c44608899007e0e1c4858463141a29bc5f384d1055a236c35681750f3a33e4039805d12b202d21c3c607079e0f5420280311182005c476828d120630b46cf8d5b120a234c5f384cb055a0a8446d88df0d5a05d460b85a1031618ac46b890f03fa14343ac883485e323b445e85751206226401f890911d60f8c00e83c5188e2f9c26686bb0bae216c65381f7101624ec5b5883f0f7a21e4178890b191a05cc5188cf9121e236c3ab86890dc50bc60fb890311d613343008d9f190a234c0fe88d719f62444178879102aa0eec1b8836b1196237c29e809d133d0bc648188eb099a24141788c5886f3096445e83cf0aea0a342628483090e1204242837909e613ec4ee8607120a2f9c46082ad0542237c1c388db0f3b05d44f48c430b420cbc31b438791da0f3c6cf88d30082226400c8d4b11b605d44f48c17065e062c48788d70eb207f441a4379898a096445e8575051a240c47683791216226401f890911d60f8c2e9801d078a2f1c4a7893b03ee32340b981d51462075c198890f0c2a231428c881886f323b41e78481090e131445e857512061804121837917ce226448488eb003a0f14653893b16d620fc3de8c8509ee0bc4630890486f318044ef84fd0f1a117c01a879c84b315cc48383790ae622f414683cf04b210d41c386e11216090c11e8589143a33a446789050f2236545f382b5118205542b6851b09122d8631c8c2d15cb170c33b46e1889a23b21c3c25906f222f41e7858911da11341c3890a8b1333ac4754387943a363a12cc8bd079e0e1c0fb88ed113200fc1e88589119e006c0b3805d134a1eb43d787b512a221b451f88d3047a088c48588d70bc218640d188490ce236ac0c182590dc2241446f88db17ce1b444274a3f935201cc3138c5b039e141406c82f3123703bc462458986f222f41c3858911da22641e8803f03ee0f3c1218a6d046a366448588d317ce18640b685dd1b3a3684460801900ba1eb43da884910da2d822c4c1f7120622642c488eb119e23b41e281670bce00fc48d458983ee240c1218235121623ac46988ed078a177c57243a78bf21b2437b438786f222f414683a711da226401f83d1070e233c00d81670b12242c30c821d0bc201743d687b5109221b434186710e821b845f385f70df1162644c8379074e0e1c4678167117a006c47683d1079e28746c689050b12235c1018dab0c46189c638890e8b13233c1e78d831a7228fc6d288de870f0de447683d10ae622f414683cf14da36444858d9b0c322f9c2ee83870b12005c00280190372367446085cb02aa365c2024387851a323410588d7031a31ec1c3803111b60ab44604bcd849e0baa54cc089019905860b08a98874f0de445e890311da226401f83d111d60e9c46781670bce246c10e82031216235c69c8da311be0a7414f88c118462f9a1d3c899117a23ac00e88ed07a200fc1bc8903079e0e9c02e87af12762f345f38d7f1216177c5f54bcd899a2f321d3c8bd051a0f3c2338cab1216082c64688d7031a368c0f781ed0b720dc41b58c7b070e02a446f803511b60a545f386f50dee124c1d380ca995722f4475801d11da0f4401f8903079e36a46bf88d717ce07f426685e311a60ff46d3880d18d3243c311868517c2212428c8cab11892b960b6803d1237007402e89a50f5e31a449d8be888a71e344fa86f70b8219e21bcc573120e0de445e83cf08a6246c0fb8379079e1204243890315ca13cc4ee890b120a2f9c47685dd0ec61864338886b141e31866a58bee95cb246c0fb8379098a22f448588ed15ca226401f83d1119e23ac00d81670bc23182572c89915ca23aa48dc573120e0de445e83cf19da114e485845108a62414279844d123533b61bc84c5117a0f3c676890b11da186444c803f07a2233c00d8167043a17846d589a5120a31a427988ea9a0b026405a4ced86f213142b988bd12060f3c44c890b11da2b9447584f309f6277448288c117ce1d8c00c85891b12082c46b4ae591da18641e8803f079e12142408487098a00742ef83fd101a24ec5f087af1a9601744828c8d09ee277c62188c112e32abc5f343798ae6241c45e8379079e341411e824303ee131445e83cf11da234c020862711320f440b688cf003601746d587af120a24ec2798dad11d50de657283cf1a0a25c444c84c5079e23b4467803f07a2006c1bc805d0f5e24ec6d688eb09f6277467688c09b5b179c1fe43798406235c6c18d390b7e237c1bc8da5853e2f9a69cc1911b0525c61e78d05113234e41e789f7090a120424384c5051a23b468d803f07a22f9c5e688eb09e613ec48288c11a96353c00c82ad1662243c46d861512e12f3600e85e3179934e61e78d391a0b33ac6748d049a730f3c4fb8485090e131444c8da911da0de446b803f07a22f9c0fe88d31886369c46d890f055a353c46084f71209346e4ef89dd09fa1e3422f80350cfe17144f94d198b821bc2682c8eb09e624121bcc48513be27743c68d0506f126ee28e89ba94f31ebc48cc93b17d51dbe0be81d68e1315b424680d08a07140c4768709113222f4473803f1232233c00d8a791216113410e805d0f5e1ed44a8886d15c6241c2b989090baa06a40d3800f002616bc3b78d1895c7))))) (q (q (q (ReplayFast.packedGroup 6 0x676295856880830674473810712060f3c23380410aea22f444c83ed121223b401f8503119e006c3708905114a23040b584f7118a191408588cb0f322444360858907aa30b44858659089a087431e8a3f14462f9c3a5866f10ca218c4a88a89092a141428d890f1a5a004c12c81a311ae06041b881f49513022445988db00260aac0d44a2385b6288a51fc6830d421ab45f388db0e960aac56d4589919e23b448183cf11d600dc2c483c507c60fdc40689890fb222cc06480d1013e0a34506c2cd11be236c0c38c86916701cc0448c2b0f292296467801b007e041c48183cf08ce02ac088811d14de00cc46588c50f3231cc28e89110a5603ac07686c100e6121c248808b05e60cd419888db121e234c15481630c52083c45981cf11d61f8420289510b9e06a2370c899008222f428188cf003623b401f8909079e119c1f68575020e112c095812511822314043885f01d603a446d850509021484179833102c6243c4698629041e073c3f287e1083a25441e288eb0c8a06a414682ab14462f9a322c3cf0baa17644858d6117cd140e4768041113224241e7846707da22f42ba81070a06241437088c105ae05ac27b88c50216232c3cc80af12220bc4484890b0c7a0f3c2ba88a5117a23b422689030d8223ac230801d078a0f8c62d83f717ce202c49d874b1622219459281810c8a07dc6aa88d68dc323b42818905007e041c48183cf08ce02ac088811d003229bc46588c50f3231cc28e89110a5603ac07686c100e6121c04582f3066a0cc446d890f11a605a445988eb14da1b845068be709a21a243dd48b3878a133c1f1884d0959140e01f810712060f3c225812b024a230446282d7010e140c07580e911d614142908331003a0f14263890f11a6329c3148b4a914b0f3c2e785d1141a2f9a3ccc54518dd0de6544819e85e30f5464f40af8aea1804121879107760dc41ba836d0cbe065c33c8599182d010608383cf0ae622f4020890711da226401f83d1119e006c0b388a5120a02bc178890b089a087430c85e106f223040b588c50216232c459879911be0db4518c09f01f91e6614683cf09e60a7c1488be711b617dc3c78798916730a40d480d7165d0de600d8107023a231428e80eb00e6022c61482a911b502be1e788ed007e0f444678167114a241400d8107120623ac01b85890bce02c4406879500e602bc460816b09ee034446282cd00fe236a057c0af06f122961e788ed020e112c09581251182231404380eb01d2141429082f30662243c4698623041e01c2178c4f30ae611543c88a1d0ada28c4244851b047a2d82058c5e717d236b2020c8bd020e0f3c020828d016229b4281890509e60bc4370c3cf051a041c08e88c50a3a03ac249808b11b60ab44598be68a07041c1e7812b024a230446284fb147d0bc646080311b42034411a84910372172c20240b18b120f3c4768573120e010445e81071206226401f83d111d60074178890b08c218642ef80b11182311c48284f718b605ac5f388c5099a0ff44068be10a0a14642b68789121d02c600e83cf11da0f4401f81070256047405780b1120a23141fe851d01da2034198879502da234a178c573117a23ac00e83cf11da241c1e8803f1206090c1788da917ce140c46b416b810e14740754041917a0f3c020816b14da23b4674844d120a242c27982431b1905ae2c48041917a041c1e786e118c229b44858041118213ec16b803101a2124420284090b96118c0dc82351b4101062b98907079e23b430c81070256044408e8905008200fc1e88019118a147407680eb05e60cb4198807311b6234c646816f194901062b98907079e23b430c889f113a229428e80ed01d60bcc1968335066201cc45388b711a605ac3498041039e2a2c1304c618dc215cc45e810712060f3c483890b11da118430c8899007e0f44475801d0bbe0de44608c47120a13dc62d8be7099a0ff44068b6b17c221e4282856d0e821df45ca86b71221316e27b85f91add311e1e788ed020e240c263812507fa2314406808717c2287e28280ea86f3240c26783fd12720de2385c87f0e151b8645e8107079e27dc12186e1146224140958125118213ec16b8031143e231251fc031143d28c62798d8c8dc3090c2b988bd12060f3c178890717ce36a44768899007e0f4447588d7003a140e26685e307fa203428188d31b4e31a2281c3d1007e07f40b68a3f0f290de61e78107120604ac08e8905118a29bc05c851d00e603aa178c24313ee0b6468d8d7e84b317546a0419d8a06239c1e7846704b215d445e819d086a0bc41ea8379166e17fc370890a86f30f3c2798905089623b2178c589033b096445e83cf0aea0a3423382f1033a0de444c83ed1212233c4768a23003600fc5f382b5053e0aac2ec88c111be236c3568089070e234c107815f00ba1ebc3da895110da32bc0c081850b5e235c1b581ed046234ac4854a2387aa180c35083ff0df21e343c7846286f3096445e82f1033a0f3c2ba828d1206226448488cf11d623b41f185db078a00fc6238be7099a0ad415583791182236c46986ad01120e1a0cec3cf033a13ec4ee88c117ce0ad4467419d91da0f3c2428487098a15d41468903113200fc48488cf11d60f8c2ed801b078a2f1c1bc894f0f4e234c0fb821d033a0e1c485801511b618b403f81d9066223121bcc0270082) (q (ReplayFast.packedGroup 6 0x18843b18a4d0cd51626476885d12060f3c23388c1177616243e089870aa614ac2988c7311952eee04a809b0132237c4658b7986da03f242ec5050a1a143c5bc4589803e02ec05a82a910b9121647681991206226447583e3078a16240ab8151029604fc48288c1118a232c2638443004212122c4c89911da23ac1e2819912060f8c1e785a30aea34242c488cf0046176c5dd8921121611141fb880d101624ec5b5898910ca1ef43ec8aad18c2133c26688c117ce22cc2c84c619242242c46788ed1a12240c1e78c61116613dc2c88be70d762e2c2b4852b133e283604a80cb051a0b045064b8b8efa1e24488890f0c7a18745c5459189ee1a843c782db092a164437c4aad8a0a146c556881898c3233c48188c10b5a29bc0fb822f016a235c0078258977722644758589119e008c47683c50332240c1f183cf0b4615d46848905147e131c221803907ea203449d8989116620fc3ec8b1b048e2e645f38bbb121e1f3c6d388db11a632f403f88c5188f14840754b1b921634d40fb822f0476235c58d88d28b13226447688eb078a066448183e3079e168c2ba8241114e01b42678021086a0fd45b587bd0b1229bc05d80b5051a01cc03c807511b62314300c32d13d1162644c88eb0332229c010824100da10d447683c512060f8c26783f516d61ef449d883f07120f3c2d18575120a117463b8601118a16246ad8be7177624044878d3111b52e6627e8d609727119c30189dd166d2cfe1208a6d1a7d2c6e0af8258947301d4682489d813202ea43ac641030a2bca0d8c1f915e506660d8887502ae240c1e785750332115c54489071a6601a4036890b1182005c01781f70476234c44c816d119e29bc2f08a3911b61dbc5f384d1056a2cfa3b7c4f30f1e17dc1678d9483330f3c2ba81571206241c47683d91242242c30c889d0332178444c816707a223ac0118445016220344c488490fb21a0c3b78be70d1a1a1446d890f0a361e2419787230c6a08ec58d85ac8edf241c2f089df0f1e1dbc0d4828d0b771be42dd86f28edf06640ab892103ee08442d688d30ede287a58dc4f703b20754319817d0a361aac58d4a1f8f1e0b6c1de476f86660cac319876e913b241c47681571242242c30c890311320f4446788eb114e111401085df099e29bc1fe880d16d61ef405a8073001201d45f08a1f118906764ef878f0bf2332c37c86b3091606744cf41e180122d6466d41b1836221d44818905120e23b444c83d1119e059c0f08be7099222740a8814b1182231400f82b516c3011403a88a8913b227446789070bca240c264816711da0f441e78a891216112430c876316c2230469a81f704762cac527817b0d061a3448788db065e0224166827496c3132400f82b518a21f0466d890110bb01cc03a88db10ba231244ec8cf120e179448184c902ce23b41e888eb0886008c1fe880d127620fc4328bbb121e2274545c8ed11d6110c46785e5147e00e4545890b1a6a18643b18b929517091c6d387cf11a6236c3138d7083c3226448388cf02ce23b41e88905079e15d40f08b611216112430c85e1151605440a588c1118a007c02280750a1e2e62545c903079e2cbc46084cb15152cbe2fb89dd165d2a2e1e78b61121617dc4ee88ed1206230400f8c2b119614c404c8c47051a0aa414e8a8b11b5311e22480bb0f7a1f043eb89870352154c10885050a1e234c60388c4985727742338c730a921ddc1ba89d501fa0b0c05341e19132233c476890707a224142ba890311d6179c263844300460ff4406893b131221943ec889d02c326a446788eb0046179c0b388ed07a20f3c51f803909fa0b6c615890b1a6a18640fb822f0476068c33588d711a6078402381609857091c5f4c9f50f1a114c37c86150d0621225ddc50d0eb22fba5b0c5f713ba1164123878d0cfe170c2e08a95091e1bba597c2db005a03442488493080a2b6e2e386f4951729fc46f4a8988b2091c036489d82a2052c09f889d118128fe0348067048e1172511c3730cae07ca45bc07518b906c643a81b1114f23041c4c1511a6d06c648283cf0aea090448184cb03620e240178a6d114a04fc68f806b120e242c21a889f17ce1d8c2ee88a7113231443e088c5119601d4456c099016d229e14682a10372063c46f489f93ba0b640dc85cb0b92101424786f4871306c44828389027e227648184cb11da226447588c51196008422180750a1e14c404c8c7f01691216287853117760fd21c4c1b1120a240c26580ab04820f3c1c4881117ce241c476806d002e10d424283d111d623142f180750a1e0ff428a8b6b094a1ef405a448592060f3c23388ad113a0f0c2f1850f0a2a14ac2988c73113d0e262ba824108ce0b642fc8389090a1a74036845d0f1a288c1de86f70c7217240e981b287130b64120806d08ba36a43c686f107760ef42e086d10d92172433c8549036631cc0e98389063a18e20d8c14b0362229601788108363241c1e785890296241448184cb0aea09040d885050a421234476806d01d210d422e82f306620cb446986390c4e288c5f388a51206229c45b868d0eb22dba511c2d908a506c61e785890296241448184cb048206c45f388ed00da301c076843511a60cd444c88a587a2011c6a7890e8dc3052c07541b18296090416c85f901d601b424981b108b916260a58487090203aa281c1870349) (ReplayFast.packedGroup 6 0x1b3c66e4103828615140814ceb82561562674c7670735334e528839c999b01344dc472588760fd4215805a8e1b1c343368725073112ce3028ccd0f0612cc3784a9f8f022a7a666c60505b22a82655c69b194b1b2c3b586ee993f0f7c2968a718c8e29c24dbc04b0a6a26da648c68f052a1bb2646c5350ab1320e08c8c8295bb0b6456e4c878d9622ba54cc4fb153132160a78528958f18ac5634c7f851a0e52425c17510950ed619883b49333266412f4c778a661562638c17703b531be025805a95db1aa45764c69868a07b2506c15514191916091864498c304bc1ce4c4185a209d2615c5fd18812fee3c782db13be1be2078c33101e1283627582db0f1e28344f24bbb88ee295a0f9c65703e52e2e09c8ba696e3261c2a94b1b8a920412390c76b0dfe1c82556c44915592b16127831f04e12abe089809901f12ab63ec87db141e21b42ad84170ce12a9e00b806695171d0433b4a898ec20abc0968bac94bf277c36b4a4d825a156a51bca5f0fb528362608d7494071aa42d049bb914e02da4cec10700d126665b880bc92f3064455349718aa6109c1fa41f3845607ca490c559085a19ba459c6ff05d922c64c581a4914f2b143e048a586aa25e244ec803073121764fa8a408fbf24dc0d247a782ae2482370c04f0a7610ca322c30f073919064ef83a68c07025c53a459193be1e042b645898fbe24c227bc41f07f10c5e15f8998833b13543b1855a8333081450141618996045444e40d792060f3c0cc8107113223b406b8575121234240b089211216067445388c1119e13dc69985d511d60f1422283e300460fdc406893b16d626244598865155a1f642c88be7099a1aec5c585690a562834256419d8332041c0b089211216226406b8909079e119c1f6857511da02ac0ce88eb114a13cc22b83d51af2233c2d68be7003e07dc11782b511ae280c3a087570ada146c487419d8156066408381611242242c44c80d7121223b448183cf078a111401084cf194e203449d8a8b033a233c2d68cbd0476234a0cec89901ae24240108199020e0584490890b11da111448184cf078a329c5b587bd17760f3c49d8a8b017215d46848aad10160f8c0558467033a2f9c35d82ad133e236c2958c7311960424462808b0dc1058606b8909079e119c1f6857511da06640838903120a21740b088a71182233c18b88eb151200b427d83d5149a242c69a84050c8a11240fb822f0476180c46b88d317ce061432086210d761d8c6668af710d612845fd43179132058445388cf118223b40cc8107120a21741e780d70aea34244848903078a110c2638023194e20344c488b317c21f6458d824717322f9c18b828d0556236c35683870f9e234c314890e862f091c01185db140a1d643a6890f12221f3c67d88db11ae058c0c281a482c323b40cc8107120a217406b8909079e15d448184670156132c08a88cb18e614ac2a4837501fa029c45888a515121624467890b17ce17542248763056a1aec51b855081af23b444c8199020e0f3c2b9890707a20584490890b0c32035c47588a51a66115c46785ad1182059c2f081f7045e08ec46b88d3008e0c5c15482b511b61dbe3b78be6862f007c4ce8c29037a01cc03c807511c6236c46283171375035e2b9890711da066408381611242242c30c889907a2240c1e7844512e2229c46088cf02d6059c01188c50162011449d87a71032035c00a49718332041c0b08921121615cc48385df11da111444c83d112060f3c0558bbb099e00841fe893b16d61e9c3de8a8b017230ac469823b0b5a2abc59f897098570f44023816d00292cfe0b88c90955f0a341e789df0f1e17e466e86f90da21a946c24a8b80e6002403a8aad147f03ac462416191da22642b9890707a2066408383cf120a217451f88a71182233c0b08a89165e242c69a8be708921d8c2f5861903ee08ec5498a6f808e234a0b0c573120e226451f88a7119e059c48288ed07a20664083890311d6110c26380230bce36b4406893b131221943ec816117ce2a2c48786230d0a212251fc8ed11320664083890510ba15cc48383d112060f3c23380ab09962eec08a88cb18e614ac2a4837501fa029c45888a5151230ac467890b17ce007c15a84490ec618642a88841107e206c5648009017122c651f803904820afc03683bb0ef61172419cce30dd5168e4c48832833b0b640ce458993ba1ddc366860305861bda242c7d71496334a0ccc903079e119c0cc85a30aea0fb424283d50b12055c27984571a6622945128b37172601b446088cf002e173c5f381f7045e29bc15a84d111ae02ec0c28d468b130f3c0cc85a30aea23b444c8d09090a119c1f68903120a29342c48151029604fc46088c51196143c03a8531013222c4467801f016a1ef43dc87c1129a261c071855305e61034224884d197a242c0ad88d3048e0752458c9030b1205444608899027e232c04c83cf03322414298814b118a01d4476850f0b4615d423383ed090a29341ea8241005e347c306806b12162f9c21a85d10ec6154c458883f11be2b2415f80b7167e2aba2c4c199079e168c2ba846707da12144828a4d113222942c488ce949b0f3c1ea8903098a13242658be71182180c01684048b1323b442e8a89121611242ea83cf07aa119c2d183ed0b1200b427d8d35080a07dc117823b0c06235c4698be70c82))) (q (ReplayFast.packedGroup 6 0x12162f084849aaf04bc6ab4c51899231426a1c7591a85295600c8a5499ef008c67b4cc980523592636c01919912ede0118c6c9173001c45c4567800a2eda270c4d90acd0de601084e082bb05741bc48ad8a6222b2548c7671521365621e8dd6913f17dc44f4d7f89f236524a2c1151289306614d8c1884f30a3c13c4a33851e28ca503c449140d182e3058e2296d30aac5b44d71842235c268dc5d11afd14062808d1a97270f545c94d6f89fa35ba597c151165d09661028258914305544504d4989aa3522694c4b51a512586279896093df05544f746818bfa1a026c7c14f1b1d2aae1658aaa985718ac6154d058c16341248bc605122d2e2e0158b8a9b4f08f46d34cfb846233ea3ccc1430f31287e0aa8a1e99e708d467947cf848e1f3a277c03109dd34ce0a98d3290731df441c49238a02248a0b5c14902d536a61168da890bf021442f405188ce014271bc34506a20d6446f89111c6b064432b81f49c67277c48645678bc60f1c3458566940f18742868be0927b1294254893c84f70e6c503827a97670f840c38bb29c631b141af827e950334ec5408c229c5f1d9c1cd88051002201c5078a0b18a21bac20784a30aa9353e6a786ec9c5b15e42c08a5699c3338405e4e2b824225b2714c5e50d161ba23cdc79b107d389e01f8c5c96bb028c5ae4e2589aa26ba12ac251064609525f9c2cd17e52606315898092c3146c22a89609c470b743bf869d0df138863b983a68dcf1d3435c86e689ff13fc2b2497b809625ea70fc76907392f7600e8bdc9c3b0074220863f0ba60f843378b2510d6003453189bc985f04bc2ab46e58dda1b942628c2e9c37342400d82ab043a121443c4a85945636fa2f4c6310f022a12228c21f003211442f48a549c3307dc4de44e180f2138405e4e1782c608644d24de99bd21ef2423c8470aa5224616088909c1f383c3de4959803202f44ac8e0099c700fc53187a1081a01724e4c4f10da627225e8c9f517a122464fa878d17a117be0b185ef19c63752325c8910c9538562688900938b27145844e13887e2a444b3c967161138461ce8803100225fc3f88261000600244de4e0f8fae24a2575cc030d860d4c5754e0d80f237162708dc49a7727d43c68c048e071b543bd870289c7138c69d4c138992304a705c3cb02de01e42678795101a2d3a632c079054a04a46324e098546381e0cf85ab035137e60b48df89747132c5d14ab982c60a8c00d85d5157138161a6894a9c07058c0d44e01807a084c4de4dff937a25646254a91825e14b45484c5d80f20a9400c812918b90be626382f8927b156449e8b4e9bfb01e41528b73189537ee00482608d0318ac3bf86809bf30c140e7499b82de0a8c10d85e10ce22cac4328007133537de1538767140937d63b28a049be71edc05c48558c7e1d8c42a4df18bca1ba26f7c13f16f122b62658099132222b25dac3df0042133c1e587bb017215ec5da4ded899e042404c8db7016937ae4c880b48fbf007c1548163030e1f7c6ed4de996d6329a6f3c34503e125de4bb839c9bcb062c0f74de383f60d5c1cc8ae90c95378649c8c4a86f30a8c182820d06f12b9e11f8ae69bbf1334406887307f2129c3744ddd83ee06a26edc0790526026c05c4dd9843611140d4898b07ed375e31f821b0ed219ba6e7c5db07c2008c21b876709be2f1c5b5898910f21f646e74dd58bde1ba262bc01f09c210dc62b8cda9ba7273c6e44dd18f7a1f043eb8a871b9f1bac2d9c5a70b65373621c85ed178d372e2638bc69a131a342f282ab1a122e4255ec4f114f62af40a280929b930c1c6e3c07f04c1294652887f89b8b008421b8d3a9b870f842e98439178d351e1228c3496ef13842ef83cb16ed299605980bd012a2992447c9e11a8d21be0b087c1130e045429884cb111e25122b8c59902f90d962b8886e86330c641b282ea9b830c243af839c9b7f0f6c2024d919b22200a6dec6c1129535ee6bd83929b77089c5fb4a0986a61d545044db98e9a14cc39749cb8da6272a547c6bf151d07960fc81bd03c927262fc82c7139125a64b480b29b6f1ef43db8b6b133e10841fd4db594162e5a6d9c68304c1154e09585529b6304e407f427382ea09ca449c72f0866224a41bc6c5106d36be40083929b571d8c4dd4da589fe30b26d0c13f11353676536802f0805366e372849d0dd9366632889f70b9935ee40187d71af5365e5c8816519c536464bf805a9b1f1e2428f85689b1b0b6c0aa8501019536262f183fc9b0b06142ed81a69257081449544b38d360b642594d7f8e9632fa2d9c5b3034935d62f886cf0b99009e21d802707f507ce0c8837f03e535c62f0861b0cd51ea63d4866e9ac32e5452e87f8966b1d3c15983571669356e321874b0cdd2d4e3a986430f522d4a456c11511592aa61598aa8990b15ac6428564946b1b2c39f447d8ec611f423c86ed146a06726aac14d00d92be6093876915f1353e2d386e69a9713244d74bcf8c161dcc36582dd179d351e29d8aae9a83026c05d4d3f810a04c40654b278d3e2c9a527c75d149d34de25580ba99d304bc6744d31865608f41de47038ca21c0a078c14701e134b628e814f0ad934ae36486ee9a370b6c0aa878f0196124c3794d09893a1b9265bc5f7196d2aae11a8171155534163c6851299f328d463b47038e7a1cfc1b487028a270b642894ced8bf2) (q (ReplayFast.packedGroup 6 0x13f435085731212035c473889912060b241a685cf148e17e447588cf078a0f8c222802304360fdc49d88650c7a2444394c6cd0de61dac3a08bec8c7b1d4c3f4434d8b6224340cc88c1059223b41e784fd0d4201442b983ed1212226437c86f50e821acc36689110c7a1c6c47583c50ba611141a6890502d62a7c462890f008a146430e8be110c6199a1a6c91100a2240c2a684c70a920d344a5471b805a1c461ea8404869b035c473834506b2232c09c8100833319841e785b1121a1a842b9890901ae239c4818199051a0abc14c82a5119e237c46d85f90506241409684cb0e52124424389170df21bd4366834d0f26238c38d8711049e0bba394c283120a1da447689030996112409681750bf20f3c3508573121222641398275049e238c1a686f50de2277424188eb122e0f14010871b194e243c5b5850d108229321a6c76911da112448186b30d9a244431e8e04850705d447685f90cc20f3c35085731212277c71c86f90dea2a7c48887410d66243c31e861d0cd228941398275049e0a0c17988e303660d3437e81f70e522ba41cc4a25921e05d447683cf0d42226403984910116245c4628637008a0c3c28c8ac501c6238c3e686fd186119a61e78107023e231428e808b01d506662d8890d0ae6242447680d711ce22641e78903033223ac1e284cf0ba60f8c010844507f22dac3de8803108228943a087690ea61d7c4828911121e277c334851b020e044c2b485451195289606b88e7079e240c25289050cd2041c08f8113118a232c28e80eb01da01cc17980b9012a026c07e88df068a0df41ca820911ad19a644c83cf1206312c4b68073118a14740a680ea894b04b42ac84a5017506662d8890d11da01442b983ed1212035c4738899079e240c4ee8a4707aa2e4c202806308ae005c0178905119e04b426587690baa086c0cc886f155a2c4c44688d71196060446f862186fa07b22d8c8ed00a215cc1f6890901ae239c44c83cf12061aec2d888c105661344310890b0eca1744375887910f61f5c5258b59141e16bc4678ab711d60f546ce843508ae24140968559094a2f222d7c21b162616bc334462191da240c2d888c109a2035c47382b30ae6242435d805107da22641e7862111d6116450e83d51a3e0ffc64788cf145e120424380170bb224143b38d4b10de21ec4658b591c562314503c13301d5188647689030b62230426880d711ce0acc2b989090d7622641f783c507c6175c01083f916d6262443c87d9135e1bac48287410eb6116c487862b1a8e233c01c806b03ee08cc6c288d68b6315cc48488ed12061aec06b88e711320f3c2d88017005600b446788eb0bb20ac41e284cd07c60fe45b58879135e1bac48287410eca1d6c0a98a151216243c22d8d7c8b6323b4028857307da242406b88e711320f3c48185b105e62894310890b140e39144758153120a1d9c2218a048c4323b406b88e70b620bcc512857312122264481862111d62ade2228df4944b0f3c14682a70562236c467808913d118862b989090ba223b406b88e70eca16c417989030d7601441f683cf09f60f546998a25080a241421a8a6d0b26163446781db04360ac44698d4b0c4221e452585068b6315cc48489030d7601441f680d711ce22641e78ab711b602242d8806900ce07dc722890b0ba2391c22b84fb07aa241420280d114da0a3415d88cf1a96237c43c81870fae2c4a723c90b086a226448188eb08ba37d450a828d01a13916034843500ce01442b983ed1212035c4738899079e240c22d8a07048a241447588cf0ece0ac450245b1956e236c47680510ae60fb448480d711ce22641e78903020e04e40a28153119623144828531008a143c3b384c90aaa210441e8b6b129a038c00885b11216281c475844307c6175c6e54a0788b213ec1ea84008b6315cc48488ed113211242d88a071036234c48786151b130ce46384ab791da035c473889912062adc0838139028a054c46588c5120a14c4022850f0ece13242aa897d19012ade06b88e7054e15cc4848899120601a421a8ab7120a116c699890b1bea23aa55bc06703ee01a421a80d711ce0a9c2b9890912061aec02883ed11320f3c3b384c91bee23ac22c84fb07aa242c20285d114da26bc467887902c61f5c5258ab6878f13641e38d8882cb00a415483c702ca179c5a18e409c871bc466883bc9c8300a46d64c6b8eba31aa71fc2ad1b352dce5b980bc9c7b05947114e3b8662052c0744e238602388a71cc7750d9a0b1c37b4e2f8d261c3a711c69304c1386e26b8b408c8b1d6c322444f898e113c2ac4cc7998e1562201c40307ce29da2c8c51b0b21099e30e875f04cd11d603d8cdb0f72253400f830b02be038c23a88a89c2f1da410f8559085f10bc02d4b7b83f62dea1e1c3c30c46206a2dec4f30b79384e16b8243037507260fe81c896fb179c5a18b4e815f050c057479d85961e72012c02516f92ece2ed8bb29c1713247174ded8bd6386a6ecc01b1c2d375e1ef8dec85f30f0c17c4d618ece384a2f7c2ab0bdd2dde0108b769a0f17b46ec4ab9843e2ae266cc7651ac113962728cd8998b119c68347d5803a1f5226fc4df198924f624f893c9b2f0aac6cb4dd18042382a6e7c2b11b9d2f461648bd0957b00ac55e4db787be36da632c01918c935962ec8dd088fb135423e49b7887e26da43ac5d510e9) (ReplayFast.packedGroup 6 0x240c5b088c5033314740a680eb01da022c1798dfd11b5017e0b088ed1132057448383d101ae239c481812d09960664475834d10de232c02f890b0c3211242aa87e5100a21ac2da857f0bc2233c0178b61118a04cc62f8067174e234c0fb88d7008e0e6c33681e3039516d60ae890711da18642ba80d711ce199c338863b03ee082410d88d717ca233a2aac4cb16b2283c25242f7899604b42ee8c510f8202ec25284ab107e282c5ca405f833223ac1a688ed1206132c06b88e7025a058444c815d120e0f442ba8d1f08b22874467816700be24342f28555122219442da890f0eda260c33f86150c5e07dc11988d31c16235c02382f7068a25dc47182f3116516d62f286230d0a205466045558d6e14bc5ca887b141e2f1202fc8ed11320574483819911d6347c4678167143a0584481834d10de232c26580d711ce04b42a680ab0aea01444ee85b100be1dcc3bf89110a92243c297850d0aaa20fc56480bb1c56025460788c480bf116437785c10b8e1b44364867f080e029c2a4805f01fd16c644c83cf12061a0c352869d11b6243c29ec3091bf90d360ae857501ae239c1e787410ece1da43b08755121a242c487891113ea277417cc69d1a55066647689030996035c473812d02c222640ae890707a215d402883ef08860fa40cc890b05f21d043b387610eaa243448789110d9219441a689f50b9a233c0c081670bce22c4058434d91da15d436483cf0d3a226448383d113ee366437881ab05a6255c46d88d302de01e402388a885f3132c49e8c9b01750666265812d0bbe1da45f5893d17810586476889902ba241c1e8857501ae239c1e78051051a0abc14c82a50566233c46f88db121a17e4368818f0d4a1bd437884c513be27743a0890511d60fa409684430b9a18ec0b0890b0c32177c48e416191da110c2fc815d120e035c4738899120609143bf81b3121e05c453782f882bb23b406b88e711320f3c4818573121216c4486819912160574460866111d60f14267834d0042277c24189050886329c5b588410a7a233c0b082a511b605d4615890f0ec21434526416191da22641e785b1121a0664485866111d60f140ae88c1004215cc4848903099e0d344ef89050886329c5b587bd090e12047158161118a281c465453d91da22641e785b1121a0664485866111d60f140ae88c1004215cc4848903099e0d344ef89050886329c4c487d916d61ef406b88e7055e18f42ed85b50c52232c31088de869b0f3c2d8890d0332242c33088eb02ba23042b9890901ae239c1a688cf0c7a176c4768899003e15cc484890307c6133c1e2898d0a7919862b98459172516d60ae88c101ae239c1578899003e066448585b1121a15cc1e78903022602640b080bb120a133c22d8b9311d514f61578899003e01442b983ed1212240c2d981a5035206040c281870b6a07dc10688d711be234c0f686210c5a0dfc46581d7122214f42cf8bbf0996133c4828c2d11d518f60cc890b1132056c0af88d3047e33c2310c1a5035206040c281f70c42235a314c5db07c6133c00f809b030e159c0d2434d82ba23042d8890d11da066448589f5079e1a842b9890901ae239c44c8903048a347c47583c5099e0f8c010834d0ee61bbc37c86b30d9a0a3416988df11b6026c6ed87bd0f6e2dac54683f907ea16ac21a844304fe01b448283510282232a1a6c8990042242448183e3099e27d402889110d820d3416982c711b6237c36d809b1bb61bbc3db878b133e14bc482434d91da22640108903099e0f144fa86d70df224143a0812d088632b462c415d8b6224344768199121627d41e786a100a215cc1f68899120613f438888eb078a0574467802b05ba09143058d0d0dae1be4033806b121e234c48287410ee6041c21a850d008e18a42638911170231620aec573121223b448183cf00a20fb42d8890d0e2223ac1f184fd0332242c4fa86a11132176c0ae8911069a1b5c37c89050e821dfc221852f098e372c4878b6b0a1a21042a8434d9212176c47688990046240c1f183cf09fa27d4028828d05920b5446f86db11b6061c37781630f16069448287d9088626246e5415d8ae6242447683cf00a20fb42d8890d0e2223ac2ed88990046240c1f183c509fa066448589f50d42035c47387730dde1be435986cd051a0b5446f88db030e058c0d287d90fa2262458883f70c7610d4208841315ce0574469419991da0f3c2d8890d0d4201442b983ed1212035c47388991206066446084fd0e2223ac1e285d307c611141a685f9119e008c10d879307ee18f446f893b12220b244328728869b23b41e780510ae60fb42d8890d0332230438888eb088a242448183e30ba622641e284fd0d42035c473834d002e00ac467821b0f2618f446f891105921b3437a434d91da0f3c028857307da16c4486819911821c44475834d020e242448183e311320f1427e86610d42035c4738a0100d2236c22e816b118a043446587e9119e008c0b182a31a0d1fa616e8d1512461be404f87750db51c4627e802d148e1c421a6c34d11be16c448688ed079e066446084fd0d4215cc48480d711ce22640288903078a174c1f184450f26233c01582dd0bf2345437c86db07de198447689030eea1dac482845d121e131c03581f7149d1e4e2e980230436061c14b83f713162c4a1a6c5b1121a23b41e781991182)))) (q (q (ReplayFast.packedGroup 6 0x21ac43187a11352008c6fc8abf119d1126476805f11820f3c023890502d6231428c890f0a0a054c03381f700e2116c485815d1a660f644758a15120e035c4738903092a034434e828d121a1d9450d404780be230447683cf008e141428788c50837021c0a280ea808f0be4038843500be23040ae890711da035c47383cf1206106c48586190892011c42088850aa22fbc2648107024e24344628a01010e03a407588db05e61484717890e808f057448388ed0c3201c421a805f118222641e88a4b103616d402380450bc2234c46288cf028a317a224c15d120e23b4038841b1216186417c843500be230444c83d1120614c446581390892292c40d85b5008e17844698c5f119d112602f88c1120614c4465813900ce07dc2958101068a12641e780710a9a106c22e84fb05f210d406b88e7100621042ad8127118a021c07480d105e631fa20dc2f9086a017c460815d120e23b406b88e711320f3c481845911d6131c1e1890d0bc6106c4f885510ab6231425184a1020e021c5e380eb16d6148443c8b55121d106e2f183d1108220fc41e8b6b14162f1c5f584a70002220437143c391da240c26382f900be230444c815d120e0f442ba80d711ce0f3c27e844908361acc36886c911be24441a9852f0aa2210441d8b6b12921cac1e1890f0c16233c01180b08787017c460815d120e23b444c83cf07861bf4023804511c6234c46283250a2b021c29b444985f2057448388ed01ae239c1e789030d061a9434e848b0926236c487862306122dbc0838127147d106e47689f500be23041e784fd1132057448383d11206345437786f5119e1dfc16a81670046179c058890f11b62034311834d8d26212217cc05f118205742ba80d711ce0f3c3a087670ed21d843aa890d1216243c48881e389fa27d417c407180be2304476889902ba241c1e8890300d601a40838139028a054c46588c5120a14c42878071119e078c1a688eb0046131c22185e70a29078e31088ed113205744838071119e059c287804507a2035c473890302c2078c224830b083518860ae890711da1864313841b993a242a0f1c1f711da22640ae890707a2035c473890302c21124485823f0466234c46b88a5039d05865f0883d17dd01c6476850f113201140fb815d120e0f4406b88e7048a08dc48588d30c3211240b6830b00e1017e0ae857511320f3c02f8017003e008446788eb14da106c48689dd02c201ac204892703c6123c2e38b0482c3058446288ed01ae239c20d890d0c42236c183811f02ba241c44c805f003e233c01088eb1a3e242c30c800107a210d422b89050a1e1e943e68c8083c7058446288ed01ae239c20d890d0c42236c18381e3023e0574483889900be007c467802111d6347c4858619000a00040fb823712ee234a20dc1e311da035c4738161118a047c0ae89071132017c00f88cf004223ac68f890b0c3200140008003002e240c2ee87650cd216d421a841b00d519a6268886b10ca2d6450580b70c7b12ac5ca462183c623b406b88e702c2231408f815d120e226402f801f119e00844758d1f1216186453680050002005c2ba83cf13ba1a9416986f90dea1d042e481b9083707dc11b88d3061625da0f1c89900be007c467802111d629b40ae857501ae239c1e7828d05320a9415988df11b624340e5c6d113ba2b020b0c8ed1132017c00f88cf004223ac68f890b14da000400b815d120e0f442ba80d711ce0f3c4818199120a04b4265834d08922eac4878161051a0a6415282b311be236c48686d10d56277437a416191da0f3c06b88e700be005c44c802111d60664482812d0002057448383d11206132c1a6801f119e347c48584491756243c290800302c203b409988cb013214c44dd416191da035c473805f002e226401088eb03322414096800102ba241c1e8890309960d3400f88cf1a3e242c2248bab121e0cec0b0419988ae0534034416191b60bcc0ae890711da226402f801f119e00844758d1f1216186400280010006005c2ba80d711ce0ca419e88e311a605fc10a81cf0fc21fc4130825d0d1a09344868a4911bd017e476889902ba241c1e880d711ce0f3c481816100be24140cc81cb020e047c33488c511b614740b7807901da0bcc0f1884d0f2a1fcc40682610d1a1a4c486890f0b2210d422b8beb11d5078e476889902de0f44023841b11a60c9419e88e3121e388c3498b868397017c482816111da22640ae890707a2035c47383cf1206072c462851d029a03ac076807301160bcc62588db0f7a05bc6fe884d0d26011c487833d11a5072e0b088ed1132057448383d11206011403a8c4b0f7a1ee4426894d02b605bc0b3816d11b6233c469823703ae2cfc0ea862f05e631d4487419980be24140b088ed1132057448383d1120615fc0e584c509a2133c48688eb03c606644628045116d066602f89050396131448184d1121a133c47581e302ba241c2bd857f01ae239c44c8199079d078e22b815d120e035c47383cf020e047c03488c5005e1474467856d0bc21e2c48541cb82ba241c2bd85790afe017c482816111da22641e880d711ce0f3c0e58107023e044c33488c51196236c28e807901da0bcc13087bb0fe61fdc04a884d111203fc02384190a8a234c488833d121e1d2438741cb82ba241c2bd857f00be24140b088ed11320f4406b88e7079e) (q (ReplayFast.packedGroup 6 0x269446981f70c62343a023c8ed082e10540388045008222f444c83cf0ade242402388eb018a057400b80030036001400c88cf118229b427d8377121e072446d83c3118a143c1838905088a06fc4698499121a1a743c08cba89331a3415382610fe61fc464488010bba0e744858741047218bc037444591da0f0c462850f120a011445e889902ba00644608377121e072446d804711d60f3c27d801b119e29b400280170ade24240628417082a103c02080510922124c2de840508aa171c4858d15121a1a342ee8765165506fe46d856f121203142bb88ed1132011445e803f008201440df8df902fe1f843f8841d0887034406681b7027a063c054441d851a0b74130868d12190f0e02288bd11da22640ae801911820ddc48781c911b6011c475801b119e29b400b856f121203142bb8417081e1414038803f00820f3c0b5808701de03ac098890505e60ca419e88cb11c6234c0bf834b1bf21f943f18a631006320c1c988d7051a06340db437791da0f3c28c850d05f323140b5890483930f3c02288bd1132057400c88c1011214140e488c5067603ba0e4c045117a23b444c815d0032230400b83cf008e23ac00d88cf05a22a6404484fb01a229b400280030ade24240628417081e01c401f804100a2143c482813d119602a44c7817111a60c2c0e787e50f96298c06e8b0901a6012447188d706460ddc5e6415d8ade2424062804711d623b420b840f00e2226402288bd007e01040e48905145e05744628519121e01743da886d05f2056c2bf816f02ce05b446d88cf11a6255c48586710e821d4c3b28911121a0b4c1d342f991da103c02288bd00e2226401f856f1212031402e897f10061ebc4a8815d118a146448781c9120a011c4758417082a01041e782f911b61aac4d2807501b223044d588d30672106403983c3119d10661e786ab145e011402083ef08260ac44868a470f021be2209c56f121203140388045008206a41ce85cf0bca1d0437c890c87df15bc48480c5051a0b540d485e512190f0e0b88c40818b011402088bd0432031217cc8ed082a103c0388899008a22f401f804100fe37644d280c5818a233a0aec1c9120a23b420b8415081e14140388899008a22f401f8041079e240c0b588c102ba317446d808b01de0bcc19b805e82bb22640ae83ce839314144768899079e143c46280d702bb05bc0b688db11a6022c61c40d791da143c46284150a0a226402288bd007e01041e7890301ae03bc043808b1182317446d40d791da1434487850f118a105c20780711132011445e803f00820bcc19e805f9356234a023c56f121215dc4768417082a103c28280711132011445e803f12060fbc00e83d9008e233c062805d0f5a1ebc4d4893b17d615fc2f185df0f2a243448580731b52235c02f89050a1e1434462890f01de0ca4179833d11c60724469405f8a0a01c4476804500820f3c4ef84950d3a16c448788c10a32017a038c045008222f40978071120903160228041117a087c103890b1b52235a038c045008222f41e781290246230402fc16b1189011e476857707de0f6402288bd1132007420b8415081e141401f8041079e240c0b385e70162203449d898910921e543d787d90d0601cc5de8929092a38cc482404591da22641e7890301ae239c0ae890707a2017c4608047002e00ac01688cf11d60f640b385e7083a01142828419081e02c44068b6b10921e54420868300e612540628a1501d6241446282f913e101160ae890700be2304023802d11d600ac46785e7002e23b444c83d112060114038890b088a02c44ff85b480e310740ae890700be2304023802d11d600ac46785e711da22640b3801707a215d406b88e7120601c41e181f70402104c46b80b11b0634e44c4818111be1f6414b81a4883b017c46080470056057448388ed0c2a189c311862111a62bec48743c382ba241c02f88c1008e00b4475802b119e179c476889902ce005c1e8857501ae239c03881f70402235c6c18d390302237c14b81a50fb2107421a806d02a6110c4824071808a0574483805f1182011c01688eb0056233c2f388ed1132059c00b83d101ae239c4818071121a133415881a90fb21f6c4c48a8707f2129c5ca407180be23041e784fd078624140a9845b0f1615b424580708787017c4608047005a23ac4768443078501c602f88c111da0f3c27e815d120e011c01688eb0056233c2f3889902ce005c1e886d70a360a3416a890f161e1a4c46d404582ba241c02f88c1008e00b4475802b119e179c476889902ce005c1e880d711ce0f3c481874105f224140a9816b142a231402280711216116c036856d03ee188411f848b0a36234c487830b19461d6c349890d11b6112616a86d680e318642228b4b0161011e02f88c111da22640ae890707a2035c47383cf00e210d4023890502a634cc0b58a1508b6019c47583d9118a242c0fb86210bbe011424c844915261d7c3b2890f121a146c559449991da226402f88c1079e011c482816b118a01140ae890700e2116c4858d3311d6177c0a9806703ee285421a83d10aea035c47380730112124c46d816f093216d43a087530eca244448686c90dde1bcc2fc828d119e008c614449982ba241c4768899079e017c460808911b605bc0398047120a05ac462804502a6019c31081f71a6623ac1e880d711ce) (ReplayFast.packedGroup 6 0x36446981bf0fca073c179830b118a072628e83e2837f011445e88ed11320064038803f079e298c671805300e601d402488c51196147409b80ea81b3011445e88ed1132006402f8071120605c411c81b313d60a3416988c5121a13445b0405f91da011402088bd11320f3c028890311b6017c21a840d089a111c225890b11d6241450e8a2f02ba241c06c816f1c4e23020aec57301bb0f5459b40d991da226402288bd007e01c402388db0082017c2258905079e05ac462830719021f1c3f887c90fc601fc22388eb145e11344858a1d0822103421a8575120e03140b78df9109a234c00b801b080e233c2e5841d047206e202fc8db00e223b40228041117a22641e780511206017c00b801b0032007446788c111d629b427d80d70aea241c06280d9080a101c244849101ba057430a85790c32189c311890b11a6243c6d484550472182c46b890503b2243419382a71c160d24471415d91da01441e78045117a226402f801b119e0064460801d11d6035c2ba80c5000e011c038803f0082240c3d287e70f9a37e44698c81118a05ac0778905067a05843b0890e81bb0f3c2488489008a01041798307123503664768051079e011445e889911b6017c00d88cf0032230400e88eb01ae241c2ba8a6d000a001c0018017008e00fc02085c70b96037448580d90472234c0bf8627060a06dc40c87f10839036602288bd11da226402f801b119e01441e780191182007447580d70aea171c06e890b1b52235c06c85cb0b8603144838a6d002e01c4020890303720a3416e82c5121a237c1a7815d0c2a15e433d8e0b08aa24120aec8ed00a20f3c02288bd1132017c00d88cf0032230400e88eb01ae15d40628005000e011c01f804110322f843f887ff1b9233a417c40dd80be03644768051079e011445e88990036233c00c88c1003a23ac06b890709f629b40038047007e010430c88b90bba243468a869d121e0c2413340d980a20f3c02288bd1132006c46780191182007447580d7120e13ec53686830d1a345448640d78ae60fb40df405f808a010445e889900be056c0b78169120e234c17888ed00a2226402f816f120e15cc1f6890902c6233c0b488d30026056c0238071008a22f401f8041079e240c02e8c6516621ebc4608615127606fc0eb88eb04722fac2e9890a80bf011c03888ed1132011445e803f079e017c2ba8907018a0f4459889a50c4e188c039807f11a6243c46285210bf5017e0228041117a017c0fb821f0432084c4858d11119d017e47680510ae60fb448480711132011445e803f00820f3c481805d18ca1ebc46089511c12233c0df88eb078a216c4d284c700fe0be2023c07111da226402288bd007e01042078047120e15cc48480d7119e006c10c805d0f5e254402f88db02c6382202fc045117a23b444c80d7119e006c0238907082e103c2828071007e01041e780dd001e017c1f188c50a32036448789ab11a605dc68e405f91da226406e800f008a22f406b88cf0036105c2078071007e010417983c300bd037602288bd11da226406b88cf0036103c038803f0082086402e87ad008e241c20a8505079e269465e815b11a60f0c0ed83e30c62072206bc047120e23b420780711132011445e803f00820f3c48180d711b61ab40ae8005001e12841e188d3042601743d78ac9088a0374487850d06ee24144608c4b05320acc46f890d0506277c36b890a81bb035c46d88ed11320574002800f081e011445e8071007e010425083c311a6084c02e87af1592111420b82f30f5a26a40e6897f10061ed4436894d008e241c1e786ad0ae60cec19188c511c6143c06e80d305d206f448288cb07260e6446b8741093209cc12a837d031607b40fa822d0c761964485866b0a8a1d942e78105121a0a143784499808a01041e78089090e126446044a191da22640ae800f000a011c48380d711b605d4207850500e2011445e803f00820f3c1f188c50a1e1464482890f09421ef44bf805d03ee084c0ea88d2894301c40228041079e240c22289e90112121c4608c4b09330acc48685f9153d11160388903051a0b4462588c087c7022c077415d91da105c20a840f0a0a01c444c8045117a00fc020815d1182006422288d3042626ac4d282f306160f8a222c045117a23b444c815d11820064023890701ae236c0ba8415081e1414038803f078607540ed81f70c622694487851907c701cc48d43c391da0ce419b81c9921e1464462415d808e241c06b88db02ea23b4028857307da242420b8415081e01c444c8045117a00fc02083cf06ee06fc04482d1121e23ac4f4801d02ba0bcc02f40d791da10542828045008222f444c83cf1206072471380d711820bcc18388c5010e03ba0e4c8ed00a2011c483857307da103c44c8045117a00fc02083cf1206056c0b488d3039223ac0df88c118ca0bc60fb821f03ae18b448541c991da22640b488d3001e00140ad8047120e15cc4848415081e01c402288bd007e010448183e302ba243c1bb88c1099e0a946f083f482bb240c318895703ae242c0fb85d314f22f7206bc8ed00a2011c483857307da105c20a840f00e2226402288bd007e01041e789031c4e23041bb890f037e23ac00e89ab01ae0574469890500e601fc41488c4837f13ec178415d808e241c4768417082a103c0388899008a22f401f80411356))) (q (ReplayFast.packedGroup 6 0x73447584fb04ae242c50e8059086a05742ba80c500e201040248355186e298c402839307320ac43a081be81eb089c69c40e1808e23b444c8051079e03640e688eb09f6095c4858a1d00b210d40ae890702c2233c0b38045117a006c225890502d623142ba80c500be02240388041027a2584065890f013e0c3c46f82971386235c029c2270ca607bc0f88181068a35ea023c8ed113201441e780d9039a23ac27d82571216287402c843502ba241c0b088cf02ce011445e801b089624140b588c50aea0314208805f0112011c038803f0082234c18581cf0fca1f843f187cb14c6254440180e100a61064487863901ea232c09e80cb013e237c14b84130c8a1a9448640f580a20f3c06c81cd11d613ec12b890b143a016421a815d0aea03140388045008222f402480f511ae0e643298a8a82c3036447683cf008a22f402c844b120a05ac4628051039a23ac27d82571216287421a815d0aea0314208805f0112011c0388899007e01040188da901a2110c46b813d02b605c446588d300920c2c0e787e50f96298c071800300a501660e688eb11da095c48580d900be011445e8899079e014412a80170036233c16880d7120e016431388d302e22f8a02cc267121a23b412b890b008a22f444c82550036233c02883cf01b2073447580d70aea36a446b80c5002e017c04484fb05a20344003804700e200fc020890317c21eb402c8049119604f4482876702c1099e4768051079e03640e688eb008a22f444c82550036233c06b890700be0b4400382571216287427d804700e200fc48186a50dae182c37c8905121e1d04311816084ab23b412b890b039a23ac50e80d9079e13ec02f804700e2226402288bd007e010412a8575120e03141e8805d16621ebc30a85790c4e188c2c2895111a6243c19c86ab130a233c55a892907de0a5c4868a7d11bd09564768257121607344758a1d01b20f3c27d805f008e01c444c8045117a00fc0208051120615cc1ea80d70d5a0fb461688cf120a2ef43da898717de1d043b3890d05aa1be20e6c2571216036402f8045117a22641e78903003a095435681cd098a131c26689050892243212bc07111da226402288bd007e0104481821f089a095c47583c5003a09545ee85730f5e242449d85d317d5095e4768045117a1134020821f079e017c06c8089008e01c444c803f00a2240c27d825700ba005c00180070036233c1688a6d01ae15d4483861917c21e9441e87cd04ce24140b58443118a05c44da80e284af23b402288bd089a011c038804112061ed44c38257120a099e3b48bee84af25fc40187b510da1eb443f80d911da0f3c27d8045117a1134020821f00be011c038816b118a095c2e78267121a1a9416a86f90e821e043ba890f12221874187870c84cf17442ee8d2284af036447683cf02d623143da886d008a22f42268041043e017c12b8071113201444818283121a1d941338671119e186406b89068507036447683cf09f6011445e844d0082087c02f86a505aa291c605426792fe200c3da886d0f5e282c4a8844d043e00fc23282b10eca19146cd8ae30b5e0d9434c40d980e223b444c8045117a00fc02089031182006413388eb01b2173c5238a1d14da243448588cf0566134410f844d170a003c55a4267808a22f44768899003201c401f804112060f1422384cf04aa15cc0e689091216087c42d4255808a22f4476844711320f140238071007e240c2ba8907018a01745ff87af0af224620e6c045117a23b42238899078a017c038803f008215cc484885b03ee086410988cf11a605d467840d9808a22f447688991182006402f804700e200fc02083cf01b213144ee8a2f090624344828767089620d46ab82190426031448588cf11a615d4316884a81b3011445e88ed1132230400c804700e200fc02080d91216087c226805d0f5a073448383d10c322f820e6c8ed008a22f406c890b089a2264460801900e200fc020821f00ba1ed443687af1592017c02383cf00a215cc1ea815d12120fb423184050066212c30a8b310a0e00443af8765088a243c54f890c81b3011445e88ed1132230400c805f008e01c401f8041079e014448180d90ae60f540ae83ed086a115420289050066132c425862d0c56234c48782130ec220d206cc045117a23b444c88c10032017c0238071007e01041e789030aea241c06283d101b210d422a8b3100ba241430a85850c4e188c3da84cb134a234c4878987149a01d419c86ab0e822314290872281b323b444c890707a215d40628045117a230400c805f008e01c401f83cf039a036459889a50c4e188c03a88d3121e2314290833907c507364768575018a241c02f804700e2226402288bd007e01041e7815b001e059c0b688cf11a636a411c895711ae07544f5890f05e60c7c46280e311c61f1c4a6834915921ffc1cc84450e821d6c0dfcd7f121903664768045117a112c4828899120e0f442ba88c1003201c401f8041079e240c06c848f091212440df88c500ea1e543dc8c4b051a0acc36b890c837f23b402288bd0896241420880c500be01c444c803f00820f3c1f180eb05e60cdc190813711a6238c46581cf06961f943f181bf1006235c1c98da9055e233a06cc8ed008a22f422589050822226448383d10aea0314460805f007e01041e78409185a00cc2e58da911ae) (q (ReplayFast.packedGroup 6 0xae445f88fb11ba04b426580d50d76026c0018bb880a30f7c21b84c700a106b61068169003604bc70089531c110106020838b051a00fc20588d1118606b42ba88f5008a0ba419f88f302d60d2417382df0d3a277c4fa86d10ddd0d26205889705d223640b588bf00f205b423388f1069223a41e58365117600f462e436588b609146aa43498816225c23388f112c2347c08388bb007a038219fc40b05d2236444b816d008a148423388f1051a0ca4466833b117e078c04380eb020e05141ce88bb1006006c4bf8e00867704b403c84cb003e336c6fe87bd0af62d12194c40b008a225c23388f1051a36a446a8329117600f421f812f009a31946b088bf05ba2f9a194c40b112e119c4788d1f11d20f7c21b84c7063e106c45f4323810e03aa18fc12d00420de417cc939169d0ba6290833b07c506b601f840b112e1484468838b0d4e18ac391871f15da0ca446c870511c20ba4479816b117e01e40d682e705be277c2fe86cd0ddd06b601f840b02d622fc44b846711e20a344fb80dd11d2133c0d6814d117610ec63641ad81d6124424385a10ad206b439a8678804b133c2058107029a22ec01e843b00490bc60fb8213009230d206ec57308ce115451780dc85d300fc20588d1112e23640b4846711e215cc47b83e5051a0ba44668179041a09ac47484370bb6008c5a18dca85d300fc205889702d215cc47b846711e20a1447484371bee2f9c16e82c7117e237403c809b0d8e28ca142c03f0816225c23388f11a3e035c45d88bf0507084c01e843f18c9095e016840080a3008c5be404184ae0144233828d007e102c46888f1119a23cc1068127112e010c0af82670aea23d402088d900fe0a0c45f81e3073a25dc40085810fe224920f1c7670eaa2f9c0f188fe8507007c2658dfd0b0e22a2020c20d08ce23c41468041117e0b5415d88fb11ba258c26487671b6a2002020c15f0086049c106846711e20a3400f84cb00ea01042c188a884cf102c46688d1112e057c021820d08ce23c414685730d4e18ac47b81cd117e099c46c817900fe09ac4748dcf0bb6008c5f38c29077e30aa135ca1d07aa1682133c28d05aa0aec47d88dd12c617640c38b1684af0144146803f08162344479889704ae22fc16882c505ba236446e88fb02d201fc3b382670aea23d46d4868d11aa0d3c4e94267807e102c44b846711e215cc06b88f711d210dc6fb42578816225c021812708ce23c4146807501aa236412b857511ea011407088bb1a3e23a421b83df1ba1095e205846711e2035446c84cb112e27dc296828d0ae618ac47b8161086a31b445d82451a3e23a41bc8dc51bee2b243aa8be7100223fc1638bf711ba2dec46a41618816351c61a88bb03ee038206ac4cb0a5a0a3420582d3057223ec46e876701361afc4dd80b7083e2642028c1610a36014406a86ab0e4609ac146803f08162344466820d112e010c0af81fb0aea23d402385830af2095445f8a15092a0f6450e845512e5095600f8075185107ee205846711e20a342b988f707ca073445f82d50576285447d88dd092a17640c383bf07aa2c4c47487d90046133440941cd823e007c03a8c4b0f7a06fe3eb8e0682c3146c02880d50d561c7c39183230e0a0a3416882d30572119c01f840b11a223c447088bf11f623744fb8347023e134404d889700ea02dc564880107262dec0fb8bf511a9035602880d5007d03660a98a150ad9035628d80d508ce0e2c146840b11a223c446c889700fe05a4021805f0ae61a9c47b87230e3e0cfc37d86ff11fe14e432480d91176048c10980e1117e0584466801b1c12254c4de4161858a0b7446e8c1917cd038600c8dfe81b315cc47b846711e21b0428d86a70e3e1bec468889711b205a422d8d4700e223340bc820d1c121f643e887a112920efc3938c2b018b1d3c5f3405f912e010c0b4807f0aea23d4022805f1bf2160c2c08dc90fe6213400b80711176006c00c801d119a22fc47485f5142a1154572840680e3005c44b845b1a8e01a44668153003e22fa02fc8f50aea01fc3f287e10fe2372434185870d1a1e845f389f513be1bbc2e086770c12116c4748059803a22ea028c28d007e102c30a862b11ea23442ba8897008605b402281cf0fc21f8c3f88803008e23646e486830d1a2f9c4fa89df0dde1b2436888ff11ba0d4c1c9810702461644024c45b1175011e44b804302da01140e787e31006010402388cd0036007c01188bb117e34cc4744047851a0b446d482b9117e235446e811f16f501160fd820d11aa36a4466404182da010c23388f1051a073c3f287e116b2254402088cd05a222fc08f80751895010614681a90bca15f45f387a105aa01d445f403f91da01441e78899008a22f4020803f00be036412b890b039a23ac27d8a1d00b210d42068411089605744828575120e05ac06288c5008e0a3416a82d1121a233c2f2801b02ce06a458787d30d061a144d4890f0a361e144b9862f12de234a023c0d911da0f3c02288bd00b2112c482816b118a095c485805f0082011c02482f3061e243c31786ab0a362d92024c0e11196011c02288bd11320584467801b00a20f3c06c81cd11d613ec12b890b143a016421a815d0aea031448380710082012446b82270ca638dc07a81ef11be060414b8d7a809303844658045117a23b444c8161119e006c02883cf01b2) (ReplayFast.packedGroup 6 0x225c14682d1058a236446e808302d21a3c13083510fe220040de88bb038f116c015824500d506f61098117072501c6205889711f623bc1c5828d117e137403d80710aea23d402283d302da1a2c0de88cd05ce007c2f281a9161e30a43ec8625007a010c41688fd1176230c282814d17b106f644b816d008a099c6d488d506421d043ad874f11fa23fc2a086d50ca21cfc39e83450dfe0e4c4708803100a06f43f18b59038e000405e432182da0e74401880510021f8c5ac8a0b017a1bb40008579039d01c620588ef112e01ec26e857311ee01c4466820d02be007c2ec81a90fb22d6466d8285817207860838113012a05e66b688c880e3102c477889700f6137413381e10e821d6c3a788fd11fe18ac2a0817911b205a43478b73003201c445d41798c56102c13389f711de225c03d84dd02ea1aa40bc85a1077e0f5c27384551a3e159445d8505003233820f0c40b04ce15cc47b88ef09ba225c0df88d902ea05e46a7887b14162d6440081e10739099e08f812911860d9445d41e183ee084c45d845b06ca01b403588c3020e005c66f4179881627dc477889700f61374341868711fa1e1431582f10b420f5c68f88bb007a006409488b513790236146803f081623bc47d88f309aa1d9c44b817911ee15cc02288f502da1a2c0f088bf04ce23342f28cc1165221e450588bb0fae20040d4839d002e008c083808d11d1099e44b828d05a20b146d488d911ba23540418261069e27420f0c16d0ece135403d812d073a20144008b59141602f4716800112ed05e620588970ece13541468179117e06fc46c82d10576233446e820d0bb21af40c3833f1c4906fe04181690d1e1efc6a741798816225c3b384d500f6017c45d80d511d2347c466820d02be176402340d5825a01ec1e484370bae139202fc43f18d9014600f84d11065011e096801f1365009601f840b08ce234447880250e820a3401f840b112e011c466820d02be0144479878b0f0a1de447d88fd11fe1adc02f88f50c4a1a142f283291b35017e106803f0816225c233857301ba0fb447481bf0046133446c86890bdd014601f840b112e009402388cd02be08343a0828d01aa23f43bf876d11f623fc26486b700be23d402885e5172a23a443c8a0b0fae20040d48929073a005c45d8107011b1164034405f8816233444b85730d4e18ac13388f71186373c17488e902f209aa023c03f08161d04146804711e61e2c3c2877911f623f447f808d0a721adc2ba80451b52235432783571631011e01f840b0e820a3429680d5050a23f42ba877f0eda01146d488fb11fe235432783570d6e2c62020c4cb0a5a0f7c21b8dc5004215640088886804b0104233838b051a00fc20588fd11a223c444b80d511e600942ba88f50c7218940b6834b119a011c46c805f0d26230c0b5851d117e0b9c16f801f13be27d43688dfd0dde041c24980ea808f102c44b846711e2011c461816b0a3a022c45f83e301d6007c1908107029a04dc47088bb11920784700434b881615d402288f5112e119c478828d1b5223540fd88d900be230c0b58365117e22ec03c803d025203820fdc28d05a20b4c15c88bf11f62374268875b172e0d3c5058ae0804b00fc205804111fa234406a88f3112e119c478838b051a15cc1f688f707ca0234466820d02be06fc46c817901ba23a42ed802303521f644c481fb118605ac28e88bf05ce133c01289df178e10d42b641fb82be08340d487d3139e26a4021807f18520efc6fc8dc90c2a1a0c34485a113ea2f9a06eca1d01b906fe205889702be083423388f1037e230c0b5851d011622fc1f180eb003e0c84083814d026e238445d88c9007a26f40f0c04b0696223c3d541bf8d5a102c2b988f708ce23c414681cd117e022416a82bb03f623ec46e84890bb21d6c0c38da5162623a43ed84cd159d023601f840b0ae623dc06a88f3112e119c47889f701ba23a40df88d9011a05ac1b288bf1176084c01e843b18c9023644b88d902d2119c478828d1186010c04682c505ba237447d84cd0eb61a242eb8a170fde3722046c89711b2230c03f846711e222fc04684cf0042047c5b9896d11521a0c34487b9077e2f9c4a689df1902141424a41bf87ca0a3420582d105a60ae445f88fb11ba133c35d875b140a175c04d84211325035601f840b112e119c478828d0ec206fc2ba88f5008a18940b683771186035446681e1117e021c1e188d90d260f1407585050e1e221444187e30fe237e40048924878b102c08381451c2222ea1e1c28d05aa0aec47d88dd099217943428b97065321e43eb8c89000e06a206ac40b051a225c3b080450c4a05b41bb88c308ce23c406a88d90d260ca4282870f110a220c3f187f11bf637e21bbc043024e25da06ac28d08160b4445f812d01aa00244bb41bf8ec200fc205889708ce23c4146857307da23dc14288cd041a06fc45f834911b206b445d83771186021c0a280eb0a0a12041e188e9143a1c6a1e1c3e50a5a10dc26385db0aa233dc42043778ec2010c0938511175a1f1464041bf82be0834544801f037e200a1a4c28d05aa0aec47d88dd099217640c38997067f26c458941e182be08343b0812d09962a244bb81e110090a1601f840b0ae623dc23388f10a5a225c146833f11b20a1447484371bee2f9c16e88bf025a383219fc3e50a5a0a3420582d105a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbc45d44a18ae623dc2e988e909da173c3af875311fa32ac47f4483805e102c20888f308ae01ac034822b020e050446a88c9069e2ce2208c12d09ae10f41ce88051002283c3f88a4d08ee09820f0c40b112e119c4778215051a1d942e88411119a057c0f088bf082632a4464847511d234cc45d8441007a006c08b8ab488eb18fc1e4843907c2008c59244138ba21d9431f840b11de085447984d5087a06fc52988d9020e049c6ac88c283c3119c47784dd00f6007c0238d65145202e40f088f2882317443b2828d0816104c45f84dd00f6104445d844118d9104e14682d1058a236446e808302d21a3c62444118ba21d9410a828d0816137420081bf11d2236401782b911ba1af437588791416292c4008353073a10d44ce43cf804a0a3401f840b11e223e444b8469042a104c2ba88f50c3605b423a8be709060f3c46683d912621d043b4875f0ea623cc47e88ff13be1a7436486ef148e23a421c83cb00462d0c5f543cf842a0a3420582d305ba0b1c2fc88d9117e237424b88f313be126447483cf11761104208449988720f7c01084cf178e24e46ed43cf805e115c2048069080e123c08385c70dde1d041e744978ed204b41e74483912e05b430d8215051a17842ef857b119a23a416982dd11b222fc03c82610fe61f8c0e7803d0086000445d88c31bfa00bc096819911e511d60b6861b042a102c3b285dd126621944318a0b1352366c0e7868d0d0a010c232c8d9089b23f420ac2e91185104e10a8469007e102c44b88f1051a15cc47b83ed07ca105420988cd02be0f4446e844917ce0b2415e88bf11b2007c03c81a90fb21f6c5ac898910da312c6ca812911e622ec22588e9099e3732225c57308ae2e4a224c40b051a0f4446e863f0eca1aec02888bf0576236422288f3088e23a469988bb08822ae2223c4391be9111635d8d9514ba352a209c03f081623c4234857307da105447b8215112e0a3420c8be705a60b7416388d9117e2374363841d11d22e4c20d84350825107604d8021099e36dc6ed441b87aa00bc30644198ae60fb401f840b11ee23c43b286bb082e134426688bf01ae23a220bc40b0ae623dc375887916d6292c6e1835311d210d422083d51b3a22ea20ac03f081615cc47b8215112e17442ea85d317ce233447482d305ba2e4c1ea860d11b222fc21a802f082722ec208c03d18c9103e1e980830d2e2e22206c15f0086047c12a846f08e9100631f84db087200841f08b2287df110401e8129003231b423789a487a317541e843d982be21944318951135206a400081ce87a318fc1f281870d8e2bc40d043cf842a334c49943538c7e174433741bd94ba2aa2012c03f0816009446841ad842600f400c812902be01ec1a940718252135c21f87610a12284c1ce404580f6007c0af820d19b61ef43eb81a9033e16ac463804308e900960388025092e0a3401f840b11e2225c0d688f3067e011416e82c91952233446e88c9041a0d441e788bb007a006c08b81bd13c626f21e7c40b08b6054c1a5806900da23fc00b823311aa060c327804f1676067a022c40b112e0cfc0d688f311de0a3445f804500f622ec109803d003204a41a9c9bd0f5a1ebc3ca8ac908de02f219fc16902be236416988cc808b23bc44b88bf00f613a43c589f5051a116c19f857511ea0f6c02286cf07a605b4377868306a6233400f83cf0d3e236413087f3109a010c461814d16050f3e47a88fd0c72189433b8b0f0b86179c54a88e886a7116c44b807b048a347c133836500d623a4461801709b6010c454433f88b6225c45f807b09d21e2c4fa838b051a15cc47b833f119a08340af801f06a6236416f8e090da61f4c37789cf1b650d4e2b988f709d20a3415e86a311ba1bbc0c386cb0972067c47f856b0fae0d4c0838c3e867f116c44b807b05a6091468f836511b21a0403588e9118605a447e80170792136c02185170d2a2c020d6c40b112e23bc146833f117e0b7416a82c9119a236446e820d02be020c1e788bb007a006c0d6843f025e23dc4d28ab50ae615f447a43cf8816225c477808302be13c41e7857511ea0f6c1e9869704c21fcc5b5825711d210dc26980231b59095e22c83e704ad0f3e106840b112e23bc2b988f7079e23a421b84d300462eca1e7c4f1112e27d44778459005a01ac5108069081208cc25e8107028a166c46a88c30dde0d3c28580430e822c7a19fc40b112e0a3403d812d09ae017c45d833f119a08340af801f19b61ef456487d7100206a40cf839d072606042d587410eaa0d1447b88ff0d9e194439f84b71ae90cfe26b840b112e01ec14682d31a3e23644748169079210dc010837916e61ef434b8b6b065323d4653857311ed01c601280708643178c27b83c6811b0f842eb83f880e3023424b828d007e102c47888ef11f6225c03884eb1952232419088cd065223dc2b988f507b61a2c2f28377067e0f1626c83c3996623a21bbc34506a20d541ac88dd11aa38d447f433f82be083419f874f11fe0d2c45d892912d606f21a5c4eb08b6054c56f433f932a0e52194c15f041a0a342ec832908de11cc26c88e91a6622ec01e801b18510ca62ec815f041a13ac146832911ba0aec46c80830d1e24943f987f70fae2a1c6af81a086531764106818706a21af458987db0fae2a1c40186eb037a0e4c3a788bb020e23fc22d8ade8643) (q (ReplayFast.packedGroup 6 0x15d444b828d03f62f9c16982dd058e236445f88dd02de01e404d826b11d215bc47c857d0b0616042bd85851176110400c812918961ef44bf8a4b161210c43354585846e00bc2bf806b100610d422b8a4b0ce21da4479458380f209843f888010afe22ec00c81291bf915fe11b802f00d6019c22b81071c3e23ca2bec40b03ee087c10488bb11aa00bc0c681ef00d6019c32b843508ae041c47f88f30ea614e426589ba8adf225c6d488d5069e347c45d80190252081c4b4839284d701e40b78bb483f7102c47a8575112e0a340fd88f90eca1774135856f117e0b4446c816f0d1a366c43c88731416292c4e78801126209846e4839d0c2e01cc4618107188e23f22b7c40b11ea23e42ee8765112e0a34268856f11b205bc34680790f7e366a2b7c40b11f223d414682b9167e237411b82210d7e22ec46a844119b109ae20588f511f217743b2857503ee082459f88d511b206340f781ed0d1a18ec32b83451b3623fc43885390d6e2b0a0fdc40b112e0a3411c8da911aa07ec45f82d1058a236446e816f0d1a1afc1a7826b11760134103856f11e605ac4618dc9024615de3f88dae8adf04bc6b0426b8816225c68f802b11d201ac1ef84cd0bc60f2c21a86e9168e0fca0fdc40b112e0a34268826b0ade22ec00c8129040e07ec46c807902de1a345b9456f89a208e420588971a3e23a41ef83cb00420fe45b587bd10f20aec46189eb06ca2364479868d14ad0aee08f896c84d7225c2bf857b0bc623a468f88bb003204a41038dfd11b207ee0b881fb12ae23f20d0c03f081611a444b88f1004a0a342b988f707da0aec20c88cd034223e410d826b117e0b5416488d911ba0f460b183d084d700fc2058025083223342b988f7034223e42ea821b0c7e0f9444b828d0156007c13588f313be10344748439099e2ecc5e3851991ba262415e87d91c062362206c3d5148e1014225803284d71da420641a1807e102c0128419119a15cc47b83e5112e0a344fa862d04d6146429888bf05aa0b2446c88dd02c61b1c0c381a10fa22c44326864911aa36ec47f4531807e102c4fa88cd0ae623dc1f28897015614bc47484cf0a1a22ec21d812919711436316840b047e14340eb817711b114be1ea89dd0cc2361a28cc62d007e102c4fa88cd0ae623dc1f28897051a07dc10c820103ae22ec46a815b02ee19845fb88d911d223fc01186c10c92143445f82c911ba061c577450d881623a44668897015601e401c806b00ce116c0838c5711e509ae012862d007e102c4fa8419119a1a842b988f707ca225c14685a50b56176c47480dd17260f544ee866104d623cc21a84051176056c296801700660864097819f138a0b243eb804d032a112640188d50726089c6344419881615cc47b8897051a0b4c16e82c709f6236445f88dd11f201e404d841911d2174c24c441982e6181435083d50c1a106c2d08017117618c410f812911fa25a46e042bb807e102c478857311ee0f941f68469112e00941468be70d760d2447c863f0eca17440da88cd043611240078163000a2364579818711ba0aec45f84d10dd621ec5058b591002336c05c8395020e044c04a834501fa23220dac03f081611a447888970ae623dc22388e907aa17443b2863f0d760f941f6841902e6181c0fb821f03ae22ec30a802f1b3a06d421a818115e90d2601f840b0ae623dc5f386bb07ca225c146862d09f623342ec850d117e14641a488f301ba23a4266802319ee21e437586e90e821d6c34188fd0a361c8c19c88d902c606a43ec898907f6009c21a80d911750d262b988f70bb21aec1468767099226bc1a4887911b21f5c67b8163125223a445d8a1d0a1d1466316840b0ae623dc0fb821903ae22ec0ad85930a1e23a46e788f308b6054c036450f94561c6a286c40b0ae623dc46685d90c5a0e2c05582e70d5a05dc0eb826b03ee08fc47488bb0a0f10ec52a44fb8c5a344a012c03f0816009446844978ed21042014c63f09b610e41f080291645120e31f86bd030e06843e887db162221b420f8352837b13743b282150c361a2c0de8930881b04b41e7c43d14a507862e88be6804b00fc2058025079e23e410a8467051a23bc44b81e10aea23d431a83d30c3605b419f8be70906103c46c82d305aa233445f83d9081a125c49988c311e61d043af88fd0a3e27ea241c89711ea05b423388ef07a60a342e785e10bbe15ec46688e905a613b41f388d91b7e020c1308017005e1fd43d083ef807a22ea19fc7650d161774586893083c3102c44b846711de0854146857311ee07845f3833f07de120c46684f7117e0b5416488d911ba020c0c381a10fb21f4c3ed87d71312273c436880304c2365423888f31b8632a447488c9148e0d44250839489ef18fc233840b11de085400f840d0352230c3ec87db14c621b46ca88f309ee041c0a68e01117513de2748215081613dc3a0875f0ea623f447f851f13d913de20589310cde187c21a8b0311f9120e205857311ee18fc23388ef051a0b4c16e82c70bf2236445f88dd0942120c45d84410252294a250c7690ebe1d4c47988fd11fe13a46554483810618fc2058411080223cc4748457005e01ac034822b020e050446a8a5311920d3c02784210c050fbe205833f0ae623dc23388ef042a0a342ea85d30b4e16ac46688e905a60b7416388d9117e237404184a10906) (ReplayFast.packedGroup 6 0x1e4c53488be8a07102c10d863f0baa0f3c4798475073a23a44018d330fae292c45f8b131262007c0c286150352349c46a43cf8ed20f3a1a3c03f081608fc316834711e6116c5fe4347807e102c11f862d03ae056c2b988f7119a225c23388ef051a0d1c47483e100460f242ed84d30a1a0fe445f898905921f6428188dc868f00fc205889708ce23bc11f862d03ae05dc46c80830b3e056c4fa85a508b2100c45f8681002e135c47e869516e50c9e205857311ee233444b838b051a2f9c2ec832711f2086c31f876503f611d41ce843d11d220144798d3316b222fc03d801f14510c9e5f3857311ee233444b828d047e18b40eb815b02ee236417380830d1e09842d287f30fee23a43eb8a87004613642d98dd4835700fc20588970156119c4778025051a08dc2fa857511ea182447981ab17ce1b3c16982c70bf213a446c88dd010605bc34b82610fe2200430c88f90c3a1d7c47e857f081e185433181d907260c9c1a388e08aff19942ef857f11d118761ce8397180608241a288ff11aa195c0f846198f16116c3778bfd0c5e1ac20d5c89711ea0f4c11b828d0d16186447c8b3f0bba1d9446c808302de098420787f10c2a20040eb839d072e06ac104834503da235230cc237051a116c1b28d1f00d6230c4748017035e00ac26c8957117e01dc28b88fc8c13119c1ed840b11ea15d444b88ef051a18245f382d305ba236445f808302de1a5c26b8b73002e008447483e70c19182623383db081623d42ba8237112e23bc34584d50c0a23a41f38d1f1b3a23e459f84350bba23644ad8a5702de1efa302c4d50ece1a2c1e9840b086e178c4ad84e516fe138445f850b002e230c2fdc14500cd17d60128237007e102c44b80ab08ce23bc146857309f6279c47b88f90c2a18c42cb858d0c7e23f43af85f505a60b7446c88bf0d2a17ec47985fd11d210e401086038792174c26d891c8bfb00bc22b8a768bf710f428484d7171e156a2fac75f007e102c47b846711de2f9c0f0868708fa23cc2fa88bf0056054c03345f5807e102c47b863f112e01ec26e8aa910f221ec5b58a4b16b2370c33380bd11d210d400b8a7688fb10f426a847d14e517be6148439176d170e28b882c8b6b374c3e945b184360e7424288028b070f9431f86c70baa2b621cac16304360e7440188010fae292c3f881a9135a000c2c08260869b00ec03a80e0864b006c10c839d100625fc3eb89bd001624a2170c7650bba0e7440188011496282c49885811b3509e6094801909a20e74401880512fe2d6460889bc83f71d942e88a52834337a405e40c987920232055c025051a00fc20588f1112e11a40d0857511ea07ec4668167015623e410d85e1019209e445d801b03521f643eb8b5914c6200c2d388c305c222fc0b588f30ed23182170c12905c109e62f0821b0816225c0b3828d069a22fc16a82c911b2237413c81a90fb21f6c3eb898910da200c19288f31a6623a421c8383879602c2192c21b08161da421e8395125619bc1a288d50c7628b213cc21b0816005c01188e91a6623cc3b48383020e049c03388c3044a021c46a80e903060c9413c88e0870710f429687690816294c31d84310c86191c4ed88ff11aa23241c18a2c869b178410d889702ce007c0d487d90fa61f5c5ac89cf10060d34170811f025a230c479851d01d603b4039808b064a236419e88e11c7a23f2170c39d18961d7c03c807508c90b7e20a88d88193102c46685e10436225c0b3828d17ce1d942d088e901ea22fc06488bb0882006c49484850fb621e44368d9b0b0226b2064c40b14562f9c3b288cd04360e2c1468d33005a23cc21e82df020e046c09388c91186021c60d80c9013e0b8216fcc51100e0e7207ac7650bc2086c0b384d1003e06a43ed886d150e26b42c08aa88157102c0fd88cd11ea15d444b828d066e03d405588bf05aa0b2446c817d11ba0b7c45d801b0676048c09788c302d623ca19dc89702ce014c4e188d485bf225c0b3823f0ade075c47486150c5e179c1e58023161e1a4c47e40ab93ea225c4668167051a007c05588bb0252014c46a89c311ba1b4415e88d9067637f447986830f16277c37740ab919a225c00f80ab02ce0a3411f82df03521f643eb8b5910060d34036806708b200e21a6c10718960e4c03a8377118604cc46442df912e007c4fa8167051a179c2bd88e908b201b40838dfd11b20af435288dd0136270c46a8da30ca6379c2d840f5881615d447a81fb066e27d444b88cd02ce0a340fb8219040222ec46a80f51b06368c329818103e20d1416f88bf05aa15bc46c817d11d2075c2f383cb0046185431781a511fa0d343e942df88162374466816707160a34055801f01360b7c35285b111d20f7c2f383cb099e160a2d8c9dd08b21bbc03687410f16041c479839709962e6a19bc40b112e23340b3828d17ce179419b88bf0b0a168447485a51176006c49487d9141e298c2d388c302d623cc2d7c43f1521169e01d81231379169611f856e8b4317940b383df099a0f2c01187968b0b1794205889702ce07dc10c8201117623546c181810ade23a41ef84cd0796008c2c1c8b107f115be016845900d50cde5f3840b119a225c1c5828d0156134400f82e505ce03d446a820103521f645ac8a0f0576230c19b82e901160f8c07488fd0a0a1474083875b12ca23ca0fdc40b11ea))) (q (ReplayFast.packedGroup 6 0x19c03c8307086a230c0a6813311e623242968767013226ea164c03f081611a401282f3059222fc25083d1823e04b408388c311e6147407642c9807e102c01282f308d2125c46884df11f215cc1f688f711e2225c146851917ce106416a82c9119a236446e821b07a1146601f840b0ae623dc4788897036a174422388cd11d211142bf44a1807e102c01282f308d2125c46884df11f215cc1f688f711e2225c14688bf09421064466801f043617542c188dd057a23640b18079035224dc62544df847e2d22250c03f081622fc478857311ee0f941f6802508d2125c468889705e60e2c1468be706921aec47c81b5119a0b9c10d801f02ee21d40ea822511a9125e182830b061a1192224c2e911f90f3e10d8d95030e0e4e58a88648677006c10c897f0fae0b945de85ab18490b9600d821912fe1f5c5de800b033d02ae4be896480e3029407e405380f6137466d404789aa1d9c4c38a8717762592012c0ab007e102c02388bb004a04a40978117117e23cc65488c8804b00fc20580471176225c0558467004a0a34038857511ea0f6c17288cd02ce086400d805311f211042f0834715c616c40d48be700761d043af87690ea61f6446188fd11e623fc531851f09d22c244fc804b1191014e205889708ce0b94466801b0432059c477828d00a60cec46a88dd0db20e4c5f382c9057a22fc46c807b0d2e2dcc26b84db11e623a41f3845515290e4e10c81670816179405f8325125223cc3a0874f0fae23fc40185410ca2203c1c942e58816225c47783d3051a0b9447c8441043e0d1c5f382d305ba236404888bf010605bc34b8019092e38444d288f30ebe00ec47e882911850d1e10f84410bba1d94529839d08622f2a172c40b112e0a3411c8da913ee2354103834717ce0b4c16388d911ba020c0b7869705c90d1e103804d051a102c34580bf11e607ec45f82d1058a236446e808302de0b961a7857704c107ee103807b0032137405e8b350f7a23fc4bf87790ca22c2421a867e817f081c026843f0ece31345844071807e102c02388bb112e02ac23388ef004a0a342b988f705ca233410c807111f2110431f85d503f6294c1e78be70e8212843a988f309d2291c47f88e907d611842a089cd199215ac05f88be80e3102c44b88bb05ca233400d82190ae623dc23388ef051a18b403888f3032a2f9c4fa833919520b5416488c911b223741a88163173e382219cc4e90f1623342b988f7112e119c47788bf006633244748455081235a451041958816225c00d82190ae623dc2ec83250eb623f46c488d90106058c3478b211c1101c6205889705ca233400d82190ae623dc146832717ce27d403888bf05aa0b2446c88dd032a058c70489c30fae1122038c219081615cc47b846711de01ec664807109ae336c47488fd159213b434d8ca5100223fc3aa839c864f17643b3832485cb102c2b988f7112e119c477828d09f623e4220863f043e07ec5f382d305ba17e446c88bf0942020c00c839d100620144bf8b59137a02f400584711c21011e01f840b112e02ac23388ef004a0a34023810705ca15d447a83db07a60c9c4668167067a23e410d85e1068e23cc19c862111d210e401181a90fb21f4c4c489cf0c3a36b219cc40b119a086c44b816707a60a345f38765067e185c47e83391a6623a421c802309c10ce6083838b117e0b9c08f83391a5e230a1a3c107112e119c477812d024e046c3b488bf1186232460d80a101fa23641a280830d2e2c2a19ec40b119a225c23388ef07a608fc30c806700da2f9c00b843508b2116c34585e511d2137c4794327820e08dc03381af0056075c0ea88bf023e04b446188f3067a099c31942e5820e102c44b846711de0a342b988f70356233419388f904361754172834711e6180c474843907c2008c1e487930a320fda301c57311ee175410d8107148e115c69984a100da22fc112811311aa23240c2854302022c4c1a28d66868f1da41a342e5881623342ea821b020e225c23388ef07160a345f3876508ea23a41a388f31a6622fc17281131192150c05280fe868f175410d8107081604b408d8d95117e232452580a101fa200c5d74327820e08fc316806700da076422d845911e600e409380c11186326407541ab881615cc47b8897046e13ec4f3806700da23e430a8631002e00bc01584350c7e23f447488bf0ebe180a023c03f0816225c055846711de009414681ab119a0c9c2ba88f507b6059c1e9834717ce186447c821b0bc2011c479862111d210e401181a90fb21f4c4c489cf07fa1876238847309b6098430e462187ce115c54a40478bc2086c0b3828d08161da402383950c3b22fc16a88d88c33102c44b846711de0f4c4668167047e16cc47480230bce17d43ec89890c1223cc22d806b00da054c01c460989a610dc6d645f58352069410081811b0623522d9c3e708b22a521a3c40b112e23340b3846711de1a2c2f2834711f2086c3b2839d100620043eb8a0b03521bb400f802309aa22fc474857f9a6623ca1a3c40b119a119c477823f068e23cc22d806b00da054c4558038868f08fc2f2868b0816225c26a860514ae23a443d85a516b222fc03d8cda864f00fc20581ab119a225c055846711de0094146857311ee0c9c1a388f9043618fc2ea83cf11e6140c2508753148e23fc47483eb08720f841e48cc9139a) (q (ReplayFast.packedGroup 6 0x336c3de87c112fe1f5c5b582630e4a06a45f388e90b9e13b415cc3e71b7d06b601f840b051a225c099846711de22fc012819f117606f446681ad11a20864019801902520bcc1c5857311ee332447482b911e60cfc46184a103b605dc2ce88d905ce0c242f488fc894300fc205857311ee225c30a85970b1a18b420188f9086a18fc2ea866b10d621945318951184d0cfe183830f11b20b4e15e88fc857304a403d843f09ae0cec3de8cda837b102c45f812911de0bcc14681bd11a209542ba828111e60ae446182d311b20244184882911f90b4e20588970252095447a83d3003201ec146817113d60b4c0ed81f704722f9c30a88f909ba0cfc2208b828573102c0de88d1112e0064094807b05e60a34183803b061e236447e817105a607544ab8be703ee23e426e844117090a062058897003204a403d843f09ae02f43de87c112fe261c70b88f91b52235402682071611095620588970ae605cc27d88f703b6075447c86150c6207dc11084410c7e23f446a875f009a19b45358b08837b102c44b8019025201ec14683051c0223643d782d315922f9c26e80bc833f102c45f846705e60a340de88cd033e234408f88c304aa15d447a83db050223cc0a683d1067a03a4319809104da076a140c40b112e23340b3801f08ce23bc03d812d09ae336c3e0826317ce186447c85e11681098e2f2804684ab102c14688bf08ce06f408f88c3119a067c46888ef112e0bcc2b984df11ee23e410d85d5039223cc0a683d101d223f404882630ebe0bec01488e111d20bbc175845709ce1c0439b87310ad507262ea807b025a135c6ca8c7d19b5047e20588cd033e234444b801f08ce23bc183811f061e236447e82bd0aea23d41ed83d302ce072447980db17ce186431088f911d2178410d843909b62edc12a40db87a601ec26e868b1152036c03b41c982ce0f4c08f801f00f6135c715850b0f7a1f0467087d7130e15ec4b283910351067e44b801f08ce23bc03d82f306160c34106815f118623f41e888f3025a135c66d87bd0fae06a40cf85ab11ee15cc47a83db0bca17842f38be711f216cc47441bd881622fc47782f3037a234411b81d903aa05c446c8091060e0c2417a88c311fa2384077871705de0bb41408250837b0bcc146840b060a0c2c18688d9118623f415c82d311ba2f9c1e888f3025a072447b857311ea106447c85dd037910662058897048a347c30288e883931af40e443d1829a34ba0e4c4dd0816225c06a876711d2347c47c82150c7e174421e8866826700fc2058897004a0bcc4788469092e234409988bb039209bc46c82d105aa02244668be70432006c16388c302d603a4479813109921d9c4648107136d0b1e2058897003608642d3830f0f5e23f44a882bd11ea059c2f28928857b18c46c4426f85e60c1c18488c311fa021c29080ee839300fc2058133117611a44788897004a0bcc14688bf02520064137857511ea0b1c4668219069a230c0e483d111e50726205828d112e04a42ba88f5058e233410c834d1186006424b88d105e614b421f84cb03920af446c817d00f20c240ed8cdb11fa18bc3de87c111f20b264bf89871c2d0af6265828d057a0f8c46e850501361e6c2a942c78816225c00c8129092e2344179828d058e23cc16488c307a3147407780ed00e604dc464853b00960ddc5578a5918950b2609482f308160c1c1a688d903ee2e82163c40b112e0064094849711a20bcc146852d087e132c1648be705a60b1c46c88dd00f20c1c18482f50136230c47e88e113761a7429087210eaa23fa164c8970ece138c17b807900ea23e446c8c8b118509be01f840b026622ec44b88bf003204a423488f1004a0bcc146857311ee0fb41f2826f119a08641a688c305920d2447984f5081a23a421d85db099e32d21a4c019025214b421f833b09961ef44208c4b0aa601cc19bc50501dd0b2601f840b051a23c409988bb112e22fc094826f119a08641a688c30ae60fb447b802508d2125c46882f307162f9c17383490bb20f8c47c851d088a23ca137c57307da00fc205802508d2125c46888f1051a13ec20c88f9036a2f9a099c03f08160094234849711a223c444b82f3051a0b242ba88f5026622fc0d788cd0a2a230c18388d905aa2f9c19b88f9043616844748d3311e6049c0e4c52d081623341468be7066e17943b384c911f2086c21e8c13108220fc5258a0b1c5a24c20d7c23700560b4403388d9028a0c1c4614133807e102c234802505e60f4401f840b059223d42ba802508d2125c46888f1112e0bcc14684a1035e233400f8167026623cc27a826f11f2178410d81a90fb22d64625807900ea23640e488c284df08fc4fa878b08b6075433f817d04de170437741338816225c47a88cd02ce007c146813311f2178410d8769087a06a42aa87d88267225c466801f092e2344179828d047e07640ea862f02fa09b447e830f0ec2230c1f180e90a0a04cc4a288c8835f00fc012840b059215d447a84a108d2125c46888f1112e0bcc146823705a60b1c0ec81d511b2237412881af00f20c1c18482f5013601ac03388c311fa23840a6869d0a4218bc39082ef05d623cc22e88f911fe1bec1a2852d0ed215f4321872c8943102c234849711a223c444b828d17ce1284466833701ea23e2250c4d105e60a34205823703aa05c40d788d900d6) (ReplayFast.packedGroup 6 0x1e4146852105ce03bc1d883af05ea124c39188d104fb18c41c5426b912e01e417988fd02660c4c344824b1186266408382e6849b1344205889711b201e4179828d057e237412886bf01360b1c05c87c1150e04cc12688d105fa0c4447088c305d60e8c173424d9b4e33cc47c88f50bba2d8a099c2f311fa0c0447082ef05d60da438040b3881604cc13e88fc814f00fc205846911e2225c45f802511ca0a34053827d11b201e412688cd003e058c28a82c311ba094404d831b09ea00fc20588cd11b223c444b826b11a20ccc05988bb04760d6c1c5c17d03a909ae01f840b11e2026c44b8163003e01e42348043071622ec1ad88f504d623a428c84cb11e6115c2c84519813601e46ed87bb0f7a161c426431b87560c6a1c5c0430715145645f8897119a007c13e88d900f211a4478828d17ce0b8c26f8e1505aa041c27ac8c3066a0b9a26fc89702c61ef43dc87d7139e098434688f50ae623dc2ec837a85ab134403c8e150172041c084809505a90dee0d281a9030206140fb82dd98422352126c40b11b2225c14682d9057e2f9c46e8251049a09760b7816911ea33cc468424d8816225c268807901360b1c6ed87b9139e1edc35f80b704ba1a3412688f511c215cc18e82ef11ee1bfc1f288ff0a72267a163c4d10816225c00b8019004222ec47482411022347c035810702ae23e421a88f30a5a36aa13ec46911e2225c14682cf05960adc1748be7119a237446184d1003e1afc04d807501721ef43e087d7150e09f44688da7057a23e42ba88f50bc2059c5cb81a503521d2c0c0818303ee23fc51188d484fb1f5c0af8043033e213447b857311ea17946a840a7807e102c23488f1112e22fc01288e5051a23f409988d900f20b1c466801f02c60b745f382c311ba0944053809b04fa23441bd88bb0166230c198831b05cd02ce04d8163003e01e4205803b023a038405982030f7223544e7831904ba0e4e12688e086f700fc20588f1004a239416188dd013623f409988d9058e233444b828d04760d6c47a817d04d607540eb88e9075618cc22c806c84fb00fc205802511ca0b0c46e88f10266236416388cd112e01e4146827d1186010c1bd88bb0717047410780e086f700fc20588f10136225c0b1801f00f20d6c47a86250d2609843dd87f309961f8c47981cf0f4e084447c435b807e102c23488f1112e15cc47b86c706b61f7c20e84cb11d2112c479435b807e102c2b988f70baa176c47c866111d10c6e1468107074602cc17587b911c2273c183c24d04b909f620588f10136225c0b1801f00f211a414682f505ce0c6c1cf88e101fa0934464825d06b61fd43f68b59151a376c24e827c85eb007c20581070296053c45d88f3041e00f421f84cb17090b9e076848d01d10b7646c88bf051a1b74268868905c62dcc3dd8107012a026416acb7911910b1e44b828d05b20afc5f388dd09a21a2404d80b702de05a400288f511a2376c2b98d9f0f8223dc47c8a870eae353a05bc89700f209843dd87f5002e00645ac88bb016e041c40842c5912e01e40d687bb02b605a460088d0835b225c00b80191176052c4084133881611a44788897051a0b3c16582b717ce233446e84d1003e026c0d680b900ea230c1968132835b1afc20587bd0f6e1f0454381ad11ea15cc47b83e5030e17644cf842d0b6d06b63428df0833f061c2ec81a48267022c1f180e90a0a147409a88f311921d644a240c1907e00245648c4a804b0094179828d007e102c44b813308ce23bc0cf81ad119a030445d821900360b1446882d111ea059c16e82d517ce0b1c2f2892911861f6c04280e9020e052413188f285bb225c46688f502ce0f4c17988d902fa0c2434b81db11fa18543178b0f0bc223e2168c2f308160cfc46182d111e605240de80e911fa021418488d885a3102c19f88c30ae623dc44b801b0432119c179854d025e10fc16888d902c60bd470488e10fb2298c584804d0096235446480a102620dea168c2bd010a148c07742c58816225c0d688cd00360864179830506160c3401e88d9118623f416a8085037a2f9c07480ef11e613543b381070a0a10fc41a40c18816119c47781ad119a225c179828d035e2344060857511ea0f6c1e98167058a23cc699815311d20cf401185e711f2086c21c81a90fb226246d683c708e22f9c58782d50c2a05f40ed42c588ce102c47781ad119a03041ed88f50aea06bc468889705e60a3416288c31836051446c817d067a1a5c0ed88f90c2a10f43b4899a858b225c1e9828d060e020428588d905aa2f9c2f2868b09aa1d9c51d40c1881606bc468889705e60a342b984df067e23dc47c88c30436175460d814511b203a418480c111fa019c0de822511e623546ca8185072506be17983050616236446180850a6d06b6179828d08160b7416882c517ce236446e82510d1e0c1c184830505ea230c47e88d111c206bc17788bb0dfe23fc3a781bd11e604bc0d641bd829234ba0d6c43f09aa33e4373419f807e102c099846711de225c012828d117e067c45d8129037a23340198219035a15d447a83db05ce23cc1c58be709d213d426d8cb711d113d6205889711ea059c23388ef07a6006403d8cdb0f7a25fc3eb8b6b0e4a06a447485cf05710e2e0b3812900a6179470742e78816225c47a816708ce23bc1e9857504320064094807b09ae)))) (q (q (ReplayFast.packedGroup 6 0x1afc13b88f70ae623d42f2868d00fe22ec15e87d30fb6273c5438b69099223cc0b588c3057e371a15ec897003606940d48181030607dc10e88d51b0623e203fc03f081601dc01288e505b62f9c16688d9051a0b5c46682c111ba225c0b1827711ee15cc47a868d0bca1afc12882bd02d634cc46188e9057e01fc01183cb04c2273c6ef42bd82a2179401f840b11e613245b4887916d6292c15e88f90ec610f4161c92b11aa08bc69a42bd82a2225c123806d00ce15bc21a8017070623a213bc6bf0816225c1f285d9030e09dc45d801b033e1f44588864d0c9218fc46a88ff19f623e213bc1870bb20f9435f840b112e09dc4798d330f4e23a447c84cd1b9a18fc2d14277830e17641f286bf0816132413b885511f109de0a885d9112e091c03680670ade10d400b88e91b96262c0cf426d8a12185c40b41c582be007c66d88a90f7a1f5c0e28c8884bb168c1fd413388ce1f0454389350dc9036e26780da814f1aec265852d003e0f9404d80a7133e003c6f940db9b6e02e2053c6bf030e067c1f287d1133e10b45884077804a0a3401f840b11ca22fc44b80a708ce23bc03d807711b2024406d82c305b20944466801f02c604cc12e88c3057e09b4237847109ae136c13088f311d21fcc426803b056e22ec2ba83db0c4109b646182d9119a058c00f82c311ba119c477807b051a09b415e8b730f7609dc084809502f2149215fc8d905e60bfc18888e111a20bac1d081d50ae2076215ec46711de01ec34b847b11ea0adc42688a90f7a048408482c701710ade01d80431176234411d8333192909b6146810707560e8c66782eb0f7223844e782ff060d0976205833501de03a4282851f020e052c09a88f31176232421f84d70a6a211a099c2d9119a058c00f82c311ba119c477807b051a23f4099869504c21fd413688c30a5209dc23784d709b61e8447988e90076010c45d88d10476055c12e427788ce23bc03d82610fea2d643dd8b731c56025c08388f311921e3c27485430ad109b6146807b04c21fd4136846f09ae136c3d088f311d2053c07483a90662234401e82b684db0a343dd8b73012a025c083826d1191036e233840b117e01dc04888d9112e23bc03d828d17ce1a3c06d88cd05c6007c0b182bd04ee230c15f87b909be273c17982ff04be2384125836305d50afe23388ef09ba0afc66f427789ba102c19a80ef01d2141428f8107029604d4479827700a50af644b8163003e119c477868f09ba01ec146824d0fea1fdc5ac8053057a230c15fce2b021223cc60a88c8857b041c44b846711de01ec07480eb07520e7c282852300e2209c46483c9022223a415bc8bb04bb115c036424d84be0984125813281b7102c23388ef17ce137403b88d9112e01ec14682bf04a2093415b88c304ba02de23388ef0d1e0af444b80b705e60bfc18888e111a20bac679836711ea232408480da857b137444b807b002e001c00c8021117623a4120881102ae01ac68f810711e610d447c850b0ec62dfa15bc40b066a06b407780e90a0a147c083814b026a23cc05e82779176232421f87c10a6a261c2a9424d857e237423388ef17ce1a3c26e889700f60a3447e8133049a09dc4618517016e004c0b488d1056e05bc47a42b797ce23bc2b988f70d7a17cc0f08d9f11f102de23388ef0d1e137444b807b16e602dc083812105a909de15f88dd051a0b1404a8097119204d4136c0e9073e03f2126c68f09ba225c03d8007000a06b413088c30b861fd203bc40b112e119c477807b051a0b3c16582b717ce233446e84dd003e01dc197826d118609344688da7057a23e447a85eb07a6059c345827704fa337c05c8e2b05ab0424163c09502f223ca13ec5eb0f7a1f043eb8c89150e06a433186ec84ef1a2c0b383d3051a041c1d7805303b21ef430a8c88849b007c26e807b02be010c13b88f70ae623d41e985e5109a1e543de88790fa6093213bc0b3033e11ec5b3426d8816225c23388ef059e2f9c03b832f0596233400f84dd056e237403d828d04ee23446d382bd11f223d42f583d302ce1a2c13e80e901da09b428281db105a1854417427d8816041c0a5814f026a22ec47988c9043a1d8c4db4277912e007c23388ef09ba01ec0af827711ee15cc47a83d30d16179413e80ed0a0a209c580882d0fb620bc0e2c1c5035109f6083814b07de22a213bc89702be007c23388ef09ba01ec35e85d90166067c23d87d90fb62d643d08a8700a602e401e86eb020e025404b88bb11920f4460f88f304d71d3447f40778596233400f84dd056e237403d828d11fa1a1c13588d1065609f447a827707a61794461851700ee28ec090811d0eae23cc45d87a711f109f62b9817711ee075435e85d903ee1ba44d8888c84ef0cac47e82cb119a007c03d828d11ea0f4c13b80e904da07540ed823d0c6509de083814f19c21424479426b8d0e007c26e807b02be02cc47b857311ea0f4c2f286250b1621243e087db10e6093605c81a504ee38a2059c6bd0bb2067c4d886e8814f00fc20588bf004a23944788469014e0bcc05988d9049a0b0c16c825102660b1c461831105fe234447082eb074209f40ec424d881623641798897117e0a345f384d1049a2334171801f02c609ac16388c306220bfc16a88d111c21f046d3836305da1bfc54388f911fe17ac35b8bc2858f102c466889711b2) (q (ReplayFast.packedGroup 6 0x18a446e837b001e058c0af8cdb11b223440838d30808300fc2058897117e0584466801f01662394478857311ee0f941f68469004a14b426580410e82029c5f386a113ea1be4378852f0902121c35988e9086e176c6e5880b16d6267c3de80991c56232465888c2814f0f9420586bb0bb21d643a688fd11fe369c67d88d111aa061432681b0808300fc2058161119a02cc47288bf0ae60fb447b846911e2225c01280a717ce1a843c689f50df214bc24084870081029e265852d003e0f9420586bb0bb2029c4c986eb11ba025404c887b11922d641b68e2b01fa04d44614161807e102c05988e5117e23c42b988f707ca11a4012816104c323cc6b180dd015e1e9c5f388e9119222ec35d85d70a7610ec5134161807e102c012889708d222fc05988e503a213ec468824313ee23c42b988f707ca1534130874104ee2f9c3508d050df21acc4ee88ad11920a0c083813f1176117c01a803d02c216641e04283877631cc1ba854884ef1d041f2840b0d761d3445688ff119233ec1ba88d50776041c09f81351176230c0fe834c84c3102c44b846903a227dc2b988f711e209845f386a10f1a1be4240848713ba01064748041020e0484136c0eb11850986296840b112e06d44748d1f11760064095843f09c50746039807900ea236430088c2836b10dc50240b3807e102c45f88f10ae623dc1f283ed08d2225c01280b311f218fc0da82af054a0a6415988cd11b223745f385f90d4a098447989df115e2a7c37c8e390d661d0447f86590a7209b447483d508962e4c3068917117610d400b86370252087c4e3804d04aa23540e88de484db14e431f83e50042133c21c85d31b862c8c405838d1585098601f840b11f215cc1f688f708d223c444b854d0a5a132c096843d0ed215644208b6b1b8623a40e6cb930836118a0dac03f081615cc47b80b311f218fc45f88f107ca0fb42348897004a06d45f386a1039a233400f821b0baa160c46e826111e6277c20688e9099e10e459187410ea61bcc36688fe84c317546ca843d0ed2155443541cd807e102c23488f9036a2f9c350857311ee18fc1f688f1112e00942fc81cd117604a410f826111e6277c37c86f50e821dd43598e1d11fe1b6c4748539167a2e4c464855d0ac6040414380fe84c300fc20588bb025223e40da8be70ae611a447888970a9a1da42318041172623a20e6c40b08d21a842b988f70c7e23c41f2841b11d2008426784390ba6370c4058b6b12921ef442082bb1186073447989df029a147437c86f501d61d043ba86b300e62c8c47f8c4b071e14e439741cd8ed212920dac03f081615cc47b88f1112e134435d87650ba21bac43c887b14962d640da88cd003e086c02889ad0576056c0b1815f0c2a230c46c855f11a106d601f840b0ae623dc2e8876511e21aec1f68469112e06d420b821511a102ce01f840b117e11a44788897004a02cc5f386a113ea297c479812d039a132c45d8019087e09841578299119a237427d824d11a223fc700875517f1098601f840b117e02cc5f381cd1176009423486a114be23cc4fa857307da23dc478889704c2234427d88cd0a5e086447485db0a61098621f8019025a102c01e821305062e8c1a688d90ec211320e6c03f0816009423486a114be23cc09689f50ae623dc47888970cc223a42678437039a0abc1528299119a236446e824502ea06cc0c588d50c9a093447f875506ae36f2126c6cd0ee61bc20e6c437099e008409686a1081615cc47b8041039a1d043aa81f7048a1bc447f88cd0d9a2ecc46e41cd8d42102c09680410e821d843aa86f90de223f447f84810c561c7c3998678816700fc20588bf0ae623dc23488f1112e0acc05988bb0252070c46884fb119a176410c834d1186073447980dd0a0e23a20e6c12905660c9c1798348838704a4159840b007a125c109827901c20d343ad807908c902ce01f840b0ae623dc47886bb117e0acc1f28469112e02cc46685d9038623cc06e845b00721434035806911a207dc0a6815f039a230a0e1c40b112e007c26882b30a5a04b46a58767177e21ec4648b59141e0aec66d8965118601cc2828a0681671aec26882b307ca102c44b8d1f048a23a401085d701662dac5e38435084210dc0368bbf11e6050446440b389a20acc3de88790576352c461836511e501fe3b184d50dd901de3b184d506a629746a7402580fe119c03b8025051a00fc20588e511de0b5c16d82cd0582225c4668be711b223740b180830d1e02cc47b857311ea05f42f283d3033e22ec00d82bd0fb21f4c3d089cf109200f4130861517e223420cfc40b112e0f4c2f2868f0106058c0a8819f11f2070c4798d3311d2008c26c8439078e138440687951092198c5db41c38ec6135413682bf147623f4461850516b5067e0a8889707a61794347808302c6091c3d3856f00ce01b447988e9002e10d426a84e1078e1d6440688fd139e1e546d38261176e070c46840b38d1e020c0b1840b058e23a413b88bb0036067c05987d309aa11bc4e7879511e60934130803b05e606f4461427788160544699827711e60b1447c42c78046136405942c58bb21d8c26a8483016607dc5534277848e1e9c03388f3002e09da15fc76309aa28f213bc4d5016501fe03b8025051a00fc20588e511e20b5c16d82cd0582225c23488cd17ce236446e825102c6) (ReplayFast.packedGroup 6 0x2f9c27e86a10bf2018437a86b301c223cc0b58a9f0eea230c47e88ff061e14e40b088bb043e048c70e416191ee00ac0a987e900ce23241158237021a23546f188d081c300fc20588e911f210e444b854d0a5a372c22e8b6b12762104432844f0cde041c09781f702c10366205857311ee174c21c863f088e13341538dc311b224ec0ba8865018f199c1a9861503ee0854056c1d711a1010620588e511e215cc47b83e508d2225c27d89f711a201043a0806117ce1d9c3ad84cd0bae23cc47e816b0a3618ac46180b305e2010c063406189fa251a020c40b11ca11a427d88d1092e27dc478857311ee0f9444b806117ce1aec26685d700820a9c14d88d911ba022435689e904e6093c05688f302d6230c1a080430a3618ac3c282f10166031e45d843b003a048c4a740b388b60362056c4cd081614b421b8dcb10162dac4cf8841012a16bc2ac88bb020e00ac0634061881627dc2b988f708d223c427e86a10df2297c37a877311e61acc47f86db0a5a131c21b80ad00c222ec0978ab11c010186565802b00c102b600b801d11762b2c030c2450316019c46a81071bc501061f2840b0d7613342eb8a050dd610ec2118879117616dc0c08aca801f00fc20588f10ae623dc1f28469112e009445f80b311ca010447c863f015a23342ea80e117ce1a84030874103be23a42678dc310162dac4c487bd0fb2003c154829d11b2237412688f3109e1acc3668b110cb206040c288d506d607d2126c7410d421d443ae88ff11fa1b3419786f10de6164c2438274801f133c44b801f0c5223741bd800f02c6057c2b38cdb11b2234404c8107065623241b683b883bf13e452386f880c300fc205846911e215cc47b88bf0166239402088f9015a23340708be70d42175431f83e507da00940e883d509f2291c5c9840d0df21bd4202843508c6018447987770d6614b4265854918e6232404c81150c25074601f840b112e22fc466801f11f223a401c84cf08722c8c0fb821d1176019c035815708b903862ea840b112e007c31f83e509a21aec15a80db10f2346c37588ff0ec623cc3cc88c90a76026425640db912e1f5c2db8181030e061446e88d506f630840af822311a102b601f840b0ae623dc02088f90c7e02cc47288bf11e20f942348897004a074405688f31ac62f9c26886bb0ba2036c15682a111b2237407088e9004210e46e1880b12762c444328181039a1d5c3a588fd11fe0ba43cc88c31bae23220e6cb230cce07dc30a8c2103ba06ce46a810383fe2342070c03f081611a405988e5015a23cc6b18be7117e036c15688d902ea1ab42b988f7008223e42e888f10d7618fc1f283ed112e00941ea860709e617f42028b370f3a212c45d8017086a022c30a88c30076047407087570e9623f447f8cf30f32234446482170a76012c4e240e18c7e199c57a886b0302298c70c81b281b700fc205857311ee010447c84690166239405688f31ac62f9c2e888f10d76009444b88bf03a2038447480210872281406d874b012a026447f81031191038601f840b0ae623dc47884690166239405688f31ac62f9c35d88bf09a2009444b81d1008223e41f683d50c0e13cc2fe8b37117610d40e687570e9623f447f8cf30f3223444648217007a044407041cd881615cc47b85d10c7e1bac20b887903ee085c52588d10cce05cc30a81d6815b00fc205857311ee010447c863f0166239445f88f107ca0fb423488970a9a14b4265843d015a2f9c2fc81cd11d2117401085d31b86202c5b5884103be1d043a8851311fe1acc366899f013623720efc4cb1646113c0fb81070256058603688ba815b058401f840b117e23c4265852d0a9a010447c80b311ca15cc47b83e507da11a444b82ad0d761d8c46c81df11d2370c4058b6b133e2104056844e83bf1ab41ea86070f3a121c0ae8405005e118a0b0c03f081622fc47884cb0a9a009444b8469016623940e8804111f215cc1f688f702c22f9c0e688e90042370c5b587bd189602e409581b1117507362b981cc82c310f420588f1099614b42b988f70c7e0f9423488970d7617443b184170dd6264c0fb8879013616dc41088dd0302077c16e4041807e102c05988e5117e23c42b988f707ca0fb42348897004a01040b088cd05520ad414e88d917ce2374356878d13ea1be4297824d14be1bc426288e911fe152447986b3086e176c29c8dcb1016267c04a809918a623220b0c03f081602cc47288bf11e215cc47b83e508d20094130803f0816009444b8469117e02cc47281d1048627dc02088f10ae623dc1f2854d0a5a132c0b0874104ba0a0c5f386a11a0a1be435989dd11d2008413b8dea85070ab43ac874d0542236447e88ff11ba0dbc3b84161807e102c45f88f1099614b42a680b311ca090c4fb80410ae623dc1f28469004a05845f386a10f1a341437c86b313ba23a421b825d0c2609de04a809b01322374464824d06da2c6a12ec54d007e102c45f8025020e045414188c8836323c404a809b013223746f788c882c3132c20584fb11a2090c4fb857311ee0f9415686bb0542236446e8175182e06ec0c0818b002e235432680dd1176347c47484370bae097206ec4cb025607f46664041807e102c05988e5117e23c42b988f707ca11a444b802502c2233400f804111e603743c887a711d222ec26785db004e2dac4c487bd0fb2))) (q (ReplayFast.packedGroup 6 0x70c6b0800f11a223cc3a0874f0472115433f865111fd009e026840b09f2388447f85390026193c4e24013881610d421f8d7f0f1623ca007c12908160acc0e18d6104f20d3446888f305e6230c11c81d90a3a0f8c3178a9b11b1003601f840b08d223c444b80250ae623dc1f683e5001e003401388f90c7e01845f384fd0d42035c47484390ba6036c3a086f90de617e42c9858d0d66233405680f30046202458887db1016068c0098bea81b700fc205802711f215cc47b846907da003c006806117ce035c47485d308721a8427e863f11e20f9401280e1119a036c3c78bfb0de6164c2c686b3015a2bdc079c181030e061446e88d50d9a0dac32c81f4815b07dc10880ac81b700fc205889711d2008c47c843911e611742638b2303ee087406d88ba81c3102c2b988f70ba610e423486a109fa18fc47883e5112e0e242fc8d6311761bd456e88f3003a1b6c2638c9f164623540fb818b1841035e35085730e22291c5c98bfb08c5018601f840b0ae623dc01388f90c7e003400788f107ca11a444b86bb0ba201843a087630eae23cc47e8155142a146c2b6843501ae23a423084cd178e0e2440588cd162203660c08187030a237446a822f1841035e0308741001e003401f840b004e23e43b188f302aa2854234875711fa146c2b4852b0ada10d43a588ff0f3223240b588c30ae623dc31f88f107ca225c06b8d33119a22ec00d821d0096042c4e34061807e102c2b988f7004e23e42e888f10d7618fc006800f07ca225c03088e9087213345028bc7101624ec58888650cce0d4c30a81f7033623341c488bb0167085c68788d080c300fc205857311ee009c47c85d111e21aec31f800d001e0f942348897004a035c466806111e605540b58d33118622ec01d801b088208743378af710d6061c0c28a6311ba235402b836b009628c44644061881628ac2e888f10d7618fc1f28469112e14b421e84c900c222ec00d821d002219bc155886b11b2283c42f8559014f0494461406182a200b406880cf0112025446c82ab1325009e006800f007e102c478857311ee0f94234802517322f9c35d80610e8202cc46685d901c223a426680a711e6055450a87a7117600dc01380d1019e2dac24680950ad214ac25640a78816225c01185d900821aec1f28437014e372c14f880b11ba036458840e1807e102c0078469001a2e645f3857311ee02cc46685d900c2010447886bb07ca0fb451583d51b4a17fc0ae840511e6143c21a80170a5a029c3a688bb053e23fc46e8cfb01b22354418804d103d02ce0308741007e102c2b988f7001a0104478800f08d22e645f386bb07ca225c012838901ae22ec474843b099a175c5e3880b12762c440c08c170b32357422f80af119214ec025881e80c300fc205857311ee003402088f1001e11a45cc8be70d760f9444b802500c223342ec80b311d2008c266801105560a7c46c88dd01121ab41c388d102be03644048b110fb6202c0d18caf178e07dc45d843501b7054403640d98302061446a8231184102ce01f840b00c223342b988f7001a0104478800f08d22e645f386bb07ca0fb444b802514560f546d285ff02ba1014479850f086a005c26488bb00220aac46c808910be1ab41c38495118623442828527024a0adc107883480c300fc205857311ee003402088f1001e11a45cc8be70d760f9444b80250712035c4fb8243117623a421d84cd0bae2f1c4058b6b162221e40c086e3182e16640ba88d90d12285c47e88dd0f0e2b1c610867908be197c0aa836f07750106205864d0c92235467d88fe8023176437580db10f10036007803f081615cc47b846911e2225c01288e50082233403088f9043600343a087650ea62f9c47f84fd0d421bcc0ef86cd11d2237401182970b05003601f840b008223342b988f700c223e42ea88e5043618fc00788f107ca0fb42348897004a02cc5f384fd0d42036447480e1004610e4479866f164a2c8c0b5886b10ca0efc0098011001a127446187cb14c625444188e090b4e061c46c88bb11ba02240a980cb092a027c282851b119223f408689a281b31a8427e803f081615cc47b88f90c7e225c01283d50e222e4c0ef88bb086a118c2b08ab9092a022446c40b38baa086c31f840b08d223c444b82b102c2111447488f302d634cc46188bb0036110453085a680c300fc2058041119a239400788f10ae623dc1f28469004a036447485db01e61d040598be713ea0182059c741081611a4478889705621d9c3ad84cd11e623f40b5851b118602cc45d82190876048c65c40f3807e102c02088cd0ae623dc06c88e90bb6239400788f107ca11a444b802502c22f9c27e86a113ea018437a8a5f0ee61acc47988ff0a9214b426384371b9619244058b6b1292267c420872f012a15641a280f3036b041446441618bb60f9420582b10d7613340da8a050dd623cc21a843b10f222ec67b815316d9036601f840b00822334472800f11e215cc47b83e507da11a444b802514560f546d285ff02ba23cc28784350a5a22ec10c812f01b22f9c35080610dea1dcc47f86db0a9219244e2804b009a232446a809f06fa041206cc2b10b5e0cec4204041807e102c472800f08d2009406b88e9008223e406c87410eca2f9c2fc806081b300fc2058469001e035c474857311ee23e42e9863f11e20f9444b802501b2) (q (ReplayFast.packedGroup 6 0x102c44b84cd01ae178c4668da9038e235445d804d08760074091803b137d02763a0876103c623f2013c7410816225c5158a1d004e23cc0b5809d08aa34cc0cd88c3119a22ec5f38da90062048c01d875b0e9e2354493840911fa23fc02680c10b9612242488961130606dc27f80cd027a1854317815b0a56025446488d106ee03e424b87dc804f1d9c0708be6802700fc205800f117e003447a857508d223c444b8025004e23340b3801311e605ac50a88c3013a23a42f3802301ae2f9c4fa8a5f03861a0c35280610b6a236206bc40b112e0ac42c285a0813b102c0b588c3112e059c50e8d33033622ec5f3801b0432179415885a712a60182009c40b112e059c04e8be709fa27d40e1801311d2179c1ef84c7086e008c5d880608027102c04e8be709fa27d40e1852d112e035c45d801b043204bc009816111fe03d446a804d0c9e26e424d89c483870a8c14b88d914fe237207ac653025e086444b801b02ce03d424e849f0386089c4688497007a26ac2bc8ab4838734e46c188dd030228220b0c77313a903d60978559174a21041a282e5030207d206bc4fd08b200b405dc40702c2102204ec52d0816225c0b385e5056216142d088e9013a22ec2d78c3d125102762058a1d14561164016856f0b4a08cc034840911a2235408381390922125c46480cd06ee013c04a8a74804f00fc205800f117e00342ba846911e2225c0128da913ee235404e8be709fa388447f85390c9e009c479816b033603040e388c311d222ec1ef843b003a013409189c6804f102c6d488d509fa388447f864f06ae14e44fb8897004e23a41ef84c7086e02ec45d801d025e081c5ce40bb805609145658067031e041c62a88dc804f102c6d488d50c9e0d5c4fb88971a3e22ec09782070026009c24d84a71295027601f840b001a15d46d488d5001e22fc47a846911e2225c012809d11e605ac46180bb11d20f2c1ef85e30182071c45d843b003a0134091895c818307dc10388bb0056116c03540bb807e102c00788bf08d205ac4618a15001a15d46d488d513ee23c401280311a3e115445d89270b7a081c02681230b9612440dc80cd01a208e404a813d11a2232424b853b06ee276204ec40b1b5223544fb8897099202ec45d8d1f0056091456588e900ce06040c785e302722374464829b069e027454740bb825e081c0268d60801f00fc205800d11ea15d423488f1112e009400788cd055e007c0b380bb11f2178410d80f503522f9c3ec87db10da03043a0875f0ea61da447e88ff11e61a7436489df0de5030620589310c2e23f434e80c111e6277c3c085ba818310f42aa40bb8816225c0b3801f055e02ec47484cf0bce0f2c1ef898d00c102ee2058a1d018202ec5f3819b01c223ca05dc741112e059c00f82af09a217943b3875b0e9e018447988fd11fe1f64279845512c2146c5ac81070aca02ec2a28099119103062058a1d112e007c15780d717ce066c479852d099604b406084a9083e229c05d419b8f1611546bf40c18816287444b801f055e14b4265812d033622ec10c8013174603042ac419b825a132c296840b143a11646bf877311fe070c46a83570c9e225c00f82af03360e6c40287fd16b2252405d84ab0e5d070e22c84f90466360c6d185cb0dea123c1ff419b83ee080446a8d390ca607c446e8345013620da06bc89702ce007c15784d10bca01843ec87db16b22a1c15d8b911b36230c46c8685089101866ee85f4801f00fc205800d0aea11a44788897004a003c24d84a90856107c1ef88e914da01846d48d1f11aa22ec0948019040e016c3d78ac916be0a9414c82b311b223740e58be6801f00fc205800d0aea11a44788025001e23e403088e901ae1d043b287530ed22f9c47f864111e5035e21c84cf0816225c47a83cb00420fd449d886516d621e42ef857501ae1fe447988d5031a066c5f385f9038607dc11081f39262186c46841c391ea15d46d181ef181a18ec3c086670c2e23f20cdc5df099e0acc2288b95132e22ec35b88dd03e623fa030c40b11f215d403087410eca1d4c0aecbe711fe13e44ea4061881629b447c88f50aea225c0308be709f20574479819b1176087c22081c310d62d4c47f8775074d070e20588f90882087c44b801902522d645318e0100ba016c4688009009a312c46a82a504422cfc46c419b89f200bc22b8409124e05862478ada82bb102c29684cb025a10f42ac884114961fe446a818d01b622ec00c821f137204de21887a881b700bc11581b880c3102c44b82b309a2018447980db117604a400c821f04f20d3417988c305ce147409b83e31192236404c83770096240434687a281b7102c017845700d201ac08381f7046e0b8424b88d080c31344159852d025a10f42ac82f7107e000c505863d1375003e01f840b001a23d42ba846911e2225c01289f7001e23a41f4806101b62f9c07088f313be297c710869d01e723fc3a488fc81c31d043b0875511fa23fc34e86c90de1036e1e584cf00420acc2f187670eb60fe447988fd16d6099c3de82bb1c2a0b7a030c40b112e003c47483cb004201845f380d711e6099c52f86830d4a1a7446c88fd02de14f206bc4cf0a5a04b421b88870ab1018626782b30bc60fe45b58879172e2e5446e86b30d6e063c6cc88fe801f102c6d488d513ee225c68f88bb0252081c026802717ce) (ReplayFast.packedGroup 6 0x11a40128027117600d421d83f516d6210443c805111f201d447980db020e047446182e706620cb446888d9007a374206dc40b0246036c46a85bf0b7224fa03ac52d19d5014612189f713e60c5c2e488dd1a0a01445f34027807e102c478800911d20f7c44b800d11ea0f2c45f84cf0042003c472857508d20094120801311e61e9c0ab88f90872177c1fa880b16d624ec4a4887910ca009c5f3805111ba063c04588d50c8e199c0e685811c7e2362028c2a1172d009e20589df0f1e17e428983a707761acc47f83450a72190c3974013807e102c478800911d20f7c44b800d11ea0f2c45f84cf0042003c472854d0a5a10dc1fa8b6b10821564083811504ba01b4464845d18e61dec2a44009807e102c45f800f11ca003447a857508d223c444b8025002623340b38027117600cc00488f90bc2087403a88f3026e2f9c15a8051094e128c35b86bf14e223fc46e88d506e638d209bc4f30bee1e3c0ef8c0d091e171c20240f789a20ad469b8b9480eb110429684cb0256156407a8840801300fc2058897001a23d400988cd02ce007c00788e50aea11a44788025143a0024479879109e611540cd8d2d0b7a2f9c46183bf09a20ad403a811d007622a2004c40b0a5a132c21f8009025623542ac82310ca633ec69c8d83107e07c447f88dd03021fec1a286c5053a026c13f4027807e102c44b800d11ea22fc00988cd02ce007c00788e50aea11a44788025004e23e42f0807911e6115c0ab806d03ee08ec468861b126221944a881a905520ad43b788d880f300fc205800d11ea178444b8167117e007c00788e50aea11a4478854d099603dc0838115024223244618c7305ce1524179832d066a0dd446c88fd01fa01e41548693012a1eea07bc43d099614b42058897003e1564420883f14962b2449588d5045e022c46e829d1a81022e0c88c20804f102c3d3824708b223cc677806d0a5a132c4618107027e01d44648099016a1edc3e089e1130e15645c6842511fa03e407b8787068a034c1db831d11c1004e01f840b001e239400688f50aea11a44788897004a29b400988f9004e23cc06b88bb0882036c083811d0222230c464851d01d60b9c3cc808b05e60cd419888ff11b223f4468864302de185c01e821718c619b206dc40b112e006409188d5045206346108da311ba337406d8be6824711041058647009a016c53587a881bb08a461040db89a2026c150887d172d035e017845716e9009e20584cb087a009c45d800902562354114818d184207bc51181ed11ba18ec47f834518a9009e536802f0482027444f8317102206e446a8be711ba04fc0c085dd0542026c547835d1191004e01f840b14da003c472800d0aea11a447882431b52347c46a88bb001223cc3c884f308aa362a004c40b112e0064026852d099604ac21f80dd0ab22344420883f12fe2b2402a8009007602d446180990662232409a82e6801f00fc205800d0aea11a4012800f117e004c47c80270e821d943af8753013f2f9c47e88ff09fa1b2434e86f2804f00fc205801311f2003c45f800d11ea15d423488f1112e009401388f302d6230c04f88e907960f7c21c85df01ae23340b3802304362fac592893b131218ec32387af10ca1f6446a85a7135a068c45d861b0302234411281ee81af10e4205816b118623d444b80d7020e043409188c911762e2c015806711aa07dc11b87f911a2218c0b6861b092e010c67340d7881623d42ef843907be225c1e5816b1186285406b84cd17ce17e406d88bb043e00744ae84311649036e2ba802b02a6280403380d1046e124c0bf879f1a29035e2ef84390796102c5e3893b10ca1fe446a80d7117600ac0a98ba681af087c5e9409f881611a40b588c3142a225c69988bb0882048c01d809f119a2b8c1588be70bee070a04fc40b112e34cc45d821f08d205ac461812301ea200c50a88f114da00c406b80db17ce0e741cc8377119204f450080cf11b2027c14788dc81eb11044bf8a4b026e2c2206dc21f08160d1c153829b11b2237454c809f012a232429d83770096276206bc49704de234446c81710112110a013c03f0816004c47c800f117e003447a846911e2225c296843d004e23a41ef85df098e372c5b58841089e154408381270177141419188c2804f00fc205801311f210f4478852d001e22fc00688f50aea11a444b80251456009c5f385f7017623340e1821b01ae22ec00d812f15c612142d880db0076210417988d9118630bc044833681af102c2fb81c3005a035c06d88d90d4a2a6450086f502721b4405440db8bc2102c1378394817700fc205800d0aea0094478846911ea003c45f801311f228ac0138be70bee153401880db08c602ea06dc40b0062035c2fb843d0a5a027446a86470ff221ac5258a0f1006156424d86e1119204e403380cf140208dc04f88d911a22374137828f16f5009e21e852d0816132401388cd01b6304c2d780d701c300b445d40db85621774420883f1496282c71689ac804f13242ee843d0a5a102c5368031004e035c6098841107e292c5058d5b0ff219bc4cb88ff11aa18ec46e818d06fe07d206bc107024e034404388c2813b063406d402783ee082455181b8802700fc205800f117e003447a857508d223c401280130e82009c474809d11e605ac46180d717ce27d452f8c0d0d3a1b2407940d787be))))) (q (q (q (ReplayFast.packedGroup 6 0xc445d846318f6249c20488d507ba171c2478a710dea17745f34013801200fc205800f11ca003447a857508d223c444b8025002623340b380bb11d20f2c01180f111e605540b58a150f4e230c45d8037007610ec06880b100e62682078c5e70816225c01183cb02ce14b421b84c7016220345b5884110f2026c2a888bb048e03c446c8d0917ce13f45f440f190be1f3c461851111f902ee01f840b00262334004800f11ca00342ba846911e2009450e80bb11e6055422a879112c205c406dc67f0cee08f431c40bb8816225c02888bb003628ac2ba852d087e02ec0fb8231047a2354468804d007a015c3d587b5130e026c24d84c9103a2f9c327878d13aa23fa05dc40b00a222ec21f8a1d145623d42ba889701762f9c3c68a8108d6077c4ea84531b46237424584930d3a23fc31c88d503060d7c078804d0406193c461812514b502ee21f852d0816225c00d84c90136210441f897f14162e4446c885f1186049401d89bd00aa080c02588d5192e232204dc5590aa2041c09280ba80a3091c2b74013801200fc205800f11ca003447a857508d223c444b80250712090c6d489f71176235400988e9003a009c479815502d628543c883bd0776230c1a2803b00a22f9c54084530c16172431c81d3182d014621d83df009a102c26685e3169e26fc405810b129223243cc88ff0a72193c35b872e804f00fc205800f11ca00241c488bb112e0094006857513ee004c474801d11e20f7c6d488d5009a090c47a854d0a5a10fc22f84c7169e202c40e863b0c9e19fc3bd88fe8027090c2348a2b00620c5c4f985cb1b25002601f840b001e239400688f50aea11a44788897004a22fc00480271176006400988f90882026c47484cf07960f7c2ef8051119a059c10e8b7d05520ad414e88d917ce2374368884f11e61d7409588fd17a61052028c7410816036c47980510279036e3a087630ea22f9c47f85f90d92144a04dc4410816225c00c807511e613cc04c8be70bba1d2c47f879911920444028804b119a059c10e82b50f662c22028c40b0e9623fc3cc88c9022217742208897003201440fb8229046a235446886470c3600f463c40998e82077c4ea813680a311042058897003213443ab874b11fa23fc3cc88c90a760264088804b00a223545a887ab0f5e278456480f912020d143b888d880a306341b981ec802700fc2058897117e009c45d801900121d0400788e5001a23d42ba846911e2009406d88e9006a133c1ef843b169e202c5b58989151a1ef43ec801311e6026c46681670bce01445f382b50b420af40fb820311ba022c46a409b8aea225c1218da913ee06e446a8317030217142e488dd0cf2341404d8ddb17ce236435f82a1155638c413f863911fe0d143b84013807e102c00688f5117e23c406d88e9099e225c01388bb003210ec1ef8b4f16d61ef44c483cb006a00243a0800f11ca15d423480250a9a04ac22f811d119a059c2f3801303ee08c44ae817f809a2352009c741112e004c33e8be70c2a27d4417867f0d06346208ec24313ee0f3206dc03f0816009c45d80090e8222fc00788e5001a23d42ba846911e2225c0128a1d01b623cc279819b08aa34b45f388c3023a05c433f81f704860d3415a88cc82e31154279854a81b7102c44b8019099610fc095815d17ce1d643a688fd11fe369c67d88d111aa05b401e81fd009a036c12188cd0bca0ad455a415d8e8213e40ef89d5027f1a7407bc8ff0e8e23f206dc12b00321d6400988fd0f7a369c4bf88d1007a0152013c009007e102c45f800f11ca003447a857508d223c444b8025004e23e403c88e90042133c1e583df0872177c1fa893b10ca036c479815701ee233401c8067047608bc46888d50c8e35c207bc157081601e44748741112e09041de83bb01ee04f65f389df0bf20e9c37c813791fe1a743a288fc81ef102c3ab874b11fa23fc197836f11b2126446e40db807e102c0128469001a15d400788e50012009c47c80790e8215343b187510eba11745f388ff11fa1b2434e86f30de212042fc803900d601a41d6823b0c6a1c8a03cc74100ea23cc279845702ae15b4245851b03be23f43ab8be680eb1d043b1875102b9009e0048741007e102c45f800f11ca003447a857508d223c444b80250f4e091c47984cb04ba009c466801f00ea23a401c83cb086e019c720814b027e2dac46188c90f7a28e203ac741143a11646bf867f17ce19441354027881623c43d388f3099614b41238469112e347c474802107960f7c21b83f510162dac3de801317ce34140d886b3133d004e48082830eb22364715844c801300fc20588bf001e239400688f50aea11a44788897004a00244748021099e0f2c1ef8027119a059c2f383f91276262443287d9002622ec21d807511f2074410e892b0c76190c0d188d511fe06041b981f480eb102c267889700420f2c1ef85e707f22dac420843b00ea23cc43c87bd0f2201445f382b5172203dc2d088d9020e083c69888d080a3102c4fa8a5f181a1a9435986d111b2107446e4013807e102c00488e9117e225c01088f1099e003447a83cb07be009c46685e707f224ec4328039001e239400988f900f210e449588f311aa055c50c4013807e102c00788e50f4e091c00988f2804f00fc20588f1001223a41ef8897001a23d41e588bf099e008400788e50aea) (q (ReplayFast.packedGroup 6 0x292c5ac808d119a0224474802108720f1a046c01f02ce2cca044c3e70ae6102c23388ef112e01ec536808911e6139c6df8017005e02f409488ba8113102c536843d050224b445d809d11a9001601f840b0012003447c846711de1374159889700f615d447b85d10c7e022445d800511d20f2421c840109ca085410d810711a206ac4664005807e102c44b800908ce23bc03d82b309ba003447c88f70ba218fc04488bb004a00144798087119a007c009821b15a502260948019043e110405e8c7d0cdd021e01f840b14da15d401285fd08ae00bc2cb859f00d201ac0cc89e7036e041c0a081f70456230c4688181119223541858355009e01de4eb839c800b102c47b863f0ba215d426e82b300f604b40e48047087a23343e08a6d017a005c0028075037607dc03b866f08ee21ac03cca0f033901d6205817302ea234446c8215004f0c14208400d8816119c47784dd0566225c006857311ea0f4c345800f11d200842f1825b0641003e233857307b6102c47783e7001e228c479400f881615cc47a82b3112e04b400788cd00a6098c3e0400f8816347c14088ba801b102c23388ef09ba0acc44b807b11ee003447483c90042035404688f316d61ef405e801304ce2332006c40b11ee15d423388ef09ba0acc44b807b001a23cc00788cd003e004c3e08d65150e058c0af8d4f11b2234434382d28027007c23388ef09ba0acc03d828500a5003e20588971a3e13ec13388bb12b22342006c40b11ee15d426e82b3112e01ec096800d119a176402980470f81003620588971a3e13ec45d805f11a1002601f840b004a11a4006857511ea003c472800900261d0401388f302aa285403a88f900f22f9c04c8087119a022423080370e11022620588f108d2285404c88e9112e0f2c21c8023016224ec4328741011223fc32187451ae2026e47e88d1066608ec50f408982aa1b2428086f301e2122c24983bb0ada018c0684087871217e42308d6e80f300fc205807511f20024234802711e605ac4618a15001e23940aa80130e82003447a857511e2225c01286dd0eae1d2c47e88ff0a361e642b68569119210d403c88e907d211841c488cd0c22021c1dd83b903ee0cbc2d082ab11b1021e1b9836f0e721cec0c940798e9623fc3ab88fd11ea17743a08575112e01e405388bb119a087401d810b02ce006c55a82ab053e236446e832f19a901d601f840b001211a401388f302d6230c50a800f11ca05540098741001a23d42ba88f1004a1e9c03a88e9010e03ec5f3408788161e9c45d8897003a10ec1ef83cb007613342f183f9127626243d787d9010e23546d482311a72233446e8167053e0af2043c40b0f4e22ec026805700aa07f408588d11192369c3cc88fd0e8623fa03ac171143a11544b080da804f004c3a08009007e102c006857508d2009401388f90ec61d443ae809e804f00fc205807511d2004c3a08009001e2394006857508d223c40128027010e2f9c27e89f515021be4364813e810f102c46688f5112e1d643a688fd11fe369c67d88d102f623540fc80870b4101d60098009007e102c00788e5001a23d42ba8469112e009403a815d11f22f9c01380510eb21d3446688bb11fa23fc0b385e5087e006c6d38cfb11a205ec46a803d03fa013402b87af12a206a4043c2ab11b202243558bf28027002401f840b001e239400688f50aea11a44788897004a004c47c808711d20f2c21c85df013623cc09b88cd004602c449d88651256235405d8be7015207dc11181f281531e3c0aa83bb1b46022c1b880a90a0102ee20585df087223c444b8023079602c449d8865125623545b58879142a055423484cd0176342408e88bb11b208bc04483bb0116032c1b880a8826f00fc2058009013623cc50a800f11ca055404388e9002623e400688f50aea11a447883891176118409b8c5b17cd04de2ef84390816225c1e5801d17d62dac43c83df099a04742b5856d0a56146c53888fd11aa2d540c680dd0d7e237208ec7890efa23f45ab88fe813700fc205800d11ea004c47c808711d2177c21c88f107be002400788e508d2225c2a6852d098e372c22e8b6b12762104432844f0136041c45d806d071208bc466892b11a9021e01f840b002623e4004800f11ca003447a857508d2225c0128a2b010e23cc0aa8d331176029c46681670bc2087405d8be70bee2fec3c786a50d3a11ac46c88fd11ba185c148893113fa0af205dc21d0bc2102c44b8167088211a40b588c3007605544788ded11b2022406580bb023a0ee43c4877d11fa1c0447f86170d0a0bb46ad88e110c60c0c37e870a823b102c478834501e223fc29c86430d6e222c6ad40f18f320dbc05440bb88160bcc197832b11fa234430b8589039d029e536803101a2124404484050b961c1a043c03f0816004c47c8009001e239400688f50aea11a447880250a9a14b421e80bb119a178404388bb08c608740538be70bee35fc3c1877711fa23fc2a48c6b0c8621ac4308a0f1292026c24d849d08661cbc0258345119204ec08040a7843a10f4296840b112e13246f6809b11b2210442f80a701e9021e2f0840b1456225c0a88b2f005a03445f38067010e02240fb823b045e230c46c88d111aa0c44155861b07b224aa05dc03f081623c4296854d001228ac00988f9001e239400688f50aea11a4012838914da) (ReplayFast.packedGroup 6 0x233403c805f80be2f9a03cc40b112e006c2ec832505a223440af8e0112a624a203bc02708aa00fc20585750bfe001469988bb001232a4464804b022e23dc5158467004a00c427d8a210806234425f859f0426033c0dd81b7029208b40c088c311aa0c2c326835500ed009e01f840b0aea00145158009004a009c466807905620a8c14b8be711b2237452389ca80f300fc205802500120014479805d004e233447b846711de225c03c88f90baa086c21e8d95079e21ac4328a4b11ba283c4a88a0b1006028c5898a45073606045f3834518cd01e601f840b004a002400288f300ba009c46688f70aea28ac23388ef112e17fc03c8be710ae23f404c88bb043210fc19d8803175a0e7416888d0813317fc233802d08b2288467f840280f31764023405d825e038404f40478816225c02387b50fb6201c03c88bb043210fc00d89290016017203cc56f0b4a07dc46881af0739009e01f840b11e623dc2ba8005145600242338025006229b401388f9013e026403c8be7014e00c46948a7b08ce2af40a28175115e33140db86d30456065a03cc43d0816119c47782a70536236446e8175014606ec06681f7010a0d4c461886b0a1601e204cc03f08160094004800511e600c404f88f7004e23e431f8a6d0aea28ac2338099014a029e2318d16814b00c46948a7b0816027c2338abd028a04e44578c87198a232435988ff03ee14d459e409f820e046c421809d8142232204cc03f0012119c20588f7004a0014479802711f207845f3843d006228ac47788970f62011c23e880711fa026445d8463043e2c24510839b009612fc25b83450369026620588f70aea225c04c88d10c62279a04cc40b035e104a013c40b14da00c42ba8a2b08ce23bc44b8d1f09f622ec468843f025e084c01e802701322f9c6948857179e29ec06688fd11fe01cc2848533185e210441e897f129a2c24566804b118604c44644099842604bc21f840b08ce23bc153829b11b223740ba80a3037603341168073010a2354461804d0a160c2c1344027881615d427d88d1042604bc21f846711de225c0138be710ae2f3c47e88ff0a120c34299839d142230ba013c12f081623dc23388ef09aa009c46c8175037606dc116819711aa028c05f80cd061602144614027860a06fa006c1751405001601f840b0012119c4778897004a22fc03d800517ce00342b986cf11ea0f4c01388e90042136c04c85cf0bf217c446688f9055e059c10d85ee8133136c01083d3081602644798c0d0f161e043ba88f911fa23fc21c85df0c2e190c48e409989b600841e9807b081604b421b8087054a236404688fd0d3e1bc43bf876b11f223fc2ef8940811b1a442848b7e810f10dc0108dc5017a109c17c4027807e102c0048467001a15cc1ed88f5117e00145f388ef112e01ec1f385f709da36fc00b8027119a00cc0b385b30c4223e447985e11c35009e01f840b001a22fc0028be70bee15cc00484ed08ce0f9c6df801707b62a5421a86cf004a1bdc47a802f117604a4013829911ba063c2e6863b0ce623e4231821f0aba1ea4261886b014a298c63788c8804f04a41f3840b0ae623d423388ef112e01ec14088f308aa157447c8a65043e03d43de400d807e102c45f800517ce002423388ef112e01ec012857511ee003447483d70792008426d83e1010e233415785db004e0fe44798b6b0f7a0a1405e408787c2102c23388ef09b6225c01083c9010e23e431f85d308722c8c48e8089843e085430a88bb13ce2342043c40b112e008423388ef079213ec4688087054a023446c89df02ea23cc615812d086e23f42848064810f102c2fc846711de136c01083c900f6009c47984e9153e297c13388fd0d061a8c18688d902d22dca013c12d086e0682006c03f081623dc2ba88bf000a2f9c0048897004a003446682af003e009c47c863f0baa086c04c88d1010e22ec01981290882128455c8a5311b20bcc63840878816225c47b88cd0aea009c47c809911a213b4523846711de0abc0e488f3153e23f410d8457010e022428182f3023e0c2417d88c311b223846aa86a302ee09c456282250dea092c46e88d50d66061c1a7827a81331754157815f09ed0226083811302f1021e27684c1097e1bd42cd8d78804f13b42058a4708ce23bc42b88fd01120abc03d812d09ae142466d894312c9003601f840b000a2f9c00484ed148e23dc2ba846711de225c03d8025001a23e431f808d004e23cc54f808711fa22ec0948019043e110404c847108da0274468817304aa0bcc1ce880312fe292c02d866d009a185446a822103ad0276700861f061a2bf204cc40b112e00640948c6d017a2344564825510022d32046c2a50532236467a88dc804f10f4205846711de135c096807b004e22ec00c80bd0f7a0b243e0402789da102c23388ef00f600bc013815b036e06ec1158237032e2344369816900eb22bc46c40278816119c4778075036e06ec0fb822b046e065c46886d3115e009c46c400d89da102c523846711de225c68f84fb11762344006808991e6017e22a878b14be1bdc2cd84bd07fd003600c81291c021ed44c387af1592084c03d840b09ae10fc02f89b7016a31dc2ac82991192025447f852b11ba0e040824005807e102c004846711de225c01282b309ba003447c80050ae623d434585dd155221e443d87d716d6))) (q (ReplayFast.packedGroup 6 0x18445d801d040e013402d87af0f6a24ec4c38b4f084e1562030c9f708ce23bc44b824500562b2c033818f0b92051446e88c3053602245f3868309e21bd2024c03f081600042b988f5112e002423388ef004e23a41e483d711ca00140128049195223241bb806111f210e42ef8075020e045c08688bb118601dc46681670046086c0d487d90fb6262443683f7085219ba03bc46711de00ac4ba8c5f010a234446c816d0c3606bc20740758872102c03b88bb00ea2334011821b090a307203ac40b02a600ac03381f704560e6c52888d480c3102c65488c906ee15cc47a889700ea041c08b88bb038e116c0368069119a0cf40fb801702ce179c4688061035e359a03ac40b195223241bb857311ea225c03a88cd02ce008c2f380610fae200c1cd820d0432234445d8153067901d620588971b52071c46a88bb0182013400e843b1b220e6a024c03f081600042b988f5004e23a447280050012119c4778897004a23cc02488f908ba027c4668075024e04bc461805d117501d6205889708ce23bc2b988f5013e233421b84d3079201d404c8be7117613c4367809c813f177c1e481670046182410d8b42813b225c2fc805d0dea230c34180888133177c21b801d043e0ff407a893b10821ebc70b405d80560172044c081198501d62ef83c90d1613844ad82bf002e007446188bb00bb05140344049881623cc23388ef00b223340248107025e22ec122802b00cd0166205857311ea225c1e481670046179c304898b00c1012620588f3086e119c47784d30ae623d444b83c91b5227dc46a804917ce13c436786f7179e1dfc47f88fd0a4631dc1ab808d130e01cc04088071186313c1cb4049886e102c44b84e108320162000c03f08160024233802707ae23a4472800511de225c012857511ee0fac02e80011952232402488f9013a233403a88bb022e026203ac4eb02a600ac06788450982237414d828f00ea2f9a024c40b1952232444b846711de0f240248be705621364466807f038e01e608b88ba8003102c47b83e10aea225c23388ef079223cc03c84d3086e2f9c15882a70bae233446c83f302ea203449d8865000223e431f80c6800323cc47b857511de0f244fb8d2111fa148c6a4800100e60204083826c80bb102c47b857508ce23bc44b805d17ce13c403c8ca91192012447c85d30872027446685f9153e23f40448107022e22ec491802b0356028c03388d111ba07dc0d7861f06a22ea2044c40b112e23dc04e88cd0872174c31f85750132022445d409d8ba6086c23a4099843e3872044c40b02a600ac0d5806711a207dc0d78a52809313c420588f70aea27d442b878b14be23f45e886f70d46237436584b911b223fc18486490a7e2bac0838117009215aa03cc40b11ee15d423388ef112e23cc269843700f223e431f85d31b8624ec4328d950cde199c04488cc80f3119c47788f309a613c447b8575112e0f244fa885711fa148c2848001020e049c08d88c3119203ac0508d3f10b201cc46c852b0d2a1544415883c8003142426983c90ab6019441e80170002008c001801d129a2b3446688bb118609142fd405d881623dc44b846711de0f2426c85d700ba23cc03c88f91b862dac43c86eb1a361af447f891511b901e6205889708ce23bc1e488f700ba23cc65488c90bae13641f08079020e045c45d81c708b60d2c03688cd11fe07dc11986b50a7e0d6467b864b11a901e6205889708ce23bc1e488f700ba23cc2eb84d907c215d403f88cd004601e41fc88bb16d60d2c43c8cbf11fd01fe20588f70aea225c27d81c711a222ec109803d003a10ec42d405d8bae102c23388ef09b20f8421b8aa507e62dac43c8d4f08ee25942a88107023614ac023c8591191009e01f840b11ca00140048467004a28ac013857307ce0f6c023805d00be2334158829717ce237452386cf152a2f7c0518dbf098600b42ae846280bf00c45368a8480bb119c2b983db07ce102c51588e511de225c50e8da504ae36fc1ff826511e622ec01884350cea19cc02e88cd04320ac414b8be711ba05846ba8d3911fe060446a804d06ae193c52d4047807e102c0048467004e15cc1ed83e7000a28ac012804711f201fc479805f17ce291c54a8dbf005a118a03fc40b0ae623d444b8ca91a66232445d8377022e01de10f80f51839017e205846711de15cc47a868b0bba0f9c02e843d09aa01fc43d8a0f18ee156447f852b0a6a1b5404e84c2808f119c2b983db081623d41f38a2b11de225c50e8da504ae36fc1ff88f3117600c421a805d119a011c5f3816117be23fc3bf86730a6623f46ba85090302155c1728840808f17940234027807e102c0028a2b0012119c44b80250aea23dc0138ca91a66232445d8117009601dc02f88f90c7e110410f8b090f6a21b41a9866f17ce17542d488cd138a00c429f8d29019a033c47f8149190e024a02fca2b0bfe017c2ff840b1a6622ec65488c90096045c15882a70536233446c88dd006213ec0ba807d11a206ec0db8149042608b40c088c311aa0c2c326835513ae0e6203bc03f081600140138d331176002465488c90096045c47b8575112e01dc47c863f0882087c58487b512fe21b440183530cde0e6c5f385d506aa0d4446688d511ba00c40c589c880ef00fc2058005004e34cc45d80091952232408b88f70aea28ac01285ff00ee) (q (ReplayFast.packedGroup 6 0x2dac3de84db0ae635dc47b8be70c7e07841f0890106a6247446c8615039a07740c581b28057136c38983fd11ee177c5334005807e102c004846711de225c45f807b0002009447984d7000a00ac45d8019087e04ac01788cd05520ad414e88d917ce2374369807711f208744db88c9013a04d46a688c280ef27d43c686f70de22774351869f11d223d447e83c9011900be01f840b11e622fc01280090002001401588bb0256225c00c846711de135c03d802f11f201e403b88c3013a23244db81f7042e23444f58331012203a204ec12b087e102c0248841107e25fc56480b5012a226c46a820b0133013402d40498816156463b852b009101de095843f0032135c03d840b0a1600ec41a896500e2082c41f8077119101e601f840b004a002423388ef000222fc4798005005600bc47c88bb025610fc44b801909ae01ec03c8135119214d44db855903ee085c105883f11a223545648331016a075404b817311ba15d40c780dc80f300fc20580250012119c4778001117e23cc002802b005e23e445d812b087e225c00c84d700f6230c0ac850b007620d44b281f7041620fc46a8ac906e202d40f681f1012a063432c8547020900be20588f3117e22ec095843f09ae225c03d8243005e23446cf8da711ea23f41e9808c805f102c45f88bb003223cc26b807b007a00bc03c85050a161424461808796b623f203cc40b025601c4464843f106a25940fe883f00ef2354564889b012a02d2017c40b11e622fc26b88bb025601c44648135005d01c621f85350096331a017c40b11e622fc45d812b087e135c46181590a1620d44b281fd107a23544a6837101c60bcc18a83b70f0e23f2015c40b08ce23bc26b8897004e00ac46682a9056a0a7446c8be711ba1b4c0178965020e0454464836d00e100be205846711de135c03d883d00ba23a452384ed0dea1a0c351882b07a623d2015c40b11de009c26b8897048200ac0838115102201b4464802f086a23a402e85510a5614cc024c10106ea23fa015c241081623bc01384d7112e259402e88e914da347c017804911f206e42ba88f507b610f42e5802a80bb21045b5883f09ae01ec20583c9004210dc38983fd104623dc2bd8a66804f14142858509118623f40a58b5a800b00fc20588bf0012119c47788f309ae225c03d8001004a00140838115024204ac46488c31176009c466801f00ba23e421e807911ee15cc47a81670bc2021403b848503521ef43ed80b910da02544958da111a9021620581f7045e06a446a87db10da24aa03cc40b01b201e202ec24700ba00e40334079881618fc21e85d500c207dc03bc2050422235446883710769018651b81a680bb11646774027807e102c4798005025622ec09088c3022a2324083800908ce23bc26b889700f6000401281ad04822044036802f086a117447489f70792009c47b857311ea13845f386cf0f1a390a013c40b08ce23bc389804110162dac4a487bd0172025460f80ff01fa23fc295834506da1cbc36188dc800b00fc205800908ce23bc47984d7112e01ec0008005119a336c3e0898712ca14142858509118623f419a80ed029604d445d88c9087e3232002c03f0816002423388ef11e6135c44b807b00020094013857311ea0f6c04388e914da0f9c00288f9087a00ac45d846300322a541ff80bd17ce12d425785dd026500ae44b83d3048200bc033860d02962f9c461868b01110016205889709ae01ec04388e907a6347c45d843f000a02344688da711f9009e26b840b112e01ec2ba88f7004e23a4536802b11f210f402488bb003202f43e089870ab61564282850b0a1214d446188fd11920cd409a80ec8093102c120802f123e019c0dd88d1029605d446188d90a16010c18880ab190100ae20588971b3e347c46880051175009e26b807b0792008421b81e8800b102c00c843f007a2e1405e81fd0f8223544c38cfb18ee23fa000c009007e102c01288e5000a009c4748001009201742758ca91192018447c8077020e045c08688bb118601e401588cd05460a5c46c88dd010a2d7203cc84512ea2374042828f11b101de205857311ea177c21c8ca911920ddc275889708ce23bc1e480791176054c03b88cd02ce008c10d82b105460a5c5f388d911ba1b3c5ae8073010a230c04c8dad08e22cac30b8b2711f9026610d8167081620345b5893b0f2a200c432804307321fe44d688d105e6235430a822503b101e621c801d043e012c4ae805b0852298203bc40b02a600ac03381f7045608dc46a88d10ff206bc525889c80c3102c65488c911ca119c4778075119a071c03c806080eb0ac414b8be711ba1e2c5e84061881615cc47a8897079223946d481c713ee235445d82650182013c00e843b0f16016c5f387af09b224ec190405d809200fc20580010ae623d444b800908ce23bc01388e907922394002802511e6134c21b807500c223e422e85df013222ec02e88cd0046182410d8b6b12762104432892080bb102c44b805d0056230c034806b0a16022409c81f70b02232429a8af880eb041c093812f0236230c45d88c9014236c425780cf1a7e00ac46c82a31199018621b840b08ce23bc269857311ea225c1e48061119a008c30482b105462dac5f388d9108213c436789f50dea1a7c2ad850911f9018621b840b08ce23bc269857311ea225c1e48da911aa) (ReplayFast.packedGroup 6 0xa433788e910d6139c5ac80bd14520aa45f3810f11b1014e20588970032119c477807b0f22016c02981070222232460a87990a8635b446e88ff0202025414e834506e202e446a87bd0406013432781831639016e23388ef098a137426d8be711d227d422a8a21097a3032029c7910816225c00c808f00a602ac04b87bd03ee08c44bf817f00b5014e23388ef112e15d447a80bf17ce0ad4029868b0bca2b5a05fc9f50d9e303204cc40b029e02fc4618d530f59025e3c8840b112e00642b988f701561ef43db897f151a02fc1dd809711aa080c04c4097868a33ec1b5837111fe237446486c3053a061c04b827e817f102c0a1814f119225ec46140ab8f22119c477889700f602f451482a917ce2364274885c811f1e4420588970032119c4778435087623a42738a21143a0f9c25e8c0d0aea23dc5f3808f056a014c6b2815f11a1029601f840b112e22fc01788bb00320014000800908ce23bc05581070222232460a87990a8635b446e88ff020212d426084bf068a0dc446a804d0c9e02fc47c865d0882082c06687bd014a13745f385f9199503363f58a4b03ce19bc0c081890b9e2a7205fc03f081622fc01788bb015604444648001020e0024002854302020dc460a88dd014e35b426084b5112e006423388ef004a090c4fb8791015e028c66e856b0ae62f9c22a88f509c223a2055c03f0816225c45f802f11760064002800908ce23bc03d8001004a02ac262846f09ba136c5f388e90bf21e3c66586f90d9e12f425c857514822a842ca859b0b3a23646428c2d086a23e405f8c9311a102fe10b803d02d22692055c03f0816225c45f802f11760064002800908ce23bc03d8001015607dc1218229046a23e446a88d10882013409180cb00b623d405387b50ae6237443688f71aee0d4c5f340ab807e102c44b88bf005e22ec00c80050002002405580bf11f2110406688d5009a082c323812300b623d43d787b50ae62b2443688f7014a19bc46e8d7703c1033647c88970032119c477807b013a237405380a50f7225344e780cb11a2031c47a8b3f11b209440b7869706320e4c12f40cb8032085c01e8b84818f33cc0b988fd03aa0bcc198832b1186236401d8517190102fe055803f0816225c45f802f117600640028001004a1e4401a83bd07761ef43db897f13c2252404280b111aa013402a803d017700ec4688331118502c61a2840b1b5233ec04e837111ee23fc46e88c9008214fc361872e810b00fc2058421084a028c0428371119102ae01f840b112e22fc01788bb00320014004846711de01ec0008143029e2324461804b007602a405e80a711ba027446a80a300aa1ed4436803511f2082c32381230cde23d42b98d7703c223da01ac03f0816002445f88971176006423388ef00f602f405388dd13ee02ac2ba83db062e00d42738455194102ae01f840b13ee002445f88971176006423388ef00f602f405388dd013a00946bb8be7120223640ba81bb006a139c22a80aa81470024233803f081610d4220843b11f223a44fb84e7014602ae3c8867f08ce15cc563865f0a823212054c40b112e053c461803b02862324025801908ce1ef43db897f13c226f402a8435088210ec21088f911d227dc273808511aa07f44688d9f014715d41ed8ca0810b33ec04e88ff11ba0d8404b80f8805f001401f840b117e0004004846711de225c01287a702ae23e404f802f014623342d6801f03ee08ec468815f00f2021415a829d17ce2374274878f0da635dc3798c0d11ea1a0c52383d30c3623a421c8b2a810b00fc20580010f4e23e403c8897047623440af8077010901e62ea807880ef00fc2058897047623440af87a711f208bc46a864703ee055c00484350872107c21288e909ce01dc46480ab0ae602a447b88dd01b209641ae8b3a8157225c0af846711de15d447a83db07a6178430d8621161e1a2c5f340a9807e102c46a88f9001215cc6bb88f70cb62f9c43a88390d6a23fa051c40b0f4e23e40ab88bf08ce23bc44b824101ae204403688e9002e10d41e4802b16d624ec3de88650146029446e809d11aa191c33787a90ba62a5a052c46711de225c03d80a70172025404b81788147119c47788bf0f4e23e406b88e902ae204400b824100da10d444b83c900562dac3de807b014a02e405388dd182a027446488d5021207fc05188c2814f0a841498be711b217e4274878f14822f5c66e40a584821e9c47c8157117e119c04a8d6d1192042404b88c311ba027446a81ff014723444f580911c7502760c580dc805f102c45f809f02ae00bc46685ad03ee08bc11d88d5013a234204fc15708ce23bc26284dd09b62f9c474878f08ae291c6c08c0c813b102c44b815f0f4e23e423388ef00f6027c04e82b5053a2f9c46e84e90f1e35dc36986f70de623d42e7868307a6186c595409f88161e9c47c815708ce23bc44b807b086a10e403688e903ee08bc11d84e711aa23440af809d056a0a745f388dd0f1e1b4c52386f6813b007c66d87bd0fae09640d4807991ee178453340778a8630cc1d28100805f102c3d388f902ae119c477889700f6090406b881100da23a400b84350792136c0158b6b12761ef443280b5012a35b4464809711ba00bc2ba88f5031e1b64045828b051223541b1864704a61ea459f8102805f102c23388ef112e0f24015893b10ca)))) (q (q (ReplayFast.packedGroup 6 0x254443681a30cde060431d864303ea0dcc47f4051843a102c03c88970036110431f866f10d62194531895100ae002c01e81a304b223440c0818711aa088c61088dc805b102c02388bb11f2110465488c9009613ac0aa846711de225c00a88e90792007401688f50bbe0ff45b5893b131221e43d780510216230c42f88d901061a5c672882511a214146034051881623d447c8441112e01540918b09007a00ec46a81f711a2230c04e8b3f0662237446c8a1f19222f9a016c441081615cc47b863f0ba60f8448e8b250c2a07dc059401588ce00c4536807d019e12fc38c805f0b3e15cc4284011807e102c0128009000200140018047117613ac0aa846711de225c00a88cd0036012401788e9006e211406788dd0982308c5f3802d053e23d42b988f700820f8435e8010805f1e442338455143a15ac56f84b7005d012600180010f22002400284eb02aa119c01f840b086a10ec2b58adf11d212dc50e802f985a0f6c2cb857300de2b5433b40158f22102c65488c9008e22ec025815508ce23bc44b8243005e0ef41dd804900a223a41e480530216230c42f833111b223440418169007a00543ca88950f5a02c402b806183fa2352029c89708ce23bc1e480530aea23d46d48d3b11aa2f9c1e3893b0f5e2c2402a81fd0175014e44b85731b3e23dc4688ca7007a2702028c03108aa3112024c40b086a10ec622803111d1011e205846711de225c1c48d330f4e233447488f9079217b4011843907fa24ec4c488650fb224ac46a822f000e15d447a808b11ba00b45f3878f15062f7a016c29f09c1001e2058d3311d21e9c47c8439112e0e2446680230bda15cc47b80d90c7e11d433382110c2a2344056815b0b2616740bb81a517f623641558be680070014000803f0816002423388ef004a23cc00188cd000e23e402880491176011c26a84d317ce23a4523802c8093041c2058079087a225c00d81250232087446188c910be028461d80fd11b2226c47f836d11aa190c46e818305220182023c03f0816002400288f300a2041c0238003119a0094000800711f201e421e846711de009c024855080a300fc2058003119a00940048001000a23cc00388f900f210f423388ef112e014426a84d308da2f9c4748a47005a22ec00d821d00a621ac337842d0862259c2ab4053941e298c2178556805b119c0a8802d13ca12fc6948a8480a300fc20588f3004a002400080050006001c47c843d119a225c02888bb003608744db88c90276028461d80fd113623fc1a2836d11aa190c46e804d0306296a028c03f0816000c46680250012000400288f3000e23e403c843d08ce23bc0a8802712ca01264208a4b0585001e20588cd08ce23bc00381070092131426a84d317ce23a46118051097222ec42c81191191012608380470816119c47780491176049408c88c31192217c0508c3b10b203f444d88d911fe12bc25c834506da23543278c2311ba080c026818317ce0a7c0f3868f14861b9a024c40b112e0144013824700da019c4748435002e0f242a8884116d618241944047881614ac29a8046800f102c466846711de225c00384c509aa11bc269846d08e62f9c4748d3b0f1a27d461180510aea1be436588bb148216742ca88ff087e006c46c8d010a66155c0b188d11a7a2102003c40b119a119c4778897000e22ec21f801b0092234411e8da711fa14244b2883d129a014c0ec81d50c5a05f447a885f07a61a4404488c280a70bcc19888c3010200ec07140078816225c0a88051004e091c036806711d2259421a8017079221040328b6b11ee18245334003807e102c47980050002002423388ef004a0e2445d843f00a623e423180070006041c0928119118623240508c3b10b203f444d88ff0a5612dc25c834506da235432e864311ba013410580cd108215442828509010d001e23388ef098a13542698be711d217e40188407081212f467e83da8007102c479805311f20e2445d843f08ce23bc44b80030092234411a800711ea2cfc1e988d901061a5c046808916fe23f44618505066a340a003c235081615cc27780c711ee23a43e48b6b1b85000e1c488bb11e6119c4778897002e001c001801d11d228ac5368407081212f425f83db0b2e167c2cd86f5019e06ec5f3814707660eb46a185250e4623f2029c40b071222ec23388ef005e01c40298107024a046446188c910be028461d885901fa226c46c88ff095e12e41a2836d11aa193c61188dd17ce0a5435c868f0dce2cb46dc407193ee119c47784c509aa134c5f388e91a761e3437b80310aea1304520847e80a7102c1c488bb087e119c4778897009223446cf8da70aea23d447e8d3b07a6023435780730106310c46c4049887e102c01e8071119204ec05080491136210446a897f10d100be4fb83891176119c44b8017003a384c4748a2b00520ae42ba402988ce05d42cf871908fd00160008009007e102c44b8025117e001401788bb00320294466803300a623e4220821d00f2016c01481070222232460a87990a86237447f8101053a190c1b880610306235202dc46711de131426e84db17ce23a43c78a47181a1be436788530b3615d2014c21d0882102c44b801908ce23bc03d80290aea23d407a81230f7a235405e8a29016a0a745f3809511ba1b3c4bc4029881601e423388ef112e01ec2b988f70c7e) (q (ReplayFast.packedGroup 6 0x24ba006c4370042135c03d882500ba2dac4b8400b820e045407f88c8800f225c1e984d700f61a2c3ac874d11fa23fc6d38cfb0ca2234446a816d000e233400f82b50bca07e40e281a90a9e20b43ec4007912e1d6447e8da711a205b43a688ff19f6235426b807b0e82090c4fb82830cf219fc30a8435000e1a2c44b83d3004e347c41688e90bc620ba002c7410816225c2b988f7000a2f9c4fa800b11fa244c42b400b8816119c47784d700f61d04284874711fe1b2c37b86f113ba1a0c47483c9004210dc6538b6b10490016205857311ee119c47784d7112e01ec3ac874d11fa23fc6d38cfb11a2235400288cd003e0ad42ec815f03f206a43ec8b59017a02e40838115012a307c464400588161d3447f8cfb11aa1d6447e8da711a218ac47784d7112e01ec3a082431aba0a0c21a8005000f22ec00c812b007a07f45c24005881627dc315857311ee23bc26b889700f6009c68f88e907ae0f2401080c9001a203446c868f1055000e0008741001200fc205802511ca000c00388f309d6001447c87650ebe1d4c5f388fd11fe150436586f30dee1a6c2fc8a470c1e16e439e8715181215940a98460800b0024001803f0816009400088e5000e23cc275874108ce23bc00780050aea0f6c05f83c517cd0016007803f0816000c00480250002239400388f3195223242758741000a004445d804b0016011420588e5119a01d465488c91176045c3a0846711de1d6c3a784d911fa23fc47485410025002e00388f31952232408b800509d6225c4fb84fb11a200f40058be7179e2a7c079400b89d61d0423388ef0eb61d3c26c88fd11fe23a42a0800a801f0024001803f0816009400088e5000e23cc275874108ce23bc44b800f0aea23d41ed80bf07a62f9c3ad874f11fa23fc1a585410daa194445d873f0e7a1bfc01688cd00ea059c2f28219003606a43ec898906420f0a016c40b195223241a588bb0096239408b889708ce23bc1e98da911aa0e14060891507ba0f9c474801d0bc6257a007c009000600fc20580250002239400388f309d61d04002800f002200b4022cbe713ea303454f86cb01e500b620588cd112e22ec00d88e51952232408b821900ea15cc47b874108ce23bc3ad874f0bb223f447f8541002623a41e4843b176e216a009c40b117623344728455143a01bc27f89810a3e19544618249067e0652008c03f0816009400088e50012000c00388f3000a116c1a5815311fe0704062400f8ae6102c65488c909d6119c4778897038e13ec45d88d1022e012c01e800f11d200c422a8a21097e12dc421800b09fe0524294400f8816225c1e4807e80170bc44fb803108aa102403784ff0cee167c11685050a3e18ec0db88d5118606041aa80810616038c3e181e6800f1d043b487670eaa23e45f388ff09e227d455d4003807e102c47280010e82002423388ef004a22fc00188f3000e23e43b2875f0ea62f9c47e88ff09d21b2c37986f70d361a7c2fc8a4711ea236446688e90436136c21c8164800f00fc20588bf00021d04004846711de009400384c509ba136c5f388e914be27d405f8c0d01ce15d2003c03f0816002423388ef112e22fc03d80010e82009400388cd055e007c0078573002223dc45d81290432336c66487bd11d225fc3eb8a1d137a0ce40058be70bb206a2007c40b112e007c23388ef0aea23d405f83d317ce003c00988e90f7a2dac190401188b600fc20580250012000400388cd0e82225c2b9800500222f9c4fa8c0d17fa19dc36580c28023102c47b845b003e1d0423388ef0e9e004c47f87bd16d6032447484e70022041c56f401188b60abc23388ef09ce01bc56f823f029a011446840078816119c477889700f61d0413389f7000e22ec00c8011017a1ef44bf8e0111a213ec11c8575017e36a45f388d5009a07ea008c299056623745f384e917a9001e4fb874108b609146a3867f000a15d405f865117ce1d3c47f40058c56165447e8a5f0eb62f9a001c40b08ce23bc44b807b11ca1d0409684d70ed21d9c3b0875511f22f9c47e88ff13ea1b2c37886f70d061a6c34f84b1095e27742ba88f504ca2364474865106f205bc010843700b235d451a87bd16e60c7c4668181031a0d143f58391085210ac0f388d4800300fc205800908ce23bc44b8025000200140018ca9119200442378471005a23e400388bb0096110402388cd00f2087402888f70ae623d40b380651656042c30d86171186234447e83310379011e01f80250816002400080050006004401688f9000e13ac0aa846711de0054474846109b22f9c3c783f1114215d2003c40b08ce23bc238846f112e0e2469988cd11d201e426c843917ce1e3c003857511ea2f7c0b385bf0b72011c46a82051656186c30b809a808f08bc0f740078816225c1c488cd1a6623a4011857311ee0f841fb893b131221943ec8006805b004401f840b000a00240018ca9119213ac000815508ce23bc3d3802f117623a4025804909b22f9c69d8891184623dc46e86b30d9601041f088ff0a7e0d844494011807e102c0028009000632a4464800108ce23bc44b8025008e22ec025801111f2110401688cd003601e410e805111ee15cc47a83d302ce019408588c310be23640be86971b2e2cac5f386150c362bfc4688cd103b501960b3821d081601e400d844102462c2446a87af0f6a) (ReplayFast.packedGroup 6 0x22ec01b88e90036211426c80c907c2237440586bd1ad5002e01f840b000a00240038ca9119213ac001815500021d040128389002a22ec474804b0876002c2ba800d11f211843a5856b0a8223fa006c46711de0554275801511d2136444b83891176007465488c90e82090c00783bd066a014c08588c2801700fc2058003000e0e2445d8025001200140aa84eb002a23a421d846711de136465488c90096225c00e80010e8215cc47b80c907c2202c49d87af001623e4230863f0ad614ac40e400b881615cc47b804b112e010427d881d11a214fc01e88ff00ae33ec0304007800a000c0008741007e102c004846711de225c01288bf000e15d447a83d30016233400f8167001a2f9c27480bf0d9e1bdc37988f90b9e291c34188e909b610e4015880d1092198c30b816511fa1a7c46c400d912e059c00f846711de0f4c03d84dd0d160ad42f2800d11f21d5c3a5827d11fa23fc51487991192044408488bb1186004619a83d0801b1e9c00788bb1b4e23441078b068017001c2ba8005000600240058ced17cd002e01f840b112e002423388ef000e23d41e988bf00f6001400180010e82009400888f90eae1d2c47e88ff0f322324005800d1176006422081110026234411a81d5077a056c04c401382da085c4d3400b8666002c4684011807e102c44b800908ce23bc00388f507a615d445f807b000a000c00087a7048636a445d88d501460064026800f1b4e23440b6803d03fa21da007c8fd0e8623fc2a08702800f00fc20588bf000a000c00087410012225c012857311ee001c47c800f17ce13a46bb88dd0022233400f829d002622ec0198441043a016c5d988e9148e35cc6064013807e102c45f8003001200140078be71aee2374000800711f20044466829d112e007c274857311ee1d04233802502ae027c2d681f700ee2ecc4748a4708ae303455084b91909004627485f90966332c47e86cb0e8a23fa007c03f0816001c47c800908ce23bc44b88bf00f6001400180010e9623fc3cc88c9001e233400f801111761104088804b043a0d0c5144011807e102c45f8007001e233415a8897003e0014001800111f21d2c47f8799119215cc47b85d10012119c47784dd00f6055c06c85ad03ee08bc0d3865b0fb220e45ac8ad111b9003e01f840b000a000c00088f90e9623fc3cc88c90eae23f4004846711de13742b9889700f61d040128cf311a2002c00688bb0882044406580a711ba027432d8838801b055c12083bc8017225c19a832f063a230c46c8253055a05a405b4007807e102c2b988f70012119c4778897117e01ec002800300021d0401287a7117600640038be709d2297c4fa86f7153e29042ce859b0b2a12f425c88d91a0230b464288d111d210d401e81690792136c4d08ca6800f00fc2058897117e000c00287a7117600642b988f70012119c477807b0002137400388cd056a176400588ff0e861ad447e8da711a2057c01e820f035230a43ed847b1a15002e44b87a7117600642b988f719f61e6446a88c9030a080c08881a7126e02aa003c03f0816225c45f8003000a1e9c45d80190ae600043a08009004a090c27d80af11a2232401e8111009600d43de87b7015225fc4f083bb010a0152002c00300021d0401f840b0012119c4778897004a23cc00288f90ec61d443ae8be711fe23f4365800709e21bdc37985cf0bf2291c341869b0d3e233447488f502fa059c1e480230c1220344c4884919ca185469288d0800f00fc20588f30002001447c876317ce00243a888ff0d961d7447e843d00061d0423388ef112e009445f807b09ae001c2ba88f507a6003c466801f02ce003445d812b043a269401e803b11a2230c199800b148e16fc474802b16ee2dac14e87bd11ba02d41b780950515002e20588bf08ce225c378800b0d3e1414497400d807e102c44b8025001200043a08003000a23e4479876317ce1d4447f875d11fa22fc00388f50aea003c4668167003e119c47783d300f61b2c21e80270016291c474845d007200ac0358069101a08ec0a5879511a2010c461400b8816119c47786f70de212d425789dd0d06002c00688e8801f102c44b846711de23d41e988bf0d9617e41d386f1096a12bc4ee86830d3e002c474800d0122141428588c319a203ba003c6cb11e6119c477857309661a6c47b88cd0de61bc425a84af13ba164c2c6800b11d202b466482a9053a236446e832f06de1c8c13a80e50771001601f840b11e6000c00087410012119c4778897004a0014003857511ea34ec1e98be709aa1d643a688fd11fe369c61d8cfb0ca2234446488d502da14d400788cd03f2004445d843f003600f408c8d45134a1ed423c8b708023102c3e788d90556067a007c57508ce0e2412189f70cfe117c1f3805e800f00fc012840b0012000400188f3000a001c5f384f113ea308c55086cb01ed001e01f840b0ae623dc01280090002000c47980050e82225c3ac874d11fa23fc6d3862b187633ec46888c911aa013c00388cd0bb2057c0fc8185001e22ec21f801b023225546a2400f82a2091c3e78067077a0eec46c8017063a0d1415581e511c1001e1c489f71aba2f6c22f80310052384a002c7410816119c4778897117e00142ba88f507a6001c5f389f50d9e1bdc37884b5095e277434188e900160034282850b0a12230c47e8cd10d3e))) (q (ReplayFast.packedGroup 4 0x363c38e8093143e018c4ba401388ce23f4358874510be23fc29489ee801f009401f840b001200043a08003000a001c0058be7001a13ac0aa84671142283400788f900261b2c25c84c111fe36343a288fd153e363c5238093006e0cbc0318a1e8027163c606400f8f4e00bc01b400d89d605541c483f1002a17e42ba8bfb17aa22842ce859508c2305c1218197077607ac33c400b807e102c0028009000e32a446484eb00060554000874108ce23bc44b800b119a003447a83d30d16059c2f2800f11f21d5c3a588fd11fe27bc2a085050a3e15ac46184350102004c4748d331176006c10e803b02162692009c02309b2335a007c03f0816002c466800d11ea17942ba80050012001c65488c909d6000c0aa800108ce23bc44b80250f4e003c01788bb1b4e23a401b804b11a2136421d8845041e1f5414f88dc801b00fc205800b119a0014004800719522324275800302aa00043a0846711de225c012857311ee003447c863f0eae1d2c47e88ff13de1504282851f0ad6230c21a8081056e004c45d801b0096087408580570f5a253407180df05e6034c1dc836911c1004e2ec840b112e34cc06c88e90792008c26c80c907c220344058b110dbe20aa006c03f0816002c46685d90012001400384eb0006055423388ef112e00943d38041005e) (q (ReplayFast.packedGroup 1 0x2c5f3800d001e15d469d8c0515fe23e45238013002200dc23089e5097615aa008c69f08ce005425d8d8d0022024a00ac69f09d6055423385690ad6) (ReplayFast.packedGroup 0 0x12803f08160024000874100060014003815509d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45821 : (runProg 6 (evenMask 217) (s45821,get4 s45821 0) p45821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1912 := (m.upC 36 1 [37, 4] (by decide))
  have Z1916 := (m.upC 36 1 [38, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3901 := (m.shareC 4 1 16 0 (by decide))
  have Z3913 := (m.shareC 4 1 56 0 (by decide))
  have Z3967 := (m.outerC [1, 2, 37] (by decide))
  have Z3968 := (m.outerC [1, 2, 38] (by decide))
  have Z3990 := (m.outerC [1, 7, 38] (by decide))
  have Z4031 := (m.outerC [1, 13, 38] (by decide))
  have Z4050 := (m.outerC [1, 14, 38] (by decide))
  have Z4068 := (m.outerC [1, 19, 38] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4101 := (m.outerC [1, 22, 38] (by decide))
  have Z4116 := (m.outerC [1, 25, 38] (by decide))
  have Z4143 := (m.outerC [1, 28, 38] (by decide))
  have Z4155 := (m.outerC [1, 31, 38] (by decide))
  have Z4166 := (m.outerC [1, 35, 38] (by decide))
  have Z4176 := (m.outerC [1, 37, 38] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4193 := (m.outerC [1, 38, 61] (by decide))
  have Z4194 := (m.outerC [1, 38, 62] (by decide))
  have Z4242 := (m.outerC [2, 7, 37] (by decide))
  have Z4243 := (m.outerC [2, 7, 38] (by decide))
  have Z4263 := (m.outerC [2, 11, 37] (by decide))
  have Z4264 := (m.outerC [2, 11, 38] (by decide))
  have Z4283 := (m.outerC [2, 13, 37] (by decide))
  have Z4284 := (m.outerC [2, 13, 38] (by decide))
  have Z4289 := (m.outerC [2, 13, 50] (by decide))
  have Z4302 := (m.outerC [2, 14, 37] (by decide))
  have Z4303 := (m.outerC [2, 14, 38] (by decide))
  have Z4320 := (m.outerC [2, 19, 37] (by decide))
  have Z4321 := (m.outerC [2, 19, 38] (by decide))
  have Z4337 := (m.outerC [2, 21, 37] (by decide))
  have Z4338 := (m.outerC [2, 21, 38] (by decide))
  have Z4353 := (m.outerC [2, 22, 37] (by decide))
  have Z4354 := (m.outerC [2, 22, 38] (by decide))
  have Z4368 := (m.outerC [2, 25, 37] (by decide))
  have Z4369 := (m.outerC [2, 25, 38] (by decide))
  have Z4382 := (m.outerC [2, 26, 37] (by decide))
  have Z4383 := (m.outerC [2, 26, 38] (by decide))
  have Z4395 := (m.outerC [2, 28, 37] (by decide))
  have Z4396 := (m.outerC [2, 28, 38] (by decide))
  have Z4407 := (m.outerC [2, 31, 37] (by decide))
  have Z4408 := (m.outerC [2, 31, 38] (by decide))
  have Z4418 := (m.outerC [2, 35, 37] (by decide))
  have Z4419 := (m.outerC [2, 35, 38] (by decide))
  have Z4429 := (m.outerC [2, 37, 38] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4432 := (m.outerC [2, 37, 47] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4434 := (m.outerC [2, 37, 50] (by decide))
  have Z4435 := (m.outerC [2, 37, 55] (by decide))
  have Z4436 := (m.outerC [2, 37, 59] (by decide))
  have Z4437 := (m.outerC [2, 37, 61] (by decide))
  have Z4438 := (m.outerC [2, 37, 62] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4441 := (m.outerC [2, 38, 47] (by decide))
  have Z4442 := (m.outerC [2, 38, 49] (by decide))
  have Z4443 := (m.outerC [2, 38, 50] (by decide))
  have Z4444 := (m.outerC [2, 38, 55] (by decide))
  have Z4445 := (m.outerC [2, 38, 59] (by decide))
  have Z4446 := (m.outerC [2, 38, 61] (by decide))
  have Z4447 := (m.outerC [2, 38, 62] (by decide))
  have Z4671 := (m.outerC [7, 38, 42] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z5397 := (m.outerC [19, 38, 49] (by decide))
  have Z5699 := (m.outerC [25, 26, 38] (by decide))
  have Z6035 := (m.outerC [35, 37, 38] (by decide))
  have Z6046 := (m.outerC [35, 38, 42] (by decide))
  have Z6048 := (m.outerC [35, 38, 49] (by decide))
  have Z6049 := (m.outerC [35, 38, 50] (by decide))
  have Z6091 := (m.outerC [37, 38, 42] (by decide))
  have Z6143 := (m.outerC [38, 42, 47] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  intro h3 h5 h9 h45 h53 h69 h73 h81 h109 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u33 := Z3893
  have u97 := Z3894
  have u17 := (R u69 Z3901 69)
  have u57 := (R u69 Z3913 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u85 := (R u101 (R u69 (R u65 Z239 65) 69) 101)
  have good : Claims4 f s45821 := ⟨⟨⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1206,Z1885,Z2667⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,Z1387,(R u105 Z2144 105),Z2892⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R (R (R Z4439 u3 3) u67 67) u103 103),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,Z1526,Z2268,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨Z936,Z1617,(R u49 Z2527 49),Z3302⟩⟩,⟨⟨⟨Z156,Z3680,Z156,Z156⟩,Z1228,(R u37 Z1979 37),Z2750⟩,⟨⟨Z545,(R (R Z4068 u66 66) u103 103),Z545,Z545⟩,Z1423,(R u41 Z2181 41),Z2986⟩,⟨⟨Z790,(R Z6049 u103 103),Z790,Z790⟩,Z1551,Z2374,Z3207⟩,⟨Z1011,Z1656,Z2574,Z3336⟩⟩,⟨⟨⟨Z263,Z3761,Z263,Z263⟩,Z1244,Z2040,Z2794⟩,⟨⟨Z605,(R (R (R Z4264 u3 3) u67 67) u103 103),Z605,Z605⟩,Z1445,(R u105 Z2212 105),Z3016⟩,⟨Z812,Z1569,Z2414,Z3264⟩,⟨Z1108,Z1742,(R u113 Z2612 113),Z3439⟩⟩,⟨⟨⟨Z397,Z3826,Z397,Z397⟩,Z1333,(R (R Z2079 u102 102) u103 103),Z2840⟩,⟨⟨Z695,(R (R (R Z4395 u3 3) u67 67) u102 102),Z695,Z695⟩,Z1461,Z2241,Z3065⟩,⟨Z896,Z1591,Z2475,Z3280⟩,⟨Z1161,Z1790,Z2641,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1210,Z1889,Z2671⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,Z1410,(R u105 Z2148 105),Z2959⟩,⟨⟨Z778,(R (R (R Z4443 u3 3) u67 67) u103 103),Z778,Z778⟩,Z1532,Z2341,Z3170⟩,⟨Z954,Z1624,(R u49 Z2531 49),Z3306⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,Z1232,(R u37 Z1989 37),Z2754⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z4143 u66 66) u103 103),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1427,(R u41 Z2185 41),Z2990⟩,⟨⟨Z794,(R Z6146 u103 103),Z794,Z794⟩,Z1555,(R (R Z2380 u102 102) u109 109),Z3233⟩,⟨Z1015,Z1662,(R u49 Z2578 49),Z3341⟩⟩,⟨⟨⟨Z308,Z3771,Z308,Z308⟩,Z1248,Z2044,Z2804⟩,⟨⟨Z613,(R (R (R Z4302 u3 3) u67 67) u102 102),Z613,Z613⟩,Z1449,Z2229,Z3030⟩,⟨Z816,Z1574,(R (R Z2429 u103 103) u109 109),Z3268⟩,⟨Z1117,Z1746,(R u113 Z2616 113),Z3455⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3830,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,Z1343,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2862⟩,⟨⟨(R (R Z718 u70 70) u77 77),(R (R (R Z4418 u3 3) u67 67) u102 102),(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,Z1480,Z2255,Z3076⟩,⟨Z900,Z1602,Z2484,Z3284⟩,⟨Z1183,(R (R (R Z1832 u67 67) u97 97) u103 103),Z2645,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1214,(R u37 Z1927 37),Z2679⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3884,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1415,(R u105 Z2152 105),Z2963⟩,⟨⟨Z782,(R (R (R Z4447 u3 3) u67 67) u103 103),Z782,Z782⟩,Z1536,Z2345,Z3186⟩,⟨Z980,Z1640,(R u113 Z2551 113),Z3310⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,Z1236,(R u37 Z1993 37),Z2778⟩,⟨⟨Z584,(R (R Z4187 u66 66) u103 103),Z584,Z584⟩,Z1431,(R u105 Z2198 105),(R Z2997 u121 121)⟩,⟨Z804,Z1559,Z2389,Z3241⟩,⟨Z1036,Z1670,(R u49 Z2589 49),Z3395⟩⟩,⟨⟨⟨Z353,Z3782,Z353,Z353⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2049,Z2818⟩,⟨⟨Z617,(R (R (R Z4337 u3 3) u67 67) u102 102),Z617,Z617⟩,Z1453,Z2233,Z3034⟩,⟨Z820,Z1578,Z2456,Z3272⟩,⟨Z1136,Z1750,Z2633,Z3508⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3858,(R Z405 u70 70),(R Z405 u70 70)⟩,Z1355,(R u41 Z2120 41),Z2866⟩,⟨⟨(R Z723 u70 70),(R (R (R Z4431 u3 3) u67 67) u102 102),(R Z723 u70 70),(R Z723 u70 70)⟩,(R (R Z1518 u77 77) u85 85),Z2259,Z3100⟩,⟨Z920,Z1606,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57),Z3294⟩,⟨(R (R Z1198 u71 71) u85 85),Z1857,Z2659,Z3566⟩⟩⟩,⟨⟨⟨⟨Z152,Z3674,Z152,Z152⟩,Z1218,(R u37 Z1933 37),Z2746⟩,⟨⟨Z519,(R (R (R (R Z3968 u3 3) u66 66) u67 67) u103 103),Z519,Z519⟩,Z1419,(R u41 Z2171 41),(R Z2971 u57 57)⟩,⟨⟨Z786,(R Z5699 u103 103),Z786,Z786⟩,Z1547,Z2349,Z3198⟩,⟨Z989,Z1649,(R u113 Z2555 113),Z3332⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3721,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1240,Z2036,(R (R Z2785 u102 102) u117 117)⟩,⟨⟨Z589,(R (R Z4194 u66 66) u103 103),Z589,Z589⟩,Z1441,(R u105 Z2208 105),Z3006⟩,⟨Z808,Z1563,Z2399,Z3256⟩,⟨Z1040,Z1674,(R u113 Z2602 113),Z3433⟩⟩,⟨⟨⟨Z377,Z3789,Z377,Z377⟩,Z1323,Z2075,(R (R Z2834 u103 103) u117 117)⟩,⟨⟨Z690,(R (R (R Z4368 u3 3) u67 67) u102 102),Z690,Z690⟩,Z1457,Z2237,Z3045⟩,⟨Z825,Z1582,Z2460,Z3276⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R (R Z1780 u66 66) u97 97) u102 102),Z2637,Z3514⟩⟩,⟨⟨⟨Z473,Z3862,Z473,Z473⟩,Z1381,(R u41 Z2124 41),Z2888⟩,⟨⟨Z749,(R (R (R Z4435 u3 3) u67 67) u102 102),Z749,Z749⟩,Z1522,Z2263,Z3104⟩,⟨(R (R Z930 u66 66) u81 81),Z1611,(R u49 Z2523 49),Z3298⟩,⟨Z1202,Z1861,Z2663,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1207,Z1886,Z2668⟩,⟨⟨Z479,Z3876,Z479,Z479⟩,Z1401,(R u105 Z2145 105),Z2946⟩,⟨⟨(R Z775 u71 71),(R (R (R Z4440 u3 3) u67 67) u103 103),(R Z775 u71 71),(R Z775 u71 71)⟩,Z1529,Z2274,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z941,Z1618,(R u49 Z2528 49),Z3303⟩⟩,⟨⟨⟨Z157,Z3683,Z157,Z157⟩,Z1229,(R u37 Z1980 37),Z2751⟩,⟨⟨Z548,(R (R Z4085 u66 66) u103 103),Z548,Z548⟩,Z1424,(R u41 Z2182 41),Z2987⟩,⟨⟨Z791,(R (R Z6091 u102 102) u103 103),Z791,Z791⟩,Z1552,(R (R Z2376 u102 102) u109 109),Z3210⟩,⟨Z1012,Z1657,Z2575,Z3337⟩⟩,⟨⟨⟨Z264,Z3762,Z264,Z264⟩,Z1245,Z2041,Z2795⟩,⟨⟨Z608,(R (R (R Z4283 u3 3) u67 67) u102 102),Z608,Z608⟩,Z1446,Z2221,Z3017⟩,⟨Z813,Z1570,Z2415,Z3265⟩,⟨Z1109,Z1743,(R u113 Z2613 113),Z3451⟩⟩,⟨⟨⟨Z398,Z3827,Z398,Z398⟩,Z1336,(R (R Z2080 u102 102) u103 103),Z2855⟩,⟨⟨Z697,(R (R (R Z4396 u3 3) u67 67) u103 103),Z697,Z697⟩,Z1463,Z2242,Z3073⟩,⟨Z897,Z1599,Z2481,Z3281⟩,⟨Z1163,Z1792,Z2642,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3652,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1211,(R u37 Z1892 37),Z2672⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,Z1411,(R u105 Z2149 105),Z2960⟩,⟨⟨Z779,(R (R (R Z4444 u3 3) u67 67) u103 103),Z779,Z779⟩,Z1533,Z2342,Z3180⟩,⟨Z967,Z1625,Z2548,Z3307⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,Z1233,(R u37 Z1990 37),Z2771⟩,⟨⟨Z565,(R (R Z4155 u66 66) u103 103),Z565,Z565⟩,Z1428,(R u41 Z2186 41),Z2991⟩,⟨Z795,Z1556,Z2382,Z3234⟩,⟨Z1017,Z1663,(R u49 Z2579 49),Z3392⟩⟩,⟨⟨⟨Z309,Z3776,Z309,Z309⟩,Z1254,Z2045,Z2805⟩,⟨⟨Z614,(R (R (R Z4303 u3 3) u67 67) u103 103),Z614,Z614⟩,Z1450,Z2230,Z3031⟩,⟨Z817,Z1575,(R (R Z2434 u103 103) u109 109),Z3269⟩,⟨Z1118,Z1747,(R u113 Z2617 113),Z3456⟩⟩,⟨⟨⟨(R (R Z402 u70 70) u71 71),Z3831,(R (R Z402 u70 70) u71 71),(R (R Z402 u70 70) u71 71)⟩,Z1345,Z2117,Z2863⟩,⟨⟨(R (R Z719 u70 70) u77 77),(R (R (R Z4419 u3 3) u67 67) u103 103),(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,(R (R Z1513 u77 77) u85 85),Z2256,Z3077⟩,⟨Z901,Z1603,Z2486,Z3291⟩,⟨Z1192,(R (R (R Z1833 u67 67) u97 97) u103 103),Z2646,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3658,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R u37 Z1928 37),Z2680⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3885,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1416,(R u105 Z2153 105),Z2964⟩,⟨⟨Z783,(R Z4671 u103 103),Z783,Z783⟩,Z1538,Z2346,Z3187⟩,⟨(R (R Z983 u67 67) u81 81),Z1646,(R u113 Z2552 113),Z3314⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3715,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1237,Z2002,(R (R Z2781 u102 102) u117 117)⟩,⟨⟨Z586,(R (R Z4189 u66 66) u103 103),Z586,Z586⟩,Z1432,(R u105 Z2199 105),Z2999⟩,⟨Z805,Z1560,Z2390,Z3248⟩,⟨Z1037,Z1671,(R u49 Z2590 49),Z3397⟩⟩,⟨⟨⟨Z374,Z3783,Z374,Z374⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2050,Z2820⟩,⟨⟨Z621,(R (R (R Z4338 u3 3) u67 67) u103 103),Z621,Z621⟩,Z1454,Z2234,Z3035⟩,⟨Z821,Z1579,Z2457,Z3273⟩,⟨Z1139,Z1751,Z2634,Z3509⟩⟩,⟨⟨⟨Z459,Z3859,Z459,Z459⟩,Z1357,(R u41 Z2121 41),Z2874⟩,⟨⟨Z730,(R (R (R Z4432 u3 3) u67 67) u102 102),Z730,Z730⟩,Z1519,Z2260,Z3101⟩,⟨Z922,Z1607,(R u113 Z2506 113),Z3295⟩,⟨(R Z1199 u71 71),Z1858,Z2660,Z3568⟩⟩⟩,⟨⟨⟨⟨Z153,Z3675,Z153,Z153⟩,Z1219,(R u37 Z1934 37),Z2747⟩,⟨⟨Z522,(R (R Z3990 u66 66) u103 103),Z522,Z522⟩,Z1420,(R u41 Z2172 41),Z2983⟩,⟨⟨Z787,(R (R Z6035 u102 102) u103 103),Z787,Z787⟩,Z1548,Z2367,Z3199⟩,⟨Z994,Z1650,(R u113 Z2556 113),Z3333⟩⟩,⟨⟨⟨Z258,Z3758,Z258,Z258⟩,Z1241,Z2037,Z2787⟩,⟨⟨Z590,(R (R (R Z4242 u3 3) u67 67) u102 102),Z590,Z590⟩,Z1442,(R u105 Z2209 105),Z3007⟩,⟨Z809,Z1564,Z2400,Z3257⟩,⟨Z1041,Z1676,(R u113 Z2603 113),Z3434⟩⟩,⟨⟨⟨Z378,Z3791,Z378,Z378⟩,Z1325,Z2076,(R (R Z2836 u103 103) u117 117)⟩,⟨⟨Z691,(R (R (R Z4369 u3 3) u67 67) u103 103),Z691,Z691⟩,Z1458,Z2238,(R Z3051 u121 121)⟩,⟨Z883,Z1584,Z2461,Z3277⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R (R Z1782 u66 66) u97 97) u102 102),Z2638,Z3515⟩⟩,⟨⟨⟨Z474,Z3863,Z474,Z474⟩,Z1382,(R u41 Z2125 41),Z2889⟩,⟨⟨Z769,(R (R (R Z4436 u3 3) u67 67) u102 102),Z769,Z769⟩,Z1523,Z2264,Z3105⟩,⟨(R (R Z932 u66 66) u81 81),Z1612,(R u49 Z2524 49),Z3299⟩,⟨Z1203,Z1862,Z2664,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1208,Z1887,Z2669⟩,⟨⟨Z497,Z3877,Z497,Z497⟩,Z1402,(R u105 Z2146 105),Z2957⟩,⟨⟨(R (R Z776 u71 71) u77 77),(R (R (R Z4441 u3 3) u67 67) u103 103),(R (R Z776 u71 71) u77 77),(R (R Z776 u71 71) u77 77)⟩,Z1530,Z2329,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z943,Z1619,(R u49 Z2529 49),Z3304⟩⟩,⟨⟨⟨Z159,Z3684,Z159,Z159⟩,Z1230,(R u37 Z1981 37),Z2752⟩,⟨⟨Z557,(R (R Z4101 u66 66) u103 103),Z557,Z557⟩,Z1425,(R u41 Z2183 41),Z2988⟩,⟨⟨Z792,(R Z6143 u103 103),Z792,Z792⟩,Z1553,(R (R Z2377 u102 102) u109 109),Z3226⟩,⟨Z1013,Z1660,(R u49 Z2576 49),Z3338⟩⟩,⟨⟨⟨Z265,Z3763,Z265,Z265⟩,Z1246,Z2042,Z2796⟩,⟨⟨Z609,(R (R (R Z4284 u3 3) u67 67) u103 103),Z609,Z609⟩,Z1447,Z2223,Z3018⟩,⟨Z814,Z1572,Z2418,Z3266⟩,⟨Z1111,Z1744,(R u113 Z2614 113),Z3452⟩⟩,⟨⟨⟨Z399,Z3828,Z399,Z399⟩,Z1339,(R u41 Z2085 41),Z2858⟩,⟨⟨Z710,(R (R (R Z4407 u3 3) u67 67) u102 102),Z710,Z710⟩,Z1464,Z2243,Z3074⟩,⟨Z898,Z1600,Z2482,Z3282⟩,⟨Z1169,Z1801,Z2643,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3653,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1212,(R u37 Z1925 37),Z2674⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3881,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1413,(R u105 Z2150 105),Z2961⟩,⟨⟨Z780,(R (R (R Z4445 u3 3) u67 67) u103 103),Z780,Z780⟩,Z1534,Z2343,Z3182⟩,⟨Z969,Z1630,(R u113 Z2549 113),Z3308⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,Z1234,(R u37 Z1991 37),Z2773⟩,⟨⟨Z571,(R (R Z4166 u66 66) u103 103),Z571,Z571⟩,Z1429,Z2195,Z2992⟩,⟨Z796,Z1557,Z2387,Z3235⟩,⟨Z1026,Z1665,(R u49 Z2587 49),Z3393⟩⟩,⟨⟨⟨Z310,Z3778,Z310,Z310⟩,Z1255,Z2046,Z2806⟩,⟨⟨Z615,(R (R (R Z4320 u3 3) u67 67) u102 102),Z615,Z615⟩,Z1451,Z2231,Z3032⟩,⟨Z818,Z1576,Z2435,Z3270⟩,⟨Z1119,Z1748,Z2626,Z3458⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3832,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,Z1347,(R u41 Z2118 41),Z2864⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R (R (R Z4429 u3 3) u67 67) u102 102) u103 103),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R (R Z1516 u77 77) u85 85),Z2257,Z3078⟩,⟨Z902,Z1604,Z2487,Z3292⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R (R Z1836 u67 67) u97 97) u103 103),Z2647,Z3563⟩⟩⟩,⟨⟨⟨⟨Z61,Z3660,Z61,Z61⟩,Z1216,(R u37 Z1929 37),Z2734⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,Z1417,Z2169,Z2965⟩,⟨⟨Z784,(R Z4674 u103 103),Z784,Z784⟩,Z1539,Z2347,Z3190⟩,⟨(R (R Z986 u67 67) u81 81),Z1647,(R u113 Z2553 113),Z3330⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3716,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1238,Z2030,(R (R Z2783 u102 102) u117 117)⟩,⟨⟨Z587,(R (R Z4191 u66 66) u103 103),Z587,Z587⟩,Z1433,(R u105 Z2200 105),Z3004⟩,⟨Z806,Z1561,Z2391,Z3251⟩,⟨Z1038,Z1672,(R u49 Z2591 49),Z3399⟩⟩,⟨⟨⟨Z375,Z3784,Z375,Z375⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2073,Z2822⟩,⟨⟨Z671,(R (R (R Z4353 u3 3) u67 67) u102 102),Z671,Z671⟩,Z1455,Z2235,Z3042⟩,⟨Z822,Z1580,Z2458,Z3274⟩,⟨(R (R Z1142 u70 70) u85 85),Z1771,Z2635,Z3510⟩⟩,⟨⟨⟨Z470,Z3860,Z470,Z470⟩,Z1359,(R u41 Z2122 41),Z2886⟩,⟨⟨Z738,(R (R (R Z4433 u3 3) u67 67) u102 102),Z738,Z738⟩,Z1520,Z2261,Z3102⟩,⟨Z924,Z1608,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3296⟩,⟨(R (R Z1200 u71 71) u85 85),Z1859,Z2661,Z3569⟩⟩⟩,⟨⟨⟨⟨Z154,Z3677,Z154,Z154⟩,Z1220,Z1950,Z2748⟩,⟨⟨Z531,(R (R Z4031 u66 66) u103 103),Z531,Z531⟩,Z1421,(R u41 Z2173 41),Z2984⟩,⟨⟨Z788,(R Z6046 u103 103),Z788,Z788⟩,Z1549,Z2368,Z3203⟩,⟨Z1000,Z1651,(R u113 Z2557 113),Z3334⟩⟩,⟨⟨⟨Z259,Z3759,Z259,Z259⟩,Z1242,Z2038,Z2792⟩,⟨⟨Z591,(R (R (R Z4243 u3 3) u67 67) u103 103),Z591,Z591⟩,Z1443,(R u105 Z2210 105),Z3008⟩,⟨Z810,Z1565,Z2401,Z3258⟩,⟨Z1044,Z1677,(R u113 Z2604 113),Z3436⟩⟩,⟨⟨⟨Z379,Z3792,Z379,Z379⟩,Z1328,(R (R Z2077 u102 102) u103 103),(R (R Z2837 u103 103) u117 117)⟩,⟨⟨Z692,(R (R (R Z4382 u3 3) u67 67) u102 102),Z692,Z692⟩,Z1459,Z2239,Z3052⟩,⟨Z894,Z1589,Z2469,Z3278⟩,⟨(R Z1147 u70 70),Z1784,Z2639,Z3527⟩⟩,⟨⟨⟨Z475,Z3864,Z475,Z475⟩,Z1383,(R u41 Z2127 41),Z2890⟩,⟨⟨(R (R Z771 u71 71) u77 77),(R (R (R Z4437 u3 3) u67 67) u102 102),(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,Z1524,Z2265,Z3109⟩,⟨(R (R Z933 u66 66) u81 81),Z1615,(R u49 Z2525 49),Z3300⟩,⟨Z1204,Z1863,Z2665,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1209,Z1888,Z2670⟩,⟨⟨Z498,Z3878,Z498,Z498⟩,Z1405,(R u105 Z2147 105),Z2958⟩,⟨⟨Z777,(R (R (R Z4442 u3 3) u67 67) u103 103),Z777,Z777⟩,Z1531,Z2340,Z3158⟩,⟨Z945,Z1622,(R u49 Z2530 49),Z3305⟩⟩,⟨⟨⟨Z160,Z3686,Z160,Z160⟩,Z1231,(R u37 Z1988 37),Z2753⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z4116 u66 66) u103 103),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1426,(R u41 Z2184 41),Z2989⟩,⟨⟨Z793,(R Z6144 u103 103),Z793,Z793⟩,Z1554,(R (R Z2379 u102 102) u109 109),Z3232⟩,⟨Z1014,Z1661,(R u49 Z2577 49),Z3339⟩⟩,⟨⟨⟨Z266,Z3764,Z266,Z266⟩,Z1247,Z2043,Z2797⟩,⟨⟨Z612,(R (R Z4289 u3 3) u67 67),Z612,Z612⟩,Z1448,Z2228,Z3019⟩,⟨Z815,Z1573,Z2427,Z3267⟩,⟨Z1116,Z1745,(R u113 Z2615 113),Z3454⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3829,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,Z1342,(R u105 Z2101 105),Z2861⟩,⟨⟨Z716,(R (R (R Z4408 u3 3) u67 67) u103 103),Z716,Z716⟩,Z1465,Z2254,Z3075⟩,⟨Z899,Z1601,Z2483,Z3283⟩,⟨Z1173,Z1818,Z2644,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1213,(R u37 Z1926 37),Z2677⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3883,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1414,(R u105 Z2151 105),Z2962⟩,⟨⟨Z781,(R (R (R Z4446 u3 3) u67 67) u103 103),Z781,Z781⟩,Z1535,Z2344,Z3184⟩,⟨Z971,Z1633,(R u113 Z2550 113),Z3309⟩⟩,⟨⟨⟨Z186,Z3712,Z186,Z186⟩,Z1235,(R u37 Z1992 37),Z2775⟩,⟨⟨Z577,(R (R (R Z4176 u66 66) u102 102) u103 103),Z577,Z577⟩,Z1430,(R u105 Z2197 105),(R Z2993 u121 121)⟩,⟨Z797,Z1558,Z2388,Z3236⟩,⟨Z1029,Z1668,(R u49 Z2588 49),Z3394⟩⟩,⟨⟨⟨Z320,Z3780,Z320,Z320⟩,Z1281,Z2047,Z2807⟩,⟨⟨Z616,(R (R (R Z4321 u3 3) u67 67) u103 103),Z616,Z616⟩,Z1452,Z2232,Z3033⟩,⟨Z819,Z1577,Z2451,Z3271⟩,⟨Z1121,Z1749,Z2628,Z3460⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3847,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1348,(R u41 Z2119 41),Z2865⟩,⟨⟨(R (R Z722 u70 70) u77 77),(R (R (R Z4430 u3 3) u67 67) u102 102),(R (R Z722 u70 70) u77 77),(R (R Z722 u70 70) u77 77)⟩,(R (R Z1517 u77 77) u85 85),Z2258,Z3099⟩,⟨Z903,Z1605,(R u49 Z2490 49),Z3293⟩,⟨(R (R Z1197 u71 71) u85 85),Z1837,Z2648,Z3564⟩⟩⟩,⟨⟨⟨⟨Z141,Z3672,Z141,Z141⟩,Z1217,(R u37 Z1932 37),Z2745⟩,⟨⟨Z518,(R (R (R (R Z3967 u3 3) u66 66) u67 67) u102 102),Z518,Z518⟩,Z1418,Z2170,Z2966⟩,⟨⟨Z785,(R Z5397 u103 103),Z785,Z785⟩,Z1546,Z2348,Z3192⟩,⟨(R (R Z988 u67 67) u81 81),Z1648,(R u113 Z2554 113),Z3331⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3719,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1239,Z2035,(R (R Z2784 u102 102) u117 117)⟩,⟨⟨Z588,(R (R Z4193 u66 66) u103 103),Z588,Z588⟩,Z1440,(R u105 Z2207 105),Z3005⟩,⟨Z807,Z1562,Z2392,Z3253⟩,⟨Z1039,Z1673,Z2600,Z3432⟩⟩,⟨⟨⟨Z376,Z3787,Z376,Z376⟩,Z1307,Z2074,Z2831⟩,⟨⟨Z684,(R (R (R Z4354 u3 3) u67 67) u103 103),Z684,Z684⟩,Z1456,Z2236,Z3044⟩,⟨Z823,Z1581,Z2459,Z3275⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R (R Z1779 u66 66) u97 97) u102 102),Z2636,Z3512⟩⟩,⟨⟨⟨Z472,Z3861,Z472,Z472⟩,Z1380,(R u41 Z2123 41),Z2887⟩,⟨⟨Z746,(R (R (R Z4434 u3 3) u67 67) u102 102),Z746,Z746⟩,Z1521,Z2262,Z3103⟩,⟨Z927,Z1609,Z2522,Z3297⟩,⟨Z1201,Z1860,Z2662,Z3570⟩⟩⟩,⟨⟨⟨⟨Z155,Z3679,Z155,Z155⟩,Z1221,(R u37 Z1978 37),Z2749⟩,⟨⟨Z544,(R (R Z4050 u66 66) u103 103),Z544,Z544⟩,Z1422,(R u41 Z2174 41),Z2985⟩,⟨⟨Z789,(R Z6048 u103 103),Z789,Z789⟩,Z1550,Z2371,Z3205⟩,⟨Z1010,Z1652,(R u113 Z2558 113),Z3335⟩⟩,⟨⟨⟨Z260,Z3760,Z260,Z260⟩,Z1243,Z2039,Z2793⟩,⟨⟨Z597,(R (R (R Z4263 u3 3) u67 67) u102 102),Z597,Z597⟩,Z1444,(R u105 Z2211 105),Z3009⟩,⟨Z811,Z1566,Z2402,Z3262⟩,⟨Z1095,Z1731,(R u113 Z2605 113),Z3437⟩⟩,⟨⟨⟨Z396,Z3823,Z396,Z396⟩,Z1331,(R (R Z2078 u102 102) u103 103),(R (R Z2839 u103 103) u117 117)⟩,⟨⟨Z693,(R (R (R Z4383 u3 3) u67 67) u103 103),Z693,Z693⟩,Z1460,Z2240,Z3053⟩,⟨Z895,Z1590,Z2470,Z3279⟩,⟨Z1154,Z1789,Z2640,Z3528⟩⟩,⟨⟨⟨Z476,Z3874,Z476,Z476⟩,Z1385,Z2143,Z2891⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R (R (R Z4438 u3 3) u67 67) u102 102),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,Z1525,Z2267,Z3135⟩,⟨(R (R Z934 u66 66) u81 81),Z1616,(R u49 Z2526 49),Z3301⟩,⟨Z1205,Z1884,Z2666,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45821 ok45821)
