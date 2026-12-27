import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s48802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621024313) (lf 57349) (lf 57349)) (node (lf 122606218076311) (lf 3473789) (lf 122606218076311) (lf 122606218076311)) (lf 35737953542185) (lf 5973385285)) (node (node (lf 40134926082057) (lf 70927023841345) (lf 40134926082057) (lf 40134926082057)) (node (lf 98967590600869) (lf 13825998912) (lf 98967590600869) (lf 98967590600869)) (lf 35738221977629) (lf 136903762043081)) (node (node (lf 82208726765350394861289480) (lf 3490065) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 34637904994343) (lf 140200551833775) (lf 106389051217826615441096736)) (node (node (lf 118209782145159) (lf 3211591) (lf 118209782145159) (lf 118209782145159)) (lf 8855301943827497320592) (lf 99135754527527676485877768) (lf 140203773255855))) (node (node (node (lf 10000343173) (lf 140204713140411) (lf 10000343173) (lf 10000343173)) (node (lf 53328528793625) (lf 1135019265277001734) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184567) (lf 14832803989)) (node (node (lf 7379454317793767399556) (lf 70926084087873) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766215) (lf 1080987069696573536) (lf 11342766215) (lf 11342766215)) (lf 103916399599773) (lf 53332555767837)) (node (node (lf 7674638256168252833928) (lf 3440927) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781442908838841073806) (lf 106115557171377) (lf 1958121)) (node (node (lf 119307817394327) (lf 3473749) (lf 119307817394327) (lf 119307817394327)) (lf 93091568025198314593222676) (lf 15906480325) (lf 132506789224625))) (node (node (node (lf 2617368583) (lf 139104127525053) (lf 2617368583) (lf 2617368583)) (node (lf 106113677910173) (lf 13691502622) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433594008) (lf 103367511432038939215052822)) (node (node (lf 112710479093893) (lf 141304224555201) (lf 112710479093893) (lf 112710479093893)) (lf 6789194545579406164104) (lf 35738356244527) (lf 1826911)) (node (node (lf 117108257235077) (lf 3522861) (lf 117108257235077) (lf 117108257235077)) (lf 26941055115281) (lf 117111747322053) (lf 1621361844068098120)) (node (node (lf 12483543195) (lf 3514795) (lf 12483543195) (lf 12483543195)) (lf 1499191) (lf 1712209) (lf 136905641074869))) (node (node (node (lf 1122313) (lf 141304358985967) (lf 1122313) (lf 1122313)) (node (lf 123708011454617) (lf 1135019267961356334) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 66526426882121)) (node (node (lf 113809185431687) (lf 3547567) (lf 113809185431687) (lf 113809185431687)) (lf 1351112876580175884) (lf 106115691405487) (lf 140202699514015)) (node (node (lf 47830433718279) (lf 3391803) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783057) (lf 13490512007) (lf 139104396091565)) (node (node (lf 1302559) (lf 3228023) (lf 1302559) (lf 1302559)) (lf 7010591510958326464662) (lf 114912724066449) (lf 140204444672183)))) (node (node (node (node (lf 872488965) (lf 113643491687329514818043960) (lf 872488965) (lf 872488965)) (node (lf 8191075032088930599054) (lf 3383707) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 66524279119913) (lf 7852499029)) (node (node (lf 92919001325703) (lf 70927023743073) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368103) (lf 1687756) (lf 1368103) (lf 1368103)) (lf 68723839311901) (lf 136904298930389)) (node (node (lf 82209907429036952849072136) (lf 3408153) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899384334) (lf 1581121) (lf 106390194929469984315408416)) (node (node (lf 963870386017198214) (lf 3375433) (lf 963870386017198214) (lf 963870386017198214)) (lf 168229171789875) (lf 7969930299079227113608) (lf 62129454063665))) (node (node (node (lf 11074117765) (lf 1711438235534524508) (lf 11074117765) (lf 11074117765)) (node (lf 18143888220177) (lf 13825605648) (lf 18143888220177) (lf 18143888220177)) (lf 106115288703145) (lf 9003002018649834291348)) (node (node (lf 24740957921293) (lf 141304359002305) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282290311) (lf 17047339134) (lf 12282290311) (lf 12282290311)) (lf 106115557138589) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 3162407) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 141300197695665) (lf 2023663)) (node (node (lf 7969714099905612644488) (lf 3424599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 134702322573477) (lf 15906480269) (lf 9445818464107209818288))) (node (node (node (lf 4765048839) (lf 9445872513899808129212) (lf 4765048839) (lf 4765048839)) (node (lf 123705863954585) (lf 13825802280) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487963) (lf 14564384919)) (node (node (lf 918820095555379332) (lf 141303419248833) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 35738356211743) (lf 69825364418591)) (node (node (lf 117110136348821) (lf 3457327) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672337) (lf 116561924391109) (lf 16712081641)) (node (node (lf 51129505521677) (lf 3309929) (lf 51129505521677) (lf 51129505521677)) (lf 93694038668630720082395158) (lf 62128917192721) (lf 136355885252788))) (node (node (node (lf 22541666164743) (lf 141304358887615) (lf 22541666164743) (lf 22541666164743)) (node (lf 8265006124671624773776) (lf 918834391621746740) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 138001260044443) (lf 66526963769429)) (node (node (lf 96217938911367) (lf 3457287) (lf 96217938911367) (lf 96217938911367)) (lf 103915460059277) (lf 106115691372703) (lf 1144037465621381278)) (node (node (lf 47832447049751) (lf 3375425) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 14430036103) (lf 138554573168812)) (node (node (lf 52231030431759) (lf 3408249) (lf 52231030431759) (lf 52231030431759)) (lf 9076653868811560468630) (lf 132506252353737) (lf 17114783959)))) (node (node (node (node (lf 1409392645) (lf 141303956185273) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 3506559) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524816023577) (lf 7852433429)) (node (node (lf 92918464454789) (lf 70926889590881) (lf 92918464454789) (lf 92918464454789)) (node (lf 30239724199943) (lf 16107798640) (lf 30239724199943) (lf 30239724199943)) (lf 68723570745373) (lf 136903762026649)) (node (node (lf 97317584773263) (lf 3522841) (lf 97317584773263) (lf 97317584773263)) (lf 131404458762415) (lf 96718788228421268288241712) (lf 141302345441441)) (node (node (lf 48932092911641) (lf 3490121) (lf 48932092911641) (lf 48932092911641)) (lf 12483739827) (lf 8560262142083443753096) (lf 1657395039200477232))) (node (node (node (lf 13221798021) (lf 1711436585662906428) (lf 13221798021) (lf 13221798021)) (node (lf 53328528777233) (lf 13825671192) (lf 53328528777233) (lf 53328528777233)) (lf 136901614280873) (lf 7986683991)) (node (node (lf 1206988891270258692) (lf 141304358904033) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 89464347826477860678582308) (lf 139101174472861) (lf 123709890863261)) (node (node (lf 29139004465157) (lf 3457321) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688749) (lf 9445602264933595545776) (lf 2023591)) (node (node (lf 7969822190145161560200) (lf 3244383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 16040730831) (lf 68727597867093))) (node (node (node (lf 11208302727) (lf 70927023792223) (lf 11208302727) (lf 11208302727)) (node (lf 88521223381137) (lf 918834391084875820) (lf 88521223381137) (lf 88521223381137)) (lf 1414164371814629402) (lf 16577650887)) (node (node (lf 17043571204103) (lf 3416479) (lf 17043571204103) (lf 17043571204103)) (lf 12483657899) (lf 69823350956063) (lf 140202833862871)) (node (node (lf 954862087519273109) (lf 3375413) (lf 954862087519273109) (lf 954862087519273109)) (lf 62126769446929) (lf 1630279) (lf 16712016041)) (node (node (lf 88521223397525) (lf 3441009) (lf 88521223397525) (lf 88521223397525)) (lf 93696104730989123407757334) (lf 123709085573321) (lf 69827109511223))) (node (node (node (lf 22541129293829) (lf 9445881521099733975230) (lf 22541129293829) (lf 22541129293829)) (node (lf 29140078370853) (lf 13825900596) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026805) (lf 66526426865689)) (node (node (lf 783713206245908614) (lf 3293453) (lf 783713206245908614) (lf 783713206245908614)) (lf 130304812916909) (lf 140200686117023) (lf 53332690051105)) (node (node (lf 100615985504407) (lf 3506497) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833297) (lf 57729796874311) (lf 16175194319)) (node (node (lf 86441664369572614550765582) (lf 3506553) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 31339772813337) (lf 8855446076609906966728) (lf 1144050661371592886)))) (node (node (node (node (lf 4630683653) (lf 9445854497302812229816) (lf 4630683653) (lf 4630683653)) (node (lf 35736342749213) (lf 918833289023094790) (lf 35736342749213) (lf 35736342749213)) (lf 101717107974297) (lf 16443449557)) (node (node (lf 110512261111941) (lf 70926889394241) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218610196615) (lf 14228766804) (lf 96218610196615) (lf 96218610196615)) (lf 106115557187741) (lf 9150593986187843141784)) (node (node (lf 7674566190327676371080) (lf 3391773) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 131403384971407) (lf 96718788228420168508112928) (lf 9445746397716005191840)) (node (node (lf 84628054252196339615170568) (lf 3244369) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93089501971846011145191444) (lf 14832771277) (lf 132507057856689))) (node (node (node (lf 1543577607) (lf 141304224719085) (lf 1543577607) (lf 1543577607)) (node (lf 53330676293657) (lf 13691486236) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184537) (lf 6376054807)) (node (node (lf 95118293082253) (lf 141304224751841) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335525) (lf 139100905906333) (lf 139103053717661)) (node (node (lf 86321931657349) (lf 3391789) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 9445602263833815416992) (lf 66528037642313)) (node (node (lf 155035032076315) (lf 3408225) (lf 155035032076315) (lf 155035032076315)) (lf 9002857885867424759956) (lf 16040845519) (lf 1675407239156768820))) (node (node (node (lf 13355835527) (lf 14093889002893308837950) (lf 13355835527) (lf 13355835527)) (node (lf 123705863938193) (lf 1080977171810222124) (lf 123705863938193) (lf 123705863938193)) (lf 138001394393243) (lf 1777753)) (node (node (lf 1215988393138315270) (lf 3482023) (lf 1215988393138315270) (lf 1215988393138315270)) (lf 11068316686594672459788) (lf 69823216672815) (lf 140202833862815)) (node (node (lf 17044108140551) (lf 3424567) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849709) (lf 13893181639) (lf 132506789159081)) (node (node (lf 8117414157133615939732) (lf 3539313) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015777091735) (lf 123709085573265) (lf 1684412239320891446))) (node (node (node (lf 40134925950981) (lf 2105473) (lf 40134925950981) (lf 40134925950981)) (node (lf 99517413531813) (lf 13825916982) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 66526426767385)) (node (node (lf 927837191354310790) (lf 3375377) (lf 927837191354310790) (lf 927837191354310790)) (lf 8707709976289488486540) (lf 105015911243935) (lf 53332555735073)) (node (node (lf 118209782161559) (lf 3195205) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 99135754527527676485877828) (lf 132507191861423)) (node (node (lf 105014166282391) (lf 3375485) (lf 105014166282391) (lf 105014166282391)) (lf 66524816023607) (lf 1761493) (lf 66528440295481))))) (node (node (node (node (node (lf 1106053) (lf 113643749955258445950943320) (lf 1106053) (lf 1106053)) (node (lf 105014032031887) (lf 3506557) (lf 105014032031887) (lf 105014032031887)) (lf 35737953542169) (lf 7852466261)) (node (node (lf 84122371432583) (lf 70927023808625) (lf 84122371432583) (lf 84122371432583)) (node (lf 94569275629700) (lf 13691846728) (lf 94569275629700) (lf 94569275629700)) (lf 68723839311925) (lf 119311441666201)) (node (node (lf 82209907356971112272592904) (lf 3522833) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 34637770711055) (lf 140200551833759) (lf 106390194929471084095537184)) (node (node (lf 819742003801809030) (lf 3227975) (lf 819742003801809030) (lf 819742003801809030)) (lf 8855301943827363070096) (lf 99135754527527676485861384) (lf 1144046262788145326))) (node (node (node (lf 11074084997) (lf 16913490106) (lf 11074084997) (lf 11074084997)) (node (lf 35736342749201) (lf 13825523718) (lf 35736342749201) (lf 35736342749201)) (lf 101717107875993) (lf 16443416773)) (node (node (lf 1155085) (lf 141304359002361) (lf 1155085) (lf 1155085)) (node (lf 100617059360903) (lf 16107815024) (lf 100617059360903) (lf 100617059360903)) (lf 139100906021037) (lf 68725987057693)) (node (node (lf 1220629) (lf 3473695) (lf 1220629) (lf 1220629)) (lf 8781505959783715651726) (lf 106115557171361) (lf 2023657)) (node (node (lf 101715631349897) (lf 3490133) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447603) (lf 13758931085) (lf 9445818464107210014928))) (node (node (node (lf 4764852231) (lf 9445872513900345131228) (lf 4764852231) (lf 4764852231)) (node (lf 123705863954589) (lf 13825720350) (lf 123705863954589) (lf 123705863954589)) (lf 9150418326558640242840) (lf 14967054551)) (node (node (lf 112711552835717) (lf 141303956250849) (lf 112711552835717) (lf 112711552835717)) (lf 8560118009301034123428) (lf 35738356244511) (lf 69825498701911)) (node (node (lf 117110136316053) (lf 3359023) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 112713432342661) (lf 1621361844068098088)) (node (node (lf 1286173) (lf 3539297) (lf 1286173) (lf 1286173)) (lf 34638441930775) (lf 62128917192777) (lf 139104664330421))) (node (node (node (lf 13745036271623) (lf 141304358953183) (lf 13745036271623) (lf 13745036271623)) (node (lf 123708011454609) (lf 1144026467216113710) (lf 123708011454609) (lf 123708011454609)) (lf 138001528610987) (lf 48934106505241)) (node (node (lf 96217938927759) (lf 3358983) (lf 96217938927759) (lf 96217938927759)) (lf 11068316686594672459788) (lf 106115691405471) (lf 1144037465621446862)) (node (node (lf 47832447000599) (lf 3473723) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 14430101703) (lf 132507057627309)) (node (node (lf 52229017165839) (lf 3252619) (lf 52229017165839) (lf 52229017165839)) (lf 9076653869361651925158) (lf 132506252353741) (lf 16712130775)))) (node (node (node (node (lf 1409359877) (lf 113643749955258445145505848) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119897) (lf 6241820693)) (node (node (lf 110511187370119) (lf 70927023743041) (lf 110511187370119) (lf 110511187370119)) (node (lf 30239724216359) (lf 14228750420) (lf 30239724216359) (lf 30239724216359)) (lf 33538661785629) (lf 123709622493337)) (node (node (lf 82209907429036952849055752) (lf 3424537) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360121175547961358) (lf 70922862583869) (lf 141302345490593)) (node (node (lf 963870386419851398) (lf 3408201) (lf 963870386419851398) (lf 963870386419851398)) (lf 102816619602099) (lf 8560226109437932765320) (lf 1657395039200673872))) (node (node (node (lf 13221601413) (lf 1711438235534524476) (lf 13221601413) (lf 13221601413)) (node (lf 35736342732825) (lf 1080977169931173904) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703129) (lf 1761367)) (node (node (lf 24740957888517) (lf 141304358969585) (lf 24740957888517) (lf 24740957888517)) (lf 819750800968704134) (lf 139101174472885) (lf 139103322218709)) (node (node (lf 29138736029701) (lf 3375401) (lf 29138736029701) (lf 29138736029701)) (lf 26941189365801) (lf 141300197695649) (lf 1958087)) (node (node (lf 7969822190145161576596) (lf 3473751) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 134702322573461) (lf 8707854109071898083468) (lf 9445818464106941382832))) (node (node (node (lf 79187223900077411688054791) (lf 9335178535360133824700) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 106113677910161) (lf 918829993038299180) (lf 106113677910161) (lf 106113677910161)) (lf 1414164371881812018) (lf 14967038151)) (node (node (lf 918828891648401540) (lf 9482770506747171700960) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 69823350956087) (lf 1576329145255452758)) (node (node (lf 117110136283269) (lf 3506479) (lf 117110136283269) (lf 117110136283269)) (lf 35737416572945) (lf 112163609419908) (lf 16175145161)) (node (node (lf 85835946946058649289785356) (lf 3285391) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 93696104730989123407855654) (lf 1513271053890756680) (lf 138554908508340))) (node (node (node (lf 40133852209159) (lf 140204578693311) (lf 40133852209159) (lf 40133852209159)) (node (lf 8265006124671624741008) (lf 13691682868) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9224227824150620029098) (lf 53332287332377)) (node (node (lf 113810124955783) (lf 3490055) (lf 113810124955783) (lf 113810124955783)) (lf 130303739125901) (lf 140200686117047) (lf 1144036915261587614)) (node (node (lf 47832446984199) (lf 3408193) (lf 47832446984199) (lf 47832446984199)) (lf 132503030833321) (lf 963883583378350214) (lf 131957301805228)) (node (node (lf 86440483642843358226989070) (lf 3424633) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1515577) (lf 123709085524113) (lf 17114783927)))) (node (node (node (node (lf 2483134469) (lf 141303956054201) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 66524279021593) (lf 102762974726248130400518164)) (node (node (lf 110510650499205) (lf 70926889590849) (lf 110510650499205) (lf 110510650499205)) (node (lf 1324087980348211239) (lf 16644669560) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 95509714830349899919622172) (lf 136904298930377)) (node (node (lf 97317584773261) (lf 3162395) (lf 97317584773261) (lf 97317584773261)) (lf 131403519221903) (lf 96718788228421268288241696) (lf 141302345375905)) (node (node (lf 84626873552489231146975240) (lf 3539273) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1482805) (lf 1695949) (lf 13577380161131920359472))) (node (node (node (lf 7231862348606289805445) (lf 14020102025498824769596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293661) (lf 927828395126145052) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280857) (lf 5973401623)) (node (node (lf 86321394720901) (lf 141304358904001) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826474012186542088) (lf 103915996946589) (lf 139103322218653)) (node (node (lf 46731190509573) (lf 3506473) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622121) (lf 9445602264933595545760) (lf 1630375)) (node (node (lf 1269787) (lf 3277151) (lf 1269787) (lf 1269787)) (lf 134702322458773) (lf 14027448463) (lf 68727597867061))) (node (node (node (lf 13355786375) (lf 69826975096895) (lf 13355786375) (lf 13355786375)) (node (lf 106113677893785) (lf 105564659515436) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648939) (lf 14430036119)) (node (node (lf 25839664226311) (lf 3424517) (lf 25839664226311) (lf 25839664226311)) (lf 12483674283) (lf 34638576148511) (lf 123710025162911)) (node (node (lf 954862087250813060) (lf 3391797) (lf 954862087250813060) (lf 954862087250813060)) (lf 97318524526761) (lf 47833655336967) (lf 15638012073)) (node (node (lf 121508719730843) (lf 3457393) (lf 121508719730843) (lf 121508719730843)) (lf 101717107957927) (lf 132505178595529) (lf 66528440148023))) (node (node (node (lf 40133315338245) (lf 9445881521099197104318) (lf 40133315338245) (lf 40133315338245)) (node (lf 24741763391493) (lf 1080977172347093044) (lf 24741763391493) (lf 24741763391493)) (lf 35738222026797) (lf 66526963769417)) (node (node (lf 927828394321764486) (lf 3326221) (lf 927828394321764486) (lf 927828394321764486)) (lf 6936768500368374268044) (lf 105015911309487) (lf 70925010329681)) (node (node (lf 118208171548823) (lf 3522881) (lf 118208171548823) (lf 118208171548823)) (lf 106114751733905) (lf 57729796874309) (lf 16175194287)) (node (node (lf 88521357615255) (lf 3539321) (lf 88521357615255) (lf 88521357615255)) (lf 66524279136309) (lf 8855446076609906933904) (lf 2039929)))) (node (node (node (node (lf 4630814725) (lf 9187586568371679461560) (lf 4630814725) (lf 4630814725)) (node (lf 53328528793629) (lf 918836587558027270) (lf 53328528793629) (lf 53328528793629)) (lf 136901614297269) (lf 14564368533)) (node (node (lf 92919001391241) (lf 70926621089889) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745435815) (lf 14362984534) (lf 11745435815) (lf 11745435815)) (lf 103916399665325) (lf 9150593986187708924056)) (node (node (lf 7674638247921714299016) (lf 3490077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015105872015) (lf 106115691389105) (lf 9445746397716005126304)) (node (node (lf 84628054252200188107210760) (lf 3260753) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93091568025198314593337380) (lf 15906513101) (lf 141303419347121))) (node (node (node (lf 2617319431) (lf 141304224719069) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293649) (lf 13825703964) (lf 53330676293649) (lf 53330676293649)) (lf 136901614182553) (lf 7986667591)) (node (node (lf 112710479126669) (lf 141304224751809) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222823) (lf 7084401006900703232156) (lf 139103053652125)) (node (node (lf 99516339658901) (lf 3440941) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 1613893) (lf 66528037642281)) (node (node (lf 102815008792731) (lf 3440993) (lf 102815008792731) (lf 102815008792731)) (lf 9002839869819446395028) (lf 14966972559) (lf 1675407238955171892))) (node (node (node (lf 11208417415) (lf 1720445434923302974) (lf 11208417415) (lf 11208417415)) (node (lf 123708011454621) (lf 105564793733166) (lf 123708011454621) (lf 123708011454621)) (lf 105015911276715) (lf 53332287348809)) (node (node (lf 1215997190170861574) (lf 3490053) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1351112876781576228) (lf 69823216672799) (lf 140202699579599)) (node (node (lf 30238650343447) (lf 3473719) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 113812943986823) (lf 136904835670185)) (node (node (lf 8117414157133615939724) (lf 3195253) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107859607) (lf 132505178595473) (lf 1684415537855774774))) (node (node (node (lf 22541666230281) (lf 70927023841401) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119098552453) (lf 13691732026) (lf 95119098552453) (lf 95119098552453)) (lf 68723570860085) (lf 123709622509769)) (node (node (lf 1187857) (lf 3408145) (lf 1187857) (lf 1187857)) (lf 8707709974640019669132) (lf 140200551866543) (lf 70925010313249)) (node (node (lf 100615985488007) (lf 3293509) (lf 100615985488007) (lf 100615985488007)) (lf 7084346957107568115856) (lf 99135164195684672269221896) (lf 17114718415)) (node (node (lf 122606352326807) (lf 3391869) (lf 122606352326807) (lf 122606352326807)) (lf 31339772715033) (lf 1753300) (lf 70926621122665))))) (node (node (node (node (node (lf 1097860) (lf 113643749955258445950943288) (lf 1097860) (lf 1097860)) (node (lf 122608365592731) (lf 3539325) (lf 122608365592731) (lf 122608365592731)) (lf 66524816023605) (lf 5973385237)) (node (node (lf 92918464454791) (lf 70927023808609) (lf 92918464454791) (lf 92918464454791)) (node (lf 98967322140804) (lf 13826064456) (lf 98967322140804) (lf 98967322140804)) (lf 35738221912093) (lf 136903762043033)) (node (node (lf 82209907429028706310520840) (lf 3326231) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11142112670088899641358) (lf 140200551768223) (lf 106390194929471084095471648)) (node (node (lf 963857191877664902) (lf 3260743) (lf 963857191877664902) (lf 963857191877664902)) (lf 1466419) (lf 119310502109321) (lf 1974385))) (node (node (node (lf 13221568645) (lf 17047707834) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793617) (lf 1080977169260085254) (lf 53328528793617) (lf 53328528793617)) (lf 136901614297257) (lf 14295802005)) (node (node (lf 15944059559941) (lf 141304359002353) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282355879) (lf 16644685944) (lf 12282355879) (lf 12282355879)) (lf 139100906021021) (lf 68725718556701)) (node (node (lf 15944596496389) (lf 3490079) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 141300197728441) (lf 1908935)) (node (node (lf 119309428072601) (lf 3539285) (lf 119309428072601) (lf 119309428072601)) (lf 103915996995749) (lf 15906611405) (lf 9445818464107210014896))) (node (node (node (lf 2617434119) (lf 9445872513900345131196) (lf 2617434119) (lf 2617434119)) (node (lf 88521357598865) (lf 927851485675978792) (lf 88521357598865) (lf 88521357598865)) (lf 9150449853405299277976) (lf 14564384967)) (node (node (lf 112711552966797) (lf 141303956250817) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 69823350956091) (lf 53332690001951)) (node (node (lf 99516339626117) (lf 3408175) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605713) (lf 117111478853765) (lf 1621357445551554600)) (node (node (lf 33537051025421) (lf 3178857) (lf 33537051025421) (lf 33537051025421)) (lf 31339772698647) (lf 53331750363153) (lf 138555110105300))) (node (node (node (lf 22541129293831) (lf 141304358953151) (lf 22541129293831) (lf 22541129293831)) (node (lf 7084274890716363292816) (lf 13825851438) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 138001260109995) (lf 66526426882073)) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (lf 95119232770189) (lf 140200686117051) (lf 1008928926440472734)) (node (node (lf 30238650327047) (lf 3195197) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 118211393151111) (lf 139104127393965)) (node (node (lf 52231030448159) (lf 3277175) (lf 52231030448159) (lf 52231030448159)) (lf 9076626847213796245654) (lf 123709085556881) (lf 16712130743)))) (node (node (node (node (lf 2483101701) (lf 113643749955257345633878072) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 3441023) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35737953443865) (lf 7852433477)) (node (node (lf 110512261111943) (lf 70927023611969) (lf 110512261111943) (lf 110512261111943)) (node (lf 25841275035655) (lf 14362968150) (lf 25841275035655) (lf 25841275035655)) (lf 68723570810925) (lf 136903762026697)) (node (node (lf 88520417992845) (lf 3473689) (lf 88520417992845) (lf 88520417992845)) (lf 11142112670088899641358) (lf 70922862567481) (lf 123709890961569)) (node (node (lf 1253401) (lf 3424585) (lf 1253401) (lf 1253401)) (lf 12215287987) (lf 8560262138234951729288) (lf 1657395039200673840))) (node (node (node (lf 11074183301) (lf 14020102025498824769596) (lf 11074183301) (lf 11074183301)) (node (lf 53328528777241) (lf 92369177608216) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184565) (lf 6376071255)) (node (node (lf 1206980094371930116) (lf 141304358969569) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1384489) (lf 106115557073053) (lf 123709890928797)) (node (node (lf 46730922074117) (lf 3408169) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622125) (lf 141300197630113) (lf 1958055)) (node (node (lf 7969822186296669536392) (lf 3490135) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 14027448519) (lf 9445818463007429755056))) (node (node (node (lf 9597689991) (lf 9445872510601273245884) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954577) (lf 927837192293040172) (lf 123705863954577) (lf 123705863954577)) (lf 1414164371881811994) (lf 16577716439)) (node (node (lf 918828892453707908) (lf 9482770506746634698944) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 35738356146207) (lf 1576312652513853470)) (node (node (lf 810733705035423876) (lf 3522863) (lf 810733705035423876) (lf 810733705035423876)) (lf 62126769446953) (lf 116561655931012) (lf 16175145129)) (node (node (lf 85837127537679366701088780) (lf 3375473) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 93696104730989123407855638) (lf 1513271052884049936) (lf 2023543))) (node (node (node (lf 40134925950983) (lf 9445881521099734106334) (lf 40134925950983) (lf 40134925950983)) (node (lf 8265006124671490523280) (lf 1080976072835465268) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9224227824150620029082) (lf 66526426865737)) (node (node (lf 113811198697607) (lf 3195149) (lf 113811198697607) (lf 113811198697607)) (lf 97318390243469) (lf 106115691307167) (lf 1843297)) (node (node (lf 10256777044239291965446) (lf 3440961) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 106114751766673) (lf 1646665) (lf 138554371571884)) (node (node (lf 86441664234464075638292494) (lf 3449251) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35737953558581) (lf 132505178546321) (lf 140204310192311)))) (node (node (node (node (lf 4630618117) (lf 9445854497302812360920) (lf 4630618117) (lf 4630618117)) (node (lf 18144022470681) (lf 13691289604) (lf 18144022470681) (lf 18144022470681)) (lf 106115288719541) (lf 14832836821)) (node (node (lf 92919001325701) (lf 70926889525345) (lf 92919001325701) (lf 92919001325701)) (node (lf 1324087979945549830) (lf 16913105020) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 106115557187765) (lf 123709622395033)) (node (node (lf 114910844690577) (lf 3195163) (lf 114910844690577) (lf 114910844690577)) (lf 105015105904783) (lf 96718788228421268288176160) (lf 9445746397716005191888)) (node (node (lf 84628054144109948558278664) (lf 3178833) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33538661834789) (lf 1687756) (lf 13577380161131920359472))) (node (node (node (lf 1105927) (lf 139105067245805) (lf 1105927) (lf 1105927)) (node (lf 35736342700049) (lf 927841589265874972) (lf 35736342700049) (lf 35736342700049)) (lf 106115288604825) (lf 6376054855)) (node (node (lf 95117487743109) (lf 141304358772929) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826477860678582280) (lf 139100905971885) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3522857) (lf 46732801187861) (lf 46732801187861)) (lf 26941189333009) (lf 9445602264933595480224) (lf 1108016365787725990)) (node (node (lf 32437673631771) (lf 3318163) (lf 32437673631771) (lf 32437673631771)) (lf 6936804533563976614036) (lf 14966972615) (lf 66528305913909))) (node (node (node (lf 10134610055) (lf 1720445434923499614) (lf 10134610055) (lf 10134610055)) (node (lf 123705863938201) (lf 13691617324) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648923) (lf 16577650839)) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 69823216705583) (lf 140202833862863)) (node (node (lf 954862087519248516) (lf 3506485) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751783085) (lf 179226167271430) (lf 136905372803273)) (node (node (lf 6936696433977169445004) (lf 3482023) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107957911) (lf 114912858284177) (lf 69826975031351))) (node (node (node (lf 22541666164741) (lf 9445881518900173848766) (lf 22541666164741) (lf 22541666164741)) (node (lf 29139809902597) (lf 918839889314185270) (lf 29139809902597) (lf 29139809902597)) (lf 35738222026781) (lf 53332287234073)) (node (node (lf 927837190414786694) (lf 3162383) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488486564) (lf 105015911309471) (lf 53332689952801)) (node (node (lf 100615582834823) (lf 3547567) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607913) (lf 57730333810761) (lf 140203907735759)) (node (node (lf 105014166282395) (lf 3187075) (lf 105014166282395) (lf 105014166282395)) (lf 35737953558569) (lf 8855446076609772716176) (lf 70926621139049)))) (node (node (node (node (lf 78582687194285503361908741) (lf 9445854497302006923448) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 18144022437905) (lf 918844284139536390) (lf 18144022437905) (lf 18144022437905)) (lf 106115288719529) (lf 14832804037)) (node (node (lf 110512261177481) (lf 70926621089857) (lf 110512261177481) (lf 110512261177481)) (node (lf 100616656707719) (lf 1080981572138434646) (lf 100616656707719) (lf 100616656707719)) (lf 103916399665309) (lf 1810525)) (node (node (lf 7674638256168252850316) (lf 3522845) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7010555477762724118670) (lf 106115691389089) (lf 9445746397715736690848)) (node (node (lf 84628054252200188107194376) (lf 3375445) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93091568025198314593337364) (lf 14027432077) (lf 141303419314385))) (node (node (node (lf 4764803079) (lf 139104664527037) (lf 4764803079) (lf 4764803079)) (node (lf 88521357631641) (lf 1080977170736480284) (lf 88521357631641) (lf 88521357631641)) (lf 7084382990303170461848) (lf 5839052823)) (node (node (lf 112711552868493) (lf 141304224686305) (lf 112711552868493) (lf 112711552868493)) (lf 128104984289447) (lf 1564735) (lf 1135030266232471756)) (node (node (lf 117108525703317) (lf 3457325) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688721) (lf 46734143692805) (lf 62129453998121)) (node (node (lf 10604478619) (lf 3473761) (lf 10604478619) (lf 10604478619)) (lf 9002857884217955877012) (lf 16040714383) (lf 139104933028053))) (node (node (node (lf 13355901063) (lf 14093889002893308837950) (lf 13355901063) (lf 13355901063)) (node (lf 106113677861009) (lf 13691633710) (lf 106113677861009) (lf 106113677861009)) (lf 105015911276699) (lf 66526963769431)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (lf 1351106279510409228) (lf 69823216607263) (lf 122609976598687)) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 14430052551) (lf 1117024664621220008)) (node (node (lf 8117414155484147122316) (lf 3309941) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 135802102669463) (lf 123709085556937) (lf 17114800375))) (node (node (node (lf 40133852274697) (lf 70927023841393) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 13825949754) (lf 99517145063557) (lf 99517145063557)) (lf 68723570860077) (lf 136904298930391)) (node (node (lf 44533509398543) (lf 3440913) (lf 44533509398543) (lf 44533509398543)) (lf 8707709976289488437388) (lf 140200551866527) (lf 70925010214945)) (node (node (lf 118208171532423) (lf 3342661) (lf 118208171532423) (lf 118208171532423)) (lf 8855301943827497320616) (lf 99135754491495030974873608) (lf 17114718383)) (node (node (lf 105014166282383) (lf 3416479) (lf 105014166282383) (lf 105014166282383)) (lf 66524279136297) (lf 1744981) (lf 70926621122617))))) (node (node (node (node (node (lf 1089541) (lf 113643749955258445950812216) (lf 1089541) (lf 1089541)) (node (lf 7010483411371519295630) (lf 3359103) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 31339638497305) (lf 6241820741)) (node (node (lf 110510650499207) (lf 70927023808577) (lf 110510650499207) (lf 110510650499207)) (node (lf 98967590576260) (lf 1080977173689270344) (lf 98967590576260) (lf 98967590576260)) (lf 68723839311917) (lf 123709622493385)) (node (node (lf 82209907429036952849072140) (lf 3375385) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360121175547961382) (lf 9371810785588751483038) (lf 106390194929471083827036192)) (node (node (lf 963870386419859607) (lf 3342663) (lf 963870386419859607) (lf 963870386419859607)) (lf 32439284441139) (lf 8560262142083443769540) (lf 70926084153393))) (node (node (node (lf 10000375941) (lf 2072701) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293663) (lf 13691387920) (lf 53330676293663) (lf 53330676293663)) (lf 136901614297241) (lf 16443416725)) (node (node (lf 24740152582149) (lf 141304359002337) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745419399) (lf 16913121404) (lf 11745419399) (lf 11745419399)) (lf 106115557138605) (lf 1567320846489067548)) (node (node (lf 29139004497941) (lf 3522847) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959233624260750) (lf 106115288670369) (lf 1908903)) (node (node (lf 6789122479188201341064) (lf 3359063) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99517816152213) (lf 14832738445) (lf 8892402629997261095088))) (node (node (node (lf 4764917767) (lf 9445872513900345000124) (lf 4764917767) (lf 4764917767)) (node (lf 106113677910169) (lf 13691584552) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 16577667287)) (node (node (lf 774704907479523460) (lf 141303956119745) (lf 774704907479523460) (lf 774704907479523460)) (lf 8560118005452542083208) (lf 35738356211759) (lf 69825498701855)) (node (node (lf 117108525670533) (lf 3440943) (lf 117108525670533) (lf 117108525670533)) (lf 62126769446957) (lf 117111747289221) (lf 1621361843598065704)) (node (node (lf 51131384569883) (lf 3228009) (lf 51131384569883) (lf 51131384569883)) (lf 65424633258007) (lf 62127843385361) (lf 138555110105268))) (node (node (node (lf 40133315338247) (lf 141304358887647) (lf 40133315338247) (lf 40133315338247)) (node (lf 8264866511433774596240) (lf 1080977171944439854) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 138001260109979) (lf 53332287332425)) (node (node (lf 113811198713999) (lf 3424519) (lf 113811198713999) (lf 113811198713999)) (lf 130303739125925) (lf 106115691372719) (lf 1144037465621446814)) (node (node (lf 47830836371463) (lf 3350935) (lf 47830836371463) (lf 47830836371463)) (lf 106114751766697) (lf 13893165191) (lf 138554573168844)) (node (node (lf 52228882882575) (lf 3375481) (lf 52228882882575) (lf 52228882882575)) (lf 9076653869361651826838) (lf 132505178579089) (lf 136905775308983)))) (node (node (node (node (lf 4630585349) (lf 141303956299961) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 3473791) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 66524816023593) (lf 5704818709)) (node (node (lf 84122371432581) (lf 70926889590897) (lf 84122371432581) (lf 84122371432581)) (node (lf 30239321546759) (lf 15034056800) (lf 30239321546759) (lf 30239321546759)) (lf 68723570810909) (lf 119311307448473)) (node (node (lf 88520417992841) (lf 3490073) (lf 88520417992841) (lf 88520417992841)) (lf 1360121175480778766) (lf 96716463925156082222497824) (lf 141302345474209)) (node (node (lf 31338296188937) (lf 3457353) (lf 31338296188937) (lf 31338296188937)) (lf 12483723443) (lf 8560262142083443769480) (lf 1657386792259289136))) (node (node (node (lf 13221666949) (lf 1711438235534327868) (lf 13221666949) (lf 13221666949)) (node (lf 35736342732817) (lf 13691453464) (lf 35736342732817) (lf 35736342732817)) (lf 101716973658265) (lf 5973401671)) (node (node (lf 1206988891270283277) (lf 141304358969537) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 89462576903014139050622984) (lf 139101174472877) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 3424553) (lf 46732801155093) (lf 46732801155093)) (lf 26941189365777) (lf 7121298999747529801888) (lf 2023623)) (node (node (lf 7969822190145161576584) (lf 3195229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 134702859493557) (lf 14966989007) (lf 2007157))) (node (node (node (lf 10134560903) (lf 2089087) (lf 10134560903) (lf 10134560903)) (node (lf 123708011454623) (lf 95669054717996) (lf 123708011454623) (lf 123708011454623)) (lf 1414163272303001626) (lf 14967038103)) (node (node (lf 1171471) (lf 3391749) (lf 1171471) (lf 1171471)) (lf 11678351531) (lf 69823350956079) (lf 123710025162959)) (node (node (lf 954848893111279748) (lf 3195187) (lf 954848893111279748) (lf 954848893111279748)) (lf 62125695639569) (lf 116561924366468) (lf 16712016073)) (node (node (lf 85837127663781805736230924) (lf 3408241) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 93696104703966975552176150) (lf 1513271053890756624) (lf 69827109511255))) (node (node (node (lf 13745036271621) (lf 9445881521099734106302) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351717) (lf 1144026467618766900) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 48933972287513)) (node (node (lf 113811198828687) (lf 3244301) (lf 113811198828687) (lf 113811198828687)) (lf 130304007577765) (lf 140200686117039) (lf 53332690051153)) (node (node (lf 87421443301511) (lf 3473729) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607917) (lf 44535120453701) (lf 17114734831)) (node (node (lf 86441664369572614550798358) (lf 3473785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339772813353) (lf 132506252353681) (lf 16577650871)))) (node (node (node (node (lf 2483200005) (lf 9445854497302812360888) (lf 2483200005) (lf 2483200005)) (node (lf 18144022470673) (lf 13825507332) (lf 18144022470673) (lf 18144022470673)) (lf 101717107974313) (lf 14564368581)) (node (node (lf 110511187370117) (lf 70926889525313) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059377319) (lf 17047322750) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187757) (lf 136904298930329)) (node (node (lf 6493974569610265067656) (lf 3244315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 131404458746027) (lf 96718788228421268019740704) (lf 8302034753247350751392)) (node (node (lf 84628054252200188107210772) (lf 3211601) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 64324987412517) (lf 14027432133) (lf 141303419363505))) (node (node (node (lf 1006706695) (lf 139105067180253) (lf 1006706695) (lf 1006706695)) (node (lf 53328528744465) (lf 918839887569354780) (lf 53328528744465) (lf 53328528744465)) (lf 136902151184553) (lf 7986733143)) (node (node (lf 112709673787525) (lf 141304224751857) (lf 112709673787525) (lf 112709673787525)) (lf 89464347826477860678565896) (lf 139100905971869) (lf 121510330736797)) (node (node (lf 46732801122309) (lf 3375405) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 9445602264933327044768) (lf 1908841)) (node (node (lf 155035032059931) (lf 3375457) (lf 155035032059931) (lf 155035032059931)) (lf 9002857885867424759972) (lf 13893165199) (lf 68727329169461))) (node (node (node (lf 11208351879) (lf 1720445434923499582) (lf 11208351879) (lf 11208351879)) (node (lf 106113677893777) (lf 13825835052) (lf 106113677893777) (lf 106113677893777)) (lf 138001394393259) (lf 9076798002144061472918)) (node (node (lf 25840603750407) (lf 3457285) (lf 25840603750407) (lf 25840603750407)) (lf 33538124849165) (lf 34638307647519) (lf 123710025097375)) (node (node (lf 1237015) (lf 3359031) (lf 1237015) (lf 1237015)) (lf 97318524526737) (lf 118211393167559) (lf 136905372803241)) (node (node (lf 8117288054694580748428) (lf 3506545) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 135802102669491) (lf 132506252353743) (lf 1684415537923154006))) (node (node (node (lf 40133852209157) (lf 9408965512754617893054) (lf 40133852209157) (lf 40133852209157)) (node (lf 29140078338053) (lf 13691699254) (lf 29140078338053) (lf 29140078338053)) (lf 68723839311931) (lf 66526963769369)) (node (node (lf 927837191354318991) (lf 3326223) (lf 927837191354318991) (lf 927837191354318991)) (lf 8707655931444491223180) (lf 140200551866551) (lf 70925010313297)) (node (node (lf 118207768879239) (lf 3178821) (lf 118207768879239) (lf 118207768879239)) (lf 132503030800529) (lf 57729796874249) (lf 140203907735727)) (node (node (lf 88521357582479) (lf 3219847) (lf 88521357582479) (lf 88521357582479)) (lf 35737953558553) (lf 712789) (lf 70926621139001)))) (node (node (node (node (lf 9463472261) (lf 9445854496202495295672) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749209) (lf 13691305990) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719513) (lf 16443482325)) (node (node (lf 7379454317793767399558) (lf 70926620958785) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12282306727) (lf 15034073184) (lf 12282306727) (lf 12282306727)) (lf 139100906021045) (lf 68725987057749)) (node (node (lf 7674638256168252850312) (lf 3359007) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715651750) (lf 106115691323553) (lf 9445746396616225063072)) (node (node (lf 101715631349911) (lf 3391829) (lf 101715631349911) (lf 101715631349911)) (lf 93091568007182266614972436) (lf 14832738501) (lf 141303419314353))) (node (node (node (lf 1543626759) (lf 139104664395965) (lf 1543626759) (lf 1543626759)) (node (lf 88521357631633) (lf 1144027565519781916) (lf 88521357631633) (lf 88521357631633)) (lf 9150449853405433594024) (lf 7986667543)) (node (node (lf 95118293049477) (lf 141304224686273) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222821) (lf 35738356244535) (lf 1135028616360984732)) (node (node (lf 99516071190661) (lf 3506477) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 178126521409540) (lf 66527500509225)) (node (node (lf 12483526811) (lf 3490145) (lf 12483526811) (lf 12483526811)) (lf 9002857885867424645268) (lf 8781650092566125265038) (lf 139104933028021))) (node (node (node (lf 7305658333200028598407) (lf 1720444884563509310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863905425) (lf 1117004869451841582) (lf 123705863905425) (lf 123705863905425)) (lf 138001528610995) (lf 53332287348761)) (node (node (lf 96216999387271) (lf 3522821) (lf 96216999387271) (lf 96216999387271)) (lf 1351112876781576204) (lf 106115691405495) (lf 140202699579551)) (node (node (lf 30238247673863) (lf 3359035) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849705) (lf 118210990497927) (lf 139104396091597)) (node (node (lf 8117414157133615890572) (lf 3211639) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015642841239) (lf 132505178579145) (lf 140204444672215))) (node (node (node (lf 40134926016521) (lf 70927023841377) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413499013) (lf 13691781184) (lf 99517413499013) (lf 99517413499013)) (lf 35738221977645) (lf 123709622509721)) (node (node (lf 26940249612301) (lf 3457297) (lf 26940249612301) (lf 26940249612301)) (lf 1433647) (lf 105015642808479) (lf 106390194929471084095537232)) (node (node (lf 118209782210711) (lf 3162439) (lf 118209782210711) (lf 118209782210711)) (lf 8855234388183685070992) (lf 99135754527523827993837576) (lf 16040714415)) (node (node (lf 122606352326799) (lf 3441021) (lf 122606352326799) (lf 122606352326799)) (lf 66524279136281) (lf 6241853525) (lf 66528306077753))))))
set_option maxRecDepth 524288 in
private def p48802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c0904ccb97ee1ba2663c0bd198d33262f08b35023e168c02c858a998f0db459a4cc5850a0bf25dbc0df06c22edc2ce811e99870d6c14c82c8998327cc4064cbf8b2e163265ec7df0cad32ee3998656997304ec1344cb7817a0da408d4cad8e9632b265ac7e90e6932ce4a4830a99630ddc1644caf91aa242a656c5d30b1d32ae2ea858e972f31345cb4ca9897a0c92653cb070e0d329643c87069947116c1c84ca185320b0264fc4e7030d3276314863719371ebc4014c83800602dc12e8c8299331d8c2d54c97887606b264ac36b0589324e01682ca99231ac45c54c8f8f7a18a2646c1790359322e572870699130d7c1924c878e4e0b02642c4e707cd320e08c812106c203e2640cb2b05b931fe3bc87aa98fb1f9439a4c7b84f60b1263cc8bd0ed9247e48f8c77941226da63ac1790cad2bf657e851898e7146457e82d898e3039c19249eb91aa27aa637c5d50b1131b6309830b17f22672635c9e718d328244ab4c6789be0e2c1f14c658612318e5fc892a93d727ac4064c619656041a62fc9ed1275317612b8ba498b7120c2874c5386be314a492c8dd12493166468899f0c25315e08f859d022d31561ae8c5385320b124f9c8e113e531460708373189f098c2ec811e989b1a14625c6910bf531262668304988f1b4438a4c45890a0b7a621c75f1605246e46e891a98830ddc3d64c3f816e097c2f2812096c32d842894c3d901a2f7c3844c3b852e0b0261cc4b103bd30de4058c35921e27044f84c33816e17941318c3186e60482480c9011382275a615c5d904be30aa617c9ed12b130b632c86569857039c08f4c2986122fe44834b5f96be0c2a613c8dd120130961df83bb092a0e425a6cb4d12bd25fe4fa897e984721e428b4c2181662e9260fc80d183b2e9c4e84c1b97f223e260cc58d0b5a164260bc8fd11fe235446c89eb137a2ffa60ac60b032d304e44f880c9823301c4b74c0f97360c22606c0e70235302e3848795181326f4603c9d513a53016212829f0ea20b1a601c0e70efe16fa600c7530b1d2ffe334889b0e1218244064bfd895a0bf2151c0df0546017a4a4c8d912912fee43c871497f328244a14bf789d60f9a509c8e114252fb612e8bec97eb159c154805e97e709745ba4bf1913e133428b4bef84c22fb620f81ae97d7223c3d8880c97d312ac454853097c32f843834be7901a2f9630989e913fa267a5f1c6c70e0d2f864058bdf974e26ea5eec9fb17b727f44f44bd9892e0b4a5ebc67b0d0e17ea5eac2cd06452f4e3df83be97a31a0c34785fa979f05045b84bcd8b76195a5e5c795179323844ec4bc78a9e16225e2c8e5123e07b25e1c4a7077d2f062c48bbf8e4a16425dec4c91142145a5ddc91912112ee63af86bb17192bae2af8aea976f037c1b08116976b19fc34585fa97671d843d14bb18c2220325d7c94913aa248a5afcb5f12852eb63848bab92e22ea64e089be974f27b44f54b6d92922db428b4ba5822e16cc0904ba38a2e2e865af8956973f10ac5cec1b10c92069a5b8c25f16e12e5e0a18b969737250c5ccca0913992e5e21981b0972b1c5c45686ea94b7296c4984b938aba161c2c7808d004a00125c8c98d171f27b44e84b8d896e1efc4264b8b84b2179438f4b898db21c625c3c37505912e1627483e6970710d40d74b818ea62dfe2c5858f0c2e153a5bec4e106aa0b3418f4b7b916a1b4438c4b79817e12cc1794b7780220652252c1df03ae12940e04b758d0a10e40d74b7382de02245b8c68b03512dbe47f8b6d93aa25ba5b5ca09123d2da6344867d0bf52d9e340868d0bf52d960258101169a238a5b1c5570d02161a5b0c91f16bf28244b44b5d843a07b25adc1d703be12640e04b598466120428983a112d62d5e4fe895296ab165c2a74b53853a0f9a5a8c1b5015207b40808b4f923e2d3650488f896971f04463868910312d262f286a90d121c7a5a3c10315ae16025a2c25b03bd2d0e043809300092d0635486870c512cfe5728108967b1a3c04b8590967709f404880329673179c2a085610e96021c2c54b37881e01c415b4b358242013408e4b3390162cc64988b2f93aa27ba55ac76515692cb60c381f9022d2cae47d8b2993fa24e2593c10b003a23ec592c9fd119d2c8e4d38640964324ec58fcad3056d2c763e7880a96370a7c1644b1987f22c5e3e9880a962b19044f38a09134d2c4e14f82c696230a6c1624b0f8afe2c364998b0b93822642584cac710b92c1e47089c2960b0dac13c82fc96071dbc45287a29603275447f4aff8e9a1dcc1af87a694a70cb4529851515fb24e457dc9fd12d52be642688430f46127c3b7882495ef12ac45f884c95eb04940ce4af3925e2bc64f6896c95df0dd455c4aed811a162a575c6830b112ba60848ae78e122b9647f89d513792b8e1bc8ab895c308cc207851895bf1d7c1b88ab495bb22f438f4adb856200ec15b4ad982122b5e4c68ad593da23f2569c9ed125d2b4647d891993fa2462567cac10e112b3649b8acb9412257a564c85b158f26dc562ca09140d24f646c893c95870b1439687a69583242c4f689ba957f091407c4abd8b0626ec55dc9ed13192ae625588bf0ebe21342cc8ab78f5a1c843d44ab5818609fc559c4b505f92ac63b282fc955f160c556c1991557263c52dc9d51219294e23982da949f294c1a3833b149d294e52d833114a5) (q (ReplayFast.packedGroup 6 0xb24724c0230585391e3f2881c9c8b0ddc164872d0f55390e1bb87aa9c8309e41614e3f8fca0a7c1f24e3d854238e271dc5610b192b4656881ce9c73026c6584e2f8ad238ba71bc683012e06b271ac68317252ba619c80d30476019c5744b7984fe2de2719c6430b7d2b5e56b85829c5f1fbc15487349c4738647118e1d07d638bc01a80051c6a387c3f18817103a1ebc32186490d0a19f43228e1b07ee100c7198a7914e22a7c14f83e504fa1efc11c83e707160b0c70b8aa7097a29f41948aa9110211dc41589fb0a2938ce2c98e329c6b38741f5841107f2101470d80951c62164c2b18e3394ee0a7c7194e3194f229c414f827d058d38be70c8e231c3a0fac71482a10ad238cc7178a790fde06041f3873507ca1dbc3b98e311c3e10442028e1b14e202241c5805f058e141c0fe83a7034d38c671482a11c3a15a47198e2f14f21fbc39a876f15520fac0c083e5070a0f9c25e8e31102e207470d87af0cfa100c54f8a71111a0e2c3df8a7d154e11dc225882b12be28244fc4e2f87d60fdc1fc8e1b1c5e387a719ce1d0b261dc439a87e30fde387c1fc8a769c6338741f58e2c9c5f3874716c6850fc62072715c7e7103938a65118593143d388e7118e1f1c42103c70c4e278fce3896342881c9c4738741f587e31c3220743428e1b081a38865248593148d387e5528593152538762fe85fa9c3728c42c98a2e9c332a042c98a7e9c2f1dbc43a886d1c2b13dc4114e13918a205a708c3290589269e32089a70e0526b64d6864096131b0c58487069c1f13646844e0d81ca35724acc3d1061a25644f689469c171de46b34e09853203a41924e0795ca042a63bc6410e0e269e63b89a69c0b0e1c1e64e03844e36ac3834e018b02003c2bc4dff8676145a6fecd3510153426320885d1a1226a26fdc0e71ab937e614c80ed064937de2a7858a9beb220c3c54df3975e0c2a6f8ca070f1937be555819a98d70f44635880a87371ecc1cd4ded93da26ec3844deb856a2c342c04b2f913e202a4e9c9d3165e202a695cd2b0b0137a626885169bcf05c40d34de5867e121c28c4de386d2337a6f0c4c902d207c26efc47f0f2a304428848e586ba23926eecc110f21376e2ef85d30b29294e2398a529bb302d408d4dd79756145a4abcb8f056d23960718116879711c41c3851112d223944ab83c90c7e0f2a6eac0bb168604626e9c4c705160ccc1578af30a1d3746578819a9b9f0adc52d819c9b9b30243c84d7f8902049c6bf4d59810a35626e5c5db0bce16526e4c0dd023111ee5d58518873711ec1cd4dc7983a1e2a4a9c3290f210e6e1c383f30fa60e6c4a988069b8b022404a80049b8720cc6e0cd0d137136066c081989b7f034c08448d591aa242c0cd4dbd80ae00126ddc22d0d461c0a6dcc03700820aca6dbc25d18ad36d612e8ba498c308c424580a918c20b8a6d9c19d1b63042c56acad51215366e6cd819c9b5f0a2402f4dad93721c026d5c91f03e136a64dc87089b4f354c16f4da584fa0b2a6d1c5d70bc616526d0c03703e1367e05981209b3b2c2c2c04d9b9556160a6ccc0e1023d365e25585389b2b1b5c2df4d93986a20226c8c0ef041d363e2a9857e9b1b254c1d04d8b817204826bfc3a11afe065a6c4c2631b0f0dcc08f4d8586c2038c6ae4d83895a14e26c0c3a11aff2d5c4844d7d843235ee240851891a327443c748cf91a2233c00e4d7980aa013c08f4d77837e082261fc08f187d35d66ad8580931f27544c74d739a8206726a7c90b0996353a470c8e1122135c60bd8b849adf153c2c34d6d846a066a6b5c34b056d35a62768d6781de0c923acc759013216426b2c9c1121d33fe2f18cfe9ac71c742cc87189ac31c7c2d787189abf0cf406a81089abb047400f811e964b007459289089ab72cbc4c74d59812200126abc46f0779236646c8d55921a066a6a9c93913fa24226a8c02b0231353e46a8d4d92da145a6a5c0b3023134ee03a812b1a760ada02cc0590e3d352605e8d329a8f2ca44964d45920204226a1c2990641350628b8af195e2242a69fc8331a7b27ec28c4d3b94b6064a69cc09717b7022c0024afb84c22e0a4a9cbdb12a527ee57d89fa9a6f108c0c54d35958a279a699c0df06ae046a694cd29056d34c602a81a89a5f09c423f83a0971f2e3c4974d2d8afa34ae5c887929a53254c4fe892c9a4f2cc415a4d2593aa24c2006c2b5001a0ac2691c4271a4305d40d74d1f951a34762c98a9a973322d436a871c940f2e645034d1b91921c7a68ccac511f12e8e2648ba280b3167c2d3858900b20462004c1070012042268bc4c907f2145a68ac8b90d661c7a689c38708e20e641e68c6912a134460b7823d0351343e4638439103134364fe89fa91c7238c0254d0b915a1b6438e4b4f81a207c45a7810897472e8c1e84d0993da2832475c2b51266237602588dd11d5341e014811a9a0b09ec1654d0395ae042a680c5dd19ff1ac438f4cfd90ba33ee562896899f317542f0859499ef17642f2859499eb24bc62f82e299e716245e385a3023133c657982b699df069c30d81ae99db13b41924ceb8dc216fa674c80b0c6e1c1a673c6170b15339636b8bd719c71ab438b4ce18dc21e042df4cdf886209e41654cdd849a047a66dc7dd0e6933664f78c070f25335e5b4871c99ab05d46424cd387ca2d4c668c4df071d333e05e8ccd86f2) (ReplayFast.packedGroup 6 0x42a798c43502f23cc43238fa187ce3e7e66883e49f3b0dcc643c4350bf62e740168c869f370fcc3da8dc79b8e20327ccc9ed13a21e2a7cbc3731b0e015c1644ded9bda26327cac435173a04fc3428b750ea2195440d881d1f2722ec3e54e898f4e3a243d54f918b2a3e042fd4f8f8d8a1c027c6c04905693e2e14783ef05693e2614783fd0569320e2ca85fb1efa179433f8c8302e63bd429481ae9f0f0a9c02f4b1787fa2c5a151c17505453e162f2867f035e06a4215815501762e2c29481209f0714a428d88749f031a0c7944f7f816e33327bec5e5016e04827bdc75305913de60a281de958f2b1c3814f77918a1eaa7bac19b1ee735944eb4f71808e06627b7cdc1105d3db602385809b4b10a46d24f6b86b63da614d82c898770d6c61d4f679202042a600c67b18013d9606781029b6336c40cd4f63892e0b341794ad982122b6446c4f618efa21d27afc8c90bc61c6a7aec4ad06ce077c17e827902a524be47e89ed125e263415b801b0b053d6e0098015161b0adc58685829d573aac0854ad79192178c7868cfe876700640088ad686ff17ec2ca88c706fe193473b437f918e1ac438f859b0b3a2d6c0a9842d095214e440e88190a66076c3a883b30382118427082fb06fd3b764ea8edc9eb336c431946958bd61a5438b48e993aa23a40254b6196c207c27abcb250c653d5615287349ea7066c31f880a9ea31b0c3834f4f93da26ec3834f4d89961f545844f4b91ae00727a4c2a90fca0f9a7a3c81b103a3d1645b87ca9e87016c0d64f41927e3cfe613810a9e7b00dc0834b13882e2c4a47fc5611bed236646c88fe9e772dbc28c4633833a18cc0c94e3b8a9e38ea4b0c96112d5169e2f286d301ba1c5c2d381189e731d8c57f4f379de2146279ac0b7017600140bb81a9035e10bc0aa4f3381c6083a798c179084606ba797c67b0bba3c62794c74b1e513cb606281de9e57230c67f4f298bbe3c62793c419027e06b24e1c045056923864e188e103393c962e087009c5710947154f23853a017a790c0c304f600ca78fc96f12e227544e088ff121e042401f8d6c9e3b133c76b4e6d86d639b278dc6af188d3c662c8858f0a86157c0024f1788de077a78ac4b10d76077a789c5ef02393c463b18bd89e1f05640cd496193fa25825c5c6b117163c36321871a9e170ad402485809e13095467f4f0781a204225ecc2f717b20bf2782c4ff07cd3c0e3f28c849e03042477fc041056924c64de89c313aa25d44988911056a01140cd4efd821200fc0cd4efb8e9a1eb277cc5e311923ba277bccc112213bd6369824f0e393bce2e285809de325cc777c82f140b25d45024eed8d5e3bae3af85aa9dd31ac4121871a95b3011c01f8ad90b013b9e38a871f1dcb1b4c1324ee38d62090c38b4ee189922d3a665c7e70cae2e146654e778e3a39dc38c49bf937e3b8442a4edb918a1eb2762cedb020135de369824f1d8a083c2718d769dc327045084edf925a0ada76ec8ff1262042c76dc013056d3b663f68e909daf145c67d885a9dab1efc21e4e4186ce3902754c439118a1d2440e4b7b8cfe098445a86d11d522dea769c253027606aa768c2610872231c0d588190a6604ec25887ca9d9f1b7c7674d0184b63402767c4f1041d3b3644188589d97190c38f4ec9849617943698b35041e082405d8ec789c606fa762c67b0bba1ac436987169d871e0c39a4ec18ebe2e3275fcb690da6195a75ec583002a042a75dc6d116d2195a42cc80b1a6a216275cc4cb110e1f4475bccfd0a2d3ad615b801703393ace3a6837505853ac63b18b049d5f13a41074ead91921c6a755c01103393aa62cc871c9d4f1a6c752c6e90cad3a8e5b4881c9d43230c40e4e9f8e923a76340881c9d37221c28b4e918cfe3a4274cc8fd13da26342bd4e9781761ac412c81de9d2b17143804e938cf63a4636886569d1f140c1074e8d811a0264002491b9236280a745c6830abe195a744c8bf0ed93a1e34b87189cdb1d3473682c904f60a840024e8589ce137c1694e8381be0c92740c4391c59391e2138e469cff1f8c2b486569cfb10cc3e5482d93f620b273dc8c30e921eb2591ca0916452afe08d8abf02412f6e2fd86830b0e163c2a18bda9cf322ac3bb87a49cef16642ca4e75811e04e40d44e738e0a18b43844e718012306c1864ca186a63282737c5830c5e15f2736c74d06d60b2a735c75f0f5939a62e3810a980302342ee855f1801399e1c783e89ccb227468b4e6387d210541c74e61915a21d272fc0730b8e029456bcad70215257e4af8961141227f44e689450f1a0c2c5334d1d90b62aa25cdc89d13230c2c5cd878c92730fac70f841107f210142078e57132234742fd85931492025449c8e310ea62a1249cc0950b2629c413e8e5f0cc224e272fc3291cb7321c16549398b2629c40a08547012a09f401980c3018202dc05180030b26396c49c89fd1316288c7188a290aa61cdc3a680670b02171c5514e5d88de0b7a72dca3b188a295a4c8c5930bf239645248a7114f22a6404a827d053e04fc0bc8b9d1c620b040d68e3704261cdc3a683290cb219fc5428aa3153e22742e1878d13ae27044df89910e12181c2bcc583007a15e272cc5930006288a72bc5931461340e68185809cab181c2c14e538b3a165c0194c418bce3102728c35f0ee6393e3d2859b0f5539363b687a29c97))) (q (ReplayFast.packedGroup 6 0x3142619c09118652d2e2168b4a968315045a04b3d8a8a2cf241fc83f142d37b650b80a700de264a62fc17718bd36f6273831e99272c940ce4c8789da081a62fc683035d302e703870894b30f0c3c846538c92194c2c649fd95aa04224cfc74d11af0a8416442038406165215ccbdd1055080e54c82b904060dd4002874d150a2a7c33382a1170e0b141f58435085210dc137828714621d8c6678a29046e01f450b853d025a0674486890913aa27f446b899f003a028c0528e1f153228ec5388f5d0d3a296256ccbdd100d2b4600e88d318be0b72533c0d51ce129663da812f0c25242e39882c885731654001820306ea2a647bf85fb0e9a369454f8a850cce263451882b914ce0fac20e84371c3e28a45118a7114f208dc03e87b5025e057c0ce890b13da251c56882c504de09ec01680291b02295c2468a591e2a2a9a568c37505120a6c3968a651c9e034c18788b309b22aa2533c3750e9a369400182cb059239b4137802d00520a7c3968a571c9e1e9c46285a515a10ae60018a310cce0dd43a68da51efe166c2cc859d15b20fac20e84371c3e28a45118a7114f208dc03e812f033a242c4f688fd05720b14137827b005a299c52b42b98006288c15c829b1816299452b80d3065e042256cc59d0b320dd43a68da500060b2c1648e6d04de00b414f872d14ae393c4628ad19c3e2b445114acf8ebe2a9a550c7a50ede2aa24c6c43519262e72101c2030b2920fe0008a22878b37b42c14203954620fc002820314620a845428a9f078a28a411b807d131a1cdc7988aa5142e10dc16482c706520d9c54ec26f150f295c539c0a713273d0416e498d953228c4542807d153e08dc3378a170a7a04b42c1899312ea24440ce83eb153228c4542807d0cde2a7c50b853d0b0626344f689d1000a0a843c7878b0652226c16489d98ea2387a1e2c83f078a1cdc79885f1086e2a921e2ca990cce0dcc62b883f04060014518805501ba0f142f88437142e14f403b8e1f0b06226c487cf9913190f1654c85fb000a15a451886670ea21c8c34d86570d82285c29e80771c3e160c521889b131a08847a743c393ae27644e08975121e25340ce8195078a0f0c1834315862a1e2a4a1cacf033920fe41f859490c309ec17b483f8006080c54c8aa3150e17cc54f8a850cce20fc39b8f311c3e28c45118a29086e01ac11b8f6b057a2994069810911f223f450489ed1286242c1848291008a38c40978194907f396454c8a850cce28a441f841d085210dc70f889b153920fe54c8a850bf6218470f87510fc63dac5398879112a207440b8649107e0ca455387bf154229e414f8e3f19a20f9a550c0671532199c5188a6514e208dc1f880d315b120fe1658da50a7200a401887cb107e20f42d54a7395323dac3338c871b4a0b2414f8aa090c32a1444d88611ed6321c6d28a7290c3226c54286670e4e218464382c104fa29ca643c067065228c46438a6490c31c8c390872706b60b0413e88611539321e11b80d31a8a1e52605c36701862f62568ca6714f12a1e54c8a8708522a7c21b8e1f11363cc420e8a850cce3964550ca99153b2a7453c4a8795322a7c542866700060dcc62b80cf150e369416582c904f60a2414d829f14ae28c45118a6514e229e4035815f066204bc1f88c2903312a765188a7100d6057c09783f107630ec40cc4a739e62226c3348a72950f2a6454f83730e6e1d443938e1f0582226c334827d14e728c453887b50f16274420589ea94cf29c43da8a31025e01ac1ff815f1b023c5c52cca3114e228ec03583ff02be1ed451ec48b1b012186273852f07c6191618f846188a60e3a1d8cf730f15080e1018594857b28a419e8a648407118421a82bd0bf62e74002820302ee330c0d786470c861914150873505920b1c02f878306ce03dc2788287059e082c09d83b1074e06fc299886108d5232e14e8f23170a03da101c20306521cdc21a8a990bf6118415e800502ee06bc32c8a291546285c542878f0a7a01cc18ac9d71616160a101caa3153210d42fd82bd000a05dc0d786450cb21d4439b8b9d08c20a84160805f0406295c143813b14520d2450b8a9f150a28ec29e82311cbd080e13c8155095a031429c852f062a03dc10184f103b61aec4654315862a13bc17c87651195118621a82bd0be2118455145f186e60b2451e85f11f2e001251ecdbd18ad11862fd82bd0b2a10d45ce873706e62a6462b8461000a05dc5db805701ba06bc1608659050e0ec409d853910f2295c5328331153e28ec52186a10436302a515c035000911861b98c57017a30c42cd8599144a055425681db0a5e0be4230831505a5289613c84a705f90af621a8a990bee000c15e8c871f2a289454e8aa1150e28ac5ce8067024604e4016813f147a0b2c53982310d420ca41ad836714ce2964069848b01522b440844f95886a3e9421a8139005a04fc16582c706520d9c2ca85fb1f2a387c54f8a99053e295c7d18f318e722a12643c43506e60b2c0168fa4857b000c21a8a990bee3e74643832906ce0af45128a9d15422a1c5158a59173a019c0918139027e28f453982310d42122c0548ad102150af664382bd06ce0ca47ce8f309f4f22bc4364f31886a16547988fa5973a17ea798c13f02721d4470f85fb1e622a7c39b8a9914ae3e8e72c8a2914e22a1451d8a7900ce08c405483f3182e) (q (ReplayFast.packedGroup 6 0x40c19480a5147609541298a9f1502304c1a883eb133e2a8a533c2a102ee15a4044805f0fc61a143a8843b1cfe0b2439a81af062607fc08880f68e172a6429e8595000a388403c870b153e199c5338e1f0e7e160c4c5898f161631644f789330d421a7c7da8a3b154e386412984b1138e3c5409d8a71081236bc4068a291136020c6668aa2938f028c06289c69b5f09d420482b7101a0ca419a8879110a14d45328dad89de2aa2533c5951c421c2c00285fb02ee15a43f186851cfe299c6d687370e7a2a8c6d78a290106179c0d481af0866055405d811900ae037439a876f0dd136be54c85950bf61a143f18e211b5a1cf45518ea915021cdc533800502ee39fc360870b153e199c03c853d0ad23b4411d8fb9147639f434e869f154e22dc3af8e471c462e3453c8a71050a09d47de892d1b5e0abc028828b0e6a3efe3b98a649f7b09d45ab88cf1a5e0e840518a5708de11c417d81db10923eee2348a7c9b5f23ec4968109055e033c6d74e7d8cce31644dc8e949b5b2a642ca8e2114ce17ec342870b153e199c03c853d000a05dc2c1898b16162d5c62c89330d421a7c51d8aa71b5a28a40418bf3017606a40d78a8102760fac538828504ea34bc1d082b714ae11bc1948ab09b5b2a6433380790a7a160c55d89d111fa17ec34287e31da21e3c55187491d5222dc5408e231eb63bb2533ca990bf61a1400281771cfe1b043858a9f0cce01e429e82131cfa1cdc39e8aa314ce28a41288a3b0d4231646d64a67953217ec34287e31d522a04109800502ee39fc54f85691da23ee451d823d14861ba4455876f1c8e1cd453c8289054e13245338a649f731a8405288e71d43240c0854e7d84262a642fd8685000a05dc73f86c10fc61c2c54f866700f214f42c1898b1576316447e89bb0d421c1c51d887904a2094c5148a811da23bb44508f5b15461d24711470b80f22a6429e85950bf619fc75087370e7a1cfc5518e1f0bc6230c3f1870b0e3e38b440a86af1cf93a8654c85950bf619fc03c853d000a05dc2b48d6b1c3e19b42c1898b13122aec4c78c5917f223f44f7869d1d423b641f5840f07fa06bc70c8a79010601443f78d7119aa0f9c5148fb79486299425e833501aa0c2a76cc5fb0cfe202440687cd10f23a4438f8aa90bc6220c5514ea18426097c12a8261145228ec54080a51db135ae2fd867f000a05dc2b487e31d7e290c3858fb7010628a46b58433035604ec51d80a5042e3b44085890317921e3c55187491d413b461a7834b15463aa470c4d6b8b2a00142fd870b1f6e020c51480510fc619fc0bb8a7104ea35ac7958aa3069e1e3c4e88ad3056e0fac20083ef1c3229e47cf8ed09ad728ec0aa80a50356236c1f58439126635ac5404fb78b2a00142fd81770ad21f8c75f8a430cfe39fc3608e8b15522dd40d481af150210cc26881551e562a8c445834d0f2a3eae503885a8e1700140bb85690fc63afc521867f1cfe1b047458aa90426097c12a82610e1628a451d8a8106960294268810b11f223ec56288cf10b609d44408a71154e1efc7d54fb5881e304a5cfc253173d3c660bb86851cfe10cc36081ab04261c0265fccbf1e313ece2cf859915d53ec62178b9c9f5f224c4064fad82aa06a278bc7511e2d3eae219868510313ea6042817704be10bc0d74fa59602042a7d1c5eb168616227cec08d13ed3e66026805106413e5e10e81089f2b17a43a585869f0b1acc25c81dc9ec7056c0cc4f5d913a20327a7c123025a04cc5188a3b0cfe05dc12a81a89e1b3c3438f4a238002288c091812d1462097c33f8177010606a22f6c74b0bda162a7a5c35f0ee60a6c1904f17887638b2776c23b1db30d2c0854ed396ce161a72ac123026e06b42198a709b9f10341a682391b9d28264d188de93ef2d9c3ad858c93eb134442b49ed8ffa06724f1c32d14ad278612e820293b722fc29c49d58e7a29224e5c87f1551271e467827314ad2706333878b13ae2ea45858e550e11194632386510b1926d627586d1135f1fb443a49679aca2c2c0cc860f0b0523de4b388f691e7259c479490592ce24124bdc9b512f523c64da88f09337272c4cd4985939626124d6c9e313c126ae4f189c69307278c4c1497993ee25e24b2c9f712c923b64fb88ec935327dc4ed491593ee24524a7c9f7129d25d64fb89ae925327d4494491393ea244a47ac9f511e9239e4ba88e6934b27044d649a19382268246dc9c111b5268e4ea8f4a933b27b44ce404b93da012a469c9ed11a5238e50488e28c8326ac320499d93521902309c99d0c2526864d1861291cf269430948df9342184a025c8e70095007646f801c91b7236c00e48d391a60072764c2611f0938ee0018e3a9d7703747644ccb8842332a5a8c21716a124c60348930879712fc1e54ae98b8a2ba270bc7eb1c2d34ee2038d3a9a2712fc68948ff800623fa745c7df1d7539163a68e449c6b1d4c71a4dd387ea374a5f8c22717e12ef61138bbc95c3227c5704b3786962cda5c5c259171538f63a68e3c9a5f10046974cc9810e332266ac41f19a92dce1248b72944b0d9c51242a381060a8a61dc41d187539d61aa8f628d2b097c34a4e718bc63bb2720c4291c81397e0bb8e8a9cb3094473a4e5188563b4a71fc1791db138c62128e3e9c0f1d347284d8584963612575c08b15d5319e20a8c6698ab021462a4c51810a) (ReplayFast.packedGroup 6 0x444518866f00ee14f42b6812d000a0eac2258a8108fa239c62c8911131606742c18213046a08ac7988a2914762004551447d88962a041d5856d0a9a2a642ca8111146219bc03b853d025a00142fd869d08fa28ec3fc8f311546178c4b18a5715ae28a405d82591c712b5e11a80a7068a36ca4b1c0c51931200605d8e388ff3160c4c7890d13de0674406823510f228a4309c5e5171511f62b6854d153219bc2ca81c304561a940ce8aa7121a263c2c187371e622a8c2f188bd1ce21d7c6208efb06d6031a225c3ab153216540888a310cde01dc29e856d025a00142fd87f90c2610a420e8a7102a629e423e88e718b224444c5819d0332160c0ab815b1e62112c5218aa314761b4c77c447d8ff2184c20e8a79153219bc2b685fb0d3a11f451d88011e622b5c551495f9ebe190c67f48018b06262c4c78b57121a27bc0cc880d1012056c43c83c714860e74369846f1dd216740ef47f9953219bc109825b033a28ec484847d18b1184e54c866f0ada17ec30988e718b224444c5819d0332160c0ab8f3108962a8c51d85e311921ac47864613953219bc2b685fb0d3a11f451d86131e622a8c2f18f5f11923b2a309c5fb0b062aec4c789d113de203443c8613154e21ec4478aa915461b447af46138962114429c8aa306521e3a23eca990cde15b42fd86a5154e11445518f310b06263c486819d0332055c22544519182178c1ba875f1df5112e10a822914862b9451443ab953200141508111146219bc03b853d025a17ec1f5840b08220ffc5388e1914f206043f78d7116a6319c64283e509d6290c25e8a7d0382209453283851552112c1d5821304c6096c5148a3b014a03540da8103169a1142225c61318b22b144c5858310021fe442b43ab870a16545328005054215b434e8963147612a40ec81db074e0eac2d480bb018a3acc4258a2914ae2a8c55380d5069211f4798888312be112a4b1c56d15321a940da8aa708a212ac46089630a72263c1ba85831e622a8a6d7c7510bf61f8c5188005040622ec2588085102e14e451487bf065208dc0a9810b0146077a668c19d0df620324e0c1810fde35c44e04ae586e63aea4e0cb5309d63a9a252cf4919a238c2088ca990bf600142b48177094a2a1408881230c16002c3028133002204dc51d8a7113822924150808914ce10bc02f8f4f173e387c5ce80cf153e2a041098251113e28a43848ae50205270654c84a5150a044409b8a71026628ec00b86050016048c29e8595000a17ec0bb8569138236bc54f8e5f1c3e1cfc2c18989131e2c2c5fc89ef12663ed470c8e51085612a45cf8647010601445148ed907fa29e46b88cd51f6e0f9a76cc2b7101a0ca443c85389cbf1a1421981aa9b5f17ec33f86b103560fac2198e1f0e7e36ba4e0c13714e204cc51d80110c0a002c3058123000a084c12a825104a62a7c5148a811dda0d2c48183b3160e1cfc78c8e1e894b165454c80050bf605dc2b4808b0d063e047d98cbf15461cdc391874f0ea6397c70f8e21094a317c1f589c1153e19a444d8dc693831b0434185dd1d261b4c38f8aa9148621e43c589d1139a2e9c562880510b61f442688a7917de3862252c0050ad21a0c0458cbf0e46397c36087370426129454f866911361c1c385cc090f151296002808b02ee15a43418cbf0e4e017c3918e5f03fe290c10986c104be09847498a2915022aa41a8840f113a134476b41118b2a2a6400285fb02ee15a42b6853d0e160a84044805f14ce387c3368111138228a406e8a431a322a7c1018a81113e089c6d4869d0d421a7c51d8aa70176129409d8a71080a38e45518f310f1630746094e398bce0ddc59a4ddf8b06356c6094d198b2a17ec00282a102ee15a4044805f01be299406e8a4314ce387c33f85e51d923ea40d781a91e6a2cd45408a7102aa0fac194837706d213346488aa314ae21e47988dde9383044454c85fb000a1c2c5338e1f0cda0a840bb85690112017c067853d0ada03ec0398e39153e080c540889f04763ee451d89c10e6e3cc45518d19173a39b4163813b050d346600282a102ee15a4044805f019e0fac2118a791db21cd43b9876f14ca2aa419c84c70fa2215c68c80089db31f343f488071552279c2658ac510ad270611d889f00e62a64336853d0b06270455d898f154623f44f7800918260ca41f5899e9c7316542fd800514ce387c15081770ad2022402f856d0cfe06bc0d483eb085e05543588daf0e6e3cc455185e30e2e193436987350ee603da6d7ca990cda160c6ad8ed882232a642fd80050e16299c70f866d011214f42b68213022201cc514825f13c2094454f8a811476227c3508da998b236a2088ca990b2a17ec002870b14ce387c33682a102ee15a4044805f0a7a15b46d787371e622a8c7e08a2904be2784128824501be044471c8a9f150228ec5218a65058a0fac217889f099a09bc5ac8a709f83084c00282a102ee15a4044805f019e03ec7688a9f1f7228ec11e8253148603dc540835f0ee6227c164873507d61f343f488071552279c3638fbd958a21527dcc6a1014a239c48181029da3001404482490bc603dc1af8c531e720b2421782869b5f2a642fd80050e16299c70f866d0a7a160c4c58abb131e316447e89ef1b5e28a412f8251153e39f63508a3a9b5f084c2fd800514ce387c15081770ad2022402f80cf0012)))) (q (q (ReplayFast.packedGroup 6 0x2bc54285fb18022a7c04682a10ad21d4c65f864900be111c323873516ce19ac189812d06fe003c0378a2906e603741648319148610744738a791222056c0cb4447846e0884514839d81ba290a1bfc595153202bc5428005011a0a842fd85690ea632fc324805f019e191c39a8b671c3e04445188c01153e19ac189812d033a24344888b01160e0dfc18c88e70e1214ec44d8aed0bbe2a8a18cca99000a0a8434e86a10d3e28ec18c8aa686ff0ca41b9800914510c6625882c9058a10a40a987c9050e03143b282f903ba212c18c846905a50c4e2fd856907d60c4c710841307f6103470f8a791c321f8c5b3874f03020aa42258cca86270fac2fd8569054202343a982c9197e2d9c32486471c3e017c39a841107fe0c4c70c8a7906e6232a188c0a5164902be54c8595022228c4096853d00ee19bc0578e210622387c1ce837f153e111c5408239033a2434484898f16ae31642c1869d0d421a7c39e8a3b154e2a8c4e3875f116e2e345388153050a09d469783a114ae11bc23882fb10923eec0ee44478b2a2a641bf8a9f073a02bc7108111146219bc03b853d025a001422388e718b224444c5819d0b06084c11b822d0e7a28a451d8aa30d4f02ec249c5e706f22cd2223c59515320dfc54f839d022228c4096853d00ee02bc71083111c3e15b42a6866f0d3a1a8434f8a3b154e12c445d86a70e7a2a8c3af8b8d14e2054c223819d042608dc0ef80bb1451111e13a8aa70ebe28ec25885090a7a17dc0028035121a24244c789a316ae271c2bd83a10b56077c0ee85550bce09040e089811452111c4b280a709251a9e54c869f154e1a8451d869d0b2a28c433780770a7a04b42c1898b1576263c4e389d1121a067410986fb03be1e2c0a98ec115450dfe1ce8a990bee16542fd8111146204b429e8077015e38841888e1f0fc619bc0028569006a2da40dc8a81039624344838909131e2b1462c85830af61a7439b873d0aaa2a8c4c288c30bc6279440e88150e2a1b0436986d114862aa4268885f10b61f6444083c11daa2a9a0dcca990b2a17ec3f1856d0a9a28c43378077025a00142b4837f033a06640dc81570d623afc1d5ca3b042a290a1bfc8c715322da429e890d1212263c2c187370e7a207440a8aa3085a29c43e582751ce2028c46741b9918e2da42fd87e3146200142b4819d0332084c0dc81570e3e28ec75f85e30bca0dfa1ceca990b2a17ec0888a31025a14f403b80af1c420c4470f87e30cde00141f583fb080e103453c8a711c3206047a482a9190a13ac2748a651552290c18b8e2f0f06231440e88170cfa1efc54f8aa704421a7c43f8da8862f1cdc3a4858315462aec19b88d086232a6433785fb0e7e104c2c1898b1576263c62c89d1121a27bc34e83ab033a203454f821310f206e451d83110ff22a02188c8790bf60c444af8aa2862321e4447878f11062a9c1948337155212c429a84ef14c906e610982150452290c51486d30bca1c6a057ca990bee0444518866f00ee14f40968005006a17ec15681b9153e0e7470f875112ea2a9c1888317150208e40ce890d1212263c6038c590b0615ec3508555130225fc47689c50e8622843c8833b06a20d1c5328a29015e315413789a2862f2a642fb85fb000a0444518812d0a7a19bc0dc8a9f073a387c3a8803500ee0ab44ba8aa7062215b43c3819d121a24244c78c590b0615ec34e86a10aaa28ec4bf89150b2a17ec00282a10ea215a43f18735086e22ec40b87bf062e299454f8a31033a24345808daf04ae090451483a79abe290a18bc4b106b614c41618317050e03143b282f8862315a415087e30e6a0fac3538a810472100c1fb8a7114f21efc0c08f491c62205c1c58879114622dc6d487830d3a1a8427f83111476070416482c3096e02141d3826b03b125d62fb869f18b226844c58a030b0615ec4148555112a25fc48ac9c50e851a9e1f587e31176207440b86490f7e129653883f1094a29e21ceca9903722a7c00282a1022228c433780770a7a15b409685fb0ad21fcc34d839d0d4e2a0411c889f1bbe067439b8f3112222a8c58389f30e0e201c36087cd0e6a195c3b7817d15521b1c52146a7953217ec0028111146215b40dc839d153e19bc03b853d025a1a9c4738911033a1e1e10982370406021451446a7953216542fd8005022228c42b681b9073a1fcc54f866f00ee14f4096869d0d421a7c51d8aa709620eac39b8f3115460dd445f875f1c0e310477d884d14ca28a42ce87c9046e28940ce8a57121a0cbc0538fa48757160c4c7890d13de33421cec7f3054215a41f5841107fe38644e08a7883730ab42ca8a990bee0444518866f00ee14f409685fb000a15a401a83ab1c3e1f8c5b48751075211f454081cb121a24244c78c070b0615ec2aa898112fe25d44e2874318b22da43a8847d15021bb401a81b914761a9c44b879106760d441a38a651452295c6ac85e5017634ca0e5c19d0332087c0ab8ebf148506e623e8a81055a19bc03b853d025a17dc11586a5033a2a9c4868909195e22e44c7891916ae25b440e8e2b0b0615ec2188a790aaa29c44c0897f09020e841ce8915138a004c1c38743039606e4264850f0f0e144a23ec4370897231c40e43a98ad20a843f1873507d6206c40e88c31172231c45687cb15021e0c1fb8a7903023d24718831107520b0a1d5ca990b2a) (q (ReplayFast.packedGroup 6 0x278452447fd8b2a2a6400787af142e2a142fd80050c06183418b8a311986387c3da8a710f622a9c67986090b062aec47e89bb0e12226c3fe8aa315c62ae45778a29065238847ad810a99e71cfc7988a4915de2a8a661c1770dda1f8c34284391cfe206c40c86c10e6e21e445787070dd226f4123898f16ea01842c14317942e2a6400786110c12180c3d785950bf600142b483171286387c3da87b1062629c45538cc3033a24445838709113622145518aa919db177c3a58c429987018403a806f149228a4150875306e610a416449438fc62d9c3a78bfb1036205403083eb10f2250a18bca171532003c30686110c12180c5428077062e387c3ff87090ff61ff46cd47ff937a26ec4c78caf0b061ffc0ce4317942e2a645428077001e183430886090c061ebc2fd80050ad21f8c6768cc31c4233cc3848879062e055c3248195102a243439b8d5f931e160a18bca990b2a00142fd8569001e1ebc3f18cc31c42285c03b860d0c0635dc5148d5f0e4e0c5c02f80df14c935de54c80050bf615a400787af0fc6330c7108a1700ee18343018d770e6e1c9c3a4858300be2a8c55d80cf069e23f40844d779532165471085fb0fc6285c03b800f0c1a184430187af102e0fac216819d14e20a144868275131e268c2c180a3014e1cf452b8aa306de1d8c3d287731e21330e1508751086e330c39a8817170e22bc3c14ced8b2a2a6450b800f150a01dc2fd87e3031a183430886090c061ebc002804d00a233b45148d591c4233cc38488791abe1c843a483171546299444483611b5a0c926afca990c1a184430187af102e0fac216819d14e224343db898f154e160c39e8aa306f2179c7354cf3937a26ec4c78caf0b06067439b873d07d6384c5514ced9532001402885fb0fc6003c30486030f5e15a407d80a10ea210dc39a881710f222bc45d88c50e121e0c5538aa3137a0d6c3db8c07058629c43c882790692295a007c00f142d33465a185a7849a169a665c08b0d06178406e8cf29933037411f811896bf2d7c5f84bfb96ce1d3c65f4b4d86720c2a572c085133d2b26263830481d303a467642038112080a465c0e900bd214e04282028897179443c8b8a822304a40ce40af8542017a007c595000a17ec0888a31015e2a144658a81001e084c11c8235043e2a7c5148a430cf62d0c2d3400f91962a0454c8595022228c40078e2100ea00140578a85062604b42fd856915922a7c335819d121a24446578c07160e27cc4b688531c3e1f8c5b3874f197e013c0288e7f0e6a1b04383888d1142112a429ca990bf6227c4768c130e0e201c3848aa30e6e1a7c2ef8aa70ebe2c0c55488530fa2145c53c83331f7e38ba564c8cb15022a642ca81111462003c7108075000a02bc5428313025a17ec2b4867b06fe387c3f1874f1e5e013c0288b431cfe3a2c75f873514521b045548a430696134476b888b15461dcc53280d50012270660d830a86ff2a642fd8671033a241c4888ac513e60dfc39b874b101a2274551437f8bba19ec7978587009e167c1bf86571d26259636086d3122b2aa4521888709a2216a465c595015e2a140888a31000a17ec4658975153e24544b28f2f0e9e387a4bac213046e08b42238a29147617846ea4965953216540888a310ce2232c1098005015e2a1418985fb0ad219ec2ee89151e5e3ca42c487371546167c38f88791b8d2456002804d009e2d0c6bb8a29043a290a465ca990b2a0444518800f1c4201d400280af150a0c4c09685fb0ad2232c70f87e316ce1d3c65f804f168639fc51486c1122a2a7c335819d121a24244888b070e021c1c34e86070d421a7c43c8a3b154e20744e384b1085a29c40a9827503be07744d182410382029c374882114ae1d9442449158e9e2d9c2ee88c70b0e20742d1859f0b4210b438f8a71050a149c291827505fa295c1a08dec91972a642ca81111462003c7108075000a02bc5428313025a19c40ce890d180e232c54f88ed15461d2c2ca8a99015e2a140078e21022228c40968075000a0c4c338819d121a301c4658a9f11da2a8c2ef891113e62c1c58089090bf615a44af8915197e161c5a1853b0b4228a462c869f154e22fc3d6832906de042c0538a5692bf177c028872d0b1614ec2d08c590f461a7c45f8aa6922b2a642fd86470c921fcc39a876f155222143848707100e1a74350869f0d8e1f4451d8aa7148629e425888bf0ebe2e1442684150f9123b639d889b0f15232e54c8595022228c4096800f1c4201d400280af150a0c4c338819d122227cc2fd867b0bba232c39b874b101a2a8c43c888f110623465538f1b1551232e2ca8a99015e2a142ee85fb0cf60444518812d001e388403a8005062619c40ce891113e624346038b010ad232fc2c3804d009e01445a1859f1aee28a4521837f0e6a3a4c55487f915461dcc53280d5066a00223fcc73b1be90dfe3e6864d17f6201a007c595153200140888a31015e2a14189812d0bf615a460082a1011a1d4c54f8cbf0cd62d9c32486471c3e017c39a8447001e2a0444f837f033a01bc51480df01ba299452184cd0df62a8c3b78aa90d8e1e1e56487068df7227c19d8ddd17e10dfe44f80cf000a24344888caf16022c1c4b6870706fe28a406f80dd14ca290c5f886c70676112e554876f15450dfe004835106723efc551400f9532165400281111462) (ReplayFast.packedGroup 6 0x300471086031462022c7c08fb317b62fec55187170e6e387c44e834d1be22452301c67b000a08d410f8a2919a2290a18bc1b91502003c00482130b2a17ec002856912ea08ec1138a311452332c521400f8012084c0dc8a171532003c30686030f5e16542fd80050ad22a1437d8a9f1502278451881770cfe279470f87b50f6221a45388aa7141e0c5c4c7858300c201e40d7842f1491279654c8a170b2a2a1437d8a9f0bf62784518867f000a05dc0dc8a810012084c007860d0c2215a43f18a671d7e38845218079043235ac51d89d51e562a8a4f0c5951532285c54286fb153e06e4540854d0012084c007860d0c0600142fd8077046a08ac10f8a291476290c2f286b1171602ec06e85ab166a21e408c879b1ab22a8c4ea83148df7002410981b9142e2a64007860d0c0616542fd80050ad22a0411982390476089c51d8a311452290c05d81770106037408c805f0bce0a845518e2111422754101c079062900260dc8a171532003c30886030f5e16542fd80050ad2080c70f87b50f622a045388aa700121bec54f867b0bba30043578e21081e26144f289ed146205dc0458f8110d22a8c507889d13c127b603a819c93cb17ec4868907180e2b1448a871510f222f43c58aa2922b1b0436986d11229261635785dd0bf619ec39b873b0b0e2a8c2d08981917a2be237dc0090b2a2a6400782031c3e06e454086090c0617ec0028569113e1c244de8c070df628c404586831f0232fc55189658e6e1e2a37dca99001e180c30481b9142e080c70f8a81113e1c245d48971137632bc3da8a710c2217ec0028569082206740cb806100ea01bc0ab8a4914520a8402f80dd01be290c532815b17e21bec53c83291546105c4cf40098b2a2a6450b800f0406387c3d88aa70f6a29c40dc8a810c1a184430187af0bf600142b48a8500122a7c18b87ff146205dc4348a0f131e160c03980791452292412f8d1890d321a43e687e90fde2aa453c8943910e132c42b48698cfe3a444b286568fff01dc2088d9a862f1abc39b8f311546178c45e875f15f1002654c8a85142e003c1018e1f0f6a29c40dc8a810c1a18443048603000a227c38489bd131e301c18b8a310012160c3c5807300f22a8c5148a490fb310bc71e4009953200142fd800f0c0618443068a170406387c5428317146205dc4de8b010f6a29c42b4873f1e62292455182a1011210bc71e899f00be28a419480cf00110c5e03b87fe840706e454c800f0c22182430187af0b2a17ec00285690fc6080c5428b670e9e2fec40d881500c2022c7468b4307d621e45188a29033a250c4868a9f180e230c5518a811c420d2c3c84203953217ec3f18a17001e183430887af000a080c54f8b69062e28c45338e2100f235ac39b89d5102a230c551431795322da430686110c061ebc03b831710f2230c45c8aa3154e1edc53883150e6e2754218881a84072a642fd87e3142e003c30686090c061ebc0028203146205dc3428a671cfe1b0438089bd131e388403c85830e6e275440d881515461ee621988b7088f29c43db8aa684071fcc0dc8a171532003c30686110c12180c2fb8005006a17ec03b8a81040621e438489bd137626dc4c78caf158a160c2bd819d032a1cdc2aa83eb07ee055c4c28a7913ca3d2471787d9097a21a442b8aa884072a0454c85f70bf61f8c3f9860d0c22182430187af006a080c1c98447033a0fac20688170ea22922223c90d1222263c583857b0e12155444c898113521ee2101ca81031a2a642fb85fb0fc61fcc01a8a71080606744868911131e2c1c2c1857b0e121cdc2aa888d1142205c4bf8aa9154627143b787431c5e0ab421e41b9801e1ebc54c85950bf6080c54f844704262af470f89ed03722a1255ec7af0f6a1ec45388aa709561abc460884d0b363c320dcc595001e285c1018a9f10a61ebc2fd87e316d2231c40c83eb086e06e47104447953216540078a1704062a7c4298a310c22180c3d780050bf6111c33d85dd180227b470f87b50f620c4c7108a71154e01d425586af118206744268715121a1d7c3688c0715461fe455449ed8cf61f8c3a788c71029111e2ca800f142e080c54f88531462111c54248538f5e2a642fd867f04c21ff470f87b50f6229c455384ab0d5e2304426859b0e3d1ff633f87e31a1d111e54c860d0c22180c3d785fb00ee111c70f87b50f6229c455384ab19e61abc4608583109a2aec4c7875f13a2243455189ed0f15111e3f18b69118e0c5e40a88190e6e0fac6cd4203801e2a642ca85fb000a15a418b82130406111c518808b17f6317c70f842b0f6a29c2223c203062e16544ba800484070c5c10986ed142e2a64007860d0c061ebc2ca8005150a1ff470f87b50f6229c45538cf3088e28c41018e2100f2160c55d89d111da2a8c3af8ae315ee28a435d823114751ff654c8a85062e084c007860d0c12180c3d785fb000a15a43f18447146205dc342843916ea195c40d881900c21b0439b8879157a1bfa223c59515322a1418b82130dda285c007860d0c0600142fd8237044208b403b8a2910a6111c5218a3b02fa02ec767849315522a8c4ea888906291c2e0dd8824862f2a6400786090c0616542fd80050ad20c5c51887fd01161a0c7c08bfb197e2a8c70f873711361c2c38449e1980e1e2a3fec31714621bb450b8a850ffa018403980791452))) (q (ReplayFast.packedGroup 6 0xddc1648b030f4e0fac2178417155216145188a7900ee08e43e8819d10ae271e50989108aef00242e08a99000a285c0e68a85153e199c00e8e1f001e2a0444f895f0a9a1bbc29e89a118b227c45018a11121220a455385771c421cfc7da45778ebe227c33380050b820a843a6808506ee0b2458187a707d62aa42c2880d100e216c2bb87d10dea29e40ce84231461257e54c85fb024604b40058133002e18445188a3b02ee020c12880bb1002069c59a8e2107d60ca448cc73f0f732034223cb31056d007654c8a85001e2a7c3338a170a7a15340e680050bf600243f18749003a28c40bb80830d0a299c73f8e210d82395422387af102a1ee440d44478b821bbc54089a11406111c37e8233105228ec55380bb0e171d7c35d85aa888f31644dc8a81088e1c0c43c8e228ddf1a74350869f14762a9c05d8eea888f268462c897113721a9c381887911322b3c3d1401d95321d242fd87e3150a003c5408a9f0cce073450b80050ad204b403b8239003a111c710840d033a2434657894912da1a9c39a8e2f05120a9c53c8a650dd3131c19983068d4f1dcc3b7858514ca2aa4199888d0a2d111e3a48005054202141bb86a7059222dc2188446803b2a64542800f15022a7c11c8a1700ee04b4333853d0a9a073400485c1003a3884206819d121231644e38e7c803b1d2400282a1010a0ddc35382c9116e0fac6d48aa6801f2a6454f8667142e14f40e68005001217040078e1f04ce06e4710801d00f228c412e8493198e028c05d8a57147609cc35081331411007639f86670a7a04b403b8413003a24440ce8213045a124c05d8a3a83730de4150874d010a06e45c382c5050e333c3b1852b156d099e3d787b10f6a2a9c5718a70803b27cc47386f71019003e54c81cd06f2285c29e8a9f000a00242e08d0f0e922314007825d04ae1a9c3d5875f0ec628c451d8e210ede2a9c52b812d00ee1a84554887f092202ac1398eef0039073654c8a9f142e17ec00285690012170451485c90b8a2a8c542874b17b628c4096866b046e01bc0e68a81062606744868907121232bc4a48ac512da099c7948bfb0b16191c70f853b0b42227c3778c590f622a9c5818aa90e1638841a586e90a2d1c2e3a580050ad20a8457f8ae50e6a2994067858516991bbe00285c10dde1a7c5538b031552216c374c4cb0b0a38bc53c4267953200242e085fb000a15a42e28a850b922a8c3a58bdb146208dc3358a17025a01bc189819d195e25b44838ac500a23a34710834b04ce387c44f85170b0a1cd471787e914f2132c55445858ee61dbc53284cf1551099e0028051009e1d2c2b487e316ce39fc39a86c10ee61dbc5328aa9111a133c42d41cd953228a450b80090b8217ec0028569153e171454285c915461d2c5ed8a3100de08dc335812d146a387c3748313033a24240e68f290b161924323853b0b3e16846bb895f18b2017c39a86a10ee628ec12080f6839b2a6400485c1000a17ec2b48a17153e28a42e48aa30b8a2a143a58bdb146228d470f83130dd23a3471081cd0f5e1ec43da8aa714e222fc3af8ab909562be41b785270d760a0c0a783be839b00140278a29153e28c411b866b025a01bc0ce891113e624242e28a850e9615a42e081cd0b0e14ec2d08c590dee1a8434f880714762a9c3e6824116063a920e6c00500a2013c0268a29153e28c411b866b025a01bc0ce891113e6242448c890d127a1d2c2b486430c8e161439a87730ede29945548335110a28fc403826714761f4435080a514f2073427481b304211ba654c8a9f145228d470f8a17001217042fd80050ad2171454285c915461d2c5ed8a3100de08dc335812d0dd23ca42c586490c8e14ec2d1859f0b420c4c0ce89091aee257c62c805f0e6a1a8434f87730ede28ec55380f7096222fc3854da9833a1a7c6b5cc5912111ba654c8a9f146a387c50b80090b8217ec00285690b8a2a142e48aa30e962f6c518806f046e19ac096804f1d1a0c4c710819d121a2424488893d160e27cc6b585870a76168c2cf85a10dd235de3d787b10f6a2a9c57b8a708dd3170462c86f70d421a7c4038a3b154e1f3445f8b030962195c374870b83b61c2c4244d6b92320014028804f009a1d2c2b486430c8e161439a87730ede29945548335110a35ac51d8a3f0f5e1ec43da8aa714e222fc3af86bb15f135ae35080a50e06073436381b30412290a51fcd0d138e181c00a801b10520b745538a570d76258a4e3c9c718b21a7434f8acf0b5528d654c8a17001217042fd80050ad2171454285c915461d2c5ed8a3100de08dc335812d0fc623145fd8b67102a207402780510b0e1ebc1f5842d084239fc39a853b0b4616840ce81530f961b043b9876f001e241c4848a650a4e2b1462c8f150dee1a8451f8a3509b2216a68ccb4317f5343e24983790b52003a679c6710221334605e8b34999705dc12f8083035e05dc12f808308663eb2661c8c30d4d32fe2b487e30e92230c39a87a30f560a9c3b1837a97cb23241318379092616a455b4aef96d211f2572c56905421d4c5c9864900bd27963b987a693c32f9440346fb81060a843a68e3d18820ddc2178763050e0b12353c749054231040428377133e1d8c1628431050d0c5e12b86a683730de42148ae4801f1d2476d40098b2a17ec002856903720024109800f15020c5c54f867b0bba) (q (ReplayFast.packedGroup 6 0x21e44ab878c84cf2a642fd800f01ee098c55e80090b8200145f28aa3198e285c511856d0a7a15341338f0d10f2230455387690b5602ec51d86a51342280c41442678d3a1abc4d08aa71406223c41441cd84c62da4463857717163bd438e869d0d5e28ec52186d1154e02ac10a8491155221f4417891b039d03de00785fb000a15a400485c11452073470f80f7150a300471082671c320d2c1888a3102ee022c5ed88691f021cdc5078aa3180e22743c643119532073470f800f000a17ec07b8a85180238841338e19081e28a41a58a1700e219ec2b480090b8204b4338860306fe06743d787b10f6a24344838aa714e2301c56286af130a245438a8879117a1e345514267801e00142fd80f7150a3004710867b039a387c5148569001217041338a3102ee022c7d98bdb10a609845bd8f8117de1cdc62f8f0d15522a8c53c83eb10f20d3c3e8878d183a2012133ca99142e28a400780050bf603dc5428c011c4201c40e68e1f0012170409683130ce2099c551834f0e760c4443c88c10f1a2a9c4e887b113d50c4633d8d011dea28ec5218229014a06744868b01180e04043c680d51106299455484ef0da21fa47b04267825a01c433d80050ad23e54464853b0b3e0dec7868a5704e60c4207bca99039a387c514800f142e17ec0028569001217042b685c70a7a01cc336854d1546099c51881770cfe168470c8869141e282c6928d0d0b4603dc710873f06962cdc207827304ea0ad452b8a7105121d8c55b835914ca0a2c53c87ef1c7e10641f383e50cae0e2c369850681ef19fc00281770ad20a843a680891c0e017c76880f70da639da2d0c00f153217ec33f8a1700121704429826111923bd47868cff06f6290c34e86af1476295c5538133014a085c24888e7123a073a133ca99001228a42e38aa30ada15340e68e1f0cda285c039800f0bf600142b485c1031a04b41338e19046a10440ce890d120e24246578b011a4a2b14686896d122a168c2d08e2101421cfc1a58b37056a004c13982890202295c067876300be2adc0be83590b9b290c06a8a648b4721e445e8aa70f6220a4415869d0d4a121c51d896314ad16863a68005054215a47038a65067216143d187350b4a191c38a45858ede161474d8aa884cf2a6450b812d001228a42e38aa3039a387c33680730a7a003c2fd85c11192099c710873f08260dec52b80a7068209cc4678ede86f71d8c1b78ab68623084c12d89ed062228ea133c8c90e9a11447038375154e29947278ab70f621dbc2d2876315523c3452b824f04b60cbc5218a3b01aa13743528c6c839b2a64514800f142e17ec0028569001217043f18b69039a2a146008bfb0e9e3884030804f00a2022c2c38e8b1d7e39fc39a8a310a76168c2cf85a11552290c360812d062608741338e190696134476b8879111622047738aa3154e1dcc73d8b8d06f6054c14284b91f0a0bec42484690381099e10e88c71a02207451d8421085a029453c8a7102b609d45928192839b2a640078b690bf61f8c5148a17000a00242e0856d0b8e153455187491186207440a85cd1c321a9c51881cd04cd1a9e3f1874916d2230c40a87af103a0fac51480730a7a00142b4818d025a19bc0e5890d120e24245628c590d3a1c5477386c10da61b444b18a431552295c26880a710b6268c4408277154e3b0453845cd918610b43e586af0ebe1c7c2938ab68aef098c463871e84cf19fc0bb85690fc6299c75f8ea9197e1cb43b980f700bd073633f87e30e92230c40e8815034610cc78686af0f95003e50b85fb000a15a400485c1153e07340078aa30b862a145a18bfb1c3e226c1338a3102ee1a0c71a8bdb1c421cdc393805f01be2d345328e19066e09745f6878d198e06bc53c89d114ae0fac1458ad304e60ac2133ca99153e003c55185fb000a15a400485c3150a07345a18bfb1c3e226c3348a170b8204b44ba8313063229245728267019e037406f8e191486299419d8af886331cec4f6890d180e1e3419b834314ca352452b4267953200140048a9f001e2a8c2e18a85062625d450b812d031a17ec2b481cd16862fec70f86690b820a843a98b9315ca0dcc2c5864701ba0b2429d873514861074214831914f229c40ad87b5003b35ac0cb400f839a03ec54c8a9f142e17ec0028569001217043c2800f0ada2d0c3a585cd1f023ca45fd85ed132a266451886590c92387c29d85a3125226ac09689750626007471089ed121a24244a482671c322d34353805f023638bc14482a7065229e45328295898e0c1a133c2670926316412b8e7c803b00142b48b430bda168479486470cb21d2c2b68785006a0ab41508ae503722bfc62087450e6a033c06e8e1914ca21e43b7858514862aa4363885b10b2283c3e88949052a0c3a007c1cd15322a7c50b85fb000a15a400485c10a9a2a14333800f15021bbc00e8e1f113e257c2bb87b10f6a2a9c538875f146a388403c873f081e2b3c518817701062d3402f87270e5a2b8a5a6c40f000a033c06e80df14862994598c33315f313345af4ae396062aa47178a790fa2132c6fe88568d4f00142b4872d0ee61614353805f14ca25bc067833319652b3e44f8569031a08e434d819d122232bc58389f312da1c0c59786c10f9a195c0be8181148629e468b86c706522aa451fc8a5156d28d63af889f0cce0014150874d010a) (ReplayFast.packedGroup 6 0x186432c8e3f018e2a1452b8a9f0b8e0d2476f8ae390f222540ad8aa6959b0024518806f0bf21d341ba8f110d32178c464845115c61eac2d487631c0e1dbc52b8aa714ca0cbc053865909aa04942488da70339135630a861b14762d1412d846f16b60b7c56684d49e230dd4004874d0c3210dc77744d594ca2aa451d81d703be06cc0dd846f14fa13542264ef9960e27cc6744bc3885209e45e14eef918a393c39488169dd7226c3834ee7877e0ef420a83909dbf042c6d889030c72329a76ecdb10c7a340a595cb2b05bd3b6e6e18e7295c72b8c46488c50d313b660a18ed582ea06b2769c25f0bca020c05d813d1a6334c408c4ed181761adc2d54ecf8eca2132765c7490ede393a764c7bd109932c63a68cb09b0f35646c34dc98c2a186c05d82571b922d6a761c437062e095c2f84ec190f211bc28c4ebb8f8618a2753c0711db931b63a48c6c9d4b150472f4e9b896e213222ac455037d346e2f18d1a9d231c5412786ea9cef281449a43b38e7e01c4209867907663d6c6d94e6b827a344272fc5df0e96014a72ac68f0116163271fc0090bf22a6a029c59100a6161a71ec4ad1e5938e621c86911c6b04f41298e138356013c0d84e118f8237f63f2881a9beb1ef425c884c8fff08d42088679076606743ff890d002a3e926f8ccaf032537b634582551bbb04f40d849059116132c75b416d930e24140b64dd5940e215224cc4990962208a6e3c12b081606726d7c7530ac216542a0858c9b5b25c428c4da988c214c26cbc7c1103d362e16382c91aef0d9c1434d5f86ea267a690c8c506ea10dc72787291a3b207468ac619102d33fe3d88be69987108c6904cbf81120b22636c8c3103d31961bc8f1298bf13344c84c3d980e1e3260ec7ed0a0221d2600c6d111621c725f7c6b303b52f7e09d8e5e9797178c35788bd1e192e4e49f80d5184e04025c8c671082606725c6c4af10992e2e7b9878c97071f9c32b4b5f8b8e260a5a6cc2702112c96307857e95f332bc5d3831295cb11bc25e853495c70dd477d4acf81a2238a55ec0891705294e46485e30d62096c7864a3584a2362a511ca051281282e4d182b6938310ec16349b1887639b24d1cbcb126926160538f3e93071cf41a7897f8b0625d65c8878e92bf0b2c02882c292af1a7c3d88c5891a32244468493184ba10ac48ec8bf1b2d246e52d82b4922b121c41748e784a22002470c0a704e60b7246fc01b05b9234634f87b110511e1e36384d10f0d21a6244882e90a7130452947838106097408f46fb81aa0cd408446ef9abe237a366c289055d1a9e59482dc8ca70ce406a84cd13820422301c8e10e0d169e6a0819a8b4701a420983128b4310341a689308b3f00e40cb45858876206a2a6cf3d0215141e3f68bf68753194c0d6437f894e0bca189cbb103390c4663282b484cf020c12e8bb6839b19a40e6415b8962056a0e6c6070c1a30f20e5c3791db5056e35d884c8227227c334860b0c221c245ef8c1281ef205c323881e801300242ca40598aba19ec7ca400f8e9e3b4a004c0090b8217ec0028569001e03dc02c8a3102ee020c7648e190226387c4348a0f180e056c551889d03961e3439b8bdb1e61056e54c85f70bf600142b48059146205dc00780f701063b2470c80090b82044c70f886914163434507898f01f61bb450b80350f0a3e442e7854d150a26542d1853d0cda25fc37d85551c421cfc03c857e8227097c00285fb02ee19fc04181af0ad21f8c68c8ccb1d1615343588b8b01763cac68a88110b562cd408c876906ae015c7614059953217ec0078a1701ee288c00280090b82016470c81131c3e19c4208815b150a19ec6008b430c0638847948aa3113a0c620adca990bee016470c81131c3e104433885fb001e285c07b8a230dda001401a80090b8215b429e80770a9a056c551889d0e72072c3c689d713a227346b28b0b174e2b140cc819d0afe203448a8157042608ac10f85550f6228ec5218983154e2e2c06e820f1362229c25e86cd1a39072e1a6833b068e29245328a57010a35220adc4110ce203ec37685f7000a00d42e087850b9e26544bf855502b621e445e85a3154e280c4ff87b11aca26845d3880d033a1a9439f821314762004524415b882219c45c58a3b045633cc4868caf131e25b42bf87370e7e29241bb8c411c0e393c3b18a6513c61612089ca9900b238642fd800f142e03dc51180050ad200242e087e31a322a1403b866f02262a8c0ad887904ce003c00485c11532001407b85fb142e288c02c8e190ad23464542807702262a8c0ad88ad155222e455388790cde2da43f182a1010a1d441d485a70e6a072c5218783195e087c2688d4912da144c2438a5682b72a643378b690bf61f8c2b48b8b147607340ad82679c4227541a6840d0f1a3dcc0e5415b96d217ec3f185690ea20ea40ad8af103950736445889711a1056e11587e3054202143a88e2b0b4e207440a8a79148610c43d7815b099229c46bf848104de384428741139532285c002800f01ee330c7108075001217042fd88c3171628ec3f18b690e9220543d780591c46386451185690ada14f4337854d0396242462c869d0d4a3c345538e710ebe044c73d4059953217ec0078a1701ee288c00280090b82098c5f28cc71546295c0e68e1f0ce2099c542867b18022d0c1898e2100b201d41a182730e76))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec2b988d2863b28a471f831d142e0e9c70f866115090e9e00480051c7e2a1403986630cb628c454f8e390d52098451d8d1b014a2354551431d87660e9c50b8aa31e620c745188a8500e6113c4a8c78f13ae309c5858ebc889f00240028329069e0d2415e8e2114ae0a9c21a80891c6a3c4c16082c91476098413782790e422af466181b114e22df40b78a79024629f45218479070e06d41cc844f1596254218ecf311c7e01bc542831d14ae029c1a48db0863b264c486831d180e21e43c549939c7e00240cd819d02ba048c0928a431476090435b8e3c863b38fc004890d1222263c60389f31c021e2c31d889b111e202454f8aa70f5e1aa418e43a7876600240028a171c3e2a8c1d38a311c722a1451d8073014a235646a89d51c420d3c79648d588720a84044875105920b1c194836704de042c6408a56874f0ecc71f8a171546387c0378a85074e38844c1834f002a36c21d3c06f000a38fc1508751086e264c6d880110026029c052819d14ae28ec48689091c820d9c2568b01180e2d5c538879110f2235429c8a6504820e9a4c9c4370ea20014150806f1c7e0ca41a482bd12be295c1378e4114e204ac0ce890912222d5c58388d5115e231c5548a9f0d86329246ac81f103a1ebc39487e5073e2df453c838714f90ece0028e3f1326285c46a8a31168e388454280710e7e26fc1d9836f193d331603883411e51327e71f80090ec60dec2cc859d0bc62a7c75588911c0a2a9c3e184af19892d1e21a80891abd235650b8e3f00de2a144df88d500220054053819d14ae2434488836f06f6263c58385e30b0615ec54f87370c6a393c383876f110a2aa246ace3f001226fc542818d142e00142fc8db1065229140508e210e7e3c6419a88d50e4e1c843928a65019e0c9402f84ed193d26fe43c88c911662a7c55486c30f9e26fc3834a458e9a001415083291c7e01bc7038e4f14ca1dbc1978aa914ae1f3c1bd8e410bc629c454f8dc70d8622147de890691ab01f40818b4711fa18f446a49938012001450b8e1f118a1d2479e8f3f146238e421c8ea9103e1ca43e08e4f14e20ca41b7899300e601c452249939c4228ec52b8275014a264a79fc0091c7e285c70f87491e7a23147108a851e3236c405180a7014a295c51d836f0ec612b472782fd0e520a143e088149e7b23141ba84371e6b393c394881c818f031c2ca415b82c2066a063ca171c3228a4063815a9e5b3d9c3c74f2984e62c8416e4d558c7618fc4e58d549d572b3470086350c762f824e5cd25131e0adc00d857e82b7196471f800902b61a1c3478b671462387c4e58aa314922a7c1a7873b0b92226c77c890313c9272e0048e3f02b61a3c518806f16ce387c34386150c2e19642ef874b14922a7c4e58eab1e520dec4b188bf116628ec5538aa9024a1b0c0ce8ac11b753ca6524806f0012186430d86591c7e295c14188e1127e35946e3819b033a29c40b1812514f228ec20a8f1b89520efa76ec0a3014e16ac3b18a569d5722144488aa918862a9a4e5c32906820cd452b89cb14c927960378ea7121a3aaa4e5c76313c9056e32c8e3f0012056c34586911c3e272c5518f31150a292454f80730b8e0d3c44d8ea19eb63be475049cb801238fc0ad86911c3e1a2c00286190c2a186c32c8a8514922a7c039873f0b8a272c497cf5b125e042a4e5c32906820cd452b8a650ec60a9c3b98e051396029451d82531c79381643c8891171a2a9a4e5cef91206040c0678325097a139c2778a7915521f4c584415b8cb238fc518806f150a29240ad8aa3069e1cf42e38f5b1db9056e5428a3100de056c2e085c5153e2da44648e1f06f61cfc1d9ca57068209cc59088e082b72a14518815b16d2178c4648e1f06f60ecc1a08a5682b72a140048e3f1462186432c85f90d322a7c46287491e3238146d880a7014a295c51d836f0ec6056c7278aa70ede272a6d8c06f021636c447e863d195e2aec0ce80190af538160378edf002200540ce890d1222263c5838e050af53c6619483351f7e393a063c0091452001432c80c70d1e1a2c34884350112387c789c0051c7e357c5518f31150a2a7c2e3889b0f16275c5d48b0b0e0e18d47004acd9576263c4dd89ef19d1031e51880c7001238fc5668aa316ce387c3a986871d1a001430b86590542158457685c11e262c1c5e48a9f11361c1c3c886c30d8a0ca415e8aa9148613bc3be8e089e2701bc4818911033606740ab80111eca017a566c0090ea6001430b85df0ac22bb2063ca31159a2a8c0638b691c3e01bc32c8e3f1e622a142e38f1114ae029c1a48edc9e23002430c86150c3619645e18a711b8e2434603878b10f2223c553831d895e3b3a063c009159a28c42fc8699086e1d442f98e3f154601bc32c80c7150a2a7c2e3831d00220054053819d14ae24344888765131e2c1c553857b112a381631a8706863b002400282a1086e1d4471f8aa300de186430d8659063a0d9c5e1876512be0b245388aa705ce01340958895033a3b7c48882bd160e0c84383877d0d862aa218ec76914ae22ec1a488171b621f940b18a78818f002400282a100de186430a861b0c2e196471f85ab0146031c1b38bc312be0b2453882e5009a04ac0ce890d120e2c046348a850b8e042c15e8321063a1df425e84ed09ce13845548a4314f229f40ae87d51c09031e051806f0012) (q (ReplayFast.packedGroup 6 0x2e5c6c54a8780121d3454380050ac202342ca85410bbe162a543ca29001229cc00284d5842600245a38595146208dc1148a17153e23242f1844f06f600242ca83750bf2185c30a86991192178c4a88e071df61dbc2d48a571dba299419784d494e71d346908594874f098470940c7818e0e9c70c49bf82e206aa252c9010f210e9e71f80090bf228a455c8a170b2a129454283a700e6171c2e285c115462a7c46486a91a3615cc38a837b049e096c70d86eb14ae290c51d86630ede05740928195121a24f44a88a4911c30d04470495186ea1d3472744a5801220fc1f58ca51492129470f841307fa10245188cc514f11296004883f194a29242ca85410ac20fac3a78e551c36101c1fd8a711c2229e21d3c595142e2ae451483eb150a01cc1d384a5065225445248a4514ae0dbc4df8aa2948b09cc53949518652285c542807300120dd41b38aa314ae029c539810b003609dc47e890314e22aec5e485830f221cdc79888791b2e387a252ca291572165450b8a85074e01cc2528a4912a22a8c1a789bf8e7a36c24a8c009107e165450b8a85074e01cc71f83eb12a2387c20983fd08121cfc4df8a3114f229c471a85731a02050c51d8a9f014a042c68188fd120618d455d8b070e02160c34e86a30a763aec55349518e92231479a44a594522ae441f8595142e2a141d380730542291455184a51c3e1ce4543872312a220fc51483eb057a0d2452b8e5f1462022466a82c114f209e41f98a709cbf20fc1f5840b07fe29c453c8279190a013c1604a87907e285c1f5895f059209bc0448e1b081629c47208a57069229ca252c83f0542285c51483eb0ea2257c164826f009e022470d8a8714e6295c72084a4950f1d4441f82a114520fac15e834914ae390453883f11e0629e2522c83f0542165450b8a85074e01cc71f83eb0e9a2d1c79e8eb31c36387c137840b137e29c45228e41150d38163b786ea9b5f1d443ee881c998b29c40458ed8874f38fc33083a71c3d2ae65148009157233145518daf0b8e17245428687153d36be0048a170652186430d865907d63814542868f16ce386c70f806f082636bc710836714ad381650b832900e636bc52b8367149227546d8cdb1130536be53980a704de09dc0858a7111f60efc5948e5c998b2ae45148aa31b5e2a142e38cc49b5f0fac004868f16ce28c470f83ff082629e4710829f1b5d331655c8aa3142e19645148073198a38844ea8983069e36c600a8f2c998b285c514807315722a8c32c8db11c3e1ce44a880091b62387c41f82a10b2a2ae45518a170c32186c51483eb06920af452b8f11178628c4538808907e60b246628a789b6320fc150800915722a8c50b86190c3628a41f586910ea228c44af82c904de013c6d88a7314ae2f0c2524db1801220fc3488a310c32186c51483eb06920af452b8bc314e20fc453c84e71e9136be7468f7a957328a40048ab906520dd41b78a171492295c03880a711c224fc613810b193e2a7c2e28daf1509327e004868b16d2327a6d7c68f16ce327e5188b518826387a55cc0090c320fac2ca8c9f1c3e2ae45a88e21082628c4347868b150a171454f4b5180120fac30c883f0b2a327c2fc8d5f168e2d4474688c90d312ae60048e3f07d6186441f8595193e387c32c89bf16a2388420983fd081228c453c8a710d160aa40ba8ab9153e2a9c4488db11c9e1c8c1f384bd09d636bc5544db18e521dbc1f38aa9097a36be3e78b089a030aa419a8f1914ca33163918cd496a3002471f83eb0c3220fc2ca8c9f1c3e285c30a86170cb217e43a68d5f05422d1c7038e4f00c23a34518869914ca1ca43b7840b07fe29142f18aa914e229e477d8edd06f635c463385a914ae290c53e84d501aa05743648b50993f1d247774b45895a2d12063c0c70b2927963b084af05f10c7640f881d0c461cbc2c340c7818e0c7470c89e5001215040028e3f0ac2327c518808b1caa16243a785dd1c3e197454f4c9f801200142b085411c7e197c3328e1f001e177454f49e5942e28a400480050a8227942e080530ea61cdc72f8aa30b9217e42b087270e4238842c48071069e01340458a31153e1aa464f88fd198621e438f87151a02093c3758a3b148602940388101198a035452b8a6506aa33a627783249987327c4e8878c993f32bc66149e593ca28c400480050116150472f8e3f154615846528e550b12388439b874f0bba0d3c7538e1f137a27bc54f889b19d127960378009000a150472f8aa3193e387c6528e21069e1cec4f28ea711fa2434661cad31d6932967468dae993f0024002856100de150472f8aa3001e3e742cc859b0bba38841a78b8d033a24345808c070216029c0528a3b14ae12b43c888791d922a7c44a8aa6971b0024091812b0c521f045384993856e006c2be48d5814e3312469c6b517190ece44d8eaa863b031c70c8a29063a0ecc54285c1001238fc33185c70cc2196c5188aa31c3e10e44628749103e187c54f82610e3d15ce130844f8d52346a1d9c5c11c7e002450b83b31c3e2a1403985c70b8a2a8c54f86a91192346c1bd824f04c2295c5218a31014e05740cd890d160224f4227810111c203547108e0714c9113e1a08a451c410ece50b85c100122a1403985c70b8a2a8c54f88c50e921aa438f837b1e7a096c1308a571c4228ec51880a71e3223846628273024a) (ReplayFast.packedGroup 6 0x2a1451d8a5714f201e44ea80ab07de3ca2526c0830d1e15842f083198a8216220e5c0090b2a001454f8e3f0cbe293412b81cb171a2ce42f08b43142e388470f8aa30826226c51d812506312e36526824b04ae38fc32f8a171c42387c2098b8d15462a1439d83b2971b01d471f865f0b2a179c1bc8a3b14860494362815d032a24445838b4b154e22446dd4b4b8ebe22fc55b41cb8012165400281cb15c715842f08541001d072e526824b04ae38fc32f8005142e388403a81cb15462a1451d8a430b862754092815d032a2434603878f0f160ca45a549f989de1df419241cb9c7e16542f383790e92072c462837b0ebe1eac3b9876f14ae299451d8a43154e2aa436286a3092221fc26e882f10b62b144fc4a4d9c7e197c0048595000a2b8c59c85610bc22d0c2a08cc7001e162c5db8737142e388470f8aa300ea104c44d8cc306860cdc5264ae39c7e197c2ca800515c6285c7108e1f00ea104c542873f171a179c18b8379092628ec2d48125156e18cc43c88b3120e2aa45628bfd8d861f3c42a4b8d95460ece2e183b295c738fc32f8595000a2e24571832906da285c7108aa300ea2e3458f8a85148627542e1815d0f1e275c6b28b0b032a00642c14b8d9c4201d471f865f14f22a1452b83fb13aa170c7ad8f28963f1084274817b1e912b8e0028595171238fc32f8a171c422a8c03a8ae3163e2a145218a3b13aa170c0ae8125032a2434603878f0f162d2e19b888914ca2aa4277877d01be0a9c1924b1f95c600142ca8b891c7e285c5518e2101ba315c0278b1f084210b41428a71150a29e413a89d502c634ec1a1833714ae299405e8e75037e321a58fce2100ea001471f8b1f150a28ec53c89d50b8604941fd8633121a301c3c7878b068621e444a8a570a7212bc5534ae3942e388403a8009000a16545c48e3f1546197c05d86b7166a17042cd8b4b16b6048c313814914e2101c319890d180e2a144ea8ae30f152d2e002859517122a8c05d8b350b82166c5fe80dd16962e325fece211c7e1084216828514e22a1453c827513aa058c69d834317fa295a5c6ce2100ea001471f8b1f150a29e44ea83fb02c6066c4868c070f1e1e2c1a188791b06295a5c4c5e71a1d2d2e0278c56963f13a47a441b983722ae61b98009000a16546ac8a3104ba10d4543cc570be3015467741b9801206e404e87530be1264e0ae8196907f2d9c21b82c90e661cc42c68623103517c600285950ac217842a0858a837320fc54f8e3f0cbe17c412580050b2a06e44c98a7386e610dc3a888d7800a356446b45f1907e2a7c00485f10b2a38fc32f8373000a356462b80dd0372264e50b8a8514762a8c5528a4300ee04942e1889b1e6205743c58f73032906e62f381b88be31d442ca84371a4235642f8483f86e6095c41f8753000a33242ca483f84ae2a7c71f865f0012285c41f8a85010a165405d86b7062e30c44c98a7315461704552814911363cc4538840b1d5529ce12b8373000a16546ac80bb18ae03745ad49938ea200142ca8d591d85063e5c7878e818f031c0c78e189307198c23e48df8bba014a317c8b517110e6e67a82ae831f063c002419180ca275c4e88c2715a63bfc082418f831e28a410980090b2a06442b085411c420e6c54f86870bba1aa47ca85870e3e1c5c0078aa30e6e21e445a86c11c3e0d3c71f8aa90f9e37543c6439b801208dc112823114621a3c0458205947639ac5214191831e28a41098009142e38840c8839b07d6327c26a8a31040a28ec10b8a4302de06ac313814314e210241f78e1f14f2231c3f2881889ab327c1f580090826101c70f8a71118e1f045a58723103d0e6e7108071001216541098e3f073628c4345844f15460d3c54285c70e7a11f43c7862f13ae27445858ad313250e6e7108595042638fc542866307362a8c23ec5c70e7a0d3c038878f1306274400d8b1e873700242f188c9089e0dec5b48a571c3e1cfc46a419184262a7c11b82311462064451d820587d6388400485950d6e38e409e8e351c3e38f430c840905063c6c53841919c4200242ca8a8514761adc71c813d1c3e38f439f88d514ad063e5148a87000a08141f58a2909aa29cc10283eb1452084c0048a17031e0e6c518418f80120fac26a8aa30b2a084c11b8229031e064454f86a9147611f470f8f310816237c55c8a7088fb0fac004875116d2231c23e881f0fca1f0453c83f114e12ae60a48e3c89ab1654150821306ea2d1c7598a31046e08a454f85e3119214e41bd8287095228ea102ca29150e00141028a2909aa29ce55185c715091356514800914e61352102ca29040a2a1e0028009194a1a1c3478a31046e2a7a102c005150e28a41098009142e2a8c55c8e1f040a28c421a839b811233bc0b78a43044a085c54f8ded1475081679880090b2a084c71f8237043a08a4332806f153e1aa446f83671476290c5428e3d018a12b430d814903b629c40dd8a7d040a14d429788791182107418a8aa714f2006c1cd48df950a295c05383490f1e275c4e78b0b1652237c2c14ab98542084c00484370ea22e3455c8a30971b00243a884370b2a084c11b8229153e2da4463847d0d52207c3f287af0c46189c3e087bd171a29c466a8e3d147533560378e3f14f22a9c5428a5702c6123433182771b013316686882a840b13b410282d30e2e166c17c4ab98112))) (q (ReplayFast.packedGroup 6 0x5bc075805ea02b1f0c1df50138ec20dac17e4fc982f23f22808c89f0a2d403e3398706919705bc465500d8ac61fbc39a4c1198221462805c8b110e9402644388069f6f0d7c7db50078a860304019500585361cd2801c7b5080a304a64fc095193d400680081ae96eb2dd4800c02103553ffe12081de9ffb02fc17e4ffb8ce201f439c8312957b09840bb867f15792d365a6894a9ff3301c3c84ff78f6a0fcc4064ff5848214ca7f8c2371fe13fce12d86be9fe301ec0844fef8d5a3fb636b87169fd716f402f4fe98d3e1c227e7c3551f9d3f9e26f84eb10493f9624d839090e720844394fe38376082a7f0c22f1a453f7e03f810a9fbb1aac3144fdb8d5a18a27ecc6a30e093f5e0b983aa9fab1eb42d887a494b7296c1574fd38d4208c418b4fd1823e09440664fcf89c22f527e6c7810a02398a7e5c4e7082a3f263f783e69f8f1df47314fc5849623927e1c7c10c513f0625382d09f7f0d841318d5c9f77088444287029f5b3eb41904fb9854a3ede27f83249f673e647d6c32509c20b42763cec7041d3eae4518821108d3ea61b680b917493e9633f81a89eef0de47bb4f8f823e04641b880cc9f0b1b6c2df4f818aca16fa6cccd990b293dee278887499bb037466e4f7984be19fc0d74e8f8db23a3a7b3c67f0cad0f760fd83dd030d3d9630b858e9ec305d45fa4f5b8ebe1d245814f4f97561c1a79fc6d50b7d3cf651985b71a0d3cd63a487aa9e5b226420682391bc938361258e0c9e371b1c11087029e331b5438d4f1396d231b2788c1d505f606ec1694f0384721c2277fc14700653bee1108f8e9ddf329c0cb4edd96520b6a76cc47f05b53b0e12e8ebd811e0482561c27b0ec62b0a5d0cba1079132363428c8c9bcf108c6f34ebb967a1a3c2a287250b112f8e0bc868517d9247e390887483df1b1c5f1891f03dd32161528c8497c722245f14eb586f22d2a755c949061d3a9e3a7858e9cd7037c1b2811a9cc70d741924e5f8ad205f402f4b6d96da0c1a653cca712211ace46086b30e3539767d5878a9c6b1d8c6874e118d1605040d84dd58d5e33d26e4c82110dd36c63b08ab69b2f033c08d4c6584c631926c3c89d0822145a6c1c3791ae3232455b4d238912146268dc0dd049a0462687c5470d5216aa681c35d162134062c9811b13aa03e267acb6911721c7a66ac4b71ef1333e19d8306999322943d54cc38a8a15642c54bff926624d45d489f317fd327e13d80bf0065321e35485dd0d0e1c7a2dac5b50b721cd25f2c6ab16d21c525c4c37304fa396a58dc41d163528ce3998725058927561268f7c89ab19ac11b8196875703bc276820e86333dac14d8e48862f19a444d870884cf197c1108266837300440cc417b801238fc2ca817b0396387c0dc8213000a0eac51886650bca0c5c343831887571aa42f285f914650c5e0048a170b2a05ec0e58e1f000a17945f28aa31e622a140dc8213198e0c5c71084d513aa2cd41948b89147604941d54b89801216540bd85e5000a06e41098a17198e2f945518a850396387c79883171c4213544ea8b350652330c1d5c0771c7e295c1d58273002a0adc4998ab99aca2c2c0cc8aad8c7a15fa4eac07701460eae52b83431e510c5e2ca817b0bca00140dc82131ab2362461880dd01760eaa0bdc31702f638fc54f865b15090c5e00485950bc2001404381b9149a0c6454f8a311b9208b451d417b957200242ca8005142e06e41098a9f150a388403c817b1462020c5c48e1f0e7e0c5c551889b155a03740b78c5719de0ca44ea4aad801216540dc82131486086c51d80bb0d6e04f45ad49d59c7e0fac20f842b14f229c43e98275073b111c40543178b2a00140dc8213062e0de451d8c5704360e720bdcab91c42285c5428a9f0012165400281b9042617e4643822d01ba28ec18b80bb154627546618aad14f20aa40bd84e9041e081c37181bb0fd6398c6b84aad9c7e0fec0b18a850b8601e40cc890d1a4a263c603858300361e3c159832905122a1403c8aad193d330e00485950d6e048c09581df095229c264fca850b8601e400285830032006c0cc890d1a4a301c15b878b066e22245328aa90efa03a255cc595000a06e410983731572356462b80dd190f2a7c1108a42976f302437f4a8781062a1a133c15d033506e60dc800904ce1a1c2f58319800a16545a185610631124e40f87231031099e00482631c7e17e400285950bca1aa46638be50396099c50b8aa31c3e2a143308079092628c4519c0830d161c7c38b88b50dd605bc06e8cef0a52315a249c73b09aa295c1a18273056e3ca449980111aca27b2133c26715723882133c0090b2a072c00285e517ca098c6638a171c422a8c70f83731ab2361c0908bb701ba028c2d480bb150a01dc71f8a4302ba28ec0928665000a0a8413383eb058209bc0ca890d127a295c532833105b9099e71f866504ce243449e8c070b2a295c532833100121aa42498879111e1c7c30c8aa71cba2132249cf3114ae2994198878c84cf066c319815d024a28ca0e5c263118e2d220dcc1b9153e00240028595039628c4041826704ba293450b8e211712387c5428a6509260fac1fe8b8d99de05d453c44938e7e01e471f865d07662a8c2498ccf0146295c1958f289713388400480050b2a293412e80830d2210e471c8b89172e348c0d78aa314e2015462b832906da) (q (ReplayFast.packedGroup 6 0x33263ba8cc89ad735ac0ce4873914a21ca897c22d15e936ae3638f1b02b236aa724c29f1c9144b633b83ff224d44ae04a843b17392be63848af9137544a614f900ca24f22143e8880687530b2c018802d075144966ed8cc2a2470a6c890c35305890076097840b0039447e07581bb0421180e2e486029cd3220c42d4d2980e639a21cfcd29073d180e44d8602a23b222c42a47ff86a201bc2e387390ffd334e14e8cd2a23704ac33a819c936302244d8511984760ce4263810b16de404288bc089053a108c16450978ad20a9c84b5115880e0672713c7491c4d444e323911180a21cd2887c04d1f01111e13a873f088e43a267dc51719f6215a886c96f1a2d440e20582372205442e4058d3510a9442633f86e29b8f19946e3486590ca1fc279ac8c31e69441e279838ea20701bc88151058e922314740504f9166413a301c6770c05440e33b8dc7186a201a880c5a90b4a075a775c65d1dd543fe1ba87aa9eb304ac20182351eb143f609590fb880608d431950f384ee43ca87cc3590f4d3b7e32f8edea1bf1d847ea48db91b6437a87bc24d0dd543d61bb87a6a1e711fc17150f193de263c2bf46938e9e1a4c2c350ef8ea210ec165439b880211fc19f839aa1db04ac1f8816303312a661bb877111861eaa545ca990b262a2a4aac6cf1705236e46d8954a19705dc86550eb84be3e927c3c0df1f0d43a639f8808a1cf13342874f9f82ea1f941548f9ea1cb196c70050e1a1c206b227bc4f7071d33f643f822709a233f486d50e386d20a1a870c25102a9397e1508e5ea1bf120409883a0a1bb08e433a88a10c0530b60c9819d02ae30b286dc4831132144a86cc32b21af09c41574fe380c608dc32f815a8607138c7f14301879e0f341818301021143560688100a1a7120c44b851896ab163c5aa858ca1a32b342c050cf84ba433a80cc17701120a6480c50cf810643361b68ba487c3107c1f050cb8d0a39fa864c3790f05431e19a90c580fe0ad2861c6970e39430614783f507a131ae3e98c6a9f9b0a5c7e650bf9156207285ec29901be356402f50bb88ce0e3a85cc6cf0ef203b47c050b78116163a72fc0dd1cbd42d647189069f2f03447cb50b3846e1c026b7c5930ab235ba3f6c7ed0a060f9a858c2490dd542be12b8f14a15b1044115819aa15708b463b50a9848a08226ffc89d1bfd429e332815a9bef15646fb4f8d807a3e32852c6c51349428e3ea8d08a143092c84fc37318ad42763a9809d0b1520164028631101917d63b7874d0e6917ce2fa85930be50ac6204834304e20ac2371c6cf2105081e10582070b761b8a320c8e90c8140662b29018a03b0d2480e509b80fe1bea84cc4710a1d349e693880aa12f1dcc84040c5818a1aec0ee5095869a0fd45de509389de14c2848c2a70ee61cd2847c56505421dc402f864f0b7d4236369817d0cad422e12f8cf720dd32f636d8cbc9e4706047915089851a0cdc15a50878db61dd44559066a10b083c1088241037d420e46485d70e3942063a487e30e6941fe02b82aa9faf1b741238fd6a0ab0a9c074467980fa19e42c04dd986d23762731c29706ba398c190811b09e602d416848ff81c217545a185bf0e4223fa77ecd65184e3bf250bc5d30aae2d9c82a8a16a0fb140c8054b838cfa2e0a7e3c2a50a023f1a83dc06f1ad941e62e380670b0141de44e83f910153a463a9808d058d2f6613d836717b131b6464874916d231b4748881d085a41dc2fc87cb0d5e2d2c2938cf4a0ef2da42c988c90bf61aa422787150a4e093c76586ea9d232da42c988c90e521f743f187a30bf61694748844e98db2da43a488c9102a31b439490690fc6149c22785fa9ae7221c20884cf1ae53a9e5a185d50d023a9a655cb431955264e1108992a0eb376c59e4383864e0c941668382a0e722342688e029a33157468c4bc78b2617545e35071816a023c08b506f8d9e19fc38e506d97a2025c2c6506b8e46393c3b687a4a0d31c8c3d5449984ae126429a4ff38d9e2da412c85d90e393d762088f5c9b871c747f987149b7736ec24886a31b85419e3ef887488bf00bc01085888143119422f8326813f0284001809ea0cb000c71450638cba2cba830c75711561f7c712c43b1c4918160cd86050325368601c8da0a0bf08d40c986051ad92d8e4618b488b4322842d08f02942f1d545b14a15942e164c50a4ebf8fc63afa82ec1ff00bd416e27788749667183c0ce41ab827608f40d542b196660ac27ffc4a91ffd41665eb90578b0e4156012858ea0a71834406501184764042828c4a706de14e2827c76f2065117622e8390a09b05c45c2504b918e4126356825b0e3d30e635c8c38a08f1f7440a4f9f9f3e3d225fbc2a90fd605d420f8bf6a08b050434586289f2710e47408f931035410e2a2858ca08308dc0ce4fb3809a3eca81fc36704f2396a81ec13f173940ee41c8530a07315745fd5037918a40c23cbc8170f2e1cd281ac43504c2384263dc36718f540ce436887509ca208a818c4371a3940be13d8367086a025472d4e49883a392458d431986b60c62816c367205709ec1615029970e008c7594cb58ac632d2813c8b312a140963ee877b0e69408e3a887e315dd408620e8c8495cf2b9c083501f89ca14ca80ec0a9020d3f8e1208fe2a03719543f84b5386b60a8420e8b1b09ce1c8c5a9805506494066076805ea02f) (ReplayFast.packedGroup 6 0xd846fd4c37986e056a90ec46905a1486e43f86c3134d246e48d815aa43302cc61c521785120b1290ac6e10f02141443a4b6f96de1462909c34d0f19484614680d30611483e57e82dea41b19ac11c88fd120632bc583920b833a182c781520980d6056a903c7af0c51044e0898af8a40b05fc5c252038cfe17742a1855d1a7216228e7c8c3239d48062f2867b0aba45128ffc2551e5547f657886049a5b34b43008d2a9e5f1d4c79751fb84c60db429c51f9894e09e41da51f78ea20c628fac26f006547ce13d80c31561478e12f91e2a2d71ef48b5513f84be44fa3cdc6a922ee46f43cd8c3e863b1d3c18e51f188020ada6efc6091bbd47ae12991eaa3df05cc1229000a3db09ec72d4b75848e05cc5ba51eb8272030478a4c258f8230928f4c225201d479e3b98f54a17f1f7485f51e584ba478e04781b09d3b1d3c74e51e1918a0de429c51df853e40a28eed0290e5a25424edc37913b52be633b819d15f224443048cc0a3b70d3c4d151d9895205141df51d78ede2542005c707137632bc0cd800b1ddd47564628749102d329e32f8ca70c6530266048eeaa02b052c80a4eb58bce3ad28e9c3730122396a814c74d205140562559014a0570a6c815468d8a82376c34687550b0d45263a785e122911e5e3e0827d0fca0a7c3cb82c2a2931a348a446ef80f219b437751d18cfa38aa8e7c7490fc63a8a4d1c9a3056947363e68b22a39708a40528c92a383026c8e051c38536470a8e4c8b90925471e46185e90639471631185869b5f22b46d751c3813a47061ae82c8a37f1f7440b4e6f803639ba8dec5ef22e546ee346874f103d46e63f088ab102d46de44d86691019282605286a1141146d612e808f1efd46ce35788c1235f17948d751b18d3a3c328d7c2631e19450e5a185e1228546b631f81989aeb35d44044eff81823bfa8d5c0bb04a2077a8d4c0c103bd3d7661a8f5ca34f1af40ee4bef84aa2fba8d2c1731cb1468e1b49154a343030c1b8915a988f1774623519f8ec60dac3ab85e311861eb28cec5430aba46228cdc6810aba177c82b51998bba162203dc07b0cee35b28cbc5e50ec60dc473d5195825a19c44f6519384be04828c8c25f1691323e35a8c8ea31f12cc0ef518d896a21328c5c22b15e92fee2ae809917f546262ee8692a30f178484e51858d5217948b951838d5241128c0c21302412eb644c869f175a14628bfc67f0d62095409c87170c9e06a202cc54300b145f657881969e5f0264797517b800e00121cec0750cca0e726e8cdd10a3145e623288229e132ed47844e9b8f863a6a8b6c6b9096e45b28bbc5e7016e16aa8bac74d188545ce12f8bb50e3d45c6219881ea2df2284739516d829207728b5c8b9103d459e32f8d651752459a8b4c7bd208d459e11c87070c72066a8b2c7c70c51458e3279000989b023c62648d391761ef4469516190fe3d428afcb690d5218a2626c439189a050412e81b09907023c6414ae78b8a08c45734fc5816e3f12590c14b0a8e02dc59d43a5882a14cc1d283e285b309c459082d8895b12b412b81d4956312bc558515d863e208c22b8534931b1d344c6515b8bce3af256ec6af15b945660608d0e95870dac5614ec19d820bf28abc37722ab02440905153913a1ce4405515191263f828a7cb691f87052c7e1514da0d2402e3bb900a9c6b178c71a514b828202540194b6f96de04028a4c0930b21451e32d85c30e0d2ee645b8bb8a28b150c0498588a28715742c551419b821c0a89fc08f1c2133d63558cf497831a1c5e04fdf86823f7a89ec29b06b61d4421b82c2a24b0ca46ae4dab844236aa223c409088d23fe2b088fe8b4308e42d045a38ce2168a189c67106253b2e4618eca9bbf19cc6ef4f1f80c63c7a1d4c095075100763da801c8c0708dc301511987f24462713c4271c4d33f63638cfc9eb301bc7ac50dd8b864372158c73b05613bf60318efc9f271f8c7c94a4580e229121d9c65d07652b0e3a68ac29a0317946804ef98cba3be2566c65d15991e1e113878699971a1466549cb80f2272a56bc06f15ad259e33789669aff08ac6bf511b80ee446a1cdc27107352a662f78a989bef164c6fb50738d8e41ca50bc755142d398e0488e629f7719dc7dd4f3d8b5a3cf25bac68516e920fe3a7883e863b1a3418e46538446194a4c6c09513193ae61fc8eb887970fb41e54d3b84ea34ea689c3ed1a2544862f29120a0fb1d2c8924f9780c63e5a835c72920d5264e32f89929f6f1b6483e4fb380a23eca14bc2971f6d3f2e1528fca971310a45c44e35818638d277dc65f1df5234e3b288d29da71a2c76949578cd2255a89dc95d07a11fb60bf87eca15f02ec85750b98bae42e26ecc0911bb1413620f904ca07f10a481f4cb58ef632d27d4c2571f5140d604a9034a06f1d5c81b4c8d884e3232359c25b0d6527961b789e48c5f093c31745738d1615ca75dc0971d75360e2f78d8292630de449849b5916a26d25cfc13b173d44e62fc8008a26f0a943be8326a2430964358837112c600947be5075853244826adc66d101a356c2bc4f9197a2376c3a59137000a41d404b90570bf6155c7c8513797a2376c045858f0b22156c2ca85411f212cf62ef8b3ca26b372c6ae5133903a205c30c87ca98db178c6364ea98faa13641e84c4ba20a312c7544f558fca3d52898c40d0456064a1bfc27f06fd)))) (q (q (ReplayFast.packedGroup 6 0x3822864cdcb01c24322981cd3902862f4420c8ed4a35b1e344eb89d11aca2b4c5d382b71016005c8d653018c7e002a97fc17b018d4bf600b89eca5f70cfc0558f28a5f318ec2bf5141a28220ba97bc7cf22153a86207889f0e7e01e432e85c5069608ec7504a458682291297ac4a902920efa979c38b07714bc6209839ca5df328c2984ef99df224440cd439d8cca0e74405801713e23594319520b8bf22a2a861c24d0da61c72665c5f902ee097c5ef8cca9d07097c861470586c23a0a2ffc7050bfe1c1a503c4cb0f22281c42b4d9b9142482a0f3c73d0a7a199c450820282db08d41a885c70bee2284905879107ee275c6b28b0b1752309c0ca857b0e0e04242aa81e702d935f62e182391b3533c613a8cf11af921c63ef88a3102d126624c887092ab15940c089549fcb1f7c45790329ec70fec7b1479387763f941df41058b920cf43c9890102094bb619d82948407170c10152eb8f6a102c6b54af9825a104c03a8af8a5d304b420989ec99ff1a7c67f4cd18bce0dc466852e788663c4a0aac1a9035e10cc0aa52e5845202946d952e387de0aca970c13704ea1ed41d052df885614da7e8c5db0b26039c7e88c0ca5bb08ec2e28ddea5b712dc1de52d9916631fa6a6c4cf1a99377e207873f1bbd4b5e1fa90c49d5f1b7475752d587f22db26efc89f1bbd257e1b5895ea5a721ec88549af8eea1b6c45989ae99ff19a44488cfea5a314f439f8582a59f0dd4214895ea59b1dd47c24c35882219c409787b5033a30d480452cb90f6349a949c23b0696103c9494677913e19da964c69f0f622f72963cb330e114b1634f88d11b821c22961cd0d12290f1620982370e7e171457c860b07894a4e39f9292a5830a3495b52bf82e6195a8adc0b722b52eb62418bac981702a460547018d421c02799c24b1e65427e048909ea57b024416252bb816e1784049812097071b4c0bf8b828afb15f483c52b98cde15fc3078198a16b42d40cc52b786560c425eecbdd10194a6e94d878e905b1ec4352834b112612244169150a4f319c493c8c351f5d33ce1148cf293fb08a44fe8cf29a47225c691459fa4f208ac2cf4d238456348a95ac80d0d3a2f72959c0a31ce14ac62d28f0c971f3e245c7878ca55f00fc08452ad921a3f8a955c8af20614aa611481949fbf02a47ef52a78e7a0d343c94a2d80d601b451652a5816e023c12285e706ca0482951c06b06292dbe1a889758b8e25d257dc22f16dd0c4e20883128c03371457d457d8c0215f2089c4110225377e1e281cd1bbd49de457905a966726ec657866f00d62ccc93b528b91fa0c24657928aa54314644fdc9fb10554a7e4e8860d253b2e9c8db529b93ae011c4b34f719ee215fa905c66f0472170c3c889d71aca2ea4905529993ae1e424f5c73913d54a5e4e7860d252b34344144c7f86c631fa949c5c51e154a4693382b4a51f0a342678b6ca51b19bc91c52759dfa275a592c069056a24cc6b2927516493fc6206920d1fe14a2e0228604a4c7499c3c682b513ae01146b28604a49f171411d80670cce22843c889d716162ea461387090212181c9314d5b80ce08ec44f85c5039a0f143048d5a93d719b41a8889d0b8e1e3418a89d10c1a27aa609c9d713a22c2c5d385790c1a304a1e2c667039a0f12785c06d1e1623f40848043008237aa785c06d15762b4c7854d2d8d4a493a5b7c48501522dba4d1cd2d0092268a5eecbdd10514a2612783aaa50705fc32b50f191721afa592c66f1aca2c2c592819c862719c4189890d1222263c94143138ce20674189860f21e1044e44f823902254a1e0ac821d0c094a163368933126a2c2c941c9f320a615fa940c4e90a5d49fe474895b07a12f4e25b8bd2a4fb22444064faf8f623eba93bc66f00d649da93dc0b304b2455a93cc22b022149de4de89bb131e32bc2bd9275808e1812939c12f033149c63678b690bb2231c131871ca4df13c4833526d915e419a935c37301222e92934c0b524a5499e49989351aca27cc189524f8f62493a932c2491b2130361b28c0c935f13ac4d7510984c24422931c0430af5498614683330569497e1b280e722690d561aa8324a19b02d4866525d883e05e48004027811e09741b98435173a009c5d2503d84ba023c215903ca4b704fc2198b9c9f6304fc7d84d9189fe3642783c2231e0d44560d4802702313a16097911499473a146514acf80c6056456752598f1e24047cb525784661c220c9c12703252d76068815916b9495605180328cef19dc4034f0f84423c3a929c09319f2046a928c6d50ba22f5c919505b8f02416a90cc7b310653c660a382572431304667b8f188f2b30443ca524f891234fa926c4810f75492e138847f055e351c16d52498b86196c6954fcd81ce3f32923c6c50c8137ae0368deaa12712bc849524581a60a3419a9228a487198c2a9923b8b8e48ea920c4891de23f8291cc5c7247148fe39c878ca47b1b54919523b8e7a0d3c4bac97520f148e61a88235081a1cf477e923793ae1e3a91ac0ef052d48ce35588a70e2948c61ad8ce89e33098c90f4bbba106185475648b59732185445a8f1892f325e44cb41cf832e2eec0e7522f828e3f6a916c505064d48ae6e58f76a45323744a5830899c303bc670522791123d42779c5531de52ff64428bfca44b17241a7878ea447243c2c05221910a1f3c361910aa43f) (q (ReplayFast.packedGroup 6 0x48120b6cec7215104ce3a48105000e0ddc21888d6820b17e454580070bf204ec0038005026604144a182a10ea215a43f187350bf2157c70d800900de164c3b8877f15062974548833d0b8e05b4547867d15de423470c89858ca629020b6c5c70cde14f40038001000a0a842fc8009196a164c54b806f025a08dc0b688891c321e4472089d7130a29524a1c2a10ea215a43f187351b8a05dc7f58a66820b001c2fc813b000e001409982a10ad217e408287531d1a2d5432386490e6a017c2de9138829f09e464a4105800e001409982a10ad217e470f80090b262a0c039866d020a386c096814f1c3208d43ff8411152206743a68df70ee2241c7178735152e2b1453b87cd1285053e0998e1f000e17e400485931506041470d812d0cda01cc29e8abd15221ce42e3831512fe226c1a48a8f029e295255ec4290b26001c00282a10e9a1dc46af83751d6639047d9826f14aa2974053832f15a1041603980070bf200242c98005054215a42178dc502ee406402f901714ba033c52081051c32088c19c8653099a0c2c2e3894b1522309c7368101014e2952082c007000a05dc15085691b8a017c0678073168e2af45cf8a91151e28e444d8739014a04120a7c4a706ce09e42148ec504b6053c8fc8bc30f8a23042988ca305ea0bcc3b280c89d8b129c1b38279085214bc29c88c10f8a3d0c65182f505e616a43b34e938ee23e026fbc7e90be9368e3b98fb2826717e40998a8a9adf106c7a44cb9912a3f620aac88d10a904ce09987e3000e00142b485f919721cdc0048e210b260554548873d15062d9c6b78b550b6244420aac0070bf200242c98a2700e200142b490970ee205546d18a5d210238bc70d8a83066a0a2402d8a77025a19bc5ef83fb151e171411b8db313da004c52d4cb99c4204cc3f18007000a15a42fc8cb90e9e2d9c5aa8051009e1cd473f85b9227132e62fc8007197204ee09d8008997332e40998007000a17e403880090b262a44541853d16be19bc3338e1b151e1b3c8654ddb8382076a65cc133000e3d9c0038005212e1d242b485951b461dc48408e2f00b605545ef8e1b144e29745418a8f14ee0cd433785c5046e0fec4974bdf8cfa1b3c73f41558ad21dc4840805100b61f8c34284332196312c0d68155239e1b7465c41558bf21a145ef81549b4717e400385950a9e2e42099c1330bf2001c70f80091c42164c39d873f0a9e2a445c88a82988f1dcc87c4af98fd23a4a099c5f902662a2a555c6af17ae311a099ce1f02661e76514813b8b26289a099c1330bf2001c70d80091c42164c2a7879d150604ec5c88a8f152208dc2e4889b15f11e7600385f90012164c3388075082600142b4853d0f3a1dc45558a8f0d9e42e46d185bf14ba033c075833514820874974890d160234947624aab8ce201d43768237264a2aac9744b918ee2001c00285690bf2376c3a58df72226161a3d0c6470e6904ee5eb8007000a15a42fc85950a9e1b3c2e880530b121c8c027865681ff04b44c5898f121a2e4407f88ce826717e454580071ece04cc003800502ee15a42fc85950a9e255c3d087710276387c7108a27150628e4038840f045e0d2c96e866d25f624bc4168a8f14aa170454a86cf176a1d8445e86570e461e8a3d0c007000a16542fc854f12ae387c3d08e20827704ec00380050b2a17e42a789570266443c70f8e21144e2a0c547807125b9443e3b881770d9e2ed46d18255221e06a2099c00702663d9e2c991389ca317cc2d54e3b814600440ef869d0ddd2bae3678f668267001c00285950bf2153c4ab8e211c3e386409987a1950614f43d0495782ee15a42fc8bd101162bac71d85b30e4e017a3d0c66d0f3b01e45138b5f152104ce2ca8007000a44247c88a830f3a032451c853d265204cc3368079264a262c467826f04e62954253836f05fa1d84547895715291e763b8842b02ee15a45cf84a904a63944028804d0c8e190c39a8f810f421e7429c5329814a289a992d2d1144e17145474f4384f24c941dd429d828610bc13c8369053a0b0430c8f42a5b71f0c0a492da876f0edc31383b4a64f08b43508d6aa64b0edc259814e9dbf08dc76f475788621d5c4af455f8bf602345b3855f0eb62d52559c279017a0da4559495f84f2257a3bcc779191303bc6444d4386ba037c6a14db586e636d2991c6d91dd14c8643c8893154e1aac3e18842a63f12f41f3531d80de35946b64fdb82923f6a5bbc0150c6a15ea31cc5c7046a198c03b88a10f22275c6b28ba9184e451c085863916ed14362868f509903104439c823907652b5e11a80a715ae042c00b8c80a637052435682590172463a98cc34d0e7a01e42078661113a1e344eb89d116162b4c5d382b71016006c97c5317881e221c3e7839c925f01e449753158b262a8a480c78f120234a2353c9cf002a1a9a989c5c5046e2912737c0791a4a263c73782b69d3308ec32d85c500f210343198d6d0022006431e8e991dd93a5e76880bb029209648808e97193212740e047938d12097c989429d810a0da43c9829d05814c4e0a184331c253b5620d81430d22020c76a53118a020c92987c42d02861a4412e8e12a61b050c3488e12a617050c345842f04be384a984c08519614c1e30a871a96e7050c5b95305864a0c8427982d0a3f7129c8fd4fc1892a3f021d3c1430d1610ac1d34e098a0a) (ReplayFast.packedGroup 6 0x3b160458ec49ef3084c7094f678b621cd27b2c74f1ca93d263f28fa09e8710e434884929e7f0a1c1634f238dc23dea158c28b05613b1e36291e89d8b1d4c21a82a11b1538be34488c70872098470986211ac1155634582610aa933de34488c708720984249861f1ac1331e3458261000e038467b80830f06331c08c80cd209214a47174e8f81c2021c62740eb81d63a3a759c6ad1ac13a4e044843b0d221d6c7ce858f0c46189440f87131c252b460038ad09cdb1aac45c8d60840b088c11782049cbf0d5c6154e2f827a09440d84dfd921e43926f1c0850542378a6fbc2751685378e16390e30591338e67180cc9b2b02141648cdd084a061a6b5c2390806446a5a1c34d23e1053634487bd0d5633d4314825902992bb67b28aec853b02140708f6105390ede1c883b688bb001c0028c51168611726abc7f10e6933e603a8413056d117667c8007000a03842b3800d0bf6313c13186871f460db408c86230c3a0a0c066871f0a524bd214ec29d085e050c1b9825d1b6a384c06686190c2a12a41dc852f08ba0762672c65f0c6e4c0208ac007000a159c1509017085e038400685fb0ea21f045cb86910b0a235c39487dd022a256e37385be9097001c67c8b8087bf1dec79f42e981c2159c153877f1f0e0c84192818705d20b941ef83d9076d0f364ad896f079a14441c28d56814302844254ccb8286020c07087710ace16fc3c98b7104be1b540ba805b1af2046480d83710e6a03343cf86ad22e5330645b876c923b0de41318d83119224748fd876c99470aa43f285b498b3218c3f84bf5980e44325f3c4ab117e14c2179c42904f2129c1b382f3076e328c2974ad19d1a2abe2e88b808e1f1a243e08433028629cc24987130e1e18a42a5874f216d29ce219930c94b31f3439a49878c3247124aac25b16b5250e20d8dfc91ef174467245f1809a17c2438c4a91ffe06ec176928107211be63e086890df11bf64428f508df310b446384928aab23043558d6083c703ac6ca417d86d61db2099c00d1c3904b63df8870801b17e40068a8a820b19f43f188ad0da21df4730886d0e2a13ec3578822801b041400380050ad217e409985c10012164c07088ff1506003471082a11ab2397c791908f00be290453b8a9102ee195432785c31c36300c7c08a8f025a01dc52e877b18a2135c54b8e1911160cec1fb821f01b3145c5788c2c801b001c00281050bf200240708593026617042b4800d1c3e036454781e724e21b3c5ef895519962a4470c8c031f0205f453b8e1b069a29743bd8a4107ea13241458a97043e222c5b640d9801a387c00385f90012164c08288ff1506001407081330b8215a42e18a910ee24b3484b874921023ddc54b8a5d1c5e0a2470c8ad1111a29dc19984cf07ea2db2006c0070bf200242c9810511fe2a0c03c853d0002001407081330b8203ec2b4862b0cda1cfc37c8a8f03ce1b3c5488c031f0229743bd8337152e220c3c689d7139a301c5858bf9158a25bc2bf8555130e23dc0068e19081e133c6ff830b10b6078c06c400d800e17e40048593000a041409985c10df22a3c0f38a910ad21b3c6018a5d066e23fc541873f01c23e043bd8a9711061e344e88ba715a619b403c8e6d1c36104c5f582b7001a2a54139828b1182295453b841523f51be600385f90012164c08288ff15061cfc336853d000a038409985c10ad2170c5488771259a16fc54b86c10c9e1b7452086f91c36020c8648bf51f0e386453b8a5d0666089c75c46f988261bdc11091950c1224445838fba8def104c09686f70df21bf45f346f7882601d409692e91ad6244437b8cc08ff3020c0bb825f1bee43ac1f58123101a316443c91b083cf03843678e928267041400380050ad217e4004859301c223fc54181330e6e079c71082a11ab2397c7918cb500be290453b8a9702ee195470d8735025a19bc03b87710efe2a4452e87391c3e29cc6f18e19149e087c4458a5883cf1cdc2c9873f0e7a387c5488dcb0ee24b342df922b152e1b3c36e8e19151e290433387868267001c2fc80090b26041447f8a830a7a00143fc8e1f03ce38844a18751026610c470d8a9111ae19bc03b832912fd079e3fc8e1f000e17e40048593020a23fc541853d000a03842b4807903ce2a3c67b86cf199649c46018f811c36386452e87710cde0ccc4bf8a9083cf001c2fc80090b26041447f8a8300f21fe470f853d000a03842b48667155e2a4410181e712fe21e444a88891c320ca419b8a95152e10b4255853109de2972557c5931b961dc496687490b7e2a5c91586dd1c3229043c3c88d0f0d1fe600385f90012164c08288ff150614f400280e10ad219b43fc8e2105423564791805f14ee055c0bb8e1b025a01dc1ff8aae8ff3001c2fc80090b26041447f8a830cda00140708ec515763acc4e88a8f19ee1b3c7c087710ef62a443fc8a9691ff164c00380050ad217e45a188ff0c862f1a762c07925a13ace07085930ad226244c78abb158a26f44e888ed1522372c3b892cd0b7e2a5c36086dd110a21542ff8a4110b61f4411084dd14ee386c1518a5c94e704140038e1f14e63882736c08302ee10ac7bc4df782ee3de26ccc73b1c3d331e1b68cc71b31325600383730ea6235a568c105000e00141098a67010605dc3428433035d2af6275839095671d945594a679c3208e470d455f8fde))) (q (q (ReplayFast.packedGroup 6 0x1cf429e866f056e2c3423e8933126a17042e18a271aca2f2454780e103321e3436781571f022f7c3bd8e1f11062a5a0bdc007000a38fc2b38d1f0b260ca41a7833706860d345138a5d02f605dc0418f8682f7001c71f8593000a0e4c70d8d1f144e297452a8e19025617e447f80e1054e1dfc7e7870506aa2a2c0a98a8301d229ec0e084bd14ee19bc52084ad1ec628e44838479036a2b2c226413182f60a8c31585fb000e001413a81310b261e7470c840116862a145e88f65011615842a08e1f0b121cec44e85c114152d0e003862b0bf605ec15181310b261e7470c873d263237dc70f893517921e3c3c685c70b8621e45149191153d1e7628492fe8263001c00282750b2a159c3ce8a8317a2022c0988a7f0802232c2c787370e9e37dc70f8935113a2f243c648cb8116159c2e085d10b662a3c7b088a114ee1e444e88c0715a625bc1578bbd0512405c520413184ea001c00288cb144e04c470f84090e760adc49a8bc90f1a48944478b27951e155454a4131944e001c002808b0ace1d3c71c8e2f1caa163c51c8a8f0a7617040989329164d232e045856701c217546558f610b121cdc3a78a770c3a387c1f782b7126a2f243c68879113645cc547479d800e001413a83930e7a1e7451385c70f1e274456982b716860fac20483ef1c322a4c7cf8a768f3b1cf4003800504ea020c0708f6114ee0fbc15b893517921e3c3c685c10b8621e45478cc722e629fc355889715290a8e194834f066e0d0c1a6862b0bf6001c0028e191eae1e742ca8a8314ba29545138567198e0a9c3bf80ed0546433c0418a8f119627e43828a770172196c2e18a41152e12f43ea8a3904362224584417b82f6328c6e7862b06520d3c19b834d1eaf001c0028e190f3a3a3e2ca8a2714ba17540708e8f054e256a6e7c17b20aa328e003800504ea386c70f812b080e199439d82b7126624d46b28bc91b8e43b40cc878d0426055c0ae889b113a220c70c80eb0f3b164c97f40eb8b2a29dc5208a8f01d62a5a0bdc17b0e9e2d9c3ce862b0bf6001c0028e1b0ac2328c2c9854111be003c54f85c10bc228a406386ef1142335e7fc890c9947101c095856104ea0ab41c985951956289c66b8a8f0ba2003c29d8dcf1472412c53f823521f632bc4b690d3152a22e45f2910f194610f26e7ca27265208a47ab4cd78cbe08dc2e4819d121a24446928b07055e489c1449025152d05ee3ce862b0bf609d41c98e1b0256101c66b8593150a1cf433182b7126a2f243c6817b08fa28a20bdc6630e7a164c003817b1c3242dc6e7853b153e17940a68897154d335e2ca8a830e7a198c15b8933126a35945e4863303321e3c3c6821302ba17042e1887914822a3c36b8cd68f3b0d3c1a6905516ce1d3c00380051c3215843ce9219995605ea82ac34d06860cdc1a783291c3638643ce8007000a05ec2c980e11506295452e8663054e1dfc4fc9055064a0d5454b8a41097a29dc3ea92118d9247fe87691fb938e217a1aac4e706a943f62ad8caa8ddf03ec0038e3f018e43f451841158e7e1bba04dc09b022947e633892ea9d2f179474b51f191224b2278fc351249d34b64498d2c888f01e4223484b846a3c7a04ec09d10952abe2ac8aae9d8f1714763482d881e20b28f4c41124f12bee1a28afaa38f19b4968459f8252167a1e2c07d0789471632e92209de701949224ea78cb63bca03dc41300f50076338801c87531a0c1d445578aae3a9a7c9c6851f250ece39c83b29a03000c6804d7f880635fa79fc8931e7d2bb60468aec8dfb197437e4da386c6368a0f3c5ef03cd19ce3399292a38701fc96e51b188124b828d1c33524213f4e2e48fd29d5f05fc757519b80c64a1a33bc4110ced4656457926ea00719a4801516b8dae49923cdc5470f3545263a4919a9f8b02447e24a998e922a627ddc6c71f753cf60488f3c96bf01fc5af46ad8d161ab257cc55d15f136d604d8db49cdb1a247364f3389da3cca606c5db181945162f7927a9f6302547d84eff8a8e3bfa89bc7532385444e05a91a2a17f1d2485f51118a824522887c68922d5443634b91fe895b02e425650f98bc24512872c501226d3a6e35c8e9a95bb178c56e4b8981222e2273fc5af009e39fa871c66b264d3d962a085611ec942de1a6873d056e24cc55cc6631571423e110819493831d444e04f678ea63d9a593c231164d20fe1508437107d3d9e5c086511ecd1ab635682551ac1406e45e86ab237926fe21389be9fd7445c83488b10fe1372e46186891029336e0418691027a09440d48d1100b6336c37348d781121d3400380e11b960ddc08f88d7033e02ba79fc483243126c615080890e9a10ec4d88f3e815f159c05743dd800e1d3415087710ace1cd431580e1010a372c1bb8de300be16fc1ee811e9fcf07ec0c34fd988761d446f1480590f222f440287b3154d3e8e345813d1bda1ab412a81a91f4635827e8c68b027a1ab412a8d610c52230c45e87c69f671d2463e4fa382ea230c21f4f9d86ca3f4261ccc7d087a471a231c8bf04a612c435c8c3903b2032c1b787610a6a0bd43d2884908c61c9c16980e903813a463d9927c93b705d47d044df8d7212c445f837904ae276c29a844309be13a47f381c1108e189c0ec4ddd84ea388263ec2a918f935de1298ddc93a7274c3c5483f9d2235dc41f495b8ace1dfc4fc905512b5) (ReplayFast.packedGroup 6 0x2a5c444887d151e30268878a9493a7386c2fc8d1f09ee09d43a88007000a03a42c9879d1c32100c4e98a290b8e1bbc7b98c0893a7100c2c986630bf20e4c0038de3084a29e4876890d195e301c4b68c090b862a7c5b486a913a628ec240822b1a46146455388790f7a411c6514c0993b61e4454f8879112e222c5b48b27954e45a455449db9142459c94c44f784ea1d440038005072613dc044843b054205ec5658fd91382362c2c98567202e289c1438e1915062bb452083530b8220fe3298a5c89ef09d43a885f9000e001407483931a3e386c095839f0b26159c541809d15da02345688a270b8220fc5478e191142335c87d439f873e2a1213ac5f9000e00140748393181209d468f8e1f0542198439c8b430b26276c70c889d080a1e344e88ba71632202c53b87cd0f9e05d421183e507ce13dc54b49db8b26001c00280890542159c80b8a410bf2347c3308393086a362c39189db14ee0fcc3e983b1144e1e04447889b164d0ec621a8593000e0dcc1d8828705812d0e00283930f3a386444e84050f1a27445d38b19101629e43e687cf02ea108c1f283e709ee2aa213acc090bf2001c00280e91a3e386c70f82a10cc204ac205873919322d0c2ca8a270ace0214070827500be38640ab889d171606625a1c0e90256102c64c8739000e00142c9879d14523864042889d19021e345a18a9f13ae295c2f28d65017a0da48c08dc699331ce433085c70f1e275c6b28b0b033218f433c4c098bf2001c00280e9072632640448d1f1c3e0a8456585930ace405c541809d170229047628ad1144e170470c8a8f047622743628c090f212b2e5658a84993317e4003800501d2347c70d8e1f19321654541856715a21d4c576809d151e1704513889b19b21e4264cc007000a03a42c9879d150a326470c847917ae22745148a9f0dde172466b4cd993ae08dc6b28dc6997f179412f80bd06d22cd2310c691087602240b78c9719de189431082491ca11c161b98704994722e42f28b4921ee2f92650c6751af932663a98561011a32945aa4bbd913633648db4b95957227c25a1c40302561e344eb89cf15722ca400a90f293a702142f280bb04b2324464c8b948f031ce42e389d28d031e0491840e981d6001c07486811c422d0c0038001151a287c2fc81770b2a0224057901901c2297419e813a8d0303a407580071c42386c3408b4302560ca40038001151a287c54985f9054216542058a8b0f6a19c45a9813b067a0d241a88a5d14aa38643bf80ed13f20d546fc8a9714ee12f444187d1100e34d442b4b538002287c150856911fe03840428a83015e1ce413a815714fe3d740cc468181d638840748393000e1a045a1c5931c7d1a063a8800700022a3450f85690fc60a842ca87350efe297419d833d1c32289c21b8de281d30ca40758007000217dc54580e90b2638a43408e21011205ec5658a851c3e1e7470c8351068e0cec2028a2914ae299406f8d4918ae1794596c21307662a7a565cbd119491fe688383e48e0b10d412e8a868d03000407485931c52001c2fb8a8b01d638843408a8508f228a41a880c68d0303a470d80eb1c4204ac00085931c52001c194879d1c320d441a3833b080628a452b8a65010a35242f28a9f21ba1b0c3628aa914861df47044603881619943e98d9321d911e62b087530bc22bb21cfcb6719490b962f28d4881d30e4c003832901d6000407482e5148e287c54985950ace0e7c1e38a831d8a027453f8351144d0e7e04482a107260fcc2028a771c3205d41cf43c78002287c15080890ace405c52083c714fe0d441a3833b144e295452e8e5f151e089c1d943c78e7219840008a1f054202242b390171482001c2fb8a8b065210d472d82c9050e1c841d88a27067a297407689f916a62a5c53b87d50d92220c88543b18002287c6638fa9151e28e410d83b2873f10d416487231f410b960008e29148e05ee3a882a1087632fa074c0010bee2a2c19480eb02f6291c50f8e1b15260a842ca812b0816159c0748a8315a202743a98aed151e289c2d98603067a0d443618a5d1c3227e454b40e98002287c2b3862b065203a453f8351068e320419d8a2714aa2a3c52e80e1010a176485e877f1a86046c66e81871bf20b941ec8ca081d31ce42b3866505420ca413a8a27067a0d2452e8a550efe03b44fc8df901d20d5454b84bd148229dc3ea86c91d9909d639c80e1010a314402f8a8f02ae170c44d83b082f70004315832901d6291c50f8e1b0ea20a842ca82031c3210dc0bd82c90cc6023454142038ace1d441948351068e0cec5138a5514ba03840429075217a1dfc6a18f551bf20b94596417b8002287c2b382a10ea20ca41c98007086e378c1648a27009a0cf452e877f1eaa27e46fc80e90e6a29dc54b84bd14821f3490841318d9247ea075c275000e00140988e3f0b26347c2fc8a8b02f6153c0758e1b12ae2a0c39e853d0406387c20487b50cda0adc23e8b0d125a24d451385c10b8627cc3fc8a8e8407164c00385f90a9e255c541853d0e7a05dc2b3868517be32f45478a970cce222410140eb8bf22a2c09b80070b26153c0028275080e11e454188ff0276163470f8d990f6a33e4338839f126624d46b28bc913e63a140cc878d244a2024109821d02ae220c1e380ea8b1b159c3a78681001e39fc2c644798bf22a2c2c98007000a)) (q (ReplayFast.packedGroup 6 0x37741c98285150a3884331840709ee38643c188f5153e465c5b18a5704263b646a989ec91eb179c2c98d6b04722434657893d12da3b6452b8763017a0dc47608ab68f07164c19f833314ae29943b18c4681bb0b8c2f380010b2638a459c812b1bba0f1c5428e211c3e1cfc20384f71c32037454f86a90e86295c3b180bd06e22adc2d588050a762e523a1c47f067e163616d8d4719f10376203873f0cc6164c6b591c5121a24445548d2513e633e47488329154e1d7c51f40db9a3e164c51882ad0002164c71485fb000e04ac171874d078616343c180dd018e28a4201806f046a43ec486893d150a0ac43318a570ec60dac8cf8a9f0b8a036c31e86351dde21e44468aa081b71714331806f025643ec486898f160208d43f98009000215ec70080150e863d6408189c5067223d453280db1cf21e1c55440dd8e9a00042c98e2905420e4c00385e706ee02146f182c507d6109414391970ec632dc62080dd115622dc70c8a4315522a9c53c8a9f0faa33f23c1c74d1a41163600085931c520f0c003858d1c3e031c514840b025601bc11a8633121a24f4332874d0b262a141588a570ec60dac3c18a9f0bc6311c55b8a6511620ce46b98aa88f07102c095806f046a18cc48889f3120e2b1444f8bfd0b8a2aa4672876f0cee1e943d988a5154d0ac605382b08eb7178c6b846258cca058c3e98b228b1b1d3409580011c520a8400383930bce0ddc0428de3058a0fac143876319a232dc62090f50426037443c876f0b1a18cc03b86208b1b241c5628e1f0b262aa452187cf07db1b2442a43c38e9a15842ef8aec85c7164c0048aa2856309dc23f834505c50a8e20e8cd2829b08a457a4009854645ec0a68009000e0ac41e185f90a9e16542c6813b00e62a0a1e1c393054600241588a2700de28bc038807322f605340308007148e38743a8843b151616540bd82a10ace2a345418329202e0f0c7498aed148229fc54785b30b62088c3628f610e6a29dc3e687dd07da241454b42b18546053400482b10ab601e4523455ba2f62a0c13a859485630ac41518009145e01d452380090e0a0a8e2c980072272002415180730c4200240a680011c5217ec151806f1eca395a151c5930546156c51445658f7a22ec7a1455b8002164c71485fb029a00241588f650eb50ac60008e29029a001c1c98fd8854717ec0a680090002164c7148e1b078e01dc1cf414d854645ec0a68009000e0ac42fc854f0b2a04ec03780731c360ec64ab8a828277001c09d42b18726002403082a3029a289c039807100de28bc5498a47150645ec0038e1d151616543a98ec50ab62a345768a7f05422abc2e085b306a2227480b8a8f1ec2290411d8a770d8a3bac5d58d168547164c00391390bf6164c0a68009054601c451442a380120a8c00085931c522924514807315950a8e2c98a3100de28a20a6c56522f600241d88a4700ea28bc03c8a830ac22a4c39d80610726001c2ca8bd101c23d840a688ff19562f1c53b8625151a1c9c80b8a4105460ac453f843f113a06c43c6821317e90ac63e9800900f22a0c2ea917b01c201d45178cc70f062a3c1b683610cba226c52a82b114b915962c980071c7e00042c98e290c5617ec2b283b1001229343adce2100f22a122b2c00907620f1e70d80751c410ec61c980090aca1c148bd859501c2018454982a10ace02bc7b0809d202e05dc53b8a8314822a342fd83f30fa61ce433083b114fe227483b89ef078e30f2382c001143e28bc2ca856700ee027454145658b26001c71f80010b2638a43ad862b0bf61c141508565000e00240308a851c32387c7988661080a2d0c194833b068e299452b80df197e2cb462b475b9c36002403b85650c43164c5424565800e15942c985f71c7d15960008e2908f22a2a27bc593000e1e721e1c08d0eb6362a176c25b1d650a663ee8f2284eb1d3c5b390fc829b156c0438c6e81d70a64076868081d31b54453871a801303ac7108007000a03a41c9814d0bf62a2c0048565026e164c150854f04ea2a0c1768e1f0ea21f8c65a87350b6a2a5c3bf90cb14ba386c33783c31c32100c6cd888b099e2a3c5ef8b69211a055c5208199043e35021e1c0070012164c2fd854f04ea2a0c545800505421f8c2da90cb1c3619bc2b287350efe297465a8a97086e2bbc6f18d8b151e04ec02785c3046e22247d08791078629da176c007029a2a2c00485930bf6153c13a8a830a7a0014074873905da19b470d897f011205dc2e380af01c204ea176c0070012164c2a7827515061ce454587b50a7a04dc205867116a604ec2e3897e84eb001415085930aca02347b3414d800e00141c982750ea213dc0a6808908760a840bd8fd91382362c14382ed05de38641a986210b2a289c52e8567202e171c4c246218ada1e142c986211452299452185c70ca5061e32d823b0e0e2ddc694414d89ee09d43a885f9000e001407483931a3e386c09589d30b2a326470c8403029a289c2e38639046a43ec547890d195e2da4603896d0f22434c43c888b152a45a454b414d8ace001c2b6854b0cc60a842fc808501c2378c02f842502ae061c0cc890d180e05342e085c3151e2da46ca86d7049a346c1b48ce2829b001c4ed8791151e225c2ec814d1529326633182a10726001c21b8d8b1bc6013c5138f490b8e29dc876890d180e1e4443c90310fba) (ReplayFast.packedGroup 6 0x153c0048a9122f616545c88a8300ee2a2c29e86710f6a04dc3b885690302291c6ee873f01fe2a3c2eb81e703c604ec520821d239623548fc8c931472295434e80a3168903fe39f80770a7a19c487186f719fe28e42c18b0d152a262c07f84b1119e289c12b8e3a8303001c02985f90a9e2e44541877107262a2c8bd85690e9a0a840c08cb50e6a29dc54b87cd09762a3c272c5d71192137a25dc53d0ce21ed409b9127110a27c44f38d6513422b1488d86f110a90336029917b104a28bc2ca85fb152604ac2b387711a3e19940668a7f09ca2a3c2eb81e31482057410f8197121a241c692893d158a1d0c513806f056229544ab8a471bba0d2c59b82af0e6e0a2439a87cd09762a5445e8bb292af1dc42b3874d0542180c39a8a970f9a1b24268885e8e87175c0298a2f0cca1dc48bd8567072603841ee80eb0b7e291c54186c10daa1cfc54b87cf110e442a272c053145e1994095882522f6227c11c84e5144e01bc87d890d120e32bc692893d158a25b41588bfd14aa2a5c3018a471bba3a841a58b371506146439b85d309062a543b08b028c07159c3a682a106d617d43e684bb152a229486f44e580a628bc11c866522f6159c095839307ba176c5238ddd00ea27b448689071a4a2b145fe8a9701d62a0c39f874305720adc52a8a95065222946d840eb8e96021c2f68617195503360298a2f1526347c332882522f616543b8856702560334513806f01d62a3c2eb88c903c629040ae8199121a349449e84df148e37744708a5506de1eac55b87370e4e1d8415b8a95066a1ecc52e860301da0d5453b44df8e9a43fa075c06f0ee204ac029917b046e18cc48689071a4a24f45628bfd152e22cc0758a471bba238452a836f06022a0c39f82b705660cd41448a5d01da27e2180c74b0ba61eaa075c8b3025601bc11b8633120e31a44868b010ee2014c8bd85670e9a0a841ba80eb0bea1eac52e87cd0fd617042d785d314ee2a0c0b1830112ae0e1c54a8a7b09ca21ca066c053145e2a4c68f866522f616543b885670bf60e4c00380e107ba176c1bc85bf148e1b044c28a830e7e256c5478d8318ca1b5454b87cf221621ec54a84df0ec203324adc77100a645ec2b385bf0cca04ac37691c5152e22cc3708ab70f562904393815d132608844ad8d3b122229744f9832b1d2229543b08a94930b1d2c90c80870c2e17b24abc7b3112208dc88185c519c9236e03a86710dee044a412c05300122a42029c0070b2644e402948058fc617e43428e2d1e8a206a171c0a511b50a8e3a585df17b507ee2f188c925621d6a0c0c1810fde0a8a029c593000e38fc02980010b2638a40038009072607ec551879d150210042028e211362387a0fdc393000e17dc54580530002164c71482e3078e1e745408a8503f628a403988051c3e26c43a486911bba38841a58825153e230c35485e3221a391c38f8715147629e410982490902374c3758a4314ca3b2c26483590a1e295c4b78843927a0ac2412c0070bee2a2c2c987490f3a2a042e2823b148a295c3b188e7154e1ad43de88b71d92210c40a84a30fba2092473c23b0b8a196c1a580731132120c28c896f12e22c044c78ba91dda2ddc38348058002164c71480070bee2a2c02982e303f628a41e38a850f3a2a044738a9f0d522ed42f189571bba388439f88d506962cdc52b89351a4a1d8c4f9896f100a3c2438f8ab71476084c12483590902290c8738a6492af178c1c985f715162ed43548593078e2a14330879d15020a843a686ef14f21f4c25d8aa7117a2b748ba90b10e2912ee44984ba91cf164c0008e290726001c2fb8a8b078e2a1433080730f3a2a04750889f0b8a08ec71082a10e9a1bbc53c87d309762a9c3af884d15521dbc45287a51c0e0dac5328a57014e4462426c4cb161112ee3d98483050f2b6441541fb800e164c3ce8a81072617dc54580011c52179c0fd8e1f13621d2434889851c421e0c4ab88ff153e28ec553848104661a8c44c8f3683f7001c2c9879d150217dc54580011c5207ec54f901b04be46147698aa719a221e451d87b30906295c41582770156288c17041fb8b2600047148393000e17dc54583c7150a19842f3879d1502227c0fd8e2100f21cfc8e28aa90ede0ae4553875f114a0a1c3d4895706e228ec97d8a568573227c3d9848305723a42143c6190c2a185c2f3875f114a210c76887a9109a20841b884ba83f7179c04185930f3a2a041c982a10e9a0ddc47386ef058a28ec53c8287090208cc05e8cd11a6632dc1228a65019e07ec52148ff8ebe1ef447f4985918646124abc083027a094405d8d3091ff22dc40a88f58e521e8a377c0890846445c163836b050d0f1e5e88ea483f7131c0b486c516c1037604585610a82466206dc4832541031e23f8345014e31ca029c593000e38fc2c98a3101ba00042c98e290bf6036c17180071bba0f1c7108407018e28a4377834b046a24346578d25127a263c4b682b7055e0ac439b828914ae1d8c0298e1f09ee027c54288f5153e230c5b486a90bc61c7c38a87a30ede1cac37581fb20b923d633182350256164c2e28f5925ca005451d857b0d6e18f431a800b10f222646fa8aa680a71cdc00085931c521cfc31085410bbe014c5eb8615153e258c44f8d7b147513de2b0868c81bb00042c98e290bf6036c17180dd0e92179c59c812b000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c8bd8007104a015c70f80c7145e26c42c18401019a3e7c70c40cd80122094029917b00ae387c1c98007018e28bc4d8858307de29da063c00908063864029917b0012101c2c182a107e2209402b8e1f07d60e4c6af804f1e9229da02bc00900a645ec1c980070816101420483f3145e160c3a682a1168e1bbc53a40098726014c8bd8009000e033406385690b2a2a443b8815300ae1d2488289b1212e31f48408e191bba160c366828900f20ccc157892b17f20a5453b4057818e17e454581530a7a014c8bd859500122a443b88137019a05dc2b482b11c3e04543368e19035e1bdc2eb86cf176a079c85c8f810cae04ec3668057009a1f3439180730672111c2c1827705c60a1412a906f0e2e21e434e89e084ef014c1378277058a0dac52a41af8726014c06380070bf22a2c8bd8595022a386470f815300122a4406682eb0b0606bc8e1813a835f1dc40bb85f9010603842ed8f611f0210fc32190e1035d0bae08a80c71c3e014c8bd8595001217e45488771019a05dc2b4901901121d341509129015e1b3465a901701c204ec53f823b00a629fc53b8a9714820ce43638eb8822b031c70f85f915160ac40a9853d00a645ec2ca800915221dc409b80cd168e44248648ddd0b061bdc09d80710cce1714504828504a61cfc8e38115161a262c34e8329066a2d5c46786cd2362028c1538fd701da3eb45be846f1bb50ac63da8e1e850b014c51c4153818e014c066917b0b2a001c2fc854f0761031e066839300a645ec0038825018e1d240a982850bf6159c3b889b10dee160c63e8ddd1186175c67b87430d5a1eac0f18a27065201c470c8a7714722904240822f0992374c2878a5d12de0d6449e82b114a9054e0298825018e1d24066839322f6001c14285fb0d22159c3b889b10b0631f44218ddd1a3e0f741758a2700e238645418a7711ce0d2c11d8a950f7a22dc40a87dd152e1b0c0a942eb87ba014c1c9882522f6001c4d88ddd0ee21d242b38c7d0b0617ec37680e10ab6176c03c85bf19b60bac3668e1914ee28e424082331ba50bae2ed80e101061dc415383651cd63e7462382eb06410f7602985fb1a3e45ec412856710861a4421c8e390aca231486490bf1e86289c3d786271ef2014c5418a39152a2a5c2e2848f0d4621fc76d413d8d863c72063c825019a0e4c029917b000e04f406382850ace1dc42fd8e1f0dee210c2eb8bb50a96078c7e883dd0b061d0c513807100a638645418a4114720d2c39f8cf1110e224c54b923d15290f762eb87710ace1d3415087350dde3fac3f8836b0daa22c49198e4c818f347c029917b019a209409e82850ace210c70f83dd144e031c2c18e191d422a0a063c39300a6209409e82851c3e0f74513865d22f603342b38771000e1d3415087350dde1fc470c8603113e08ec0638a5487bb1974029917b019a159c4218771010603842ed88d71ec216fc6ee85830d8238645418a77113e01e439f87d3162e442c15c89ef152e2a54692893d114a0adc1ee87a9067e118e3b08a54827b2094066917b168e160c09e82850ace17ec70f86f71086175c5da82610aaa2e6484186c11a3e014c5418a95152e198439f87cf25a50a160298594827b2094066805322f616542fd90c9144e387c68f805322f603342ca8567108643243b88b470b060e4c00382850cba2a0c2e2873f11aa471452a8a9706de2fdc53b87d311b616bc2d989570ec212bc17e80c9027a118a4abc0530b2a1dc454a904f0f661cc42238ce9066a1b3246dc8b306de197483487a91e461d845208a95044a1b144488be09087022c5e88cac8e87175c04180e104be3e8c7c740ff96523b62063c277018d036e3d980da819b0e4c029917b0012033407f85f90ad22a2c2ca87e3026e2a4470d8749212e1dc48408c7d0512015c150805b1bba2f7c2c186cd0dee01d43a1813b0bb63ddc7c0843d0c863d1a3a1c33514b61bc237bc053151d1bc633590408d9b014c52e458380a6291a0c0c7dd1156345485f41538996223475b85170f9a25bc39a8d250d9904ae2ed8f7681ff03341c9805322f620943a48a2f025616542fd85670ee2347c63e8a7702c6054c5238ddd00ea060454788c30bae1eac3d1858314fe10f461c8f13221e2a0c3d780ff1529160e1b7876d19ea149c887418180ea014c8bd85670e921dc463e8a7702c604ac32f90ed121a2444692893d160e0604513823711c2295425d8a7f06960abc144828b0e6a29743e680ed06b20c8468982cd14f512ee3b888c506de3f543d587610b8216bc54a84bb22c22a5a25dc7dd209d060632f90ed121a24f402985db1eee29fc1ee87ab11562a5c3ea84cb03010f7619483711db229520a9c05322f6159c3a4877118fa29dc68f8393145e04ac15083dd0e6a289c3e687dd00de2a5c0a98181151e230c2eb84df0f5629fc1b590fb14aa210c48641818cbe1b0c8ff4153897a132c26c8e1914ba0dd46fc40ff8cc6120c6c040cd8726014c8bd8009000e03342fc85691516153c0a9859515221dc45c88e1b1c3e2a0c3da853d01fe29fc0c08a471bba1cfc46d8a8f0bae1b3c0f381e321723e0409d8a4114ba033c59b834b099a318c185418180a629fc1c9917b0b2a386c00385f90a9e00245488b91150601dc3b88a8b0ad21d341509129196a1cd42208a970f9a378c61a8235027503fe00380530bf2) (q (ReplayFast.packedGroup 6 0x161c70f8bd70c2a2a7c44f805b121a241c657893d158a25b44708bfd14ae2aa44b18ced14763f84553405b822a00042c98e29001a17ec0038053154613dc70f879d150215042b085df0e96161c5eb8a9f113e186c30a8659130e0d2c02b8e1b081a0ab411a806f1a3e01ec897863302c628ec0088a7912c6295c141920f08de11cc1de838b14f9014e08a8593000e1e7454080571c3608d4037800d1a3e000471485fb06a2016c54f8053149210344c18a850a8206bc5eb88df1c3e1cdc332889d0f1a0e744eb863f2639014e08a859300b62a7c003879d15020d4402b8e1b000238a400685fb00a618842e387ff1c3e1f045b48751086236bc40f894310362aa443c8a790f9a281a02dc1150b26001c3ce8a8106a2015c70d806f001a347c0008e290bf618e42e489db0822103470f839f1c41015e08a8593000e1e74540800d1a3e000471485fb00b62a7c05e8a2901ba2a8c1a885c911421e444eb8b0b1752309c02b813700e6061a02bc1150b26001c3ce8a81114217241a88791180e25bc4eb8c2717522c2c11d80011c5200342fd81431a3e01c47768187014a2a1451d808b17a24c0c02b8d1114f2387c68b8a4281bb04542c980070f3a2a0402d8a9f017a28a411d800d1a3e000471485fb078e188432d80730b8a03745248ea11c3e1f043a486910866160c85f853d103621e45548a790f9a213206ec1150002164c714874d05420224217855b029e0b1c1948a9c817b04542c9805b153e001c3ce8a81001a347c0008e290bf62934310865b01ba2a8c2f387d9149201e40ba8e1f113e1cfc20780bd19a2295c1398205067e111c20c8a78840b00047148083022a00342fd85f1150e046419480a31e5102f62c980011c5204543ec8a49000e1e74540800d0bf6347c0ba8e1f081e179c041824504a2290c51d92fb14ae0dc405e8d49023629940678b3082eb179c2c987490d2229cc2198583217e14f43c18213048a21e45548a7914861b0c26883f51dad037608a859300b62a7c0068d1f000238a42fd8a4d0c42196c003879d1502170c45080dd1c3e1f043488a730866084c1228a430d8a1e1c8a38aa9137a1f7460389651035037608a8593000e1e74540805b153e22840008e29001a17ec52686210b86347c32d80830e724c646fe878b1c4218d431d89d713a210bc5d48ba71dd641dc1098b8c80b7045400085931c5200342fd8143176a03740ba8a292616016c3c9854f0eb905d608a80010b2638a400685fb176a037431086a90286001c3ce8a811a3e01cc3a1817508f2084c1028a731c26022470f83eb083229243308a7906961cfc98c8e6f0fa63ca455189ef14ae1d8c377447982ea1d0c08a80010b2638a400685fb176a037431080730d52001c3ce8a8108f2173455185e3095e189c70f86f7021517361a8890088f305d43a181150002164c714800d0bf62ed406e862100e6001c3ce8a810e6e11e455183511a521cf439c89031c42387c5e4842f0f82207c43c879088f3164c2f184af0c4e387c085873f11f6388459486cc82eb1d0c08a80010b2638a400685fb176a03743108143031a001c3ce8a810b82171c55184af1c3e189c2e687370e7e15947108479154e022421786cd1486224c10281ad127a05d44b78d1714f1173608a80010b2638a400685fb176a03743108d1f0b8e2a8c2578e1f0cc217043a186a90286173410987170e3e384c360887911620fac97b8aa88e8704542c9800d0bf61aa40a180a3014a029c51d8a5704aa463a2e6c0070b26000471481150f3a2a042e0800d0bf62ed406e86210b8e2a8c31384af1c3e01cc354818d0dee04042e68e2108f20224521855b01aa0d7c53245cd80e604542c9800d0bf61aa42578e1f0dee040468f8661176a001c3ce8a81081e3ca452b87630e861bbc4f789cb0c6a173443c88b122162aa22e6cab70e3e0d6412485cc8e87045400085931c5200342fd84af1c3e001c3ce8a81081e347c33086a9176a1f3431d87d30f9e272c53c8aa912de0aa40ba841911620f9c38a84bd10d64c8428b46ef881e1bba37bc115001a347c33080730b26001c3ce8a81000238a447d88fd16522aec5698ba70d9a292420788e1166e295c00d87630afe18ec377c80b21d221e444987af231a2a9a366c74d0542022421782c7029e09bc16e8a568c4f164c1a283390696295c5328f391c41153e35485e30106153a301c7c1118a3d0a24ec49d25e5160e3e087490d2245c22b4c7c1184a186c40f45658d52178c3af87c31301156e217899e8a9f097c8de8b7100b61e7c6bc453d8f821d244a144b58f82250a257c7c125cd123e360871488f3386c5b98e20888f0adc49a89f3162d10fe1f5840d05ca38821eec7c108623c4a1d8c6631aca2c2c5568d6c8643178c46188f51b950bae23b851285cb0a8498442e3901e1cd2142c0850bce2bfc2d48e6a84ef1f0c3488433116e124a0f3c4b51d9d06be2b08541231105de2188751102d0496092822d032905be372891e80bb0dcc04282c880b71aa42c9825f230a020c2f281a90e2e016c02e816f0dd6219c4318734810f15842a08bd70bba021c2c44153810a0b9209dc115000238a400685fb0c4211e471041379596388208ac593001229c2066c77306c6393a063c5e7017608fc59a405781163d942b08bd10e9e2d52029cbd71949002600483eb0726) (ReplayFast.packedGroup 6 0x1c046809d1702289c2e0835100de276a043c74d1c85016e3e18fdc80af12a40a481d925ea21c41dc40538fba22bc0bb40118836205a000c1150002164c714800d0bf6001c68f879d1502015c70d80111452014c551805b00ea10341a680ab1c3e199439d889d26321e3454289d713a2021c6b28ad3153e0adc53392fc8157164c08a80531546001c3ce8a8100b60d3402b8e1b081a01d40008e29002228a40068d1f0bf61f0457186210e7a005c3c688791142225c54f8aa716d21aa46488a3b25f6079c52b401780ea275c4e88ad3056e005c00d8ab880b7164c08a8053154600047148007002228a402b8e1b0f3a2a040068d1f0bf604ec71080770cc60a84042805b017a295c06e80c71c3e1f0421882c7059209bc1ae8a65026604dc40d861b16d22a7c53385c310a6276c3c88a7d07ee273c53c8b29093a0b740558a3a826f164c0008e29022a001c3ce8a8100a62a8c71080c71c3e00342fd87c102660044514808501ba0a8421882c906ba2994163826f1a3e015c70d813b0cc6016c05e8a5700ee1f343f287dd14f22aa41fb8163098e215c5078a11127a35940dc82dc826721e4445817701bf1f7455440c780b600042c98e29000e04540088a291c42021402b8e1b001a347c09d866300ee014c551879d150217ec2088c810e72031a06ec05b0002164c7148007022a00445148e21010a015c70d800d1a3e04ec331807700a62a8c3ce8a810bf61cdc3a88e1f08223204063c89d153e1e344eb89d11aca2c2c5d3918b101628ec31d8e970a7615fa05ec59315660da413c8aa7058a0b0444b87370ea2105c3c68e1f14f227445d38b1880b7045400085931c52001c7108011145204ec0298aa300ae386c3ce8a81001a347c1a3833b14ae299413c815318aa2a7c3a88c811c3d014e00085931c52001c08a801114521e74540805b00a638843a682a1010a0a140a789e314c9014e02d8329022a014c70f80571c36003468f80010b2638a42fd8007002228a459c86210cc6179c3ce8a81087e1e0c39f833f06661c9c3908a5714ca1d8c66880df0f52084c1928879017a24444f9880b16321f3c53c8501155102f602d8329022a015c70d800d1a3e00042c98e290bf6001c0088a291672188433180770f3a2a0421f8af5033628ec0ae80c7148502ee49989351aca27cc7a9405b822a014c70f80010b2638a400685fb000e00445148b390c42015c70d879d1502016c1098a670456334454f8a3b14ae1aa40a488010176077c524846f0e7e09cc2c6405b822a014c70f80571c36003468f81330002164c71485fb000e00445148b390c42198c03b879d150210fc3c2805b0e6e1d3452480a5033618cc31e801700322c3c67c40a58012243448889cb1cde27cc31d9063101620242e788930f7626a44cb405b822a015c70d800d1a3e00042c98e290bf6001c0088a291672188433180770bce1e74540843f00b63884150837705ca02141428417029e0b145328a7914ae09bc0b184c70336243449e894905ba0c2c0518d9680b704540298e1f00ae386c0068d1f0002164c71485fb000e00445148b390c42198c03b85e70f3a2a0421f873f262e2aa46218aa71126355497840538002164c7148007022a004451485e700ae1e74540800d0bf61d240298a49014a1e0c02d40a58b26084c5338b63153d016e08a80010b2638a43a48007002228a42f3879d1502015c70d843f001a347c02d8a570ec60dc48cb8c470f4e1eb454f8a650ede21e409e8aa880b7164c0008e29022a001c0088a2900a6292402b8e1b001a347c2fd8b390c42198c03b879d150210fc139805b05b624fc49e8d6512de066c287815702c612f46b78a7880b7164c242848714762ee4553405388620b92008c11500ae386c2c980070f3a2a040068d1f000238a42fd806f046a014c55180111c421d341e186210cc6016c70f87c107ba1d5c2188a9f14ae17141a280a715ae042c1fb88fb120629e45948b0723720b7c2868aa880b7045402b8e1b001a347c00085931c5217ec00380531546004471083c30c42198c3a6879d150208d403787f30822016c54f86990b8a227c672916713e2201c3d780a5068a189c52b85970b3216742cd895f0c520eb458240a5822a015c70d8593000e1e74540841100b62a7c44f800d1a3e01bc0008e290bf6014c55180111c420f0c31085c522ce25c4331823515ae3b7c28c8a57014611bc758405b822a015c70d8593000e1e745408411001a347c0008e290bf6014c55180111c420f0c31086630e9a08d42f185650c4e2a9c449805b14ae1d8c4af8aff082e299453c8163098e350483d405b814e121c90740118b26001c0298aa3022a1e7454080571c3608d4037800d1a3e17ec206834b00b618843318011153e029483d863302c6005c00c8a79017a387c39f8cf9076224ca05ecb690a79029608a8593001a17ec35480070f3a2a041a5890d122224f44f988e114ae1d8c05e8e1f0f82029205ec1150b26001c3ce8a81001a347c39f89cb0c761bba052c7490641004608a80571c36003468f805b0c42198c2c980070f3a2a041a5840d00a62a8c11a806f0b8a3a8474c8e1f121a2c044c7810b00220054052857b147618d45dc8ca700f72264553405b822a164c003879d15020d2c02b8e1b081a000471480531546003468f85fb0ac2177c3a5854109ee))) (q (ReplayFast.packedGroup 6 0x1c60008bc9160e1e3c3c892270e6e21e48df8a96803745ec2fd80c7042608dc5398e1a8033000400b8d1f22f6165470c85fb009e031c33087390032289c03985c700aa1e3c4bf89d713a2273c4e6801500362c2c6138ad3174e2ca4562810b0b020b74109863b14aa01c4523847d19f20ff470d8a77074e2fdc5478bfd152d01c62538001000e10a4179827906ce032429c92f510f2326a02ac00122f60d3c1a4833d148e295452e82a10852129c13c80ed0efe3f3c1aa83b68033013c68f86610fe6000400b917b0b2a38642b3856d0f0a031c070805300aa291c3ae807100320ca419b834314ba2954153877f13f20d546ab40718002005c2ca8e190bf6226c4478883151e026c54b85d904c601be35580e880330004063804f22f6165400b8d1f1c3219840298055148e038439c80190f1a386c4e880831ec201d202ac00122f6038439c82a108523144042805d06e640fc5478721058229547d6889b0b8609bc52e878b062a0cc43534053800245ec2ca85fb018e001c03b80791c360a74523404f802e031c68f85f7000245ec0038a8b1c322a24541856700aa291c1508429192a013c0468b810ea6390416382c9144e170452a826f0652029c16e894117921e4444d88891c3e2a5c3e0805280ab000454180171c32347c2fb8a8b018e0154038806f1c3e1f042168b670e9e02f48dd881b10f222bc3e68791152e27343618fbc80df005c70c80711a3e17dc54580c7000245ec44d865d0e7601bc3c68e1b13a24c0c03acba7162e29da038c00122f60ca41a783371d1d01be44d801880ab00045418a89002e386468f85f71516031c8bd8a8f074e1be422e8e1b1c3e289c1a78019111e220c050809a80331cec332841300ea46b200bc0c71a3e00048bd80550bf616542b380170032386c0a1806f00e2387c5478a83009e22745da85d12606022c5238a770b1e16241a6873b081e1f4c39386230f1a405c4e88c0714822b4c2648169056e09bc1e640718bf6031c000917b1a3e006470d8143002e015470f8a8f26321ce45da8a47085e02249858ded0362289c51c82130b8e4ca42e6406f800245ec2fd80191c360154063806f00f201cc5478a472616289a037c061000245ec2fd85951a3e006470d80170ace01540638e1f151e2a0c027889d176a17449818589148e29dc30e834d0e7601c43e9878d144e273434a8ac50d821b5488e8a96803300042ca8055003201d403b804f148d006600b8d1f0032000470f8a47113a1994208834d0e7646b200cc0010b2a015400c804f800245ec2b38a8f15a22a0a00cc18d002e00048bd85fb0b2a01540638d1f1c3e2a3c44e87ff08221ce451380e10bb20214057815700321e3419483470676337408d8a5505d2297200cc66313ae27446b28b0b174e0664405801925f1005e000917b0bf616542b38055018e001c547870f1c36013c00b806f00ea289c3828a46809f031c2fd87c1000201545478b6922f6165468f80070ace1c3c70d80cb01ba198c31686311506174413a874f144e163c4a18235009a29dc48283df152d005e06385fb0f82000402a8a8f16d245ec2ca8d1f000e159c3878e1b0196037400b809b013a02ac51c8fdb0a96174413a874f144e163c4a18235009e29dc0b18d6d195e25b428c851708ee12f42648a7b14821b5c88f40cb800210341fb8a4714ee1d444a140ab9a462bc48c54017813a17ec06387c1000245ec2ca856700aa347c0038a8f0e1e2da473688b91c360374249821307d6106c2188a77148e02ac39e80170f1902ae0008a8f0d5616540508a830faa17442478904813b17ec02a888b112e026c04e80a1800216545478a9724a22a0a04ec5fb112e026c4458879018e1f04000917b0b2a159c02a8d1f000e2a3c54b870f16d21aac36a87dd1c3603742498715102a05dc1f585c10e6e291c00b878e8137000454a40558156228437685090f0a031c68f800122f6001c2ca85fb0ace050c04d809d1c3e1f0405e843314e61a4402a8213148e0d343c889d7180e2ea44b7916f0a321a742378629077e152c137808b04ea1d3c5bf8a2700e2232a04ec0010bf602ac45080c71a3e45ec32e809d148e0d3439d93190f1a2a0c4e89303174e2c6453b409d813600048bd85950ace17ec05588a1018e347c00382a10112405c52086c5044e0ecc54193031702027453b85c1144e132477583511bad026e000917b0b2a159c2fd80ab018e026c70f840f07f2291c53b82a101124c0c7b09017150603840768a410b86289c52e80730ca5026e1f580010bf645ec2ca80ab11421bb42848785018e347c05e8055148e0d341fa879114ee275c76a930316162ea46138a27150601c40c340558f821a44249800122f629cc0a18567000e0a84044809b02f61d4464b9017138209a42c2805504f21ca43ee876b01960e04466916d096e1ae40e080a10771031e000800914d502ae000800914d6000468f917b0b2a386c055865f0472159c2fd88a11c3e1f0405e80c7150601dc06e879113b6275c20683f71752291c53b8f510ea231f43bd8a9681bb00048bd8203069a291a063c0bd000245ec2ca8b6704ea1d3c4a18a2714ee0d4403783f713b502f6000917b0b2a170c2e48a8304ea289a055cd1f1902104432f82391142000454180ab148e0d3439d807525e21e3431f8f74815700048bd85950ace) (q (ReplayFast.packedGroup 6 0x31c1ba8429259e39045c38da31d1209bc52a8a5d0b82175c053832f151e0b7411b8f40803700048bd82a10b2a005c54887710ace031c07085db11ae021417283770b7e017c08f84171fcd004e68f804f0cb600048bd85fb0b2a004c70c80171522031c00d8e1b0856180c8648e1f144e1cfc2e2805d07fa29dc5fb8a970d861f3c4428bfd141e2844506893d17522e9c47086fd1d8e1bfc4018a55042608c4520869d0f5e015c51c405d809e00048bd85fb0b2a347c00b8a910026386400d8e1b2192289c2e280c70c06387c39f842b0cb6471446a8a9714aa22cc253836f20a214c410984ef125e0cd452e401b9a3e013c32d800122f616540098e1900f20ab400b8a910ee2159c06380550036387c39f91c5152e22cc02e8a77055210543f584eb0e6a319c4378075104629541b78be680bb00042ca8d1f0026386400b8a91009e0ab403c865b00aa006c70f873f238a2a5c4598771018e1f4c0b1805d0e463c8c52086c50442099c4888b0713e62c5c40488910f5e026c03a8a5506de1d8457b87a90d3a3c9203ac0551a3e01e4027800122f616540098e19002e2a44156865b0036387c39f91c5152e22cc3b887231e462904133890d1a4a1c9c9898273144e0adc0708379065627e452e405d8002165468f80131c32005c548804f055a01e432d80550036387c39f91c5152e22cc3b8805d14aa4c4c51380718bb60de43d5405d8002165468f801715221dc41b787ab1faa17042ed8761144e026c11b88911df1006e000917b0bf6165468f801715221dc42b380c7000e10b4462874918fa15a40958a770506289c0b1801b03362b0425d4055800245ec2ca801715221dc42b3841307f6387c7d98a76809f45ec2fd8d1f002638640638053074e1be470d866316a2013a029c001151d013e000917b0bf6165468f80131c3201e400b8a910ee2159c0638a8f0bae1be40f18a9314821cfc0ae804f144e03841bc891d1b06098c2df8c4f082a22d43608a77152e1f4c26d885910be21ec506809b185e1d841e88da305162972027cd1f000245ec2fd85950ace005c54885d70ee2078c520815d018e1be454988c9043a23540cd8a55120e0dbc5629069156e1d8404d804f152e1f3c364887b10a9013e36a904e803308e4446819b138e2172009c00122f6165468f80131c3610343318079000e15b42a5801715221dc42b380191c3e1d2463e8a7702c6013c5478239033624344838949158a014c3e687dd152e1b0c0aa4053800245ec2ca801715221dc42b3873521220a243748a5c809f00048bd85fb0b2a347c00b8a910ee2159c3a48c7d14ee031c3e085d716d2078c6e58fdb14821f343ee8a3909922a5c098918a803300048bd85fb0b2a004c70d840d0a12005c54887710ace031c39f801910f2227c4498887151e026c54b85d703c61aac07486d50b7e0384513826511aa118c74d40198e7e00048bd85951a3e004c70d840d0cc601e400b8a910ee2159c00c8a8f0bae078c520821f02ba066c486891113e6202c31d87cf13962a5c1a583330daa289c6018a5c80331cfc000917b0b2a347c0098e1b081a198c03c801715221dc42b385f7238a3a8454b8a2701c2176c2df86e11482099c48880a513e60ca41998b1714ba29dc15393108027001c000856d0a9645ec2fd85951a3e005c54887710ace031c0a180130032026c3e18277151e2a4c32d840f0e7e3a8444f91c5144e2a5c07085db010616fc7b086c10dc229dc5208b17044e05a426489f1174e31ac5d4896d05121c0c68b805f0d3a0ca46bc81a10c51006600985fb018e050c00380010ada152c8bd8d1f002e2a44547865b1132006470f87c10e92160c2198a730d2222ac40d82130c522a5c3e6869d0d862b1c42a40198026000454788991a3e196c8bd8595002e2a443b88567081e1cfc75091c5144e2a5c07085db010616fc7b086c10dc229dc5208b1702d2132411389f1174e31ac5d4896d05161c0c6f28a5d0d46295460680b91471004e2fd80c70286001c000856d0a9645ec2ca801715221dc42b385d70e1e2ed40f18ccb00b6026c5498a271482103c449834b0446004c3d786291fb61a749208a388027347c330873f000245ec2ca80171522175c03c87710ace1ee4406801313de279c58089cb158a040431a863b019e21542df86d5152d005e0278017018e347c000917b000e17ec70c801900aa2a4c3e086f9085a4c3c5478e1b017a196c03b80751482014c51c81490952095c97a83b900e20aa424e81c1095a0a0c3a8805c80e3000453b839100e22a5c44487d509b62c22038c8af203d014e000917b1a3e005c70c8055018e17ec00c8a93261e386c03a8a4102ba1be454786c500ee013c32d80bd085a1f04029812512222c1c03892271df6451c65c8329152e1a7443c809b092612ac7d58be90c362af41dc4075818e00042fd80171a3e45ec2ca8e1900aa0064549930f1c3601dc02786f9151e196c05e842d0f82014c58f8a7702c601d451c812512222c1c9138a970ef622bc14c40758496001c03a407780021be4547842d0f8245ec0038213044208b45208a39163e01d60a484a925ea0ee41c881bb09c612b429783730505015600c8001002e347c2ca8e190bf6013c0638a93144e1f0437c842d0b8e0154547865b003601c44818d29002a4ca40538b5f14722954523827925e9) (ReplayFast.packedGroup 6 0x1c8403a8a8f049a3574194808b011248fc541408b8cf632aa03ac01b0b2a158c36e800d15220234601807500ee013c60386691136419454b8a5d0116020c2e18a828117006c2ca85630dba16fc39080931956162c5e8802b1c36046408d808b0426092c1948caf1a9a3862046c595009e301c2e085db0bb217545488a8f1136020e54187390f1501ce208859e809f020c70d86710036000c2ca8563009e1b740068a9100ea27bc4868e290112022c03985c10baa2a0c035873920a60c52039c7f3180629746ae832900e6366439c8a47150602446a8909c811708fc1258a390b3e3862039c0730f1a011401f8c0e8113226c4418a8f152e176403b40838b2a158c02786dd001a2a445078173048a42a4029820f097a020c0df84fd09ea021654b8a770fa2215a041c01b0b2a158c02786dd001a2a44029808f048a01d42fc81390166014402a81170b821754194854900664194541826f057e1ce4523806d141501d600d83eb0b2a1b7403a8e190496017c70d817300aa05b203ac01b0b2a1b741f584111c36023c02a8173215206fc122817307d6006c5ce813f00ea13d4107407587f21014534404f809e19c4486801b20ca290403a85950bb2175402f8a8f150601ac7874079843e13440f84075803641940ac8671137a24342ca856300be01dc54b8075152200343678a8f044230547dd40758036165403b8a9700be158c832815912de01d4441807280ef158c3bd8f8480eb006c2ca85630fe61cdc6cc8739148e2a0c048909d20ae00ac5eb864302362a3c601832906e629745f88a7e80e7419433889ef121a015c406806100d601a43088a83148e065c84e82131aa1017e00d84110826102c70c8a4700bb2e2453540578ce227bc4868bb10331013e4f7801b0bf2013c2ca8e1b0ac62a4402b86cf0bb2422c33f825f0b7e014438b804d0e421dec35f817920ae230454b8a77150629fc3e8866d0e7241da02bce1b009e006c5488053011e16544de85f920ca29045478057147204e412880b300a2015408b85c10baa0fac19487910a922a0c4e880330e722b4c13782bf15b6291a02bc6690ac6006c350821b062e1c0c2e085c30d822a0c2df8bd10e42415a02ac08f027209445ce40538b2a21e444d908b151d014604782511a95013e4de804f0b82006c2ca8e1b0ac6003436086430d9e193c72c804d0426097470c8a8f1472227c33486a10e05013e00d85950ac6176c00686c10c861b3c3278e1b1cb20134109825d151e17fc027889f146d013e3348700809b023c88a401b8002285200bc24d023900560ac8ef70c0900363b885db0b7d002e3a4877102550026537888b14d9001e8e787e316d2000c2ca85d70ac61c7432b819f030500060048001000e00345354007800245ec00b85fb0b2a2a442b387710016174c421874b01d62bb470d801300a2013439a85bf0f9a1b045238a2700aa00540038e190696006c520804f0daa2a5c2688eb710be21e44408a0f0f46026c49e876111c22952027c001003629042fd917b0b2a159c0058d1f002e2a443a585d315da291c0758a27002a001c70c834b1086386c02a801300c21dc402685bf00a21cd454786e704ce1f743f58caf1c3e29dc4b6889f1a2d006e2fd800122f616542b3800b002e2a443a585d315da291c0758a27002a001c70c834b1086386c02a8771002601342df86c100a21cd43e686d70dc22a3c54b888d10aa3adc50784bd099e24f452e88e1064a0d6452a4015800245ec00b85fb152216542b3800b01d6289c4218e1b0ba61dc411b821d00a6078c5204007800245ec2fd85951a3e005c54885670016210c70d874b0ba62bb4523805501d6289c00980610ee2014439a8987018e001c00a88790f5631fc3d1832906de29743b68a55050612ac13988e1127e24ec6b28ad30c660abc091828b077a0efc1eb8a76802b00048bd85fb0b2a005c5488567001603ac513874b0ba62bb4523801300c21dc402685bf0d82014439a87cd002a0dbc52a80a711c224fc49b8c27158a215454b86e106520d8c0808a4101aa297200ac00122f617ec2ca8d1f002e2a442b3800b1086386c3a585d315da291c02a80eb144e004c0308771009a16fc36080510e6a1f3406383011d12232446288b3094e2a3c37387f1152e197c274841510aa14bc50882411aca053451c401399ce163a005c00b00022a0a005c00122f616542b380171522031c0098a4705421d3400d8a2700e6002c70d8b47011210bc70c855b029e405c163832906be2954520826f14ba029c1118b9305b9002e0008013148e006c513807322f617ec2ca8d1f002e2a443b8856705421d3439a80c70cc6013c70c823500ae002c00a8a55014e0d1402e85c500a6078c520815d03362434580893d02020b7c16e80cf01aa121c242847304de297404d8a3914f60d7c6298f99064a116c96d40158eae053c1b5895f009a1eac20b8c590b7d002e02b80010026291c00d8a27009e386411a8d1f0cc601cc8bd8595002e2a443b8856705421d3439a80c70b82175c547805d14aa1d5c1b5895f1c3e105c44f8a770fe2058c005819b0c6a1b144868a41131e38242bd8a5d002a446202ec34515ad015e0278e190002005c5488013148e1d348bd85950ee2159c20883f71c3e31f453b404f8002004c523801b144e01cc00b8a910e9a45ec15085950ee2)))) (q (q (ReplayFast.packedGroup 6 0x291c39e85c3014e02ac36d8a96804f482c00d85950aae2a0c04e8a910b86199c3f187511c4a10ec013887900aa386451c8787044e1a8454b8709114626e454a8d0d10d1029e053801b000638a490585950aae2a0c04e8a910b86199c3f1873d00da02ac54b877b017a0c543c580af0c0e18344eb89cf139a2c2c5d48d0d17f216043848829008607941138a95061e3864451905b14b902f600d80031c5221e445088751c3213bc81e8a5d14d6035c19b83ef062102be2e18667062a1e2c3038bb681571b1c44484db1cb9029e00d80031c52482c2ca85571506027454885c30cce023c0538a970f0e38640138bf3148e05e41478a76814f0a2400d80031c521a142ca8563197a32d40bc875114ee0a3c52340a582f20a943fc8fc8814313346248baf03e1027604785950ac6000c3b885db0e92420405080a5055605e404e40a58e921f8c712843b06ee43d445b880519be1db2050c5db181a0d9405a87a719821eaa04ec6850e92109c79388048117039436e85be80bb43c438b400d8bf2003454540538ac61b3c2ec8c02809f1d4c82b403d847e367a006c00d009e2a5c2ca85b70fd200f4548805314ee0174523805f853e17d202ec05d003600f45488595009e2a5c0298a77135e386400680e714ba16dc83280cf051a103c199831100d201b470d8a8317a2027202ec00d0b2a039452080e714ba00f4548804f152e014c53b89af1c3213342db85bd019e1cdc65a91290512291c187840f06661cfc4a48a8312de022c5f88a8e80a7006c001803d1522165400680e714ba0394520804f152e1fa42dd85b30b7a419406783c109ae0a441878947128a2b4c68680531c32017c155805d0e6e32d202fc03d1522165400685b30b7a013c54b83770e9a021c66488b1152a2344547405d8782006c52e90650006291c1558333196a3e243a5806d1505014e14883791166413c04387ab0f520c0452387370ec22a0c1fe8a5500da4ada01ec01b0b2a00340738a5d01ca29042db804f152e4194067803d0e6e1ce439d80a1196a2a0c5238a8f051232ac14f866917a229dc70d816509ae017c110830f129625246b2896f032e37fc097805d1c3100f600d8595001a039c52e80e51482419406780af14ee135c148830f128e25345d38bc900ea386401e8337014e291c5478b890cd2226c055403d803600342ca80e714ba039452080af14ee135c067906505220c3c4a68bc900ea38644a38ad312963594052803d02ca3e243c68a4700a62e2470d8a6b0ce2017c93940af8b2a00340738a5d01ca29042dd85bd009e2a5c06780af017a38642668b9a817b1fa44da84eb151e21d444d88a90f1a2a544e780b99a1a2342057c01b06520cec19b83311c32291c52a8091083a47b2052c01b0b2a00340738a5d01ca29040278a9720ca033c1e0816509ae0a44187894b128e253446e8ba7179201d470c80a50f1a0cdc0538a47151e2e2433480ab9fee29aa052c01b20ca000c029889b1c36060c547806b15f22a0a03ac89d06761e32027c00d009e29040728594809f006c0278a5d001a033c00181e109ba03e42db80a50d8e2a3c03a8a91110602844c880a780360cec19b83311c32291c52a8263016a49aa050c7370e72022c5414075801a006c001804f03c203e405286c7151e16cc2de8a5d09ba213c8328075148e0a34050894b128e25344a48d65174e284c4b780a71c32103c44383330a2e021410c821f1472386c09c808f02f243aa053c00d0036000c02781e101f21b1c54785b30b7a419413183792212232437187ab0602386c32c87371506017c0ac806b0332015c30888511011029600d800d0006013c0f080f90b6616f452e84dd20ca029c5488075014a291c02480a1128e25345698a1310b6217c442888710f61fd43fb8a8f1c322a547c68d830ec20cac52a40a780360034001804f03c203e42d98a5d09ba41940678e69141e28444a48925061e0c2c022828d06760cc40f88a471c3229541098091016a30c2052c01b001a000c02781e101f216cc2de8a5d09ba419403a8a47051a02940508379129a3864509888710b501d600d84dd109e41943a68087225221e453b8085052201d450740a580360034001804f03c203e42de8a5d09ba4194067828d0142252c4a68a1310b621e44428301151e2a0c845806d1c36056446e408d89ba1ea43d388790e9a216c5238a0f051a01d64a480a0809f00340738594801b1fcc00d804f1292301c2ca8563011a01dc03a8a41152e00345488883014a297460186cf151e029c5238d9911da1e342e1832906862a0c9348a54814f006c2ca856318061b043bf8077152e37641ae829b1cc629547d68d5d14ee386410983471d71029683280d709ba0284185828d0662291c6ec8a54801b006c2ca808d00ee2a5c03a8a4120ca158c02789490ee2003436086430d9e19345478669110a027454180a50b6a1d3452380a714ba0a3405040a7803616542b1800d0c9a013c4a4906500ea29040468077152e1dc436086cf151e19a44428643013a2a0c05285b50e9a291c39b925f06ca084c19284bd10b628445068d6517522e9c2d187031c361a840288a38814b0a240508a5d01360a945238a770e7e0ff43e8910a8143035c26e830e813b1d2c655409b8e9a4012044c049007615fa03ac01b0b2a02342b1804f180e1b7400685bf1522) (q (ReplayFast.packedGroup 6 0x137c067813a82a716540338109008600fc069857b14ba183c7eb81951c35053e45f85950ee20ca40a78a4706820cd452a8a5d0ec213b407783250e4e3f520a7c329117e16543b8874d09be3f542d9876114aa0cbc52e84ed029b0a6c19241498d82006c2ca87710ac600240018a410d8e2a5c3f488b3135e413c82d886d10ea03c441084bd259a0b4c0a1c5d3150604f67148a7714ba03440338291061e252c613810902060cbc05189e514a904ce2ca877102661fa44598f22826704cc334801b00062a5c44287090d421a7c51c82411c522a5445f84b10a6a0ca41b1837514ba291c0698065169a468a09dca47026f019408441338036000c25e84e909e213b454b88851c52021453b8a5d141e034c1488eaa8263104c787412b886a0ea2092c435012a069a08bcbd1012e06a208ac43916e9043e14688e2821b19ac742410b8bd21d62076c4390272025c5ce40eb845204a408488fd07e237c2074c28f25c5038612f925a81b31f7c3688e60819710ec02a4081811e2f8a029c66b1e05009e1f58604801b22b44364009801a387c00d85952416155c54180271c3619bc0048a8f00a638640058a91010202443a8843717120dcc58d8f6b23a609bc014827b24d6092c12b8a41147204a435080bd115e03dc3d7906514ee29ac52a806b02b20fc451e40bd8cde006c8328a9714ee297406b888909ae36aa040c595148e02043bd85bd01b1020600d859500a638640058a910aae2a0c523873d00122a3c2e187e301021b6c8ca88af017a290482d906514ee297414780ca8103165490580531c32002c548855715061cf40138e1b010200245478a9701b2222407280af0d8e290206cc59500a638640058a9100122a3c0138e1b0aae2a0c06c8a9681bb22bc05e905b0555036600d80031c521cf404085c3241619bc2ca8889015e1e2c36389d714822c2c12585811d5e011c06aca7707f6259a065c0d7066e022a05ec6db09d649b2045cc0f0f1d014e9058009151e006c2ca85571506009c70d866f0ac6014c54887710bb61d24064808b05122904055806b017a3c3c48689490196291c06a8a5d01ae0ccc62440d5a416009c70d85950aae2a0c3378009151e02ac035856300a62a443b885db011629043a480bd1e1e2444583823918060d9436087ab10f222dc381869f1529032e2ca85630ee2176c04587490fc6000c0488377010e43d489488b70eda060c6ec827b0b76396c4098656817b006c2ca877107d6100c20683f7148e02441bb91291cb609f453440aba0ca006a029c01b000638a42ca85571506002454787e30156014c48640aba416006c2ca85571506009c70d806b00122a3c45085c3047219bc3f18563015626244c78bf9137a1c1c38486c10c161a846168195147210340ab8045007e05640598a4714820244072823f174a2394107832914ba12f418640ab80d622842e182390cde014c4de80aa80a7165445085c30ac6301c02992a70f16297452387370efe4012055c70900bb182c3038195008e15ea029cc070b86228419d87908013482c2ca85571506009c70d866f0fc6158c5b492710d9e17640298e190cae055c0558a39025208ac02e80bd07d645f400440bd96d2006c2ca85630fc61b3c32b8003004e1764055805d030617e405e8a4701221d447158c05103622e413e87ca80132da400d85950ac61f8c36786570006060c0048425148d01765b485f9049a017486140099c3610341158b69003616542b187e30d9e195c0018a4103060f641ed841b018e0324548834d001103262b187712101031e3bd8e608013031c28b850f0902002205ed20b004e386c0558a390252006c2ca92711c32155c541808116d2158c3f186cf0cae055c8988caf12da2434692840d00a617642fc85490006473c548873d069a348c15b82b504de02f445c871d09263a8c3df872102a216fc087810d006502f6510828d14c102ae00d859524e2386402985d90d9e2da40138e1b0aae2a0c3f185630bf23fcc059825910f222e445680bd0156048c0108145174a04643e5832901ca206c5208751043e031c5238081081a0362055c0bd003616547f988b901662da42fc85570a921f8c055875116761f2c40d40ab817a006c2ca8ff3118622e43b38a91115a21e45b485630fc61b3c32b8157241649c470c80530aae2a0c0138e1b0cde02ac520821f148e10341a680c70102169a055cff31172230c12c80b300a617649388b690fc6158c2fc80e5011604646ae872100460df440d80ab0f9502f600d85951fe6230c45c876704b202cc5b485630fc61b3c32b80530bb249c401380030192060c07281190042024405e40c9803616547f9881107d622b443c825901662da42b187e30d9e195c0ab920b24e2386402985d90aae2a0c0138e1b0cde05fc1ed8a410e6a087c2de81191aba0184194819b195e25b428b80c7899a134453140bd8166000c0c1843d01ca04646ae802306fa02ae2598f10804f1f8c00d85950ac617e43428027151e1b3c2ec80531d06097c32b88b90e2e05e435f813900aa014489588110b7a41fc39a40278b2a158c3f18685013a009c52040a7811e0974866409d8dba4afa013c01b000638a404e8a91011e1a1490585950aae2a0c3f18563004e291c39e806d014e29dc0bc865717da1b0470c88a1015d029e00d809d152216542ab8a83004e) (ReplayFast.packedGroup 6 0x3ae05c807d0e7a04ca05ed20b00ee387c0768e1b02760374321801b0b2a158c2d7905715061b7452087e30b6a16e436d843722520a6c40e88bb118a2a54548869f0179037690580771c3e03b470d813b0fc602e400d8595000605345488771142e03244628a8301ba2a5c0758a9510fe04f4523843706ea44cc7ea8da504fa1db400f8021094e0dfc97783b4827b171433582370d3e1c244dc8d0d137632bc03e810d027a47540a7c7af105104f61f5842d16662862075c0771c3e006c001814d152223142ca80c90ee2482c0768e1b02761f8c09e815501d60544324817f102a0aac1c680ef09da0d8c1918fd50ec220d441e82d10a6a07cc23640eb80ee387c3f1815514d6006c2ca920b017201dc70f8a17150617143f187710ac6026c46280ed1c3604ec1ba8fd5086e475441e8539048228e48328a5d01a644a403e814f14ee057c07541518036000c71480771c3e1f8c0a68a9102aa04f405c814f02a1055621687bf23a905462fc801b2416165403b8e1f029a2a4450b80ed0012027c5238e1b01722a0c03e85c501920a242a4866b046e29ac086812f080e24346d98b011a4a25240518109055e468c067826f14ba00cc27683ab02a20744108413da416006c001859500ee387c3f180ed1c3604ec0a68a910ee2032406e8a970172285c541807d0b8a231411b8a410d8e04f421084370556291c1b18fd520ca29dc3b0815909b629541a08b4e827b482c520801b0006165403b8e1f0fc603b470d813b029a2a443b880c901ba2a5c36380b9142e2a0c03e85c5046e158c8ea87bf027a291c8328a6b01a20564086890d120e2c045b586fb03e2297426d8f5514ed04f603b8e1f0036000c0a68a91118a165490580ed1c3604ec1ba8fd50ee244a43f185630136475452080b9142e2a0c2e282370ec220f41678531097a04f206ec8c51f4e3f9406e843706ea475441a8fd4829b482c03b8e1f01da386c09d87e301721bb400d85950ac6002400187851c5205340a1887911122a5c3bd905b1e46054c65e80f116ce17cc2df41538c92207421081828287172433582370f22275c6b28ba9184e050c3058708829b482c03b8e1f01da386c09d80b900360d3c19e8a4714ba052621b8318827702e411b86ed0b2a158c00487370e9e1d243908751150617cc5488a470b8a01fc1a781330b7e033c084890317924892099c5950d821b6c54b8889015d03b603b8e1f0dda006c2ca85630012000c2fc8439220a2dd409d864f026628e409c825301da2e742f9801f16b61af445d84b11d0214cc0ea8721038216fc27080f0826702e400d80771c3e10e45ba8a41044a000c8828a910b9238a4068813312062f240a4834f067a291c8fb8a5c82931e3c3c8873710f23a02099c0b9003640740998a548277482c05c801b00ee387c21c8b75148208948828a910b921a143f185950ac6195c65e86c10b722a5c44485ff137a26dc6038ac50f16216c39b84db09ba1cd453b82a514b901de2fc8077151504ae0af806307fe066a092c41f02f22f4471b86570b5e117a03bc01b00ee084c05c82371c3608945208173046228e409c811715060494523873f00fe165436e83031fae419452e828d01a60cd48d18311128a0fac1fe84091a1a2e7453b8a6b11a2008c00f84e91ffe12a47738a95107614ca03bc0b9003616542b18009000601dc2e085c50b922a0c548874b0ee2415c321864717a216fc39a8e1b20ca04ac09d84df18fe1e8c1808a4720fe2974078836f082613a48d1876d129635940868cf314d628e425584151fe904ee00d85950ac602e403b85c915221dc42e28a830e96170482b86470e6a0a2432185bf019e2f4470d866910f222cc45f8a97152a1ec434f88d11402280c4ff894917522e9c78d912d148229dc077829f14ba291c19a8308826f00ac00f858a8173002451340778cd2006c0018077152238a409d89d716162ea418b860701722a0c39c85788173006c0018077152204ec4eb8ba91fa628e418b86090c1627445d38c271aca38a444d86690fe604dc523834f1b32168c5de8e1b07d602e209bc01b0ea6026409b81431c3610d405c414380c64abc0ca413780360d2419e8a55026e297209dc89b0036020c3c8878b11da0d2419e8737148e295452e8099026f0a6c63d4133a05e291c1a7813681732f4404b813904a606c203bc01b0b2a00240018771027602e44818b070bfe21e44428a970fd21b6c4d7886d1ef6416c82788751042290407884bd05a6050c03b40b98036000c2ca8e2902761dc405c8149019e034c0688a5d14820d8c276832502663f5c18082a51c362a0c53b83ff1665052600d813b02922a5405c80030b2a38a409587710cd2042419483011506053c520814d0bfe221454b87e90db626bc436905b10ea208425e82d3027905360a78a41003616543b8832906022a0c0018e29025626f44db898f16d605345238341066a1cfc52a8a5d0b021d840238ab71faa07c42d98727195105360a78a410652006c00185951c521dc43a68e4909be3f5453b85b30ec2059452a81f1065e12f40a68a5c829322444688dc10bfd02e643c88bf0bfe2a5405c89b88257006c032806700c6291c5418e1b0e9a0dd4095413b803616543b886690ac6000c3608149026626f44dd89b91602263c6578d0d1c52234454a88bf029e054c54185d30b7e))) (q (q (ReplayFast.packedGroup 6 0x17443a79056824b17e45458595043a0564068812503da01dc70c8079152e1dec36d81f1097a1fa443a8879099a297426184c900c618ac0998a8f115a402c4538e1f15222a54338841106a21ec482f8dd1122212244f981b7100e245c4d687da8267165410e815901a2049403b8e1900f22a5c3bd86db03e212f43f4887510f2133452e85630cd604f4548809b115604cc5238e1f0ce62a0a09ec21d06a217246458f968267165410e815901a2049403b8e1900f22a5c0f884cd14ba13243a58cb5054a29da092c06302b2087403b89231242249c5808caf160e482c8cd8e1907d610342088a471c3e1f8c0998a8f0cd6065430590b3024a1c0c2e48a8310f23a7c54841338fc61d4403b8e19031a078400d85950ac6000c2fc86cf16d2473c751865710362a4445c818306a21f2c14f8f9704fa0b1c2e380991505049633a8e9482231d2c82b40dd8fd23dea06ac29b1ad102f63b884de80ff21ec5ee40778bf22a2c00d800300fe2a0c03b8a8f0cf616542b185d120ae1d2c54880b90ea6291c1a786cf0e4216fc39186570e9e387c39b906500ca02f470d841301aa29dc0bf89b514822a5c8cd88831715035606783c1051e060c18880ef14b902f600d90650cf616542b185d120ae1d2c548874f1c3e1c8c39b8261024a41bc53b8879171d01fe00d859500ee2a3c36780b9017a386c33f82612212497454885c701aa291c03f834f0e7a419453b878f13a2273c4e68ad31a1a2fe47c48f8b2346387c5358a5d0fc6231c74387fd0f7e416c34e87af152a2a5c43e882881ab02e400d8077151e165405e8e1b22122a442e382610cfe497404a84350c0203540d88173005a290472d832906b6419453b8a5d01a20a4404540bd80ee2a3c2ca80bd148e0374076c77109c9037605e8a471522044406e80ed14ed044654880bd148e044406e8a768223006c0018e2900ee2a3c05e8a470222035639c80d50fc6387a088c15f0172171c05e8a470cde01f400d878f12ea275c021804912ce022c1f583ff14ba276418c40ed803641940af80b90b8e02f4523807d0ada165403b8a8f0d9e0d2419e8a5514ba09ec89e8e1f0e720ffc4b389d7010621e44418a970fd2416a06ec01b20ca02e454885c700ee2a3c3f7829f083a481452080d524b20ca41a4833d1c92295452e872104f62df42738c3b07c6007c010838f144a2f0c253903b0ecd035639b873915de387a05ec66f0172006c2ca8077151e1b3c2b180bd15220d3c39e85c7031e0354832923b24b2010c0248f8d1482022c209824f170605fc6c88a5e81ab165405c807d017a2a441a7873d0b8e01dc54786cf0ac6037470f87e316d2195c0ab92370e7a035206ec0b900362a442e3873d0cde01f420980dd12662c2c4b38f6d20c9037605c873d069e006c8328f8914ed02f633780b900fa165403b8a8f0d9e17e446485d7017a387c209873f01ba2a546e187b10c8e413c54b887b027a27c46b28cf31472096c95a8eac81bb037400d859500ee2a3c05e8e1f0826158c36787710bae16fc06788c90172002400186b3147208a4088890d160234940768133156e1d840a8413386520dbc09940ed91921fbc07580f1049e157c2748ead0a661c9c42087a281d70a941b184e71b7a0f8c5f38da881bb006c2ca856300ee2a3c36787710bae16fc46482ad031a002400185f901ba1c9c39180eb21063bd432b8dc30e2a096c28e85230a4e060c07881bd063e2adc1ea8761106e11b416840eb80ee2a3c15680dd0e461c9c00d8595017a387c20985630d9e1dc42eb85bf019e232405c8009000617e432480eb156e03b4109824f04b61474291870d01e228e4805831f02222a5c4868911160234944f9813d152a1d84168815118ce0fa43e4814d88ca211a09ec7b110f62032076c077151e006c2ca85d7119203ac55b82ad01ba02f470f85630d9e1dc42df80cf031a02e42fc8ead01da03bc520821d027a110c0a681550d6605143e2876d095209fc7734155882602e400d80030bf228e435f81110ec224345808d2502a304cc1a08a54829b138424a8534827b1c8c39384e71f9636f429a846107d103b600d859500ee2a3c36785d71d5a03ac15680dd0e461c9c2b187710b7e2324004800301e203b4274853504160fa40e9845481db006c2ca856300ee2a3c36787710bae16fc004800301e223240758ab7017a0ab40c685f9088603b435f876d06060b4c5bc40ed8036165403b8a8f017a387c20985630d9e1dc42eb85bf019e02e400186b30ec228e41148111121a2c046928133066a0d0452540eb80ee2a3c15680dd0e461c9c00d8595017a387c20985630d9e1dc42eb85bf019e23240c680b90012000c2fc832906c60dbc3cc85270a3614847c180f11d5a082c54b80eb088603b43598a39045204444868b011a4a04ce08080a91c523e2452840ed9c3e006c2ca8077151e1b3c2fc87c50d7e2a5418181450f6221ec773826f0f7103ae20a83e90f920e3c2338303108a1afa06ec01b0b2a158c36787710bae16fc464800900061eac63f87a306de149c28d852101e20b3c3b686e31d5a1acc3248647106e082c39a81bf05560f4c23540bd8bae23243b886cf16d2473c3a490830a4e1eaa03bc01b0b2a158c00180772416387c3f180ed1c3604ec06e86430b5e16d482b8a83017a291c0758a91118a207463f84210555) (ReplayFast.packedGroup 6 0x1dc70c801b0bf202543a885851c4a21e445c8515152a1f2c244925b04aa28e2058c7e30ea21cd2018c01b0b2a019c0328a83009e291a015c01b0006165471480f114ee059403b8e19000e2a441a880d10446049470d8563114217240ae806100ce019401d8a83148e2f443a98c1920ae00ac018802f0b62058c08380b105361cd416387cd07d62e8a058c0771c322a4445086ed0992078452e92d50002297400d859515062f445238753183200bc0188a9100ee002470f90ef22560e0413482d5038602c447789ab0e8e022a0b1c6ed00ee386426481e10012006c2fc88f912062c045b58b0712de07ac0b68d170a2a06cc54b8e1f08de1fa4712912b1146469c134415d8036000c0038a910b9201dc70c88a10b2a38a40788a7702ca13241a880d10446158c0848b4f11f22c043638bf912de2a5c68b90950fd21dec70f8a470ea21cd4144829b061a2972078c0771c32006c001800715220d442ca8e2901a2088c0928e1b0ac61fbc0bc8aeb151e22842e480f10cae1a145e88e1f1506019c08489031792020a078c01b0006001c54885c900ee386445083510b2a38a411186c10db617fc54b89bd136e13445808b6b1b423c1a003c01b0006165471480771c32088c0928e1b0ac61dc40a88a8300ce05ec00387ef02f244a40ba8a4714ba2bac54785c51bbe1bec70f89030d0a389c583865710f21b042ff400782f6006c2ca8771024a386c0f085630012000c0b18095000e2a3c2eb815d0d9e03c42df415d95fe0a6c04d835f02b9001e53b80771c32001c70f801b0b2a049470d8151150619b40b180031c520594033877101a2158c2e29073152e1fa404d883e800f058c00d80030b2a38a453b8165024a386c0a88a8301a201dc70c81e1000e41845478a970cce171483941638036000c2ca8e2914ee059403b8e190992049470d81511506019c068822303c2291c1a5828f07ea058c70f80c9000e0aac54786670b8a41cc0848a9711f22c048438b6b18d225bc27d81eb0792143c2248a7a82c701dc70c83f50696006c00185951c52059426481630146049470d81511506019c06882230cda470c39f8f8902d22a3a0bdc1630146006c00185951c52049470d81511506019c06880771c32088c2b187370e461d343a48a471c3e0d2c33691c3081e2a3c367867f0cae055c0bc8a7709923e240b4c933126a349449289f312de07ac7d7850f03662a5423781c517de28e20b1c01b0006165471481251c360544541806701a201dc70c82230ac6058c47e8ad302d21cdc391874d0e92291c70f834b23863e245478a7702ef1b3c33f8c7482d3049470d80771c32088c00d80030b2a38a4068816312062c1c0a88a8300ce1dc42b1817b02d217042d785d7151e05dc3f781792252195c52386851bbe387a0bbc18714ba006c2ca80771c32088c0928e1b02a22a0c0018e2901a2058c4818b0702f605a42eb8a8f0b82019c53b817722322a5c70f8cb520c20aaa0c3c01b0b2a01dc70c8223024a386c0a88a83000638a4068816312062c1c0bd81690bae2a3c2e08b0112de23f456988f918d22dac03387710ac618ac0ba8a7702ee13240b28a9703d61fa465a809b0512291c1a583f52182377c28782af07921f5c1ca844913be253c1c4417b824a386c03b8e190446006c00185951c5203440b18b0112de1dc40f08563001216ec078817514ee05dc2648a970fd232d404d831b148e21d41a583f5184505de00d80031c5229dc0b281251c3601dc70c822301a2058c47c8ac516d6078442784d103e21b1c54780071c3e221c0424175854a40320b6c6c70bfd05a62ca877100ee38642b185bf259a1b043678a97151e22342e285fe82c7006c00185951c52054454180670ee201dc70c85630202040c1948339069617042e28a5d148e2a3c57f829b013602543a6815d858a41a413d8c7882a3158c5e8874b027b174c82b413b84f6448a003c5950d9e001a092c01b0006049471441118cf60442027c5630cf61744027412580ee006c2ca856302b2018c0928e19241604f470f87e302a22a3c363813b152e1dec0aa8a911156285c7118a8320be17144868653160229747cb809b0696291a0aac3511142050a0a8c13d1c3e1f8c00d8595024a482c03b8e190d82018c0c681e10ac6000c5b480070cae04cc548818315060d4433785c724b248e43298737148e29743bf9128827b006c2ca8125241601dc70c86c100c605640f085630012000c208905f120e2b1409e8a8f02a22a443b885d70b7e03c40aa83290696291c04d87cd0fd241a454b887913e905560f080090036000c2ca8563024a1b040a88a910ee204f454785d70b7e03c403b8e1900c60564905841120be32bc4b6890d1a4a2c0410e862b1f2e055443c8887152e1b2c3f48c1d1366026c53b899b148e172c39f8f8882ab0784004801b000616542b187710bae16fc07880771c32145c68b84bd09a229dc54b87ef2015054609e8a8f00ee3864031815900361654905841120be24346038b010ac60d4444e878d13d63e5c39b8a830b8219ec82b413d80ee049470c806302b2482c208905f195e25b44848d0d0d821b1c44f88d1152e2a5409e8a9106a2050a09ec5950ef61fa403b8e190ac6229443a84bd20220ce41a58a4701362972003c0090036000c2ca85630ee2175c2df80f10e92230c7aa80068267)) (q (ReplayFast.packedGroup 6 0x2a521e6c7710b26419470d8161079a38646b6890d120e24444a48b2313e61b0433b9009100e2a3c54b88791126175c54a87ab06520d7c52e80d3061612f4260887314f50f360018e1b0ee2164c83280ed06ea0f5c1d58fe3031229dc48389110c4a27cc36086c30d8a201c54b830110f2224427880bd152a16cc439908480ff047c1e3866120ca154c2c9880913de27c44c78d651522289c0338d751d4e1704547807f1c36058485389a51ada084c14ec6c103b2386203fc80913ce2b142c98bb500fe386414e8a970daa22c49198715152a1a744498bdc853b164c443910b10ae1b2426584cf060229dc52e817122d501fe2c988c904c222d42aa8d61152e2a5434e807e823f0f1c33090650aa6164c39c880913de263c83c8a27078e198439c880913de34942c99065079a047c14e8e1b011e081412e8e21243e01b41e1d08914b90a763308739101227c46b289ef1a4a41942a9859302c201ac4d2819b1aea084c37a921f151e297445a9089152e388436483730785047e1e383cd0cc21ce440489f11aca27bc60390651c32227408f8e1b02c201ac0cd8213043e0c041e9878c823f0f1c70c889d079a198439c880913de301c83285530b26023c08f8d750b862a3c03a878d14ba0ca4615411f811e386444e873920ca01b471083d507ae2ed412f829d01ca047c194878c87af164c54743d58ada164c2e1808287a7039489243cd8cc21ce440489ef180e41942a9856d0b2617046ba806100da01ac7108e1b040a38641e4c89d01050f1e2fc8d1e8787383418043b9811e094461043b7848a0c021dac4930c3e17642bb43b38a8a15642ea800e87631ef48e441498ea205221d7c43720521cc481b40c78daa031a143c4870822224c1434201812643e42f08bbe83571aa42a39045176a178c0a085f9018209548d481d71e1239c438b88b10f8e1bac10083af03550eb6330873f1bd50eae3a68e4880231f0400843a98fca108468e43a78ed216aa1cfc099034d0e763ee92aa872b0d3c44b84830802088c79d8f06871b10dc1b9890b20610e26123830086ff08d40ad437d80d619d40cd436f81a6018c19e85c902110d9e21b80951c5a3e4c6d2852d1f61045608a830086ab34642ab8594815b0a941aa4001800202b21adc0010a7d0c868ce85fa863749c48d98594862f0a6c05841938456064a0bbc5630fde05da186c28d218d0c0e07183008547107414f87ef012a05e47e48fa104fa3ec428f8e5a822f17ec2ae815105461652017c55d012e045c32b802f0e46194215fcbb5057d03763b786df11660372180ca430b262902179c35f1ed10ba65b3905685cb109c0c542dd918a033209dc0910ea204ea16ac74d21ea444c63c8086859f024c83e42c98ac61b3c3b885d70b7d0afe130925c8553174475d413d8ab204f2153c5db0f55079e001859501f2079a150c14104a61adc0608b5a853b17e412b42998bce098c464875b18ca07ec1bd85a501f241ac7af87730dd61eac277886f0e4e4572142c5df1695013e0278f2f0b290a0e3a88aee84f302dc1b980910006179c666874d023603e4703852b063109de0598c5c84eb02442ea85590a8a1d4c2c542738a8615748c342658a8e02dc8c285e50d52343c82288390ed1096e5e8855d21f1048608c812106ae03e212bc0950282000c0d48d371c2108fe70c820586e636d421a80291cb5080e4438b1c83e70d8c4fc41e78bca04620f2c69b0bf21a6200bc5ef002d078e2f2825f0e2d07662eb8bba83ab1224289400d8fc2003470a8e6083a703bc91641d182d608ec3628ee08387176c3ba81bc821f01b408741bd81ca33aa0dcc069051a08e4199891a835f178c461871e834f15042ee8bc0834310ec0d841878d82473440a417b8a8a2f4404b858882eb17ac5e0416d81a631820b4c42d23c1057634b858481e312e41b5827b0ec23ff2026c413211100d65bd87e90da22da46b1824f006a21d44da851d03063a8c3928e8a806b1fa4390872b02a63a2a002c2130cfe1b4c6b1817314564004078852906520fac43c8035000a164c5428e19009a292404a8fb1087606a45388e1f02720ac43368163045e28a42f283770e2e4c5434e86af0e722f74553404d8b2619fc0b9900107d61b4c6b18879009a2a8c5e585e311862a9c38b8e1f0d3a19b43d8873f17b90136036859302e640041f5873d02ba1e342e085c713a228a4569804d2112038c532415d80da041a078c2130cfe28ac3698d630b2630fc07888c90bc63b8c70c8163045e28a2078c2130cfe1b4c0b98a2b02ba30fc8008d63006a001407888790cfe164c5428e21262a386439e925d118e10ac70f866d145229c453c85c71f3503c6109867f0da605cc515815d187e03c20b1c5931475057604a81a9005a28cc32b87230e620b12078ca2b042619fc0b9900107d61b4c6b18879006a00142c980f1150a3884033834b262a171c083c73d134503c62c98a28800b480c00240318fde4a0a015c89f0b8a2cfc8074007824a01dc00d85950ac6000c70c8e1b044638a40038a9106a203c453b802b151e19fc01881071e0e17042e38a830266013c82b8e1f148e1cdc7328af31f11041e0928e1b00562a3c33f80771c3203c453b84c90036000c0038a9106a2165471482230ac623f45808ad312de399470f81070266291c541873d051e4b5a083c7e30cfe) (ReplayFast.packedGroup 6 0xa7c3f585030bea21d443b85b7114a208c107820d152a05c40dd8a6703aa28e21f6c59306fe297437087710f5e12f426084c714f629dc439829f0fd62a542fa88770f6616dc535820d0296105c13e8459077d0f662c9885707da132c267830114ee48d452e417d8bae164c36a88b1260e05f2037c593165e202c10183d711262a5c2eb806f15290f3654583c7023e28444f8894b1266198483285530b26084c1e686ed087e03ec2ec826304be093470c8e1b06020fb40359209152e24343bd898f22a61174458808707b2388221fc2130cc241942a98593144e10fc180845f08ba1ce483c87812476263c44e8e21121a386490490351c35117e83280d10b261dc42eb845f1c421d340768e1907da2a5c45887ab06520d7c52e84cd06150fb644383ec88bf4194068816700ce19842a985930e7e3bcc4058a5d10f2116c54b88870d9221ec70c8b23152a155448392091c35116e2eb87710b26419436a845514ee0a3c7c4927f065212f48a644558fd61404805443fa0ca164c5138067042619842a98249049e090c70d8e1914720584904890d1602263c1e9845d087e388439f834b1de63e24101880b14ba29dc54b88790fd6485221fc59320ca1d3421f8a97110e215c25e84cb099e29dc52e82a50ef110fe2eb87710b2622c41bf87ab14ba0ca41b580d3020202a452a43cd84262a2c1e3811f142227c403f87af0cc21fcc83285530ada164c2fc83d717fa2a5c1e68e1b0d3205840359209121a241c4888b01131e2c8c58386c5060210fc51383d30b8a3a9c22e857b0e6e1cfc3fd853b1c421c241bf869d14ba18a4069802d004204244718329242d10fe1258e1920c61ce439f845d1c4211540e143cd8b262a2c1e3811f14222ff454b821313e219848328553079a289c128825d048a28e470c8301113e418c0b386c50e6e1ce439f8c77134e117471085c10d460ddc6648a94879b164c54583c7023e28445fe8a97042625c403f866120ca154c03385c507be0c04123823d079a386451c88fd1206227c3398abb160e1e04710857b0e1211741bf835b0d4629744bd833913ba493428c43df8b8a019c330855302ce1b145918c7713121fec75343cd8b8a419403382130b26091c70c889f0ce60f543c08e2114ba0dfc22e411f95160f1c33090650aa6164c6b28b0b1752309c08f8213087e48241e98e1b08ba289c03383cd07ae17142148ea70dfa0c0439f8a97048e38841bf8e1907aa29721e6c7710b2641942eb8bb504920c040b380d1134a237436086c9152e22c49198e1714ee0a3c710874d02f90a761248300823f2a2c08f83c720ca154c3308b0b07a611745d48d6500fe164c513806707be1cfc3fd8e21053a0f5c7f18ec71c360c040a080951bce29dc0b589a50d862a5c1bf8a5d01a60a4446e437f86be0a6c1e6429d9aca17e42eb829d06fe386c30b861d1fda095a1efd06500ce2c2c6b287af0cc2154c2c98ea70b02363c1eb85c10a760dfc710829d1c362ed4822922f0d3a1aac51c8a9507be38641a5848911263bc48a843df8b26076445a86c125a62a5a14ecd6520ca05844d28d6d05390dfe2c9906501da38641ef837f1c350f7e3d780951c22411421786ab14d61ecc54a43d38b26419439c9079144d047e5858a8b078e19842b68593023e117439c83d307ae170c44d880b13de301c04143d3878e0f4c71087390cc2176488985d90b260b5452a880b13de301c3c68329066235741edc0e714b90f4e39c83c70cc241942a9859300da16042e085c307ae0b5440589ef1a4a301c844878d14ba0ca46fd42d58b2622744418e19116a2a5a08fc0fb16162a2c1e3866120ca154c3c2811f07a60f5c16a8e2100da0f6639f85811b1e173c4bc835a85ab176c3b8859305a90f4e33090650aa610a418080e5088644d470c8377165e1cfc710411f80fe0f1c4f38ac513de349492f8d650cc241942a9859314ba116c1eb811f1c36058403589a50d82076470c83dd215a38848a28a38823f164c92f8a5d0cc241942a9808f1c22406c1ed8a95134a1ecc3608a6b03b210bc1ef8e1880ff0f1c3308593023e01fc1e9845d0ee2176c1ec89f1087e497c52e443f9aca41942a982132412386c12f8245087e0f5a22ec59315210f4e03f811f078e19842c98a910ee2176c1ec89ef13e2279c6928ac508b62a3c1e98e1906f2098c0ec85bb1ab90f4e2c986610ee2176c1ec89f113de34944f38ac508b62a3c6b290650aa60f7471080910e9a45141e983db1472386c03590ac88b7198483285530b262ff454b84290602070c2218e1907ba388422ac3771e7911268328213048a0df470d44438bb60de4706443f860210a60b390a487bf38841eec06d0e7e49821edd06502ae05845e78e1a87b3201c8748879010e38821e6c5051c1501fe1e3807f0e7e388439b811f0cc241942a985930bf22a445138067079a02541ec8e1906ea40bc21a83ab14aa3dac7258a7714ba0a240b580d3065e48a21ecd06500ce1dc439f8e210e6e19842a9859307a60f5c44f85c50476201c4f789f116022ea47638f5106022a5c1ea8a5d0a0a0a6c64443d581a60ce408443d3812a1dc42c990650bae2ed41e986c10daa1b5c54b83012012059c58a43d387a6279c562817d152e221c42b84cb099e29dc52e842305e505f645892330f4605f43d543d3a012201c54b88932466))))) (q (q (q (ReplayFast.packedGroup 6 0x29541a090d6809741942a98593009611743b8800b0e9223141d78a2707523474710806714ee1f34398816b051e3bcc52e836318fe35a42eb830107ae0344362865b0c81012e83285530b26012c5138c4d1c360584331806b01060f5c2e1807f1c421d440488373073a39241c68277152e29dc43c8a390d861f5485540838d12231c1da407f8e7a170c2c08abb13a21e3c3c5832906860cdc43c88951112295452e8a9521262a5a025d0650aa6012c71092432476386c32d8cf707ad012e2e3906500ce154c2c9875106320e7452e8a97067a034c0378a7707520a7c0258879117640b4137827d0f222a5452a8a6b139e123476e406f82d60a44914404b8ea2171c3f283a9180a0a0c43c809507ae1e4470d86c313ae08dc5d491468057419454583c70aa615b42c9866100560fac0378e1b07fe104c208840b14ee388470c8a6b00962e2413e845d144e0f4c80a85c715762a544e8888f010501be1f5866120ca154c2c9806f1c42025403f8e1907f2101453b8a6b053e09f416382c10e6e1d34194845d12ea2274513878d227e0d744eb83d714ba2c2c2e18581007600dc045407f812a0fac2c99065205e081452a8a2700fe396c13e8a6b07e629dc1d58e4908ba1cdc1a4897480ff4194194837508ba1ce44ba406f87d6198483285530b26103c20483fd00da1cfc70c8a6b14ee01bc22e923b144e029c89f8a5507ae0d0c2e1889b1a5501be39f906500da19842a9859300de289c03f82a514ba468c779894b02ae059c58583011d4e091c1eb8bb5200101fe2fc906500fe055c0b3830109d2091c5c283e119de40043f5838b00461864345820725ea06fa03fc7710b2641947798a5d09ce0d8c5f3831f152a3f0429785310426094c13088b314720f5c54b86a30f9e486a037c7710b2641942ed80a704ba44fc221837912621db492f83d706021ea452e86c51166023454b404b87d6104c2088e2123be3862015ca8b078e01bc3e686370c7e1f3c3e9802b078e117439c866120ca154c2c985f900062a5c53b877b0096289c4ba923b06520d4419e83491c42386452e8a5501aa4084817818480971dec22e87390fe615b42c9804b14ba3f341528501023e0d5c073875d06520d8452a90e50b6a38641688877113a208423484570f1a2a544e78c07090e2ca4686896f105e146416f869d0426028c0e481db1471012e1e387390cc241942a9856d0b26012c710809100fe0f5c2e1889b0106275c4e68b0b17f2160401d803700d60c2470d833b047d01fe83285530cc2012c710809105fe1ce42ec807f021e22d48898e19149e01d407689cd06022fe4059803b0611043e39c866120ca084c131825f1c32386c03a8f73241103b645a82d518be3862059c5d90daa164c281824d01ca22d416a820f023238643c681710166275c70d8a391aca42b203fc5d90daa024417f877b0b26419406780d71b1237641808e19149e140c126807510ea083c08c8c07114e05c4059896f152a386c6918a3880971ce4832806d051a0cdc8448deb11d624d42e085c301ae2f241eb83010f1a093416a402b878e198483285530b261dc40158e2100da1cfc0258329152e29dc03f8a2706f20d9470c8a5d051a0f744758933019e035c6b283010dc2140c7db83d70372112470d8171041d01fe2c990651de629741b18e190ce60f5c36a84548097419403687710aa6164c54b8a7700fe289c08f8a5d051a03b41eb86d511623edc43a8301097a035c187804b128d03b6832828d0bb61cfc03685530b2603b41098d5d019e03942dd88dd11d60c044a5833304360c3c70c8a39097a22cc24c40ed8bb61cfc3b8866120ca03b43d58725021e070c06b8300821f4194146806d0aa6164c08788eb120e0ccc19592091c3229540538e1a81db19842c9906510f222cc4528e19152a0f7469280ec823f0a942808c7081db164c832890d137a48243818e1b0d460ee451c40bd8cc2434203fc73f20ca01b43b885530b263bcc52e82a50a02382c19283010b76115443a83d710f217147538225159900ae3b883c70cc2164c832874d152e29dc14f80710bea16b401587ab1c963cf443c88b10846289c1eb8e1b14ce17149048ac1201d00ae3a680711c320a7c2da87710b264194194835f06ee297451380d300ce00ac1eb88b102fa3edc43a8213060212f46f981f0805708ec015407186ea3922037c11f142227c44eb897112ba24cc545807f078e19842c983cd00de01c422e87391016220c44d8a9707ae22d42e085d90b661e3c5138329069e0cf47108a5d053627e2038c5930ee201c454b8bfd07ae076436085bb0dae217c18084bd09ba136c52e8a7706c60a9419240718cc241942a985930bf222cc0388e2100da02f4180816701da289c2ed925f116a29741eb828d01ae491a076d06502ce1cfc03685530b26075418680d107ae116c52e40bd8e7e419403688b30ee2164c2788f2308861cc43f58a2714ee0c347c48a5d0652382a038c8b30ee2164c83280030e9a03b41ba80bd1c9201c41eb85b30b5e289c0ea830109e214dc10784350311075611283de80df198483285530b2638648a9845d0ee201bc39b873f0ff638841ec8a9702fa0f5c0ea830102ce1b141138c7707be1704513808721ea444c452876c83ab38642c9906506fe29741f681d514ee05ac14883d083ab1b843b88e190b26) (q (ReplayFast.packedGroup 6 0x1f941f38a2702e225d43318e1a801b117470c80c70f1a274456980a7001a0a2439380e50569029e2c990650e421dfc07283c2801b0ab422e8e19018e1e344e68ac5139e34344e88ad30b2641940068a9701da12f426784c509a2297453d830101de029c1c1400d8d120ec42c988ad0daa0032063c5931142225c1eb8a950d120ec2025c00b1c3200640258a0f20ca154c0638e2101ce1c84393834d0e7a164c04689d115a6043c54b924907ae1a2445686d507620036249800d0f8229dc7c58a6a821f164c07684bd09a20c046b384cf14b903b642b863710b5039e1a6873d0b26419407280e7011a274456982b521120a241478a5d14ee1dfc7aa85b71f720c9418084bd0a022a5c364885a81cf21e44458d1d0fba2a5a072c593081a10041fa8e1b14d629dc34884b4818f164c83287511c960a24398829b053e347452e8a7710f20cec263806f060e033c069894d144e2f24048879105961704683404b8b262524603804b07ae1a241d88a95112e02347108daf152e02cc3a88e4a81670a2414d829f14ba29dc2658cce811b1cf4909404b980e263c83285530b26196c2e188a10b021e449538737068e0cec7108a552056297200cc00b1c3241942a9859307d6012c1eb865b011a386c533806b241224344c78c07003211742e188a113b61604953832906a20d1c19d87371c42289c52a8a5d053609ec95e4019a0ca196c1f58e1b14ce4824657896d121a263c4a4893d1a4a2c04483806b02c2154c3b887490166006406785b30b6e238c3d5828905c502ce8328e1b00d638642c98329016629dc0638a5d05220a52063c59314ee0ca48328e1b00d6299c1f5856d06ca0d7c513809f1c4210f42e2854d051e052c2bd80a3055e14ec8fa40b386520fac2c99065084a106c7108a6b016629741ac8a5504e23b62059cef3051a4364513837114a900663a4877118d2252469290651c3605841f58e190b26006452e80b314ee10947108ef3051a0ccc51383070bb6133c3d588ab152d02ce2c982911d5223a454b80d3018d00663a4877120ca386c0b08a6707d638642c980b314aa035453b801906460c9416882890e620a6c710843d067e3cb40a587c1055e2a5413788b7093e20541de8615029900662c98a5520ca058425e801914f60b442398f4b0a1e0cfc7104019897a13e427d8301152e1b143ea801881ab0a9498240b38e921dc45b583eb0b26419405983010d8a2c8c06a8a771eaa106c15285ad14d60c9462384bd0ec2436c54a40d58b2637843ea80d1152e031e51388ab054d02ce3b88c690b2641940598a7b1f7229dc25f80c7164643043618e2106fe2a5a063c5930f9a1f5454b88ab2429023632d83eb20ca154c2c9843b0866109c7108a6b14ee01b40b5828f00fe29540468a270b8a08ec1a58ef32476074452e845d06021dfc1ac80ef016629ec25f838708e22e8428740b389f22f52046d06500da196c2a9808d0b82176c22e873d069a2284695408d8b264194036828f00fe295405a808f011a0ca419983db023502362c9906500da0a3c03f8a55016a023c0b58553011a3e2c39e845d181a0dc452e811b019e01ba046c0b5011e164c83289331a4a23744b780cf00a2046408d8a3904260dc424085191142117203fc33f2495012e001800b1c32164c2fc90650096289c2ec807f1c360504047843b0866109c12f8b711c4229ac53b818b00da0a3c0728119014602d41cd8a5480ff176434483eb20ca154c2c981610cc601ac0469209121a241c4848caf00fe34344b68a5d0efe039c05383010166096451c80c701aa2a540768dd91c42043c79a845c821f0d3469140ed8b262a5452a876d1cf611741a38d2281ab2b1434485930f7a22e45f286c10daa2c8c54b87cd09a2205442d874911161172063c5930d12176404690650cc64824657896d0166096451c890d131e3494035832906ba0d5c1b28e2114aa117439e8d23056e363c54a82710a761aac7e18a6a8167039c2ec85931cda497c6ae8a9508ba0d741ab88971c42379452a40a781ce17643448593049a1b5c7368d5d0e2e1c7454a83570d3a21e448a8a54811b164c109821f04560c047f78a3880ff17642c99065129201fc710828d066623a418380d7099e0c0454b824d1a1501fe2c99065084a2a6453b845d05224bb2025c3eb0016386483285530b26019c0258e210876109470d8a7702c2198c6b6890d1602301c03f8a5d0672020e069806e80ff1d44832877f00fe117446185d706be1eaa03fc5930b8e0d443c88f9711160c0454b87dd0a0a031a025d06500ce0fac0058e190aa6164c1a5804b1c3610cc2138a6b14ee05ac1478ef314ba01fc22e873d0b8e063c862407f8efe164c3a488c30bae1ab43d58a3906b22954054839a809741940338689001638642a9859302c2198c9218ef31ada117452e89070ee21d2446185d70f461eac1ac876d0f7a061c5f2400ba0ca154c2c985f90006012c1f58437084210e42168e2114ee386c516818914d605ac147866300fe0f5c34488c705da28e40938199216a2434692800b144e3bcc0688a5d06021b5c944400b8b2641940058c1108ba297439e908880ff198c83285530b2601fc513800b08ba1cf42e185811bd6263c1948337121a297413383011c1a16bc799407f8cc6164c8328fe3248608dc486891108ba349458387490976) (ReplayFast.packedGroup 6 0x185430d8a65005616aa012c595154615141e39065006e2a948888b671452172401e8e21069e01343c889d7175200947398a710d3a3f0a026c87911122254593403da0ca0f1c2ca91111452018c2e48b670a8a02644fb85910e661cbc2cc8fc314e200944eb803d07d610dc70c835113b500f668e8e4b10f2254a012c5c90cbe35945d48fe3244e0fac2018aa9004a2a0201bc595078e197c551854520ca1fcc01b8201145200ec7108099208600f44eb8d65184e3f8c1b783eb1272299418c8a80807b02642e4889b001e1e440168329146500ee2e48413069e49d44764037878e41940268d65006e38840348413214d00de0268925184e359430d86150b2a15141e385f920ca026401d8a65053600f4019827d14e2102c7f18a290bc24274397872b006d00f62ca8029016e0b1c51483eb1fc500de2ca8f210cbe41940b086ed0b5600cc3b4827d14e2102c7f1815b032e28a401b812706ba28ec01e90af06021b9470c86c51b42130c03c84bd14fa2aa44108876807716542a280991e42295c1e3865f20ca0584551836f066228a405b85e1164216ac0198a710ed209bc205815b032e00ec01b8127061228ec4a290af16523b6470c404d8c3618542ca8aa30a8a0f1c8328933127e275c4f88a1117fa2aa40078a29016e024c2f085ab0066004c13785510e6600ac53280391c422c847908a7114ae1da419882db1db2122c54090af147500e639d8069009900ae2a283c7154616540078a29012602dc019889b0cbe1df40158e210e762c5c3c68a7906520d0c2808a5705ce0c7a015c545078e2a8c2ca800f1452024c05b803304de226c32f906502c22c8489b835d1e4229c49298a570ed2038c18086c5005600e416d8ed909162a0478c8a3a80730fac1a387891502202c20e87d314f100ae44d879118ee0d1c3e98a81083a29e2007c89b0b9223b43c88e21069202647908a5680172a2c1e3859300162a0c2a28559001e388404c827513ee1d4c83e8a271c3e410c661906d08ba196434385c10b66386c1eb802b113600e44eb8a110f222ff41a8833d152e386452e829b0d0100e683280631aca309c0ad836f07d6104452e83191c31003e2ac85450b264194007814102f60aa404b868f20da17042d885d50ba616cc2d783d70e6e1c8c393874f144e11749128e1f00ca0d3c4eb89d1139a2ea45698ba717f22b147c491a317fa29dc52e8a970a020c9401c8213047606c47c18e188073226c32e8e731dd61a7464e400f8ab215142c990651c3600e470f83b316ce1d3c0078133144e04f42e085b10b5e0f5c015845d0cbe0d3c0728a5d1eaa031c53b8a970faa0fec44486c31dfa284442a40e586de035660d91a2818f1f7483280690b263d5453b83fb13b649dc70c4039a0ca386c03485590a8a164c33284130072289c16785d5012611742c48cc30e761a1c39083d71136471454b81bd060204c4110890d186e02ec60387d321121e3453b8a5d0652047a01cce1b0826199483280690ab2164c07d802b214e24344838911195e25246038b6b158a25b401c8b072346117452e874b0ba641f409e81370042185434383d717fa2a5c67083010d8a2d740d992d91c3209ac44f81d70e0628e41a581c70a31012e1448049009502ce2098069214e243469289070cca058448d8f8d0512012e52c8b228073164c1a7873b244a1e341eb8883111e2a5c9288a948057164c1098229043a08dc51c830111ee0f5a012c7dd115e347200cc0671b7d00361b48d04801700ac5458593078e17e400190651526002c70c8019004a117400680c700c200dc01c806700da01ac5138e211c361d440a08691227e06b40d883d7048a196c2e1830103161b1414f8e032382133452e40258032002c70c90650aa6164c3b8874903022a5c025802514ba02cc1eb865b0d86043c54a80e701aa039425e84c509a229ec18080ef17a903963618593004a297483280ed158a25a40728a7702d6428a072c5931eaa0a942db8e4b064a3ee471084f30602039453d822705d5043e02585930e92060454b90650f7a22dc2498d1d0d221f343f28e1b14ee05842658d0881ab1dc42c9876d0f4e17042ed85b3144e035411d8f4d14ed039e3a4859306ca0d7c1ac8a271c4229542e2823b01ca3d3c6f240b38b26230c2eb910f0f561e8c1ac876c804b419401280a68097164c3a48181152e22344408c0907ad00962c9832906660cb47108a5504f60b2c19c8091144d003654583c70b2600ac549801900163864832855308ba031c0258329001a0f5c32d85c324921e4439b873d13ae273c7108b0b1752309c5948d0d0af60d6c4be88f3004a29740538a970fba34744518a950166289c1b48a55090e245416f86a3000102ce11d83d4804b170c32d83290b2641943bf835d05360d4c5138a5504763c1c8b79147244e1534180869d0d822a5c05180a90a0a1f740e98a3910ee0b442348457028e0772006c45d0016386400c80c700960ca42c990650d120ec454a800d0e6e1cf47108daf152e029c52e829b0049029e26780ed141e25241858041060d0096194835d06a6289c52a85c7090e1e444e78b291a1a0b7c16d882b015209bc3d78a39058e0094917400d8d1211740058e190032031c025832920ca154c2c9878d139a2fe4562800d1c4236bc54b80b301da12f426784d1099629741808a7706ba))) (q (ReplayFast.packedGroup 6 0x104c36086d906020854059891b0efa0a345324013a0ca01ac1e386630aa6170c0098a490e7a160455d89d10b2a1e3c3c588ed068622545528a5711a62a9a009c5c320ca01ac1e3866302c2154c2ca8079006e0dcc0488b89002629c418086c50442451c4de89bb131e32bc2c0837d0e6e0fc458d8a78806f01e41e385c320ca01ac5148237006e01bc39c8023154a44f453282bd094a0dba03cc89b11122a945548751073901be51482370b8601ac33180370e6e1ce4552839d086e2aa47b59227057a373201bc5c3121e3a9a009d0650aa60dcc04880b704963f148508c3114ca033c2cd8bd914ae0cc40378a791c92107427487370a6e21e4924400f801e28a40098a490122165413c824b1efd004e542800f1452004c54f8379078e198c83281610aa617e42ca8eb5154e00dc55288c50e92033472783a914ca1dbc53c8aa90faa1b0c43f8e0e806f165475a85e7153e0de4832806b0e7e104c8e28aa90ede22cc834837b2066295c372824b1b0a44d453280cf2581004e1bc906500d6000c46485ef04c616541bd8b4b16c644d461980b714ae0a6455280cf1492361439f841325822992007ca8520ca01ac1e385530026003c524837511920f1c8328595075638d47038a7914ae0096532832f0105003e007801316d22a9446486170c3603ec542906500d60f1c0b0818d0aa6000c156873f0826027c2ca85e31c6a295c779834114ca1dcc1b180cd0f5241a439385a91f5a00cc06780f3050223ac12784ed051e0e9453c4013950a004c1e3400f950a0f1c0078013953e004c524906502c2154c2ca8ef314ca009406688c511662a94554873f08264712012d06500d61cdc3a48ea7154a263c20992ac80272a7c11b83c7150a198c83283750b2a0ebc1d58e1f14f204ac4838ac517fa2aa43b79026801f003c52488c90bf2165435485e3089e254438a824f1c09003e0078413080e2a9437c8a70801f419403583c70cc6165446483c720ca178c71a8013089e412452b815b049e28ec1a0890d060202a458090d48003002c545800f004a2a942a28001153e1a1c0858a490bd22f0404b8a3108260f1c332906502c2007c01b8a2900ca16543a58f951c6a39c42a88a57154e3bcc1a08a65002600f454088c9019900f644984871ba1004e1098235089e2a02000c025154a0f1c83285950e962cf4518800100d2104c009803d1fc6429c5148213016e024c666403d921a241c4a48ac517fa2aa43b788b31c9e03341bc803b94ca468c5144013804a2a943a58595167a28c4000841320ca01a41e381610bbe19742a28e1914ce1e0c44f815b1ba2241c6578ac512da2ff45548ced154e3cb4244803a800341941e3874b0b2a2cf451881610bbe0094552865d0f0a15142b68e2101321d6456180130c2a186c52b8733007a386444f893900f2299c05d826f005209f42d58a710ebe2a9c15c80db0f661d14313882b1afe272450088f1127a000417040bb80660b140518329241d01e604c847f090a29c451d827d200d00f639587331586295c32e8375205225445a58da50a56149443c88b3154e29c48d48aa90f6628ec3618dba804b00943aa8b670a8a0f1c8328595167a080434685df11fe28c451485510eb22a9c0b08a491de6299401e804d85ba2a0201ed06500c608dc1e3865f02c22264313840d1ba21224243803b9476295c35b8962804b1d545b387f30f0a15142b69065153e230c08580370bd22924514859120ae0c7403280210e5e1cac1f585951b961eac3548c6d1c6a323c0d787c10652386452b8aa7042629c4243807f04e2010416d893f1276309c569810915b6172c3a089ab1331003e545800b1546003c0128a9e806f15140498174804b1a1c2a283c720ca165410086a90bba0e7c0d38a291d763884030802114620d3c5a087af004a386411a840d006e2a946478fc3154e29c444b848313f6434a01bc40d0cca1cec7ae90a6804b0f1c2a286870b2a0804514839f1c420d3c01b8025049e283c6438c0710f2231c6cc878c806f16542ee81a7003e343c1e385450d0e0804514839f1c420d3c75d8a3100420184354906506022554068821d147600dc70f866508261cec0ad890d1602301c080878d0152223c52b8765154d00de00185450d0e165410080f320ca0f1c2ee8ebb146205841cf8e2114521aa42fc8693118e15443998c87063a1c5477985270dd627e453240258bba1aa4343862f049e2aa4643871710f2231c36088550f9e387a007c00b15462a2c2a283c720ca00940a080970d1e165475d82010b8216647298a2904de00ac54080371c4201941a7803b0362091c18080d1001e084c6a2400f8a8a16541008a29069e003c9128791154a1cdc026403b87d610e420f8e1f14f2197444d873b088d00de2a28141012e1a3c75d85c10b2a16647298201145200ac540826f20ca1d4c790843504fa295c6bb8f6b14e20d2451d816d14c900ae1378595114208ec1a8879113ae27444e78c2715a62ca40158e211e4209f452b8ed914e100ae832806502120104157893908023f0c538402580162a2c51885450b2a0094109822d046e299c51d8a290d6e051c0608e3d1e2a17841d340258b2a0f1c32f8aa30a8a419401287370ea61c9c3a78e211c3e01a4209803b113630dc0ad91c5145202ec31d890d12222aa405b85e1040200e449e8c0713e6) (q (ReplayFast.packedGroup 6 0xc043e684291405012e552889f20ca08ec1a2805f1602012c4b78e530a3209f423f8a7080bf019c783801902120c0453280cf0ee60d7c14d809b1c0e0a5c432832480970d1411d889f11f22c04562896f17fa1464554848722ea2a9a01dc59520ca1e6c0d585e3145228ec313822f01521214595854c806f16541e3866120ca154c01d820300262aa43e687d30ede29e402f8a4900da160455d88fd006e2a7c3cd85e31f6e28a43138f07060100de33090650aa601b42c08b0b1266227c33980bd1452084c01b915a8077000c1e385950cc241942a989ef13d2263c686858100c2019c0368a291492179c05b879b06ee2c8455f8a9f14e22bfc44f80788027151c4048b2f0f5e460c54f4011954a2a1439c889d02820f1c832801100c2019c0368a29149216542a380b716423c843c5914b14e2295c4e7826f068e03fa008caa5150a1ce444e866120ca154c911400fa0ca2a2c1e3800b00022a142a9806b001e38640098a9f0472004455188a10b8600ec55284110e7202f201dca85153e004455185c3078e003c70c88a120ca01ac2a9803d24921e4439e8c070076292201ec35100ea28a201dca85078e000c0078e19153e004455187510b2a151c2e1823920ca01ac33181610bf215ac48689bd06fa06548b7922707d6100c1fb81230d3a2aa45388a790fba1f04590827d053e30141df85f30e6a0b0c00f877d0b560bc41c04011953e0f1c001800f1c322a14331906502c2154c2fc856b00222aa4361803b154a2ff43e7899d141900ee1e386c3111a08e4331906502c2154c3a4803b06fa241c5628b2310b61f542678a7923ce299201dc74907d6103420183f7149229c43cb8a78802316540078e1900220fac49c8749030100461e385950a8e003c70c8a9f04722a14832806b02c206342fc837d121a24244888b011a4a25244c78d0d160e27cc0088aa50d32227c01e8a71009601e48bb8a290b8a19cc75383d50076292439b8a65005a00841af8b1080f31d8c3af8a57154e11fc3d9882a80971a7435a8f3f154d00f644f9065078e058411c837d122227cc58385470cc6052c01d85c514522c84524873f1f6a202c3d786370c521a74381403b913e08e4331900f0e1218dc34e92070ced00de1ee867314ca0d9451440118ede000c2ca85471c3217e42b58a8520ca1d243ee88ab03021cd4727828905760ca452482af04de00dc538814b00220aac1b28a29013e171492a8eec806f29241c9807f087a295c7aa83710075004e54583c70006002c000800f1c322a14832806b0cc605842a985f90ad616542a386a900262a94344914f14e2100c01b88c30e92178c71a81af0e2a23fc52b82130d822a9c23f815b120e24245918d0d0f9a372c40e87af10562204554876f1d96012c39a807f0576292201bc5950a8e1aa48a78a7108060f1c832806b0cc605842fc8aa3006e28a405b85e50b5601d401e8aa91946222c5538769014e120c5328dd106ae084c10f8303023900f62018689115a1f746488b491476084c126819309020c04657896d007901d61a6833b068e2924532813b14ad00f6869850f154e12f426684c314ca29f43be8dc8806f16542a386a9229e29c42018689078e198c83285c7248608d41a8884b1dfa292486989d70ea22a9c3c888b90f7a222c06f88148027002c54583c700022a140078e190b2a419403586630aa6004c3e687cf0fa62aa453c803715461ce401e8b6f145100f60058a8b078e0004542866320ca01ac0078e190b2a004c3e687cf15521f4c53c8037154610443f986a90a8e05840c680b70bca16ac01e90ad2412066451d8213043e048c880830103761b649918503114e1da44119113263621dc222838f0e5a0f8a01ec739113a29e42a9890d120e263c6038d8f011a01d41ad8a4914ca25dc7e38929019e0a4c47140378822151c83283c702c2178c71a876f1162295c7db8301043e056c4868caf160225b401b8a29016e021c7388a49154e224c6f24037843e178c20890650c4e034401e810125662a9a009c411078e16542a3906500d6198c0b080131546178c71a8a57006e28a411a86271ada00f44868aa7127a1d7c73891590146311451d40378b2a0f1c0098aa31c6a295c208854720ca01ac3318161016e39c45538893050e121c3d98a711642292419f873f1a4e3744146821f14ca005e180836501c6005a009c41120ca01ac331889d0e72454c3c08c3713de28a41098c07016e1794046878d14920ca48aa400f950a003c5518013153e419403583c70cc6154c2ca86a9006e2a9c03c8a490e7a48ec51480b704c617940e58d0f154a1da4209888f06da3df408e80230042033c5a28a3b0106299414683370621020e83281611b0a39d41808a7d042a06d40ad8c37120e18dc5e24079878e16540098a9f20ca01ac3318553186628a42e3807920f225d455d8349057a274452b878b04f6223c89e8aa480f316546198a29078e41942a987370e722a94463843707520c6453c8a65057a020a01bc3c70b2a2a140078aa300262a7c33190650aa600dc6198a2900de25d439b8739154a10dc887406f86520d248f98a56806f2a140078aa300262a7c4608003078e1654354906500d6198c2a985f90ad6292439e923b145202dc13185e503963c64687871b154a1d7451d87650d82104c52b8343006e2aa444192f6806f) (ReplayFast.packedGroup 6 0x1a4206823900a62b04302401386e63922008c1bb0601003e12683008017030c001808f0bce0dc46238abe8003000c8328a8b0bf2002c0008a850ad6003c518814100221a442ca854700260094514806700762a7c3548249229e06bc4df802b14e22a8c53c8a4907de171c39e834f051e063c15a403b804a28a40a086910a8e323c55383c70cb6171401d8213048e08f470c8a3b11321a8c2448f6f0e1100ee1e3865b20ca0094514806702821a442a38c8f154e154c4df8a7902d600ac524923b1de62a8c5328749009a41941e3816b1de629943b987490d22226411d834b007629c43e0858308663f0c40d88ab0d3a1f3490d8aa880770fd4147816b09060f2c03f851914fa295c4b784f9059a0d6447480cf064500ae04a81a0804b05043488547191e2a9c832808f189a02dc015824503622e5c70c8033153e0fac21d826f11322924140806d23422a8c2e180750e7a282a009c3c7004a196c54f80130057179401d4013878e009432d8a9f0a8e1aa48a78a710c5a0c040a08691191e2a9c00190650aa617e451480f300ce03440158aa30b8e004c12b8a49072a1cf41a78a810f1e0a844eb8a3b184e085c08440139452151c0a0915f0f5e1a446478aa7078e4194109825504c228ec70c8489002500ae51485470d52453c538814122be1ebc3488c8f154e0f1c8328c6d221a06bc70c8a3b0426120c009c051002620aa012c3c720ca0c040b381410d22151c6478aa70006154c2fc802b004a0184047809514522924068923b1de62a8c53287490ee63d5453c818b051e400447483eb087210cc4b78e1914e2088c1a584c918b500ae1e390650602059c3488553005601840478095034628a452480d124763bcc5518a650e9242fc3b98aa91eaa1b2453c87d5051e1902015c213078e4194180816702821a442a38c8f154e000c2fc802b1502098412e84391aee2a7c51481ad14761714362806701a2062c35187e51d2a312c4de89b9136e2a8c5808d0d16d62254081882f038a07b2015c213060205043488547191e2a9c00183c720ca154c0258a2901e6019c0158a9f0d52457c12a87af14761224009882b1402014458086c10d922aa445687150b82178c783803d1545004e1e390651102225c5548aa30fba178c71a87490ede189c52b873501520a2400940519452034428481671402280c4748925051237840f681f114f206d425e84d1099a109c53e8aa914ca42fc6d7877d070500ae832830114520344033850904260f1c0b38547191e2a9c2a985f90dda171436288990dca09a43c38c770ca6380c35b8eff15521f3453284bd00561df443a88ab1545012e109825f04a22a7c51d86c511321a8c2449140804b06a417281b08027059c068822316c9004654280110b2a170455281410a8e004c04a8f2114ae009454f90350076386451489390b8e0d1455181ab147608bc0548485241e224c01bc887154e45d45544025802602542a385c10282000c2e185c5154628a43a680b716420ddc8ab8abf15fe0bcc2d2875f034a4592009c5c1078e2a9433090650aa62924036873f004a386449c804b153e19cc2e1803714522a8c53c828f0025012e55280251c3224e439f906500da151c2e08141176a00ec51485c706962a8c0d58e351476295c11780a9090a483c16c889314e2016c553403b8a8e050404780b70f3630fc0198d0f05de099201bc3c71492009470c873f20ca01b42a385c10cc205042a985f90dda19cc2e191c514522a8c554808f016e1fac3b7803300260a24146803714ca10642808365063e0a048ad82cd033e399a009c1410a8e023c05b803304de0acc0098932806f4194144828d14ca14041b292a5063e0f8c372887510ee22948bc40138282151c04780b7006609bc1e39065056624d469289f312de004c31f88dd019e014408d8a3b06520dc4570848514ad00961e38661004a29e420f803b153e170c2e28aa3236a28a2012c73f20ca01b42e083c70cc205042a9816b0fa60ff41478025134a237436080371a4e21e43798a9f04c21aa438d4037819e0ca407e8a29011e36da012c3fd0e7e24cc4ae89f105660f3c874826f072e0e143d78a7108560eea008ca85078e2a9433090650aa600445408595006e29e40b587d3004a2924036873f07fa0a3c2c08d75075a26244c78b0b065231a459188e313de24cc1e883cf03d236e440584bd06020e5c43c824725be29c2012c3c7006e29e43e985470cc205048328553206a02547908a9f14ae0094551889b0e721e2c4eb89d116162e9c83c880b14520fcc5908a70804b10d48328553236a40a4514829b00ce009201bc0370e6e1ce439f8aa300e2292201bc41f00060f1c330814120ca154c01b8a49206a025414f8a9f20522a8c44d878b13ae27345858ac520f22ff45148aa904ba2c841b984eb0fd6427c6f38e490a5e0f8c07c87210c8900de20f83c70cc241942a985f900da16044c48abb17f22b144e8803b153e2ff4476803715522a8c391872709d622cc826816e80770f1c0a090650aa62ed48f18573145248ec5514037a0ca2ff44768aa9154646d44598a29019a468c5324011802224e42ca401180222a8c54283c7154a19840a090650aa617e4001856b0b2a151c01b873f149202547908a5700762a7c44f804b1452179c05b837716423af455f8a71048a1dcc57f809b00f2)))) (q (q (ReplayFast.packedGroup 6 0x1dc2c980ab03b617e40308a850e7a170c0368a8b07f60a3c4b3893313ae0acc3c5826f112a2ac4553405586c201dc2c981db0bf2018454280e31546170c05b8a8b0cce387c21c868504ae02040fb825d00aa0ae413a859b14f21c8451d802d02ae193c0f6821b156229f47f284d3036a07bc554421180ee164c05581db0bf2018454281c31452038c551873d0b862a2c333806d1c3e25fc3c7860f13ae27446b28b0b15a616047c68047211e386c04082c314f20fbc53841c5866e0a3404540e380ee164c05581db0bf201845428a8b0cce387c3a49105118a038c1bc8eb5146229947278aa701ae1dbc34f82111551070e03b859301560184542806d1c3e1714068822501ca016e55180e314ca035402d40e58e7a0d3c6a2878e80c3076c03b8e1f0fc617e454585930156157468c903905b20a5c15681ff1452018469c8a9f154629242e0834f146219ac0a1823710f222240728e9d155229941f581470127070c787401b8126006a0e0c1c5003504860e0801a80eb01d400d402b8056006a001c003024106960d2801a817702ec00d427384e6006a04cc0990035002e005801a807700ec00d40df81be006a0c5c18b00350b76725801a801b003400d4197832e006a05ec0bd00350136026801a8197032c00d404b8096006a04ac09500350006000801a8103020400d40f3800603ca037c06f003503e600180f881ff03fc00d40e781ce006a01ec03d00350386070801a84b7096c00d402f805e006a08bc117003504f609e801a82a3054400d40f181e2006a02ac055003506e60dc801a806b000c01a41118222006a16cc32100350a8e151801a857f0afc00d404f809e006a099c13300350b5695d801a859f494c00d42cba28a006a163d25b00350b0e81e801a85833ec400d42bba352006a15cd1e500350ade901801a855f3cbc00d42ad97f6006a155d20100350aa68e9801a854f47ac00d42a1a342006a14cd1b500350a5e8a4801a852b477400d4293a2ae006a145d12100350a1e8bf801a850744d400d4281a2b6006a13fcc830035016602c801a84fb41c400d427ba0ae006a13cd06d003509de7df801a84eb400400d426ba05e006a134cb890035099e561801a84cb335400d42579d86006a127cd010035093649c801a8497000c55f42499e4e006a059c0b30035091e619801a848b30fc00d40bf817e006a061c0c300350306060801a827304e400d408f811e006a05bc0b70035090e0018a188043008400d401f803e006a120c0031435008e011801a847f09ec00d402d805a006a11ec27f003505160a2801a827f04fc00d422d84fa006a110cab5003500ce019801a816b02d400d421795be006a07ac00301e907e62a1801a83cf000c50e41498292006a0a3c17503b6051c3be926c81c7038c03b419f83b60a7c0cf41538036076c2fc81f88217000c08584e70842076c3f181530e4e1c846de853103ce0f8a108c4dd10fe36aa107c07703b605c40418d62841b006c463807703b610e405e420b82524aa204bc01b00ee150c0ed855d0fde1a0c8368179083e025c79387271f4101de03b81da8413006c3d09056840f006c0ed8375131908168ec801a8407386c2098e20840308c402d41ff80361d3c1744115803604540ed41fd8cd64a8a009c01b0ea2004a0fcc75106cd07de00d81db0bf240f47c941f580360dd41d541ed859a125c014c0290035026e3b9809a83d30d8c5a541e788a63f041c741e1884232120edc1db00350056209867100d200520eec01b117e47720edce1d0001000e001801a83b3057c1fd86048363230c0d840fd8bce03f20eac0a915cd074e6b28b0b2571074620682b48397230c041829d1ac50726455811f0eee051c8334093812615742a185ec838f158c5e64199825e0fc40cc41c58272327a0e1cad51f2d070639085b120ad06f63bf8316834717cc0d141bb9ace0c02090c1e10241027604e8300837307840f340dd81ba0c020a9c1e102a506ce5c18300806300c418041b1a1860c020d5cf7b0601069e7828300834b4a9418041a399c20c020d0cd910601067e9028300832f47bc18041939d7e0c020c7c7ed0601062e4ea830083133ba4180418783c207020c2cee30601060e7058300830307e4180417f83ea0c020bec1f7060105ee0fe830082eb13b4180417389f20c020b8c24f060105be281830082db05fc180416b89ea0c020b3c20906010586108830082b70834180414d8dba0c020a5c1ff0601051e36f83008283082c180413b89fa0c0209bc23d060103e60f080f881e7078407940ef81de0c02093c20f0601047e2828300823b13fc180410f84960c02085c1e1030502461218300801b02440064109890e34f448a41038086042207fcb67027903f61b88db081db1d3417940e78ab21d4c2e8905881c723143a480cc81bf0dd4061876304f62f6417e8e070a4a0c6206dc23706dd031e3508c0a817b098433f91631ac502ee05b85e704f2092c8ab40b39b0a0c02053c37904c607ea04fc433239d02661f591cf127101d62ef8074812b46941804005800a0c02043c06d0cde103459280451bde0222041c6d3060101e6350925680eb15743a980990a86162a038c28b1591017e120830080b70cd400c405182e60c02026c14504fa10c45e9404b84b2367a014c2f500520be201dc36b10c100ae12f8fb0804b) (q (ReplayFast.packedGroup 6 0x1dc2c980ab00aa2a8c44d8035145202dc00086710fe6104c6cc91f1154e017c54280390f1a0ca419b8343059e0b545328a570606084c1108015056229c201cc0770b2602ac01a8a2900be2a142f0806900aa2a8c00980010ce2275c4e88d6515a604c401c80b314c9017e00987f300ee164c0558055154600046cc84131136170c0fe929f11d9016e94e89d080ab01dc2c981db006a28a400980010ce20634053801b01763ad454f8a851492080c553873f23e100d60c680770b26000400987f303b602ac2fc8063006a29241018055154601840378cf32336016c51d815f14a6030402f8a79153e08dc08686f1078a29c40918a85082a3c542ae81f90e96177c3e2858b0047008c102406f80ee164c05581db00aa2a8c01a8a4901f624344a491a314ca0d8c3b9806f153e23242f181fb019a0dec0b8872701e63eb2037c0770b2602ac02a8aa3006a29244868949234629941b189091a1a0184000801311a20f1455382851509018603b8593015601545518013031a00d41018a4900c60004338887900de24346928949131e01848d183290682299452b80cd01861d8c1bd87370e961d6c2e08a85153e19e48f88049154e0acc1378ab080df01dc2c980ab03b601545518013031a00d41018063000233cc8cd8a3b01ba294c5548885153d018643c80770b2602ac02a8aa3006a29244a491a314ca033439b80770b2602ac0ed8055154621e401a8a491292468c53280cd0e962a143b98363131e3494009818d0406018c07d82b51f1a3e241448a7909ce0c94079867901ba170455481e910f62a9a02dc0770b2602ac0ed80551546004c0c680350406018c00086710336082c11b8a3b14a62a7a02ac1db00ee164c0558013031a00d41018a4900c6000433887f31b320d3c02a8a9f00b621e44478883154e2aa45558a850b8e4a6c91d405b80ee164c01a8a49069e004c3f980011b3202ac0c6820300c61e344e88c0715a6270c02b405580ee164c01a8a49069e02ac00080131136050a01ac0770b26004c02d8a9f00aa2a8c44d803480ab015403b85930156004c0fa91d7052a1d347038a7915520fac06f8a6502be1f4452b80d305221364197895880b7015400980770b26000433880ab03b6016c55185e314a611440fa829506f628ec5538a7907d6295c094822901521244352815f039d016e03b85930156076c1578a8500aa004c00086710e72171c02d888f11062a9c554806f0fd21b4492c89750356010c024877d0116299202dc5c700261ce403b85930156018c00086710f160c544eb89d10c1a183c6b28b0b174e19e44068803008e0fac1ff87cd032a29e410e819e80ab01dc2c980ab00c6004c000867103b621e402a8a9f055e23244608a8515462a9c39c85c70f621e2c18a89cf0c0e4a5202ac879002601dc2c980010ce202ac0ed8237006a2a8c03a81f5117e2a1453c8aa70b8a0ffc34f92c6806b08dc00980770b26000433880ab0b92050c03792c5154d004e03b85930156076c2fc8a8b1c3e00d4524902302a6052454f8a3100aa2a8c02d8879002628a415e8142802701dc2c98e1f00b622ec55380ab03b617e40308a85006a29240a98a3100d62a2c8118a9f0cce10dc3a8801304d20aa40068a7914e209bc52b815f025e0fc424687b71b01016e03b85930156076c2fc8061150a387c01a8a4902a628c40358a8b20462a7c33384370ea21f8c40e80f70c921ebc02d8a29002609a4154800d14f244cc538826f005a295c0af90af025e0fc46c0848b1475016e03b85930156076c2fc80551546387c01a8a49029229940a98a3120462a7c21b8a8b01a6036c19e88f902862fe4444830915520a24148850714f1015670f80770b2600d45248437118a0a5201ac0770b2602ac0ed85f900c22a1470f8a8b006a0454518866f00aa28a405780e3153e171411b805b021701b491d804301c9038e5b4820e815f01dc2c980ab03b617e402a8a291c3e00d408a8a31151621e446288c715462a7c1a7814280ab01dc2c98e1f006a045451880ab03b617e40308a851516015454f80af10f2231445d8aa3154e170c39e878b0d3e4a5c0fe40af80ee164c70f803500aa2a7c08780ab03b617e40308a8515160454518866f00da02bc2e085e715461cf40408a65028e05d41b08aa90a6e222421684210f1629c453c89d702be35940cc40af80ee164c70f803500aa2a7c08780ab03b617e40308a8515160454518866f016629941468081154603741bc8eb506f62aa41418aa714ae033c34f887f06560c244a28d0d105e11bc246816914e1020603685c30e7a0cdc3c781c513ae010c6ce4055821e01dc0ed8b69118e020c2f2871c806b01dc2c980ab03b617e40308a8500da387c5458055153e31b4463820d154628c43378159010228a43098035147629940948215066e0a3406b8c29032900d61b0803481031cf42e3834f24b100d603b85930156387c1068a3102b2076c2fc8061150a2a2c33788c7006a2aa46368aa316d20c6c2f28263235e184c55382770e3a1a7451d887d019e1b040948215032a241c4848b6b1a1a07c4572882e80ab01dc2c980ab03b60184542806d1c3e1f8c0e18a29016e038c551873d04220d0c52b80af06520cdc53280551462042c0ac808103c229e2057c0770b26076c2fc8061150a387c5458879115e02bc3638aa88103) (ReplayFast.packedGroup 6 0x144c1948351067211bc5488a5d01de3d2c0c182c902e605fc168823f058a007c0108dc52026469c136408592d22b1404240618102018203ec595000219b43348a8301ce2a3a030c01303b6013c70f80010172001c2ca814d0ac6386404d8a770062035454880610ea62a0c06385c71c360794208807d012203344fe8a3880c3004c00081db1c32013c70f8595013629dc06a8a910ac602e4003814d0062196414f9129196a16c43bf8a9714ba133c06f8a8301ce3a340308a8f1c36172406e40df8026076c2ca809b14ee03545488563000202e4003814d006219640278e1f1c32031c2e38e1b01bb10440538d8681ab1d343b89128819b004c05c85951c32033c16489eb1521031e00981db0b2a158c00080b9000e0534018865902da0a7c70c8137053a108c51c8a8f034e1a8444f8a5d15d202aa04dc01303b6013c70f85950ac6000470c80b9000e00241fc809b1c3604dc14e809d14722a3c32c8683113e2a0c2e28079160e25cc28b84cb098e01dc54b8a5d0e9a068a04dc01303b6013c70f80010172001c2ca814d0ac6386433880b3017a2a0c2e2807d0b8e2a3c54880910ee20b2404d8a3902fa05ec0e38a5d02521c446b98875152d02f6000867103b602e405e89711aca04ac05540b38026000433881db1c320fe405c80b31506029c05e40b383b602e403e80b3015502f600981db1c320fe42ca80b901ce1d4c5478077202102ce00980010ce2076c70c83f90b2a158c05c8efd0256275c4868b0107aa29743bf829b01361cd454887530791013e009800103b602e40038595029a158c70c80090fc61d440378e1b0102025c52e80b30e5a0a7c53b83f700ee013c32c8b670cfa2a0c547826d0b8a01f40568879111a226454b8a9510ea04ec02680a7017600640af88d88177090484c8242815f228405740b3802600040ed8595012e29743f180810172001c2b1806f1c361d4470c80090bfa32d40648735152e2a442d884cf111607fc0278a830cb2192433e826d015e0fac1fb82dd14ee0e0471883e7047e02fc0b5817f180a0e3c010804d0966469a057c5c7015b145c053c84b0155025e2b181bc8103004c0ed85950ac6386405c835106722a4404d8a5c80ef004c0ed85951c32132c2638a9714ba0a6c65a404f8026076c00080b9000e16542b187e300de386c70c814d006229dc1fb865702fa06040ab87510102022c39685bf20ce170454b804f1116223454882c9151d013e009800103b6386405c851712e2359403b905f151e018c03e804f03cd022e00980b9000e16542b187e300de386c70c814d006229dc1fb865702ae32d40648735152e2a44090888b1506145c03e91fc8103004c0ed80010172001c2ca85630fc601bc70d8e19029a00c453b83f70cae05f40ab875110f2020428b873512e204846b28a8300fa417a040c01310f200040ed8e1907ee02e40038595029a158c396829b0b7e17043898a8f00ee25c428b84c714b901de6b28ba909aa182c029406f8d0a0272004c0010bfa00242fd40618ea61a0c2c7405f9ab202dc1b4823f1a06093a02dc0b71ab20ddc12740399ab20ddc0c5403591721f2a011c7710ac6174c719813c802b190c09340138026076c03b8593015617e400a8e1b006a2a7c01c8a4900462a142ae81f90d06045c04b825b04f234e42c48aa314f228a439b85c111360ff4147806523b5008e03b859303b600e45248013000200d454f86690156005470d873f00da008c551889b0b86020418a88ed14ca18344e88ba7100646dc3e683eb07fa29e40bc8c84804701dc2c981db0072292401a8a9f0156005470d8013053228a42e2802310f2221455480dd044a03cc02d8a65019a1c9c0f9405b81aa426a011c01300ee164c0ed803914921cfc0008035153e19a42fc80151c361fcc02d805f14760a9c09c87c5154e47c41f58409173a008c538405f80ee164c01a8a9f0156005470d829914521714009803914921cfc00086690d4208c438489bd137626e4580898f174e3434100857911a2299430681cd154e1dcc40183eb07fa22fc3e680eb14f1016e03b8593006a2a7c05580151c360a6451485c5002600e4524873f000219a4109838904a603cc51d86a10e1226f4580898f21363f7c2bc8a6514ae07343b980ad07fa29e201cc01300ee164c0008035153e19a405580151c3610d46e2826b14ae016c54280391546081c14c80ed03ba0a541c4825314522994553887901a228ec197869f03a9016e0ed807700ab15740fc875304f100e600980770b2600d454f889b03b602ac00a8e1b04d6295c1518a791b8a000433485c30e723e6c53882c305822e7c51482131476019c1a480c6806b076c2fc80770b26005470d800100260afc13082b716f629e413f8a8515521f44514866d006a292421a82c1040e02f45388aa310f20fcc3c0403580ee164c05581db0bf2005470d82b7150a098413f8a2900ce004c000866d16f62aa415f8a790fa22ed41fe828f0e7e00d455181fb15ba0ca49658aa6806b220c3c0401583b601dc2c980ab0002004c3f9818d0ce200d451480551546005454f824723660aac5248203154e2a140348d990f62223c5f58bdd13de27c43058607131e35947b8401580ee164c0ed8055154600d4514800100261fcc44d8015149209cc1348a8514e2170c39c82b10816016c3c540158026))) (q (q (ReplayFast.packedGroup 6 0xddc149811b21ea310457f80f9029605f43958729116e079432b4031804200241bb8244804f008400480b70bce0a4c1098d590156000402d803901da056401340218026008470c402b82f20922010c00903b6013c1578593015600042fe8aa3150a00ac70f87e30ea219f401e803100420fac751881b11721f2c11680351462371407082c1138228a414e829b00ce171c3298a64806b08b41f5800903b6164c055806b07ee29e414f8b131ab228a411a85c70f22275c61380191e0e0184532403183b600242c9803d0cfa1d443f182af150a02ac0008879112e222c78b80351d462a9c5548a3114f210c435786d10cde01ac0af8a710e321c540cc82130b8217944868a29160200647838a65023e1df406c402183b600242c9803d0cfa1d441578a8500aa1e343c885750b8e28a46ac805f0062295c51d8485009628c407080208097012c1158dac80ab076c0048593007a19f41578a850002275c603896f00aa28c4337804a80ab00240ed85931e2e008445682c11552084c6f4829c8097359400481db055e164c54280ab0002167c0b18031145208d42e38efc8063002406086b103b6164c6ac85e504b2012c08c871706ba03e4041402b8012076c1578593150a02ac00087f30cda227439c824d00aa17042e38a291ab200ac4f789f1180e35943c68329048a012c0188a30805700243f9824d03b60abc2c98a850e722274000866d015620345f582b10c1a2a9c538802b156628c452b806b068e1e344eb8c071616015c023857e80ab1ce4000866d01561e2c4eb89d116162e9c8298578809f00242c980ab0002013c02e8e1f1546093454f8669113e015454287390b86304c3c540558012076c2c980ab000209cc02a8a2902aa28c2030c16d034d01760098e1880ab002402a81da809f004c029804f1c31014e0048593153d013e009804f03b600241568593015600045518a851452170c01e88a10cce1e444eb8d6516162ea403c8163019628c4533806b00ba014a027c1db00120ab42c980ab00022a8c78f8a84809b04d45ac40358ea24742018c073147500be2b187e300dd008600085fd0fc61d4478b803502b9007e341802e8013004c00081db0172001c70c8009042608d4117823b1c3628e45478dc500a204e47d24009802600040ed8e190172001c00f80210f9a00c41f58009018e387a018c0210f9a007c0ed80010172001c0268a77053e05b40188e1b08460b047e4809b07c900c600980210f9a020400081db1c32007c2ca80b9000e05340268a7702da068452e807d152e133c06a8a911116145c4b68ba712e235944b78b010062387c7fd8a8301ce2a3c06d80aa8063004c2ca85630172001c0a680310cb238640d98b6700c5013600980210f9a02040ed85950ac6000470c80b9009a013c70d80611c3e1d4406480b100ee2a442d8808b03fe196433e8063950602bc547406180421f3404081db0b2a158c05c87d1017a02cc54b8a830b8e17d4548404f8026013401087cd03b616542b180011c3202e40038051013a01bc3418aeb1c3e2a0c54787d1152e32d439b8d5b0155013600980210f9a020400f81db0b2a158c0008e190172001c1448727053601dc52e804d1c3601bc70f808516d9013600081db053629743938077051200843e68081009a057c055404d817202ac06980630c0a24344a483048043004c00f81db0b2a158c0008e190172001c0108061009e387c3a8806f1c3600240268a7700ee025c0ab864901160a241e8895d1aca417c03180aa812f004c0ed804f1c3e1d440268a7700ee007c0308009000202e400385950ac601bc70d8021029a38640c98657151e19645b38a830b8a02bc05680a7152221e444688990ee2032454b8a95051221b44108097017610c409640979dfa057c89d404d8026007c03081db009e387c00480010172001c2ca856300de386c010814d1c320a7c0d9803102da109406a83e7151e19645b38a91097a02bc54140098026076c00080b9000e16542b1806f1c36025c3a8814d1c3200241f583f714ee0a7c0b68e3101aa0f9c89482dd02d616f41c082d3071e059c11f81bf017e0134259876705f5013e0098061003e00040ed8e190172001c042804f07d6031e20883f91c3629dc02882c1053e0f941f3809b82d60e3a042c0130002076c05c80070b2a053470c8879110e227c44e8893152e2a3c5488a950ef621b42eb8f0d0e9a20dc581404f80260184010801f0002076c05c80070b2a053470c804f14ee05b40d08a5d00fa2a5c2678cfa80fb05b414f814d0ef6063c0b7841707d221dc85d8140809f004c03e87f300c2008400f800103b6386405c804f152e021428b897112da35945d38807056202ac535812b0582386a042c01303b616543bd80010172001c0a68e19097a131c03b887714ba1c9c077832703760d4c90e815a809f0f0442784cb009d0186009802103b638643f187e90fde387c54b8a77110e132c1fc804f810a145a010c013003e00040ed80b9000e16540a68e190bfa0ca41a8833901022a4452e86470caa1f8c3f487ef0e461cc409e80ef1e96060c0b38e1f152e29dc16e8549097a05cc44383f9072206fc1688085038203c411f851308821f1423781450779007e00981db0b2a000470c80b9000e00242fe804f1c3e01843f487ef0e622a5c53b84cb07f21c8c44380850a2e) (ReplayFast.packedGroup 6 0x2a9c70c833f0bee2a6c109823b0466089c5148a3b011e02dc35d8095001a09943428a711c3e0ac4138889f123100ae0098009000217dc0558a9b149201b400a8aa71c32377c70f87e3004e29c4200807f051a0a3c5328a79084e0292013c013001200042fb8a9b015629240368e191bbe387c3f186850cce10cc3df8819116e228c5518aa902161e1c0cb8a288043004c00480010cce00545538a491c3202ac237848508fe28ec53881390b2a030435d91ab04ca28a410985c50ce6042c70f8bb9154500660098009015629240368015154e386400085f7153621e4450888d113e2a8c5548e1f0fbe1a1400c90bf1c4e10cc53c8a71051e01fa00cc0090026386452483eb080220643df8a70802b00240098e19149200042fb8a9b0156226434f8487002a29941468019150a01b4333802115d228045028a291a4a25cc047800d07ba43646f28e1f14e2084c16340198012004c70c84871132292400085f7153634e43418021001a28144b98de5047608cc1138a29012a28ea00ac009002638642438899149200645428d39001a00845028973002a379411d8a288033004c70c84870032008600980010d3e386444c882e8033004c00086671c32280c5028ba912e60054514823b0b8a00f200ac00900263864243889914920cfc00085f71536023c0068de50a22084c1198227097a28ec0288303002a0252006c0090026386452480010bee2a6c200840f07ea29c470f8a790d0a00aa004c013000200242c980210e9a386400683eb003228a46ac80b70bce0a4c0138a9f006228c40378423085e10ec1db82511c0e340c53c8a71147621e413784c905620132018c0130012076c01080750b262a140008027153e199c00c8a290bce35641338a57016e0a4c1098377023600341f58e19015606340358035154e226434f8109122a0cb45018a651aca3c3c1814027802600242c9802103b6000400c8a290bce35641338a5700ea2a1470c80ab0062016c1658a31006a381c51d806b004e2a9c43c86a52586242200cc0131c32008400481db0b2602ac000801914ca381c01b8a9f0bc622f457f8627154e1d8c52b803b007100de00980210012076c2c9801914ca381c43c80ab00ea2a14033800d07d6386400086670476171401b8a31241a2ccc01e8f0300f22a9c305860702c61bc4078890d14ae263c1a281030af500de00980210012164c00c8a651c0e21e41af829b001a0fac70c874d1b8a10bc1628a7104de08fc52b834508fe2bf476c4019802600341f5800903b6008403a8593150a386405580d3067200dc54f823b0b8a006402a88f914622fe4211830b098e29e201bc0131c32076c00485930156000401b803b846a088c0028a30806f004c01080090bc6164c01b8a571c320ce405580d303b601d45428067001a0fac01c8aa722ea2aa4267830b12962524613896f0202143c28b80a908fe221c0b18a711772387a01cc013001a0fac70c8001090e00e428c810912d6182466240398026209c70c88791126013c70f40378026386419c82ff001a0fac01080090b2600040618763047e0dac17e803b08de0b4c251849b09422a9c5388a3b0d4a1edc1178d2d1a7e387c44c919f153d00360098e19001200843a6859300ba299401b8a57001a28a419c8062806f004c0ed80010012164c02f8a31006e00848e78053007201745328e19065a018c5148d590bce00d47228cb1154e21e414f869f14f20fdc0844063802600242c980ab03b6008403a8a8500be28c40358037239e014c3f1803900ba299470c85c501a60f54329805511f20fdc5fc8a7906160a7c0b6931e80bf004c01b81db004200248e780530b2601745328075150a38643a680ab1b8a20140378685027e28a40d680670b8a194c0284037802600e4004859300ba29940ed802100ea2a1470c80ab0002387c12680630b8201dc52b805f065a28c46e2806f1452019c2e280d3153e0a1c51d8afb1a5a00da02fc0130012164c01c80630b8201dc52b8e19049a017453280ab0002063402f8a2901a60ce4039919b099a32cc4864077801200843a6876306d61e9c39682dc80e7004c00485930072018c0ed802100ea2a14000818d00be28a42e28a9f0106386402e8a65067202ac03585c11c3e19b4126807302c602440c48bcb10f222c45538aa90212182c6b94073802600240ed802100ea164c54280011c3e19b470c824d0156167c05484851b4d017e01c80630b82017400481db004201d42c98d59016e017a01cc0131c320084004859300e628c45338235043e2a7c01c8a2880e7004c109805d1c32076c00485931b8a01bc5ce8a29027208bc51d4063802600242c9805d14ca076c0108075150a38640558063146201bc514806701a60f5419c88f917f20c2c18484bd098e0a247e48a7880df371401080090b2602dc2f383770495018e0098e19001209342c9805d14ca076c0108075031a01545148d59016e179c02fc3770526046c02d8cb101f2052c0be81e50e6232ea02ac0130012164c05581db004201d4542806b1c320f5419c8c1b00a90176010874d05360d7c16e40558012164c05581db004201d4542806b0002034c9458018809f076c3f180210e9a00042fe8ea30cfa10c4025c7cb102900f644c8fe8806b0084004875f0e9a310445e802100121d7c0ed80750e9a164c6ac80b70bce)) (q (ReplayFast.packedGroup 6 0x2a7c52480010bee2a6c055806d00d22a1415b8a3080230024009800b153e3864524832906960cfc5148a57016a464a005c5950026002400d8a491c320044551834d003200540058a31081a02ac03480010bee2a6c0aa810714522a140fc914280370024009801115460064000800b146219ac70c8a49081a02ac03487370b42044c30586071c3e32843a78a848023004c0048019149202ac0058a3100d2000470c80110e6e044c3a48e1e802300240098019002a00040058a310cd6386411c8a49081a02ac0348011150a2ccc6ef8f0300f200f470f860b0c0e182451d8aa7151206745dc88b7121a2424538898f16ae34bc2bd8a570086006c7f880fd1451006e00480131c3229241a587830bce28a2008c0130012292470c801b1c3e16542ef87830021006e0048013000217dc54d8e191492006c1a580208037004c0048001149202ac0058a3100d2005470c840d0032483411c801b14523fc42a6803f0146009434f86a115122a9c51d85df03f21c2a00dc0010bee0d5454d40198012004c2e080150002002c518866b1c3208e4524840d015601a42ca80191c3e009c551802900220ca41a5833f0f0628a452b87370e9602dc3b1926723e22a141598aa7062609bc10b80470ade0bf453884b91cfa0072008c009002600a400085f71536165405580151c32002c51882391492103403486ed25221cdc39f8a850aba006c13d86490c8600ac53c802d14ca03d45b684cd098212f453e8161024e0044136402d8aba1dcc15282088057004c0048a490156002c51880691c3210340008015047200a494887370b2a07644848caf1a1a25b44688517154e132c6218aa88053002400980151c32002c5188239149202ac03480010bee2a6c144828d051e01245328a790ee61fbc0148a850e7e0c4a014c55d0e961cd2013c40d00d20d346cc92628033004c00085f701562a6c0058a311c32006455185c302aa2a14010c355145100660048013000217dc0558a9b0b2a170400a8e19001628c411c8a49081a1d2414b8783150a1714514802115524a3c53283650ee6393c3d388b70ec600645534021802600240008595149238643a48783002a002c5188239081a22ac3b78c431c9e2a9c1b880198d3e042452b4015802638644508899111a227c5518aa71552387c00a85c11eb6165200ac0090026386444f8e1f111a2aa444c8aa711422a8c43c8001001628c433582391492103405580690bee2a6c3a4876f0b2a310c72785e7065228a477e894b2346299404981c8801700240098e1914920084542800b145208ec2e28015080229c400c802700f50066004801300422a1470c8a490156002c51486731c3e00042fb8a9b002a0fd453c87e702f2100453883eb0d0a171411d8667004e042c5538aa30d3e42fc5748aa914ca1e1c15281a6802b002400980010bee2a6c0108a851c322924055800b145219cc70f86850b8a08ec1a586671e161cdc3f1801500322a9c34f8bad007a29c44dc84331a1a053c40d40158026002400a8a57000217dc54d8021150a292470c800b14520d2c2ca823b0156199c2e28f0b0e7a2a8c3b187370ce6387c0368879111a389c5548a790ede1e941ac8a6507aa034c60d80708033004c004801514ae00040108a85149238640058a290696165411d80ab0cce1714785873d15461d8c3398e1f116e00dc5388019147604e425c80c50d760aec4248137030e1e1c4108aa8803301e4240847a801700240098021150a005452b80011c322924055808f001a00a400c859500562a8c1b885e70542002c51a8ab704260edc3a48a3b10f2387c6968aa7114a2aa426886c71dad00ae03688a10055006600980090052023c00680ab14920084542806d002a295c0008e1900321654553876311322a8c015c5c3020d00a60048013002a295c70c8a49069a2a8c01487630b2900a60098009149238641998a65069a2a8c194808f001a005452b8029059a165453e85e7050206942618ab7146a084c43c8a3b08ea06d422689610a2500a60098009002a295c5248e19069a2a8c018833314ca0ca405a808f0dda00042fe802905ee09bc016823d14e200ac09a8a3b146a094425c84a10bce09f435e8303030e075a018c73700161652015c00908de00340558a4900422a14036801514ae00042fb8a9b0056323453c80e9125a2d5c1cc83a1070e1edc53e84a3154d00ae00980011c32387c1588d8d2005008600085f715360084514825b0b29008600480131a72003400085f71c32292454d80ab00ca0d2c11d8f91154617242ca90391c3e36645ff8c171e0100663b28594802b00640048015150a34e400085f7153629240108aa31b3240e42ca40218002005454285fd022d00660098009002a2a1469c800d000217dc54d86831492386419f85fd0156165408b855d03f2096c5518589145222843c685c100ca08ec505819105ae1e5200ac013001200840008667002a2a9c5248e19067e02ac2ca8031005617042e185c5154628a404780b7001a006416d826f04e229c409f80330a7600dc01a896f0a32223444f8aa91eb6387a01bc009149200042fb8a9b0e6e1cfc70f86850fc622dc3df8814806b263c692806d01120ad200cc01300121654018802b0b8a28a4047800d0042292470c833f127a25bc00c85188063004c00480010cce02ac524806d002a) (ReplayFast.packedGroup 6 0x91c4200042fe85fb0156004c0018001000a164c70c8e1b0172001c032834b005e387c207800b08ba0544541873f23862a3c0bb82c914ee033c077828f06222972005c0131c32103c2c980b9000e0534028802f069627ac6cc889d15061e3400f89d7053a04dc5d483d71fa628e2002c0ab002638640008003000a08d42fe8593017217ea002c003000a17dc20680690b26347c54880b90ac60d2c092800b1c3e00341eb82c90bae033c077811114ba2a0c146873f062100362fb8d1f0016387c2c980b9024a05341a585630ee2103444f83c515061d2c2e9820900460a2439880ef14ba4a3c5b691a3152e12f44a288751a1a22944688a948017164c05c81250696158c3b8840d0e9203fc541866f001a0f5c2e28efd1296468c52e81c91eaa2a5c53b888d001500360a685630592175c33e8193118605f438e40058bee000c2c980051a3e02e42b1815507ae19f4099928d1505002e20680691a9e0762002ce1f00d21cec00740038012004c05580010bee17f454d8a491c32002c54f8595000628c40028235001a2a1402c82d91546387c44e8026801b0024009800314623864002823514920d2c2068015000202ac2ca800b153e19bc91c8aa30022003448689091602343400b8a3b0032431404380410a7618343038101014639c45538489106100660048013002e00042fb8595000628c40028a490156386454d866f24722a8c006890d1292468c532877300162a7c2f180fb0e6e1cfc70f867d11861e8c2d281af1dca1c5200bc013001200042fb8595000628c40028a490156386454d866f24722a8c006890d1292468c53287731602241c0058a9f0bc60d2c20686b1002e3e5c00c80350e6e1cfc2b88e1f159e19f446187e305121c5432587348033004c00485950182002c54f86b1001a242468680031462001452480ab1c32000433792391546178c29d860d0c0e39c44b18aa714ae121c418401780260024006891113e6002c54f8595000628c40028a490156386400085f7153619bc91c8aa30bc610340418091030a2f2c33e8aa71c3e1cfc7d7400d802600240018a31000219bc008800b153e16540028a49015638642fb8a9b24722a8c2f1834b081a005482f859f2336011451d8083218a062439f800c8023002400980031462386400282351492103400a80010bee02ac54d859500162a7c499892b1aca2fe482f859f23363a140ec819d2346055c51d8a7114f2048c53286b1018202443f782a500c204740ef83a307d1001600480131c3229240018a31081a00042fb80ab153616540058a9f14520aac542866f000a2a8c0088933126a35945e4859f011a112c51d4011802600240558001149238642fb8a9b0b2a00540018a31000a2a8c0058a9f14520aac542873d001e387c1a685e5081a49840e88f8d14ca01140828aa911161e340e989d6801f0d34206889d0f1a27446038ad300ae01140e840058012004c0058a9f0b2a28a42f28003146200540008e1914920014194833f0f06295c39b874905161d8c70f8a3b156e47a445e8aa6800b00240098595000217dc0058a9f153628a41558a850bca02dc70c8a49000628c42068015015600140078bcb154e005c53280110086006470f873f11264a141ee40198cfa06c2008c013001202ac524828d000628c4000866f1c32103400a85f7153616540058a9f06120c444a5873f1aca387c2cf867d1e5628ea002c00900261e140018a31000216542fb800b153e2a6c51482ab150a19bc05b8e191492103400a80ab043e0564302890d120e24246928949131e2dac686800514ca004415a8f8d010e160429d860d0c0e173c7388995154e244c41888290a16122423b81b7008207aa008c00906ca00042fb85950ee6002c54f8a9b05562a142f28a490e6e1cfc3d5800d9186387a002c28d01ae3122001c59500162a7c0018aa30bc6003451480b7011e091412f801106ca06e4002400d8012004c2ca8e19000217dc0058a9f1536000c55180990bc619fc0558a490696001411180d1001a1abc45e875f0e2a1b043688aa909a23b5c4438e1f239e1d2421387a314f21dcc147816501422992006c0090026002c54f800d04aa28ec0018aa3000217dc54d867f1c3229242fe8aa7105a387c04f88c30e921f8c025400d8012004c70c8a49069600141118595000217dc0058a9f1536000c55180990bc619fc5e58c01154e2aa444084d11dae145c360896b0e2e343434e86b1105e122451d40058026165470c80010bee002c54f8a9b00062a8c04c85e30cfe02ac002808303960a740c28e1f179628ec6968aa68007002400980010bee2a6c0058a9f0b2a0adc542801501563864524834d0e7a000c51485c70f1e275c5858c270afa3c1c021800501c9000e0098009149238641a6800b153e00042fb8a9b0cfe165405b85e5011e097c143800d14760064327805103c61c7400182190d3a1abc43c8a5702122a9a00cc0130012023c006800b153e097c52480010bee2a6c2ca82b7150a1cf470c834d0cfe06a409f8a710032387c158889d0cda307c3c640198012004c70c859500162a7c00085f71536023c2f282871476097c33f81a9027e29c4240827514920adc542873d069a00540558dd5084e2a9c53c88970d4a1edc4198e771f15005600485950016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok48802 : (runProg 6 (evenMask 217) (s48802,get4 s48802 0) p48802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1895 := (m.upC 36 0 [37, 52] (by decide))
  have Z1899 := (m.upC 36 0 [38, 52] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3909 := (m.shareC 4 1 52 0 (by decide))
  have Z3935 := (m.shareC 16 0 52 0 (by decide))
  have Z3951 := (m.shareC 52 0 56 0 (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4368 := (m.outerC [2, 25, 37] (by decide))
  have Z4395 := (m.outerC [2, 28, 37] (by decide))
  have Z4418 := (m.outerC [2, 35, 37] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4437 := (m.outerC [2, 37, 61] (by decide))
  have Z4442 := (m.outerC [2, 38, 49] (by decide))
  have Z4444 := (m.outerC [2, 38, 55] (by decide))
  have Z4664 := (m.outerC [7, 37, 49] (by decide))
  have Z4673 := (m.outerC [7, 38, 49] (by decide))
  have Z4675 := (m.outerC [7, 38, 55] (by decide))
  have Z4766 := (m.outerC [11, 19, 49] (by decide))
  have Z4874 := (m.outerC [11, 37, 49] (by decide))
  have Z4883 := (m.outerC [11, 38, 49] (by decide))
  have Z4934 := (m.outerC [13, 14, 38] (by decide))
  have Z5014 := (m.outerC [13, 26, 38] (by decide))
  have Z5038 := (m.outerC [13, 31, 37] (by decide))
  have Z5064 := (m.outerC [13, 37, 49] (by decide))
  have Z5073 := (m.outerC [13, 38, 49] (by decide))
  have Z5075 := (m.outerC [13, 38, 55] (by decide))
  have Z5078 := (m.outerC [13, 38, 62] (by decide))
  have Z5235 := (m.outerC [14, 37, 49] (by decide))
  have Z5244 := (m.outerC [14, 38, 49] (by decide))
  have Z5374 := (m.outerC [19, 35, 38] (by decide))
  have Z5388 := (m.outerC [19, 37, 49] (by decide))
  have Z5397 := (m.outerC [19, 38, 49] (by decide))
  have Z5444 := (m.outerC [21, 22, 37] (by decide))
  have Z5445 := (m.outerC [21, 22, 38] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5473 := (m.outerC [21, 26, 37] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5524 := (m.outerC [21, 37, 49] (by decide))
  have Z5533 := (m.outerC [21, 38, 49] (by decide))
  have Z5535 := (m.outerC [21, 38, 55] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  have Z5644 := (m.outerC [22, 37, 49] (by decide))
  have Z5647 := (m.outerC [22, 37, 59] (by decide))
  have Z5648 := (m.outerC [22, 37, 61] (by decide))
  have Z5649 := (m.outerC [22, 37, 62] (by decide))
  have Z5653 := (m.outerC [22, 38, 49] (by decide))
  have Z5655 := (m.outerC [22, 38, 55] (by decide))
  have Z5698 := (m.outerC [25, 26, 37] (by decide))
  have Z5749 := (m.outerC [25, 37, 49] (by decide))
  have Z5751 := (m.outerC [25, 37, 55] (by decide))
  have Z5754 := (m.outerC [25, 37, 62] (by decide))
  have Z5758 := (m.outerC [25, 38, 49] (by decide))
  have Z5760 := (m.outerC [25, 38, 55] (by decide))
  have Z5814 := (m.outerC [26, 31, 37] (by decide))
  have Z5840 := (m.outerC [26, 37, 49] (by decide))
  have Z5849 := (m.outerC [26, 38, 49] (by decide))
  have Z5918 := (m.outerC [28, 37, 49] (by decide))
  have Z5927 := (m.outerC [28, 38, 49] (by decide))
  have Z5984 := (m.outerC [31, 37, 49] (by decide))
  have Z5993 := (m.outerC [31, 38, 49] (by decide))
  have Z6039 := (m.outerC [35, 37, 49] (by decide))
  have Z6048 := (m.outerC [35, 38, 49] (by decide))
  have Z6050 := (m.outerC [35, 38, 55] (by decide))
  have Z6093 := (m.outerC [37, 38, 49] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
  have Z6114 := (m.outerC [37, 47, 49] (by decide))
  have Z6121 := (m.outerC [37, 49, 55] (by decide))
  have Z6122 := (m.outerC [37, 49, 59] (by decide))
  have Z6123 := (m.outerC [37, 49, 61] (by decide))
  have Z6124 := (m.outerC [37, 49, 62] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  have Z6150 := (m.outerC [38, 47, 49] (by decide))
  have Z6152 := (m.outerC [38, 47, 55] (by decide))
  have Z6157 := (m.outerC [38, 49, 55] (by decide))
  have Z6158 := (m.outerC [38, 49, 59] (by decide))
  have Z6159 := (m.outerC [38, 49, 61] (by decide))
  have Z6160 := (m.outerC [38, 49, 62] (by decide))
  intro h5 h9 h45 h53 h73 h81 h109 h115 h117 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u38 := (R u53 (R u37 Z1895 37) 53)
  have u39 := (R u53 (R u37 Z1899 37) 53)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u50 := (R u53 (R u49 Z2491 49) 53)
  have u51 := (R u53 (R u49 Z2495 49) 53)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have u21 := (R u53 (R u49 (R u37 Z2700 37) 49) 53)
  have u33 := Z3893
  have u97 := Z3894
  have u69 := (R u53 Z3909 53)
  have u17 := (R u53 Z3935 53)
  have u57 := (R u53 Z3951 53)
  have good : Claims4 f s48802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z763,Z3877,Z763,Z763⟩,Z1424,(R u41 Z2119 41)⟩,⟨⟨Z161,Z3268,Z161,Z161⟩,⟨(R (R Z931 u81 81) u114 114),(R (R (R Z5993 u39 39) u50 50) u114 114),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1531,Z2257⟩,⟨⟨Z374,Z3397,Z374,Z374⟩,Z1153,Z1616,Z2457⟩,⟨⟨Z558,Z3644,Z558,Z558⟩,Z1251,Z1862,Z2833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3135,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z784,(R Z4437 u38 38),Z784,Z784⟩,Z1446,(R u105 Z2150 105)⟩,⟨⟨Z193,Z3284,Z193,Z193⟩,⟨(R u115 Z972 115),(R Z6152 u39 39),(R u115 Z972 115),(R u115 Z972 115)⟩,Z1553,Z2342⟩,⟨⟨Z405,Z3463,Z405,Z405⟩,Z1197,Z1662,(R u115 (R u113 Z2602 113) 115)⟩,⟨⟨Z598,Z3712,Z598,Z598⟩,Z1333,(R u101 Z1956 101),Z2885⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3204,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z806,(R (R (R Z5235 u38 38) u50 50) u114 114),Z806,Z806⟩,Z1462,Z2195⟩,⟨⟨Z291,Z3306,Z291,Z291⟩,Z1036,Z1574,Z2382⟩,⟨⟨Z500,Z3534,Z500,Z500⟩,Z1213,Z1768,(R (R Z2649 u50 50) u51 51)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3763,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1360,Z2030,Z2988⟩⟩,⟨⟨⟨Z141,Z3239,Z141,Z141⟩,⟨Z822,(R Z5648 u38 38),Z822,Z822⟩,Z1506,Z2231⟩,⟨⟨Z333,Z3339,Z333,Z333⟩,(R (R Z1120 u21 21) u54 54),Z1600,Z2428⟩,⟨⟨Z521,Z3591,Z521,Z521⟩,Z1235,(R u115 Z1820 115),Z2775⟩,⟨⟨Z724,Z3853,Z724,Z724⟩,Z1407,Z2069,Z3032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z772,Z3881,Z772,Z772⟩,Z1428,(R u41 Z2123 41)⟩,⟨⟨Z175,Z3272,Z175,Z175⟩,⟨Z936,(R (R (R (R Z6093 u38 38) u39 39) u50 50) u114 114),Z936,Z936⟩,Z1535,Z2261⟩,⟨⟨Z378,Z3433,Z378,Z378⟩,(R (R Z1171 u21 21) u55 55),Z1625,Z2461⟩,⟨⟨(R Z562 u73 73),Z3652,(R Z562 u73 73),(R Z562 u73 73)⟩,(R (R (R Z1279 u9 9) u17 17) u57 57),Z1885,Z2859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3179 u54 54) u61 61),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z788,(R (R (R Z4673 u39 39) u50 50) u114 114),Z788,Z788⟩,Z1450,Z2169⟩,⟨⟨Z261,Z3294,Z261,Z261⟩,⟨(R u115 Z982 115),(R (R (R Z6160 u39 39) u50 50) u114 114),(R u115 Z982 115),(R u115 Z982 115)⟩,Z1557,Z2366⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,Z1201,Z1669,(R u115 (R u113 Z2612 113) 115)⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,Z1342,(R u101 Z1960 101),Z2890⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3208,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z810,(R (R (R Z5397 u39 39) u50 50) u114 114),Z810,Z810⟩,Z1472,(R u105 Z2200 105)⟩,⟨⟨(R Z295 u69 69),Z3310,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1040,Z1578,Z2401⟩,⟨⟨Z504,Z3540,Z504,Z504⟩,Z1217,(R (R Z1778 u97 97) u114 114),(R u115 Z2659 115)⟩,⟨⟨Z686,Z3799,Z686,Z686⟩,Z1381,Z2050,(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨⟨Z149,Z3246,Z149,Z149⟩,⟨Z827,(R Z5698 u38 38),Z827,Z827⟩,Z1512,Z2235⟩,⟨⟨Z343,Z3345,Z343,Z343⟩,Z1129,Z1604,(R Z2432 u109 109)⟩,⟨⟨Z531,Z3614,Z531,Z531⟩,Z1239,(R u115 Z1830 115),(R (R Z2782 u114 114) u117 117)⟩,⟨⟨Z744,Z3859,Z744,Z744⟩,Z1412,Z2073,(R u115 Z3042 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3096,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z3885,Z776,Z776⟩,Z1432,(R u41 Z2127 41)⟩,⟨⟨Z179,Z3276,Z179,Z179⟩,⟨Z953,(R (R (R Z6121 u38 38) u50 50) u114 114),Z953,Z953⟩,Z1539,Z2265⟩,⟨⟨Z387,Z3439,Z387,Z387⟩,Z1183,Z1647,Z2480⟩,⟨⟨Z584,Z3658,Z584,Z584⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z1889,(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3183 u54 54) u61 61),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z792,(R (R (R Z4883 u39 39) u50 50) u114 114),Z792,Z792⟩,Z1454,(R u41 Z2173 41)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3298,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1011,Z1561,Z2370⟩,⟨⟨Z476,Z3512,Z476,Z476⟩,Z1205,Z1673,(R u115 (R u113 Z2616 113) 115)⟩,⟨⟨Z617,Z3753,Z617,Z617⟩,Z1350,(R u101 Z2006 101),Z2958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3217,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z814,(R Z5473 u38 38),Z814,Z814⟩,(R (R Z1492 u21 21) u61 61),(R u105 Z2210 105)⟩,⟨⟨Z305,Z3331,Z305,Z305⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1582,Z2414⟩,⟨⟨(R Z508 u73 73),Z3563,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1221,Z1784,(R u115 Z2663 115)⟩,⟨⟨Z698,Z3828,Z698,Z698⟩,Z1385,Z2061,Z3006⟩⟩,⟨⟨⟨Z153,Z3260,Z153,Z153⟩,⟨Z894,(R (R (R Z5758 u39 39) u50 50) u114 114),Z894,Z894⟩,Z1520,Z2239⟩,⟨⟨(R Z347 u69 69),Z3378,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1136,Z1608,Z2439⟩,⟨⟨Z544,Z3618,Z544,Z544⟩,Z1243,Z1843,(R u115 Z2819 115)⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,Z1416,Z2077,(R Z3048 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3101,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z780,(R Z4368 u38 38),Z780,Z780⟩,Z1442,(R u105 Z2146 105)⟩,⟨⟨Z183,Z3280,Z183,Z183⟩,⟨Z968,(R (R (R Z6137 u39 39) u50 50) u114 114),Z968,Z968⟩,Z1548,Z2274⟩,⟨⟨Z401,Z3452,Z401,Z401⟩,Z1190,Z1651,Z2484⟩,⟨⟨Z589,Z3691,Z589,Z589⟩,Z1328,(R u101 Z1952 101),Z2879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3195,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z796,(R (R (R Z5064 u38 38) u50 50) u114 114),Z796,Z796⟩,Z1458,(R u41 Z2183 41)⟩,⟨⟨Z287,Z3302,Z287,Z287⟩,Z1017,Z1565,Z2374⟩,⟨⟨Z496,Z3528,Z496,Z496⟩,Z1209,Z1677,Z2645⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z3759,(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1356,(R u101 Z2017 101),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3234 u61 61),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z818,(R Z5535 u39 39),Z818,Z818⟩,Z1502,Z2223⟩,⟨⟨(R (R Z322 u5 5) u39 39),Z3335,(R (R Z322 u5 5) u39 39),(R (R Z322 u5 5) u39 39)⟩,(R Z1116 u21 21),Z1590,Z2418⟩,⟨⟨Z517,Z3575,Z517,Z517⟩,Z1231,(R u115 Z1816 115),Z2673⟩,⟨⟨Z720,Z3832,Z720,Z720⟩,Z1392,Z2065,(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨⟨Z157,Z3264,Z157,Z157⟩,⟨Z920,(R (R (R Z5849 u39 39) u50 50) u114 114),Z920,Z920⟩,Z1525,Z2243⟩,⟨⟨(R Z352 u69 69),Z3392,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1145,Z1612,Z2450⟩,⟨⟨Z548,Z3633,Z548,Z548⟩,Z1247,Z1858,Z2823⟩,⟨⟨Z756,Z3873,Z756,Z756⟩,Z1420,(R u105 Z2101 105),Z3061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3073,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,Z3878,Z764,Z764⟩,Z1425,(R u41 Z2120 41)⟩,⟨⟨Z172,Z3269,Z172,Z172⟩,⟨(R (R Z932 u81 81) u114 114),(R (R (R Z6039 u38 38) u50 50) u114 114),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1532,Z2258⟩,⟨⟨Z375,Z3399,Z375,Z375⟩,Z1165,Z1617,Z2458⟩,⟨⟨(R Z559 u73 73),Z3645,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1253,Z1863,(R Z2837 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3156 u109 109) u117 117) u121 121),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z785,(R (R (R Z4442 u39 39) u50 50) u114 114),Z785,Z785⟩,Z1447,(R u105 Z2151 105)⟩,⟨⟨Z247,Z3291,Z247,Z247⟩,⟨Z979,(R (R (R Z6157 u39 39) u50 50) u114 114),Z979,Z979⟩,Z1554,Z2345⟩,⟨⟨Z459,Z3464,Z459,Z459⟩,Z1198,Z1663,(R u115 (R u113 Z2603 113) 115)⟩,⟨⟨Z608,Z3713,Z608,Z608⟩,Z1334,(R u101 Z1957 101),Z2887⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3205,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z807,(R (R (R Z5244 u39 39) u50 50) u114 114),Z807,Z807⟩,Z1463,(R u105 Z2197 105)⟩,⟨⟨Z292,Z3307,Z292,Z292⟩,Z1037,Z1575,Z2388⟩,⟨⟨Z501,Z3536,Z501,Z501⟩,Z1214,Z1770,(R (R Z2650 u50 50) u51 51)⟩,⟨⟨Z671,Z3764,Z671,Z671⟩,Z1366,Z2047,Z2991⟩⟩,⟨⟨⟨Z146,Z3243,Z146,Z146⟩,⟨Z823,(R Z5649 u38 38),Z823,Z823⟩,Z1507,Z2232⟩,⟨⟨Z334,Z3340,Z334,Z334⟩,(R Z1121 u54 54),Z1601,(R Z2429 u109 109)⟩,⟨⟨Z522,Z3594,Z522,Z522⟩,Z1236,(R u115 Z1827 115),Z2776⟩,⟨⟨Z733,Z3854,Z733,Z733⟩,Z1408,Z2070,(R u115 Z3033 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3077,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z773,Z3882,Z773,Z773⟩,Z1429,(R u41 Z2124 41)⟩,⟨⟨Z176,Z3273,Z176,Z176⟩,⟨Z941,(R (R (R Z6101 u38 38) u50 50) u114 114),Z941,Z941⟩,Z1536,Z2262⟩,⟨⟨Z379,Z3434,Z379,Z379⟩,(R (R Z1172 u21 21) u55 55),Z1629,Z2471⟩,⟨⟨(R Z564 u73 73),Z3653,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1281,Z1886,(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3180 u54 54) u61 61),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z789,(R Z4675 u39 39),Z789,Z789⟩,Z1451,Z2170⟩,⟨⟨Z264,Z3295,Z264,Z264⟩,(R Z983 u81 81),Z1558,Z2367⟩,⟨⟨Z473,Z3508,Z473,Z473⟩,Z1202,Z1670,(R u115 (R u113 Z2613 113) 115)⟩,⟨⟨Z614,Z3721,Z614,Z614⟩,Z1343,Z1976,Z2891⟩⟩,⟨⟨⟨Z113,Z3209,Z113,Z113⟩,⟨Z811,(R Z5444 u38 38),Z811,Z811⟩,(R (R Z1488 u21 21) u61 61),(R u105 Z2207 105)⟩,⟨⟨(R Z296 u69 69),Z3311,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1041,Z1579,(R (R Z2403 u39 39) u45 45)⟩,⟨⟨Z505,Z3542,Z505,Z505⟩,Z1218,(R (R Z1780 u97 97) u114 114),(R u115 Z2660 115)⟩,⟨⟨Z692,Z3823,Z692,Z692⟩,Z1382,(R (R Z2051 u38 38) u39 39),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨⟨Z150,Z3253,Z150,Z150⟩,⟨Z828,(R (R (R Z5749 u38 38) u50 50) u114 114),Z828,Z828⟩,Z1514,Z2236⟩,⟨⟨Z344,Z3347,Z344,Z344⟩,Z1131,Z1605,(R Z2434 u109 109)⟩,⟨⟨Z532,Z3615,Z532,Z532⟩,Z1240,(R Z1832 u97 97),(R (R Z2783 u114 114) u117 117)⟩,⟨⟨Z745,Z3860,Z745,Z745⟩,Z1413,Z2074,(R u115 Z3043 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3097,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z777,Z3886,Z777,Z777⟩,Z1433,Z2143⟩,⟨⟨Z180,Z3277,Z180,Z180⟩,⟨(R (R Z958 u17 17) u51 51),(R (R (R Z6122 u38 38) u50 50) u114 114),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z1543,Z2266⟩,⟨⟨Z393,Z3441,Z393,Z393⟩,Z1184,Z1648,Z2481⟩,⟨⟨Z586,Z3660,Z586,Z586⟩,Z1307,(R u101 Z1908 101),(R Z2865 u55 55)⟩⟩,⟨⟨⟨Z87,(R Z3184 u54 54),Z87,Z87⟩,⟨Z793,(R Z4934 u39 39),Z793,Z793⟩,Z1455,(R u41 Z2174 41)⟩,⟨⟨Z284,Z3299,Z284,Z284⟩,Z1013,Z1562,Z2371⟩,⟨⟨Z477,Z3514,Z477,Z477⟩,Z1206,Z1674,(R u115 (R u113 Z2617 113) 115)⟩,⟨⟨Z618,Z3754,Z618,Z618⟩,Z1353,(R u101 Z2007 101),Z2959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3230,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z815,(R (R Z5503 u50 50) u114 114),Z815,Z815⟩,Z1497,(R u105 Z2211 105)⟩,⟨⟨Z306,Z3332,Z306,Z306⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1584,Z2415⟩,⟨⟨(R Z509 u73 73),Z3564,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1228,Z1793,(R u115 Z2664 115)⟩,⟨⟨Z707,Z3829,Z707,Z707⟩,Z1388,Z2062,Z3009⟩⟩,⟨⟨⟨Z154,Z3261,Z154,Z154⟩,⟨Z895,(R Z5760 u39 39),Z895,Z895⟩,Z1521,Z2240⟩,⟨⟨(R Z348 u69 69),Z3380,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1142,Z1609,Z2443⟩,⟨⟨Z545,Z3619,Z545,Z545⟩,Z1244,Z1849,(R u115 Z2820 115)⟩,⟨⟨Z751,Z3864,Z751,Z751⟩,Z1417,Z2081,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z781,(R Z4395 u38 38),Z781,Z781⟩,Z1443,(R u105 Z2147 105)⟩,⟨⟨Z184,Z3281,Z184,Z184⟩,⟨(R u115 Z969 115),(R (R (R Z6144 u39 39) u50 50) u114 114),(R u115 Z969 115),(R u115 Z969 115)⟩,Z1550,Z2275⟩,⟨⟨Z402,Z3456,Z402,Z402⟩,Z1191,Z1656,Z2485⟩,⟨⟨Z590,Z3692,Z590,Z590⟩,Z1329,(R u101 Z1953 101),Z2881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z797,(R (R (R Z5073 u39 39) u50 50) u114 114),Z797,Z797⟩,Z1459,(R u41 Z2184 41)⟩,⟨⟨Z288,Z3303,Z288,Z288⟩,Z1020,Z1566,Z2375⟩,⟨⟨Z497,Z3530,Z497,Z497⟩,Z1210,Z1731,Z2646⟩,⟨⟨Z647,Z3760,Z647,Z647⟩,Z1357,(R u101 Z2018 101),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3235 u55 55) u61 61),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z819,(R (R Z5623 u50 50) u114 114),Z819,Z819⟩,Z1503,Z2228⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3336,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R (R Z1117 u21 21) u54 54),Z1591,Z2425⟩,⟨⟨Z518,Z3577,Z518,Z518⟩,Z1232,Z1817,Z2674⟩,⟨⟨Z721,Z3843,Z721,Z721⟩,Z1394,Z2066,(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨⟨Z158,Z3265,Z158,Z158⟩,⟨Z921,(R (R (R Z5918 u38 38) u50 50) u114 114),Z921,Z921⟩,Z1526,Z2254⟩,⟨⟨Z353,Z3393,Z353,Z353⟩,Z1146,Z1613,Z2451⟩,⟨⟨Z555,Z3639,Z555,Z555⟩,Z1248,Z1859,(R u115 Z2830 115)⟩,⟨⟨Z757,Z3874,Z757,Z757⟩,Z1421,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3074,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z766,Z3879,Z766,Z766⟩,Z1426,(R u41 Z2121 41)⟩,⟨⟨Z173,Z3270,Z173,Z173⟩,⟨(R (R Z933 u81 81) u114 114),(R (R (R Z6048 u39 39) u50 50) u114 114),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1533,Z2259⟩,⟨⟨Z376,Z3430,Z376,Z376⟩,(R Z1169 u21 21),Z1618,Z2459⟩,⟨⟨(R Z560 u73 73),Z3647,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1254,Z1878,Z2840⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3157 u109 109) u117 117) u121 121),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z786,(R Z4444 u39 39),Z786,Z786⟩,Z1448,(R u105 Z2152 105)⟩,⟨⟨Z258,Z3292,Z258,Z258⟩,⟨(R u115 Z980 115),(R (R (R Z6158 u39 39) u50 50) u114 114),(R u115 Z980 115),(R u115 Z980 115)⟩,Z1555,Z2348⟩,⟨⟨Z470,Z3465,Z470,Z470⟩,Z1199,Z1664,(R u115 (R u113 Z2604 113) 115)⟩,⟨⟨Z610,Z3715,Z610,Z610⟩,Z1338,(R u101 Z1958 101),Z2888⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3206,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z808,(R Z5374 u39 39),Z808,Z808⟩,Z1465,(R u105 Z2198 105)⟩,⟨⟨Z293,Z3308,Z293,Z293⟩,Z1038,Z1576,Z2389⟩,⟨⟨Z502,Z3538,Z502,Z502⟩,Z1215,Z1772,(R (R Z2651 u50 50) u51 51)⟩,⟨⟨Z679,Z3793,Z679,Z679⟩,Z1368,Z2048,(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨⟨Z147,Z3244,Z147,Z147⟩,⟨Z824,(R (R (R Z5653 u39 39) u50 50) u114 114),Z824,Z824⟩,Z1510,Z2233⟩,⟨⟨Z335,Z3341,Z335,Z335⟩,Z1127,Z1602,(R Z2430 u109 109)⟩,⟨⟨Z529,Z3599,Z529,Z529⟩,Z1237,Z1828,Z2780⟩,⟨⟨Z734,Z3855,Z734,Z734⟩,Z1410,Z2071,(R u115 Z3034 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3078,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z774,Z3883,Z774,Z774⟩,Z1430,(R u41 Z2125 41)⟩,⟨⟨Z177,Z3274,Z177,Z177⟩,⟨Z942,(R (R (R Z6108 u38 38) u50 50) u114 114),Z942,Z942⟩,Z1537,Z2263⟩,⟨⟨Z381,Z3436,Z381,Z381⟩,(R Z1173 u55 55),Z1638,Z2474⟩,⟨⟨Z565,Z3654,Z565,Z565⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z1887,(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3181 u61 61),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,(R (R Z4766 u50 50) u114 114),Z790,Z790⟩,Z1452,(R u41 Z2171 41)⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z3296,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z989,Z1559,Z2368⟩,⟨⟨Z474,Z3509,Z474,Z474⟩,Z1203,Z1671,(R u115 (R u113 Z2614 113) 115)⟩,⟨⟨Z615,Z3722,Z615,Z615⟩,Z1345,(R u101 Z2004 101),Z2892⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z812,(R Z5445 u39 39),Z812,Z812⟩,(R (R Z1490 u21 21) u61 61),(R u105 Z2208 105)⟩,⟨⟨(R Z298 u69 69),Z3314,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1070,Z1580,(R (R Z2404 u39 39) u45 45)⟩,⟨⟨(R Z506 u73 73),Z3543,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1219,(R (R Z1781 u97 97) u114 114),(R u115 Z2661 115)⟩,⟨⟨Z693,Z3826,Z693,Z693⟩,Z1383,(R (R Z2053 u38 38) u39 39),Z2999⟩⟩,⟨⟨⟨Z151,Z3258,Z151,Z151⟩,⟨Z829,(R Z5751 u38 38),Z829,Z829⟩,Z1515,Z2237⟩,⟨⟨Z345,Z3373,Z345,Z345⟩,Z1133,Z1606,Z2435⟩,⟨⟨(R Z538 u9 9),Z3616,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1241,Z1837,(R (R Z2785 u114 114) u117 117)⟩,⟨⟨Z746,Z3861,Z746,Z746⟩,Z1414,Z2075,Z3044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z778,(R (R (R Z4180 u38 38) u50 50) u114 114),Z778,Z778⟩,Z1440,(R u105 Z2144 105)⟩,⟨⟨Z181,Z3278,Z181,Z181⟩,⟨(R (R Z960 u17 17) u51 51),(R (R (R Z6123 u38 38) u50 50) u114 114),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z1546,Z2267⟩,⟨⟨Z399,Z3443,Z399,Z399⟩,Z1188,Z1649,Z2482⟩,⟨⟨Z587,Z3689,Z587,Z587⟩,Z1312,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),(R Z2866 u54 54)⟩⟩,⟨⟨⟨Z88,Z3189,Z88,Z88⟩,⟨Z794,(R Z5014 u39 39),Z794,Z794⟩,Z1456,(R u41 Z2181 41)⟩,⟨⟨Z285,Z3300,Z285,Z285⟩,Z1014,Z1563,Z2372⟩,⟨⟨Z478,Z3515,Z478,Z478⟩,Z1207,Z1675,(R u115 Z2626 115)⟩,⟨⟨Z621,Z3756,Z621,Z621⟩,Z1354,(R u101 Z2014 101),Z2962⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3232 u55 55) u61 61),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z816,(R (R (R Z5524 u38 38) u50 50) u114 114),Z816,Z816⟩,Z1498,(R u105 Z2212 105)⟩,⟨⟨Z308,Z3333,Z308,Z308⟩,Z1095,Z1587,Z2416⟩,⟨⟨(R Z510 u73 73),Z3569,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1229,(R (R (R Z1810 u33 33) u39 39) u51 51),Z2671⟩,⟨⟨Z718,Z3830,Z718,Z718⟩,Z1389,Z2063,Z3018⟩⟩,⟨⟨⟨Z155,Z3262,Z155,Z155⟩,⟨Z897,(R Z5814 u38 38),Z897,Z897⟩,Z1522,Z2241⟩,⟨⟨(R Z349 u69 69),Z3382,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1143,Z1610,Z2444⟩,⟨⟨Z546,Z3620,Z546,Z546⟩,Z1245,Z1854,Z2821⟩,⟨⟨Z753,Z3866,Z753,Z753⟩,Z1418,Z2082,Z3057⟩⟩⟩,⟨⟨⟨⟨Z61,Z3103,Z61,Z61⟩,⟨Z782,(R Z4418 u38 38),Z782,Z782⟩,Z1444,(R u105 Z2148 105)⟩,⟨⟨Z186,Z3282,Z186,Z186⟩,⟨Z970,(R Z6146 u39 39),Z970,Z970⟩,Z1551,Z2329⟩,⟨⟨Z403,Z3458,Z403,Z403⟩,Z1195,Z1657,Z2486⟩,⟨⟨Z591,Z3707,Z591,Z591⟩,Z1330,(R u101 Z1954 101),Z2883⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3202,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z804,(R Z5075 u39 39),Z804,Z804⟩,Z1460,(R u41 Z2185 41)⟩,⟨⟨Z289,Z3304,Z289,Z289⟩,Z1022,Z1572,(R Z2376 u109 109)⟩,⟨⟨Z498,Z3531,Z498,Z498⟩,Z1211,Z1746,Z2647⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3761,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1358,(R u101 Z2019 101),Z2984⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3236 u55 55),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z820,(R (R (R Z5644 u38 38) u50 50) u114 114),Z820,Z820⟩,Z1504,Z2229⟩,⟨⟨Z331,Z3337,Z331,Z331⟩,(R (R Z1118 u21 21) u54 54),Z1592,Z2426⟩,⟨⟨Z519,Z3578,Z519,Z519⟩,Z1233,(R u115 Z1818 115),(R Z2680 u114 114)⟩,⟨⟨Z722,Z3848,Z722,Z722⟩,Z1396,Z2067,(R u115 Z3030 115)⟩⟩,⟨⟨⟨Z159,Z3266,Z159,Z159⟩,⟨Z923,(R (R (R Z5927 u39 39) u50 50) u114 114),Z923,Z923⟩,Z1528,Z2255⟩,⟨⟨Z363,Z3394,Z363,Z363⟩,Z1147,Z1614,Z2455⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,Z1249,Z1860,(R u115 Z2831 115)⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,Z1422,Z2117,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3075,Z35,Z35⟩,⟨Z771,Z3880,Z771,Z771⟩,Z1427,(R u41 Z2122 41)⟩,⟨⟨Z174,Z3271,Z174,Z174⟩,⟨(R (R Z934 u81 81) u114 114),(R Z6050 u39 39),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1534,Z2260⟩,⟨⟨Z377,Z3432,Z377,Z377⟩,(R (R Z1170 u21 21) u55 55),Z1622,Z2460⟩,⟨⟨(R Z561 u73 73),Z3651,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1255,Z1884,Z2858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3158,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z787,(R (R (R Z4664 u38 38) u50 50) u114 114),Z787,Z787⟩,Z1449,(R u105 Z2153 105)⟩,⟨⟨Z259,Z3293,Z259,Z259⟩,⟨(R u115 Z981 115),(R (R (R Z6159 u39 39) u50 50) u114 114),(R u115 Z981 115),(R u115 Z981 115)⟩,Z1556,(R (R Z2353 u38 38) u45 45)⟩,⟨⟨Z471,Z3467,Z471,Z471⟩,Z1200,Z1668,(R u115 (R u113 Z2605 113) 115)⟩,⟨⟨Z612,Z3716,Z612,Z612⟩,Z1341,(R u101 Z1959 101),Z2889⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3207,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z809,(R (R (R Z5388 u38 38) u50 50) u114 114),Z809,Z809⟩,Z1466,(R u105 Z2199 105)⟩,⟨⟨(R Z294 u69 69),Z3309,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1039,Z1577,Z2392⟩,⟨⟨Z503,Z3539,Z503,Z503⟩,Z1216,Z1775,(R (R Z2652 u50 50) u51 51)⟩,⟨⟨Z681,Z3795,Z681,Z681⟩,Z1376,Z2049,(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨⟨Z148,Z3245,Z148,Z148⟩,⟨Z825,(R Z5655 u39 39),Z825,Z825⟩,Z1511,Z2234⟩,⟨⟨Z336,Z3343,Z336,Z336⟩,Z1128,Z1603,(R Z2431 u109 109)⟩,⟨⟨Z530,Z3613,Z530,Z530⟩,Z1238,(R u115 Z1829 115),(R (R Z2781 u114 114) u117 117)⟩,⟨⟨Z742,Z3858,Z742,Z742⟩,Z1411,Z2072,Z3035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3085,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z775,Z3884,Z775,Z775⟩,Z1431,(R u41 Z2126 41)⟩,⟨⟨Z178,Z3275,Z178,Z178⟩,⟨Z944,(R (R (R Z6114 u38 38) u50 50) u114 114),Z944,Z944⟩,Z1538,Z2264⟩,⟨⟨Z384,Z3437,Z384,Z384⟩,(R (R Z1174 u21 21) u55 55),Z1646,Z2477⟩,⟨⟨Z582,Z3656,Z582,Z582⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z1888,(R (R Z2863 u54 54) u55 55)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3182 u54 54) u61 61),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,(R (R (R Z4874 u38 38) u50 50) u114 114),Z791,Z791⟩,Z1453,(R u41 Z2172 41)⟩,⟨⟨(R (R Z271 u5 5) u38 38),Z3297,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,Z1010,Z1560,Z2369⟩,⟨⟨Z475,Z3510,Z475,Z475⟩,Z1204,Z1672,(R u115 (R u113 Z2615 113) 115)⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,Z1346,(R u101 Z2005 101),Z2946⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z813,(R (R Z5449 u50 50) u114 114),Z813,Z813⟩,(R (R Z1491 u21 21) u61 61),(R u105 Z2209 105)⟩,⟨⟨Z300,Z3330,Z300,Z300⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1581,Z2413⟩,⟨⟨(R Z507 u73 73),Z3555,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1220,(R (R Z1782 u97 97) u114 114),(R u115 Z2662 115)⟩,⟨⟨Z697,Z3827,Z697,Z697⟩,Z1384,(R (R Z2054 u38 38) u39 39),Z3005⟩⟩,⟨⟨⟨Z152,Z3259,Z152,Z152⟩,⟨Z883,(R Z5754 u38 38),Z883,Z883⟩,Z1519,Z2238⟩,⟨⟨Z346,Z3375,Z346,Z346⟩,Z1134,Z1607,Z2437⟩,⟨⟨Z543,Z3617,Z543,Z543⟩,Z1242,Z1838,(R u115 Z2818 115)⟩,⟨⟨Z747,Z3862,Z747,Z747⟩,Z1415,Z2076,(R u115 Z3045 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z779,(R (R (R Z4189 u39 39) u50 50) u114 114),Z779,Z779⟩,Z1441,(R u105 Z2145 105)⟩,⟨⟨Z182,Z3279,Z182,Z182⟩,⟨Z967,(R (R (R Z6124 u38 38) u50 50) u114 114),Z967,Z967⟩,Z1547,Z2268⟩,⟨⟨Z400,Z3445,Z400,Z400⟩,Z1189,Z1650,Z2483⟩,⟨⟨Z588,Z3690,Z588,Z588⟩,Z1316,(R u101 Z1951 101),Z2875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3192,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z795,(R Z5038 u38 38),Z795,Z795⟩,Z1457,(R u41 Z2182 41)⟩,⟨⟨Z286,Z3301,Z286,Z286⟩,Z1015,Z1564,Z2373⟩,⟨⟨Z479,Z3527,Z479,Z479⟩,Z1208,Z1676,Z2628⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z3758,(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1355,(R u101 Z2016 101),Z2965⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3233 u55 55) u61 61),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z817,(R (R (R Z5533 u39 39) u50 50) u114 114),Z817,Z817⟩,Z1501,Z2221⟩,⟨⟨Z317,Z3334,Z317,Z317⟩,Z1112,Z1589,Z2417⟩,⟨⟨Z512,Z3572,Z512,Z512⟩,Z1230,Z1815,Z2672⟩,⟨⟨Z719,Z3831,Z719,Z719⟩,Z1390,Z2064,(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨⟨Z156,Z3263,Z156,Z156⟩,⟨Z900,(R (R (R Z5840 u38 38) u50 50) u114 114),Z900,Z900⟩,Z1523,Z2242⟩,⟨⟨(R Z350 u69 69),Z3390,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1144,Z1611,Z2449⟩,⟨⟨Z547,Z3632,Z547,Z547⟩,Z1246,Z1856,Z2822⟩,⟨⟨Z755,Z3868,Z755,Z755⟩,Z1419,(R u41 Z2085 41),Z3059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z783,(R (R (R Z4433 u38 38) u50 50) u114 114),Z783,Z783⟩,Z1445,(R u105 Z2149 105)⟩,⟨⟨Z192,Z3283,Z192,Z192⟩,⟨(R u115 Z971 115),(R (R (R Z6150 u39 39) u50 50) u114 114),(R u115 Z971 115),(R u115 Z971 115)⟩,Z1552,Z2341⟩,⟨⟨Z404,Z3460,Z404,Z404⟩,Z1196,Z1659,Z2487⟩,⟨⟨Z597,Z3708,Z597,Z597⟩,Z1331,(R u101 Z1955 101),Z2884⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3203,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z805,(R Z5078 u39 39),Z805,Z805⟩,Z1461,(R u41 Z2186 41)⟩,⟨⟨Z290,Z3305,Z290,Z290⟩,Z1026,Z1573,(R Z2380 u109 109)⟩,⟨⟨Z499,Z3533,Z499,Z499⟩,Z1212,(R (R (R Z1756 u33 33) u38 38) u50 50),Z2648⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3762,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1359,Z2028,Z2985⟩⟩,⟨⟨⟨Z139,(R (R Z3237 u55 55) u61 61),Z139,Z139⟩,⟨Z821,(R Z5647 u38 38),Z821,Z821⟩,Z1505,Z2230⟩,⟨⟨Z332,Z3338,Z332,Z332⟩,(R (R Z1119 u21 21) u54 54),Z1599,Z2427⟩,⟨⟨Z520,Z3589,Z520,Z520⟩,Z1234,Z1819,Z2774⟩,⟨⟨Z723,Z3852,Z723,Z723⟩,Z1398,Z2068,Z3031⟩⟩,⟨⟨⟨Z160,Z3267,Z160,Z160⟩,⟨Z926,(R (R (R Z5984 u38 38) u50 50) u114 114),Z926,Z926⟩,Z1530,Z2256⟩,⟨⟨Z367,Z3395,Z367,Z367⟩,Z1148,Z1615,Z2456⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,Z1250,Z1861,(R u115 Z2832 115)⟩,⟨⟨Z759,Z3876,Z759,Z759⟩,Z1423,(R u41 Z2118 41),Z3067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p48802 ok48802)
