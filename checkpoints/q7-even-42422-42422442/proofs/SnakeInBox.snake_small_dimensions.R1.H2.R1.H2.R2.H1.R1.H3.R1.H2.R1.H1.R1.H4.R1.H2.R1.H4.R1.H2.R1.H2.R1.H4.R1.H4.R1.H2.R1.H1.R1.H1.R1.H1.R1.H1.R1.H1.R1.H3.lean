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
private def s39833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 57349) (lf 57349)) (lf 35736342732817) (lf 138001394393267) (lf 53332287234073)) (node (node (lf 110510650499207) (lf 3490077) (lf 110510650499207) (lf 110510650499207)) (lf 31339370061861) (lf 106115691405487) (lf 106390194929471084095537232)) (node (node (lf 97317584773263) (lf 3375457) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688745) (lf 113263121064070) (lf 139654084812974)) (node (node (lf 84628054252196339615170568) (lf 13691584552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93694038668630720082395158) (lf 132506252353681) (lf 9445854497302812360920))) (node (node (node (lf 10000343173) (lf 141304224751841) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 35738222026797) (lf 136904298930329)) (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (lf 8560118009301034107016) (lf 1581121) (lf 9445746397716005191840)) (node (node (lf 29139004465157) (lf 3506545) (lf 29139004465157) (lf 29139004465157)) (lf 97318524526737) (lf 8560262138234951729288) (lf 8892402629997261095088)) (node (node (lf 12483526811) (lf 13825949754) (lf 12483526811) (lf 12483526811)) (lf 31339772813337) (lf 5704818709) (lf 14020102025498824769596))) (node (node (node (lf 4764917767) (lf 3457285) (lf 4764917767) (lf 4764917767)) (lf 1351717) (lf 106115557187765) (lf 139103322218653)) (node (node (lf 918820095555379332) (lf 3408193) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390243469) (lf 141300197695665) (lf 66528037642313)) (node (node (lf 954848893111279748) (lf 3416479) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030800529) (lf 14027448519) (lf 136905641074869)) (node (node (lf 8117414157133615939724) (lf 14362984534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 66524816023577) (lf 6376054855) (lf 1720445434923302974))) (node (node (node (lf 22541129293831) (lf 3490065) (lf 22541129293831) (lf 22541129293831)) (lf 1368103) (lf 139100905971869) (lf 140202833862871)) (node (node (lf 113810124972175) (lf 3408201) (lf 113810124972175) (lf 113810124972175)) (lf 105015105904807) (lf 14295834821) (lf 1117024664621220008)) (node (node (lf 100615985504407) (lf 927837190413991952) (lf 100615985504407) (lf 100615985504407)) (lf 93091568007182266614972436) (lf 1513271053890756624) (lf 136356019486902)) (node (lf 8191210140627843072142) (lf 136901614280873) (lf 16577650839) (lf 2105473)))) (node (node (node (node (lf 872488965) (lf 70926084087873) (lf 872488965) (lf 872488965)) (lf 53328528744465) (lf 105015911276715) (lf 136904298930391)) (node (node (lf 84122371432581) (lf 3326247) (lf 84122371432581) (lf 84122371432581)) (lf 89464347790445215167578120) (lf 106115691372703) (lf 106390194929471083827036192)) (node (node (lf 7674566190327676371080) (lf 3490145) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 44535120453701) (lf 70926083956785)) (node (node (lf 101715631349909) (lf 13825835052) (lf 101715631349909) (lf 101715631349909)) (lf 135802102669479) (lf 712789) (lf 9445854497302006923448))) (node (node (node (lf 11074117765) (lf 141304224555201) (lf 11074117765) (lf 11074117765)) (lf 106113677893777) (lf 68723570860085) (lf 68725987057749)) (node (node (lf 24740957888517) (lf 3506479) (lf 24740957888517) (lf 24740957888517)) (lf 12483674283) (lf 96718788228421268288241712) (lf 1941737)) (node (node (lf 10182981059645553156100) (lf 3252619) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 132503030849705) (lf 1687756) (lf 2007157)) (node (node (lf 85835946946058649289785356) (lf 13691846728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524816023607) (lf 14564368581) (lf 141304224653533))) (node (node (node (lf 10134560903) (lf 3522821) (lf 10134560903) (lf 10134560903)) (lf 29140078338053) (lf 103916399665325) (lf 139103053652125)) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (lf 8707655931444491223180) (lf 9445602264933595545776) (lf 1621361844068098088)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 14966972615) (lf 16443416757)) (node (node (lf 34636696870927) (lf 16107815024) (lf 34636696870927) (lf 34636696870927)) (lf 101717107974297) (lf 5839052823) (lf 141304358953151))) (node (node (node (lf 40134925950983) (lf 3326231) (lf 40134925950983) (lf 40134925950983)) (lf 30239724199943) (lf 35738356244527) (lf 140202833862815)) (node (node (lf 113811198697607) (lf 3178833) (lf 113811198697607) (lf 113811198697607)) (lf 7010555477762724118670) (lf 117111747289221) (lf 139104396091597)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 134702591025301) (lf 132506252353743) (lf 70926621122617)) (node (lf 18144022470673) (lf 136902151184537) (lf 66526963769431) (lf 70927023841345)))) (node (node (node (node (lf 1409392645) (lf 141304359002305) (lf 1409392645) (lf 1409392645)) (lf 88521357631633) (lf 138001260109995) (lf 136903762043033)) (node (node (lf 110511187370117) (lf 3457321) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289447) (lf 140200686117023) (lf 141302345474257)) (node (node (lf 7674638256168252833928) (lf 3211625) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 99135164195684672269221896) (lf 1657395039200477232)) (node (node (lf 7969822190145161576596) (lf 1080977171944439854) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7010591510958326464662) (lf 6241853525) (lf 16913490106))) (node (node (node (lf 7231862348606289805445) (lf 141303419248833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863905425) (lf 68723839311925) (lf 1567320846489067604)) (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (lf 33538124849165) (lf 96718788228420168508112928) (lf 2007277)) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 14027432077) (lf 68727329169461)) (node (node (lf 85837127663781805736230924) (lf 14228750420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953542185) (lf 14832803989) (lf 9445872513899808129212))) (node (node (node (lf 11208351879) (lf 3457287) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 106115557138605) (lf 1135028616360984732)) (node (node (lf 25840603750407) (lf 3227973) (lf 25840603750407) (lf 25840603750407)) (lf 34637904994343) (lf 9445602263833815416992) (lf 16175145129)) (node (node (lf 30238247673863) (lf 3441023) (lf 30238247673863) (lf 30238247673863)) (lf 12215287987) (lf 14966972559) (lf 69827109511223)) (node (lf 52231030431767) (lf 136902151184567) (lf 14564384967) (lf 140204578889967))) (node (node (node (lf 22541666164741) (lf 3473689) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 69823350956087) (lf 140202699514015)) (node (node (lf 927837191354310790) (lf 3490133) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959233624260750) (lf 1630279) (lf 15906480301)) (node (node (lf 118209782145159) (lf 13691486236) (lf 118209782145159) (lf 118209782145159)) (lf 9002857884217955877012) (lf 132505178579145) (lf 113643749955258445950943288)) (node (lf 35736342749209) (lf 9150449853405433594008) (lf 66526426882073) (lf 70927023743073)))) (node (node (node (node (lf 4630683653) (lf 141304358904033) (lf 4630683653) (lf 4630683653)) (lf 106113677910169) (lf 9224227824150620029082) (lf 136903762026697)) (node (node (lf 110512261177481) (lf 3391789) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123428) (lf 105015642808479) (lf 141302345441441)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 99135754527527676485861384) (lf 141303419347121)) (node (node (lf 1269787) (lf 1080977172347093044) (lf 1269787) (lf 1269787)) (lf 9076653868811560468630) (lf 6241820741) (lf 1711438235534524476))) (node (node (node (lf 1543626759) (lf 3391749) (lf 1543626759) (lf 1543626759)) (lf 8264866511433774596240) (lf 33538661785629) (lf 139103322218709)) (node (node (lf 112710479093893) (lf 3359035) (lf 112710479093893) (lf 112710479093893)) (lf 1351112876781576204) (lf 141300197744801) (lf 2007205)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607917) (lf 15906611405) (lf 139104933028053)) (node (node (lf 121506840682645) (lf 16644669560) (lf 121506840682645) (lf 121506840682645)) (lf 66524279119913) (lf 6376071255) (lf 69826975096895))) (node (node (node (lf 13356032135) (lf 3375377) (lf 13356032135) (lf 13356032135)) (lf 12148121765) (lf 139101174472877) (lf 69825498701855)) (node (node (lf 87420906365063) (lf 3227975) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899384334) (lf 178126521409540) (lf 136905372803273)) (node (node (lf 47830836371463) (lf 13825507332) (lf 47830836371463) (lf 47830836371463)) (lf 64324987297813) (lf 62128917192777) (lf 136905775308983)) (node (lf 7010483411371519295630) (lf 106115288703145) (lf 16577716439) (lf 9445881521099733975230))) (node (node (node (lf 40133852274697) (lf 3244315) (lf 40133852274697) (lf 40133852274697)) (lf 100066833784966) (lf 34638307647519) (lf 1144037465621381278)) (node (node (lf 82209907429028706310520840) (lf 3244381) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941189365777) (lf 113812943986823) (lf 140203907735727)) (node (node (lf 1253401) (lf 13825720350) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 132505178579089) (lf 113643749955257345633878072)) (node (lf 53330676293663) (lf 1414163272303001626) (lf 66526426865737) (lf 70926889590881))))) (node (node (node (node (node (lf 1106053) (lf 70926621089889) (lf 1106053) (lf 1106053)) (lf 53328528777233) (lf 103916399583387) (lf 66526963769369)) (node (node (lf 92919001325703) (lf 3522845) (lf 92919001325703) (lf 92919001325703)) (lf 57727649128485) (lf 106115691405471) (lf 106389051217826615441096736)) (node (node (lf 97317584773257) (lf 3408225) (lf 97317584773257) (lf 97317584773257)) (lf 35737416622097) (lf 117661167575174) (lf 131957436039342)) (node (node (lf 84628054252200188107210760) (lf 13825802280) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407757334) (lf 8855446076609906966728) (lf 9445854497302812360888))) (node (node (node (lf 11074084997) (lf 141304224751809) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 68723839311931) (lf 9150593986187843141784)) (node (node (lf 15944059559941) (lf 3408175) (lf 15944059559941) (lf 15944059559941)) (lf 102816082665643) (lf 70922862583841) (lf 9445746397716005126304)) (node (node (lf 46731190509573) (lf 3539313) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849709) (lf 8560262142083443769480) (lf 9445818464107209818288)) (node (node (lf 12483543195) (lf 13691781184) (lf 12483543195) (lf 12483543195)) (lf 66524279136309) (lf 7852433429) (lf 139105067180253))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 29140078370853) (lf 106115557187757) (lf 139103053717709)) (node (node (lf 918828891648401540) (lf 3440961) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577741) (lf 141300197695649) (lf 66528037642281)) (node (node (lf 954862087519273109) (lf 3441021) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607889) (lf 14966989007) (lf 16980549845)) (node (node (lf 8117414155484147122316) (lf 1080981572138434646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 66524279021593) (lf 7986733143) (lf 14093889002893308837950))) (node (node (node (lf 40133315338247) (lf 3522833) (lf 40133315338247) (lf 40133315338247)) (lf 30239724216359) (lf 139100905906333) (lf 123710025162911)) (node (node (lf 113811198713999) (lf 3424585) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 117111478853765) (lf 16980517101)) (node (node (lf 118208171548823) (lf 13691387920) (lf 118208171548823) (lf 118208171548823)) (lf 93091568025198314593222676) (lf 123709085573321) (lf 139654554370230)) (node (lf 8191210140077751713934) (lf 136901614280857) (lf 9076798002144061472918) (lf 70927023841401)))) (node (node (node (node (lf 1409359877) (lf 141304359002361) (lf 1409359877) (lf 1409359877)) (lf 53330676293657) (lf 138001528610995) (lf 123709622509721)) (node (node (lf 92918464454789) (lf 3375401) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826474012186542088) (lf 140200686117047) (lf 106390194929469984315408416)) (node (node (lf 7674638247921714299016) (lf 3514795) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 57729796874311) (lf 1657395039200673872)) (node (node (lf 119309428072601) (lf 1080977171810222124) (lf 119309428072601) (lf 119309428072601)) (lf 135802102669463) (lf 1761493) (lf 9445854496202495295672))) (node (node (node (lf 11074183301) (lf 141303956250849) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 33539064438813) (lf 53332555767837)) (node (node (lf 86321394720901) (lf 3522863) (lf 86321394720901) (lf 86321394720901)) (lf 33538393350181) (lf 96718788228421268288241696) (lf 2007273)) (node (node (lf 86321931657349) (lf 3375481) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783057) (lf 14027432133) (lf 68727597867093)) (node (node (lf 85837127537679366701088780) (lf 13826064456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 31339772715033) (lf 16443449557) (lf 141304224653501))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (lf 99517413531813) (lf 103916399665309) (lf 1008927826794610844)) (node (node (lf 17043571204103) (lf 3547567) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 9445602264933595545760) (lf 1621357445551554600)) (node (node (lf 17044108140551) (lf 3359103) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 16040714439) (lf 1135043461982617780)) (node (node (lf 52228882915343) (lf 16644685944) (lf 52228882915343) (lf 52228882915343)) (lf 136901614297269) (lf 7986667543) (lf 141304358887647))) (node (node (node (lf 13745036271621) (lf 3375385) (lf 13745036271621) (lf 13745036271621)) (lf 1324087980348203014) (lf 69823350956091) (lf 140202699579599)) (node (node (lf 113811198828687) (lf 3391829) (lf 113811198828687) (lf 113811198828687)) (lf 8781442908838841073806) (lf 13758931077) (lf 132507057627309)) (node (node (lf 100615985488007) (lf 13691453464) (lf 100615985488007) (lf 100615985488007)) (lf 9002857885867424759972) (lf 123709085573265) (lf 66528306077753)) (node (lf 35736342749213) (lf 136901614182553) (lf 53332287348761) (lf 70927023808625)))) (node (node (node (node (lf 2483134469) (lf 141304358969585) (lf 2483134469) (lf 2483134469)) (lf 106113677910173) (lf 138001260109979) (lf 123709622493385)) (node (node (lf 110512261111941) (lf 3506473) (lf 110512261111941) (lf 110512261111941)) (lf 101716705222821) (lf 140200551866551) (lf 123709890896033)) (node (node (lf 1220629) (lf 3309929) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 99135754491495030974873608) (lf 13577380161131920359472)) (node (node (lf 7969822186296669536392) (lf 927841590876487732) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651925142) (lf 5973385285) (lf 17047707834))) (node (node (node (lf 1006706695) (lf 9482770506747171700928) (lf 1006706695) (lf 1006706695)) (lf 123708011454617) (lf 35738221912093) (lf 1567305453124878364)) (node (node (lf 112710479126669) (lf 3359031) (lf 112710479126669) (lf 112710479126669)) (lf 11068316686594672459788) (lf 106115691389105) (lf 1941701)) (node (node (lf 117108257235077) (lf 3473785) (lf 117108257235077) (lf 117108257235077)) (lf 97318390276241) (lf 14832738501) (lf 1675407239156768852)) (node (node (lf 88521223397525) (lf 14362968150) (lf 88521223397525) (lf 88521223397525)) (lf 35737953542169) (lf 16443416725) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3490055) (lf 13355835527) (lf 13355835527)) (lf 12148088997) (lf 106115557138589) (lf 1826911)) (node (node (lf 1215988393138315270) (lf 3260741) (lf 1215988393138315270) (lf 1215988393138315270)) (lf 26941189316623) (lf 1613893) (lf 16712016073)) (node (node (lf 47830433718279) (lf 3506559) (lf 47830433718279) (lf 47830433718279)) (lf 12483723443) (lf 16040714383) (lf 66528440148023)) (node (lf 86441664369572614550765582) (lf 101717107875993) (lf 16577667287) (lf 140204578824383))) (node (node (node (lf 40133852209157) (lf 3490073) (lf 40133852209157) (lf 40133852209157)) (lf 100617059360903) (lf 35738356146207) (lf 1144037465621446862)) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 47833655336967) (lf 139104127393965)) (node (node (lf 963870386419859607) (lf 13825703964) (lf 963870386419859607) (lf 963870386419859607)) (lf 9002857885867424645268) (lf 114912724066449) (lf 113643749955258445950812216)) (node (lf 53328528793625) (lf 9150449853405433495704) (lf 53332287332425) (lf 70927023743041)))) (node (node (node (node (lf 4630814725) (lf 141304358904001) (lf 4630814725) (lf 4630814725)) (lf 123705863954585) (lf 9224218816401005428890) (lf 119311307448473)) (node (node (lf 110512261243017) (lf 3440941) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 140200551833775) (lf 141302345375905)) (node (node (lf 29138736029701) (lf 3441009) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446929) (lf 8560262142083443769540) (lf 141303419117745)) (node (node (lf 32437673631771) (lf 13691699254) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 7852499029) (lf 14020102025498824769596))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (lf 8265006124671624773784) (lf 68723570810925) (lf 123709890928797)) (node (node (lf 112711552835717) (lf 3391803) (lf 112711552835717) (lf 112711552835717)) (lf 1351112876580175884) (lf 106115557105825) (lf 1613989)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833297) (lf 14832738445) (lf 139104933028021)) (node (node (lf 121506572181645) (lf 16913105020) (lf 121506572181645) (lf 121506572181645)) (lf 66524279119897) (lf 5973401671) (lf 1720445434923499614))) (node (node (node (lf 7305658333200028598407) (lf 3408145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185285) (lf 139101174472861) (lf 69825364418591)) (node (node (lf 96216999387271) (lf 3260743) (lf 96216999387271) (lf 96216999387271)) (lf 1360121175547961358) (lf 117111747322053) (lf 136905372803241)) (node (node (lf 47832447049751) (lf 13691305990) (lf 47832447049751) (lf 47832447049751)) (lf 93089501971846011145191444) (lf 53331750363153) (lf 140204310192311)) (node (lf 8191075032088930599054) (lf 106115288703129) (lf 14967038103) (lf 9445881521099197104318))) (node (node (node (lf 40134926016521) (lf 3391773) (lf 40134926016521) (lf 40134926016521)) (lf 100067236438150) (lf 69823216672799) (lf 1144036915261587614)) (node (node (lf 82209907429036952849072140) (lf 3244383) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688749) (lf 118210990497927) (lf 132507191861423)) (node (node (lf 84626873552489231146975240) (lf 927840490559537192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 65425170161715) (lf 132506252353737) (lf 141303956299961)) (node (lf 18143888220177) (lf 105016045559987) (lf 48933972287513) (lf 70926889590849))))) (node (node (node (node (node (lf 1097860) (lf 70926621089857) (lf 1097860) (lf 1097860)) (lf 53330676293661) (lf 138001394393259) (lf 66526426767385)) (node (node (lf 110511187370119) (lf 3359007) (lf 110511187370119) (lf 110511187370119)) (lf 89462576903014139050622984) (lf 140200686117051) (lf 106390194929471084095537184)) (node (node (lf 114910844690577) (lf 3440993) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446959) (lf 117661570228358) (lf 139654017433774)) (node (node (lf 84628054252200188107194376) (lf 131952670539816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015777091751) (lf 8855446076609906933904) (lf 9445854497302812229816))) (node (node (node (lf 13221568645) (lf 141304224686305) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 33539064504365) (lf 9150593986187708924056)) (node (node (lf 24740152582149) (lf 3440943) (lf 24740152582149) (lf 24740152582149)) (lf 11678351531) (lf 70922862567481) (lf 9445746397715736690848)) (node (node (lf 46732801187861) (lf 3277173) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 8560262142083443753096) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 1008919579114340416) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 102762974726248130400518164) (lf 139105067049149))) (node (node (node (lf 79187223900077411688054791) (lf 3490053) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 24741763391493) (lf 106115557187741) (lf 121510330736797)) (node (node (lf 918828892453732493) (lf 3473729) (lf 918828892453732493) (lf 918828892453732493)) (lf 6936768500368374268044) (lf 141300197630113) (lf 62129453998121)) (node (node (lf 954862087250813060) (lf 3473789) (lf 954862087250813060) (lf 954862087250813060)) (lf 7084346957107568115856) (lf 16040730831) (lf 16980549813)) (node (node (lf 8117414157133615890572) (lf 15034073184) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288719541) (lf 6376054807) (lf 141304358953199))) (node (node (node (lf 22541666164743) (lf 3227925) (lf 22541666164743) (lf 22541666164743)) (lf 25841275035655) (lf 9298023808194401632412) (lf 140202833862863)) (node (node (lf 96217938911367) (lf 3457353) (lf 96217938911367) (lf 96217938911367)) (lf 131404458746027) (lf 13490495621) (lf 16175177933)) (node (node (lf 100615582834823) (lf 13825605648) (lf 100615582834823) (lf 100615582834823)) (lf 103916265447589) (lf 132505178595529) (lf 2039929)) (node (lf 1318945) (lf 106115288604825) (lf 1777753) (lf 70927023841393)))) (node (node (node (node (lf 2483101701) (lf 141304359002353) (lf 2483101701) (lf 2483101701)) (lf 53330676293649) (lf 138001528610987) (lf 136903762043081)) (node (node (lf 110510650499205) (lf 3408169) (lf 110510650499205) (lf 110510650499205)) (lf 89464347826477860678582280) (lf 106115691307167) (lf 141302345490641)) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 57729796874309) (lf 1657395039200673840)) (node (node (lf 6789122479188201341064) (lf 13691633710) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135801968418983) (lf 1753300) (lf 140204713140411))) (node (node (node (lf 13221666949) (lf 141303956250817) (lf 13221666949) (lf 13221666949)) (lf 123708011454621) (lf 35738221977645) (lf 68725987057693)) (node (node (lf 95117487743109) (lf 3375413) (lf 95117487743109) (lf 95117487743109)) (lf 26941055082509) (lf 96718788228421268288176160) (lf 1908933)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 14832771277) (lf 68727597867061)) (node (node (lf 85837127663781805736280084) (lf 1080977173689270344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136297) (lf 14564368533) (lf 9445872513900345131228))) (node (node (node (lf 13355786375) (lf 3358983) (lf 13355786375) (lf 13355786375)) (lf 95119098552453) (lf 139100906021037) (lf 1135030266232471708)) (node (node (lf 25839664226311) (lf 3178821) (lf 25839664226311) (lf 25839664226311)) (lf 8707709974640019669132) (lf 9445602264933595480224) (lf 16712081641)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 32439284441139) (lf 13893165199) (lf 2023543)) (node (node (lf 52231030431771) (lf 16913121404) (lf 52231030431771) (lf 52231030431771)) (lf 106115288719529) (lf 103367511432038939215052822) (lf 141304358887615))) (node (node (node (lf 22541129293829) (lf 3408153) (lf 22541129293829) (lf 22541129293829)) (lf 100617059377319) (lf 35738356211759) (lf 122609976598687)) (node (node (lf 927837190414786694) (lf 3424597) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715651726) (lf 14295801989) (lf 16980484301)) (node (node (lf 118208171532423) (lf 13825671192) (lf 118208171532423) (lf 118208171532423)) (lf 9002857885867424759956) (lf 132505178595473) (lf 70926621024313)) (node (lf 53328528793629) (lf 7084382990303170461848) (lf 66526426882121) (lf 70927023808609)))) (node (node (node (node (lf 4630618117) (lf 141304358969569) (lf 4630618117) (lf 4630618117)) (lf 123705863954589) (lf 138001260044443) (lf 136904298930389)) (node (node (lf 92919001391241) (lf 3522857) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222793) (lf 105015911243935) (lf 141302345474209)) (node (node (lf 15944596496389) (lf 3285391) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 99135754527523827993837576) (lf 13577380161131920359472)) (node (node (lf 7969822190145161576584) (lf 13691682868) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076626847213796245654) (lf 7852466261) (lf 68727329235005))) (node (node (node (lf 2617319431) (lf 9482770506747171569856) (lf 2617319431) (lf 2617319431)) (lf 123708011454609) (lf 68723839311917) (lf 1567320846287667228)) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (lf 1351112876781576228) (lf 141300197744825) (lf 1941669)) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 15906480325) (lf 1675407238955171892)) (node (node (lf 121506572230797) (lf 15034056800) (lf 121506572230797) (lf 121506572230797)) (lf 66524816023605) (lf 9003002018649834291348) (lf 9445872510601273245884))) (node (node (node (lf 11208417415) (lf 3162383) (lf 11208417415) (lf 11208417415)) (lf 11342749829) (lf 139101174472885) (lf 69825498701911)) (node (node (lf 1215997190170869775) (lf 3293509) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 34637770711055) (lf 46734143692805) (lf 16712016041)) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (lf 12483739827) (lf 8781650092566125265038) (lf 140204444672215)) (node (lf 105014166282383) (lf 136901614297257) (lf 14564384919) (lf 140204310388927))) (node (node (node (lf 40134925950981) (lf 3522841) (lf 40134925950981) (lf 40134925950981)) (lf 100067236446375) (lf 69823350956079) (lf 1008928926440472734)) (node (node (lf 82208726765350394861289480) (lf 3359063) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 26941189365801) (lf 179226167271430) (lf 1135039063399170220)) (node (node (lf 963870386017198214) (lf 1080977170736480284) (lf 963870386017198214) (lf 963870386017198214)) (lf 34638441930775) (lf 132506252353741) (lf 113643491687329514818043960)) (node (lf 35736342749201) (lf 1414164371881812018) (lf 66526963769429) (lf 70927023611969)))) (node (node (node (node (lf 78582687194285503361908741) (lf 141304358772929) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910161) (lf 1548349) (lf 136903762026649)) (node (node (lf 7379454317793767399558) (lf 3457325) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8560118005452542083208) (lf 140200551833759) (lf 9445746397716005191888)) (node (node (lf 46730922074117) (lf 3457393) (lf 46730922074117) (lf 46730922074117)) (lf 97318524526761) (lf 7969930299079227113608) (lf 9445818464107210014928)) (node (node (lf 155033153011739) (lf 13825916982) (lf 155033153011739) (lf 155033153011739)) (lf 35737953558581) (lf 6241820693) (lf 1711438235534327868))) (node (node (node (lf 4764852231) (lf 3424517) (lf 4764852231) (lf 4764852231)) (lf 8265006124671624773776) (lf 68723570810909) (lf 139103322218701)) (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (lf 11068316686594672459788) (lf 141300197728417) (lf 1099008067021340836)) (node (node (lf 117110136283269) (lf 3375485) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 15906480269) (lf 16712114389)) (node (node (lf 8117288054694580748428) (lf 17047322750) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35737953443865) (lf 7986683991) (lf 1720445434923499582))) (node (node (node (lf 1122313) (lf 3440913) (lf 1122313) (lf 1122313)) (lf 12148056197) (lf 103915996946589) (lf 1576329145188270110)) (node (node (lf 113809185431687) (lf 3342663) (lf 113809185431687) (lf 113809185431687)) (lf 105015240155279) (lf 13758963909) (lf 132506789159081)) (node (node (lf 10256777044239291965446) (lf 13825523718) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 93091568025198314593337380) (lf 62127843385361) (lf 139654621749462)) (node (lf 8191210140627843104918) (lf 136902151184565) (lf 16577650887) (lf 9445881518900173848766))) (node (node (node (lf 84122371432583) (lf 3440925) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 69823216607263) (lf 1843297)) (node (node (lf 82209907429036952849072136) (lf 3277151) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622121) (lf 118211393151111) (lf 140203773255855)) (node (node (lf 84628054144109948558278664) (lf 927841590071181352) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 65425170161687) (lf 123709085524113) (lf 141303956185273)) (node (lf 35736342732825) (lf 103916399648939) (lf 66526426865689) (lf 70926889525345))))) (node (node (node (node (node (lf 1089541) (lf 70926620958785) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 138001394393243) (lf 123709622509769)) (node (node (lf 110512261111943) (lf 3408159) (lf 110512261111943) (lf 110512261111943)) (lf 89464347826477860678582308) (lf 106115691372719) (lf 106390194929471084095471648)) (node (node (lf 6493974569610265067656) (lf 3473761) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688721) (lf 1646665) (lf 1974385)) (node (node (lf 101715631349911) (lf 13691617324) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 8855446076609772716176) (lf 9187586568371679461560))) (node (node (node (lf 10000375941) (lf 141304224686273) (lf 10000375941) (lf 10000375941)) (lf 123705863938201) (lf 33539064504349) (lf 1810525)) (node (node (lf 24740957921293) (lf 3457327) (lf 24740957921293) (lf 24740957921293)) (lf 12483657899) (lf 96716463925156082222497824) (lf 9445746396616225063072)) (node (node (lf 46732801122309) (lf 3309941) (lf 46732801122309) (lf 46732801122309)) (lf 97318524493969) (lf 1695949) (lf 9445818463007429755056)) (node (node (lf 51129237020685) (lf 13825998912) (lf 51129237020685) (lf 51129237020685)) (lf 35737953558553) (lf 14832836821) (lf 141304224719069))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (lf 29139809902597) (lf 139101174472891) (lf 139103053717661)) (node (node (lf 918828892453707908) (lf 3506497) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486564) (lf 7121298999747529801888) (lf 66527500509225)) (node (node (lf 954862087519248516) (lf 3506557) (lf 954862087519248516) (lf 954862087519248516)) (lf 8855301943827497320616) (lf 14027448463) (lf 139104664330421)) (node (node (lf 1302559) (lf 1080987069696573536) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 7986667591) (lf 141304358953183))) (node (node (node (lf 40133852209159) (lf 3277077) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 1564735) (lf 123710025097375)) (node (node (lf 113810124955783) (lf 3490121) (lf 113810124955783) (lf 113810124955783)) (lf 131404458746023) (lf 14295867589) (lf 16175177901)) (node (node (lf 118207768879239) (lf 1080977169931173904) (lf 118207768879239) (lf 118207768879239)) (lf 101716973625493) (lf 114912858284177) (lf 70926621122665)) (node (lf 18144022470681) (lf 136902151184553) (lf 53332287348809) (lf 70927023841377)))) (node (node (node (node (lf 4630585349) (lf 141304359002337) (lf 4630585349) (lf 4630585349)) (lf 88521357631641) (lf 102816351084699) (lf 119311441666201)) (node (node (lf 92919001325701) (lf 3424553) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678565896) (lf 140200686117039) (lf 141302345490593)) (node (node (lf 7674638256168252850312) (lf 3178857) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 99135754527527676485877828) (lf 1657386792259289136)) (node (node (lf 7969714099905612644488) (lf 13825851438) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322647) (lf 1744981) (lf 17047716091))) (node (node (node (lf 13221798021) (lf 141303956119745) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 35738221977629) (lf 68725718556701)) (node (node (lf 112709673787525) (lf 3391797) (lf 112709673787525) (lf 112709673787525)) (lf 33538393350157) (lf 96718788228421268019740704) (lf 1908901)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849681) (lf 15906513101) (lf 66528305913909)) (node (node (lf 85837127663781805736280076) (lf 1687756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136281) (lf 16443482325) (lf 9445872513900345131196))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (lf 11611218085) (lf 139100906021021) (lf 1135030266232406172)) (node (node (lf 25840603766799) (lf 3195205) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488437388) (lf 9445602264933327044768) (lf 16175145161)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 102816619602099) (lf 16040845519) (lf 69827109511255)) (node (node (lf 52228882882575) (lf 17047339134) (lf 52228882882575) (lf 52228882882575)) (lf 106115288719513) (lf 14967054551) (lf 141304358756543))) (node (node (node (lf 40133315338245) (lf 3424537) (lf 40133315338245) (lf 40133315338245)) (lf 96218610196615) (lf 35738356211743) (lf 140202699579551)) (node (node (lf 927837191354318991) (lf 3473749) (lf 927837191354318991) (lf 927837191354318991)) (lf 8781505959783715618958) (lf 954875284611965060) (lf 16980484269)) (node (node (lf 118209782210711) (lf 927828395126145052) (lf 118209782210711) (lf 118209782210711)) (lf 9002839869819446395028) (lf 123709085556937) (lf 113643749955258445950943320)) (node (lf 18144022437905) (lf 9150449853405433594024) (lf 48934106505241) (lf 70927023808577)))) (node (node (node (node (lf 2483200005) (lf 141304358969537) (lf 2483200005) (lf 2483200005)) (lf 88521357598865) (lf 9224227824150620029098) (lf 123709622493337)) (node (node (lf 110511187435657) (lf 3375405) (lf 110511187435657) (lf 110511187435657)) (lf 6789194545579406164104) (lf 140200551866543) (lf 123709622460577)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 99135754527527676485877768) (lf 141303419363505)) (node (node (lf 7969822190145161560200) (lf 13825900596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651826838) (lf 5973385237) (lf 1711438235534524508))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (lf 7084274890716363292816) (lf 68723839311901) (lf 123709890928845)) (node (node (lf 95118293049477) (lf 3506487) (lf 95118293049477) (lf 95118293049477)) (lf 1351106279510409228) (lf 141300197744817) (lf 2007237)) (node (node (lf 99516339626117) (lf 3539321) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 13758931085) (lf 16980582645)) (node (node (lf 103914654638229) (lf 16107798640) (lf 103914654638229) (lf 103914654638229)) (lf 31339638497305) (lf 1761367) (lf 2089087))) (node (node (node (lf 13355901063) (lf 3326223) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 106115557073053) (lf 53332690001951)) (node (node (lf 1215997190170861574) (lf 3162439) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1360121175547961382) (lf 178126521434181) (lf 15638012073)) (node (node (lf 30238650327047) (lf 13691289604) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 1712209) (lf 140204444672183)) (node (lf 122608365609119) (lf 136901614297241) (lf 14967038151) (lf 9445881521099734106334))) (node (node (node (lf 22541666230281) (lf 3162395) (lf 22541666230281) (lf 22541666230281)) (lf 95668787273862) (lf 69823350956063) (lf 1144037465621446814)) (node (node (lf 82209907356971112272592904) (lf 3424599) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416622125) (lf 118211393167559) (lf 140203907735759)) (node (node (lf 963870386419851398) (lf 13691502622) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339772698647) (lf 123709085556881) (lf 113643749955258445145505848)) (node (lf 53328528793617) (lf 11584834534455804051482) (lf 53332287332377) (lf 70926889590897)))) (node (node (node (node (lf 9463472261) (lf 141304224751857) (lf 9463472261) (lf 9463472261)) (lf 123705863954577) (lf 35738222026805) (lf 136904298930377)) (node (node (lf 7379454317793767399556) (lf 3506477) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8560118009301034123400) (lf 140200551768223) (lf 8302034753247350751392)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 8560226109437932765320) (lf 9445818464107210014896)) (node (node (lf 102815008792731) (lf 13691732026) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 7852433477) (lf 1711436585662906428))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 8265006124671490523280) (lf 68723570745373) (lf 123709890863261)) (node (node (lf 774704907479523460) (lf 3375425) (lf 774704907479523460) (lf 774704907479523460)) (lf 130303739125901) (lf 106115288670369) (lf 1908841)) (node (node (lf 810733705035423876) (lf 3391869) (lf 810733705035423876) (lf 810733705035423876)) (lf 132504104607913) (lf 8707854109071898083468) (lf 16712114357)) (node (node (lf 8117414157133615939732) (lf 14228766804) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 5973401623) (lf 14093889002893308837950))) (node (node (node (lf 13745036271623) (lf 3457297) (lf 13745036271623) (lf 13745036271623)) (lf 810742502202318980) (lf 139100905971885) (lf 123710025162959)) (node (node (lf 96217938927759) (lf 3375433) (lf 96217938927759) (lf 96217938927759)) (lf 131404458762415) (lf 112713432342661) (lf 136904835670185)) (node (node (lf 87421443301511) (lf 1080977169260085254) (lf 87421443301511) (lf 87421443301511)) (lf 93091568025198314593337364) (lf 62128917192721) (lf 139654621749430)) (node (lf 8191210140627843104910) (lf 101716973658265) (lf 14430036119) (lf 9408965512754617893054))) (node (node (node (lf 92918464454791) (lf 3473693) (lf 92918464454791) (lf 92918464454791)) (lf 57728185999399) (lf 106115691405495) (lf 70925010313297)) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941189333009) (lf 117661570236615) (lf 139654084813006)) (node (node (lf 84628054252200188107210772) (lf 927847087629402152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 65424633159703) (lf 132505178546321) (lf 141303956054201)) (node (lf 53328528777241) (lf 103916399648923) (lf 66526963769417) (lf 70926889525313))))))
set_option maxRecDepth 524288 in
private def p39833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fa5efc5670ae614a25eec56b0aee14a25edc53702112f660c685ad03292f5e24682ee97ab1b9c3904bd38eee170c3444bd18ce21bf42aa4bcf843a2e625e6c21f021d2f2e40b878a979329ac3524bc788fe0d4a5e2c0b314812f0e390872710361c125dfc0b515df0d0c2bc81108cf32bbc33c4bbd816a2ef229ac5730a7a14d45df810a978315cc520810f0a6e2efe029851e977b0cdc5204ab181b60cac5588531021d2eee192826f053d2ee65a6877895330fac54c4bb78a5614825dac7550bc52ece08580b304752ec639f878a975f02cc0844bad816a14fa5d5c63f0a7d2ea605a833302152e9e5a68a28974b2bcc16d4ba386820a7a5d0c83f10dd2e7e2b3852295232d145484b9d904e1c9a5cdca1b0d112e661a1856d021d2e5e1638b9588120d525c9c26f052d2e4635d851e971f14ec2da4b7d800602bc1178b7c971b1bac29f4b8b87d6064a5c4c7550f112e1e0848111065e03c25c2c63f15112e0e39c85b4970305a40c94a25944a1de25bfc487072d2df60848111065603c25bdca37056d2de65b582b696ef1bec3924b7590462dce39b878a96e329c42574b6f885a0aca5b6c6530aa922164428901929a24025b5c89916d3250448c4b67941e12c2159c4b1141e0aca5b1c83f16c52d9641886a491130b64450888a906f20dc4444b63925e1de25b0cad111312d7e2cc868a96bb24c444d4b4f86522d3a5adc8190e092d6641d88eb0b492d5e059810a96ab043c298810696a709c414e4b51864e2d3e137829a969b212c49b4b4b8c821ed25a4c0dd067a2d1e11a856b021d2d16308861d0b192d0e1f581949683198434e4b3f8a3e14942e88504967b10cc15c4881908e220259dc3410e4d2ce6193826d05352cde05782310aee0442532ca6509552cd6397859915ab1de456a868a966709b414b4b31825600c2597c45b03892cb63bb8b2b90e6242c49a4b29815e15dc11a8b27867a0442592c86112162482590c56b04622c8245ac93111692c8e2b582351643038c0874b1f914221aa531c4af14c60b6a58ec84710c12c6e1b9836f163311041aa48d79272235a58bc779162b2a8c48d4b1385b22c464508858961f29b44354b0d8a421504292484390ba217c41f8843125e241c57b4b0b900e1de2584c6d505412c1e57c88c4960b1b5c28f4b03952a0b62580c6fd05dd2bfe071810a95fb1c5457dc90715f3247c48e4af78bea200c3458af58b361de2579c843114d2bc63f0869c914325344504aef89160e5a4aac84b12a92b9e1178ae695db08bc53b4aeb900e11cc2574ae984662b9e1e7819495cb1fdc395877895c708bc0c64ad795ae1a22570c10b0aa61c8256fc7790b4a2b76496894111d52b6e056803095b3189c3414ad78eee2b56551890495a724fc568c94112592b3e22182a8959b181c309858c95970c84564c2a305d92b1e42588c8958b200c38a4ac38c1e186c2c64ac18e2a2afe425892295772aec28e4abd88a20dca55dc6ad0a452ae6282851c916f0e0c42388b6956f17d4401872f0ef12ad62378809095d2ace4f8886c940713ec5014ab181b60cac0834aaf8c16185c2c64aad8b461de2531ca6311412aae3458aa9918e2a9e4858908954b1cdc3da4aa3926224ba537c8a714de12ba550c1070a8e044254fc4af1167298c4594a9d87b62a6e0cb85d5031929ce1188a72953308c40ca4a91826a2a4254bc4eb00612a564508a93929a245a548c3e3032d2a3e34f88150cf5275e4eb8890951b238c545c93112351cee230873b0f692a2611585770d4d2a1e33486a0950b15c426e851e95070cfc14f4a8189120e5a53fc3e5032929f640e86610d4129ee008817c94f31d24129837294ef18441f4819494eb057c0418a738c2e063a538c85f14df247c4624a6d929a2212535c6150c121632534c60d0c321632529c04501ea294c4264a6789ee183428d4a65910a298e4a688be94c306f40e284450345297e102842f09560d8c4608a5d928222ba52dc6d514b31cfc3c34a578f0e1ae414e4a5584e20e5a529c94d10b129463a0882f0c2a1e12527c5770c6e18543534a4d845a0712525c081011a0012524c6370c2616d2523c61b01221492522c251011600c2521c3bf00da0a3a520c111008e043251fc777147b224451dc91f126528e618780ff057a28de42d8a3592822262519c0ff003a216c518c941107128be47a85cc945b226c515c9f5051d28a61d48a278ea61dda512ca07125d288e3bb85cd125628864a688f4943f115441387ae943b224c473c90b11cd27a64f487c29437212c4864a19866a092c1674a17901a1c7250ac91f10bd21ee43d89411205284e194872094230bdc4e984ad141f2264506c9411181282e22a88270f69282608a8184940f24c44614a05810e147a501c60f0a39280607e868b13ff217c48f890693fb08141df84b093bb1ba419d89dc93db2094353402f8dd204dc32489ed005e14fa4fdc287006a0a3a4fcc8e313ef24c442e49f59262223a4f9c85b13e3250443d49ef88221e4a4f6c4610f6a1ecc1b881c3101a104c3c949e193c21a2a45cc94d117127ae3e089e99202279e4a6894a913b210c44e49e5913a247c43f49e38d0a278643789311209277e49888e293bb02ec12b845f059d276e37982ce93b323944ebc91f10e1275622f80b5059d274e21082b493a30ccc12680ad059d) (ReplayFast.packedGroup 6 0xa3a448c85f112203fc009828e99eb1d6c67a4d2b895e2f843e04d0987d220b4366878894fb182c119881d0cc2342453e4d29844a04b40c8466f8cde3492693c66f043a349624881e09a47181c2b7863f0cc61a7a690c519002a03fa68fc66114d6178a3dfc77712561efa5f1c4710fde1d445f184ae9a3b0a3c00b818495fb15643f88afd0d05346e3688d19867e0a6268bc48903c1345641886a29a2709641674d1184b21b9c3668d0f8e7e1af2686c6cf0a35342e00881849a1314b43524d0793d61a12682ca070955340e53587889a031b3467fc60d0f1133d63058cf499fb217449888e30a2133ee059863f0456071267cc78d0f5d33de2ad868299eb19842f14cf3893a0782678c0870126001243ec87d116324c44584cef84b600c2676c881128d33ae30784fb0bc530ee1e781630b9e17640c8819518762a02674c6210d4122ce244816103b90e0e1c188b30951335e1278cd688ff121c23f82a899cf036c177479b941a1e6a672c82b0d9a1c9a4a5c6ef129528be4a68a2e99c7204c37c871e99c30f8461182a099bf11541b94cdd8a5a14a266dc66f093e0782343c0890256063a2dcc6870b721a2a655c167025a32ac0c980ef0ba2016a5c9c31d1725336628c85bb0a25335e3688335054133562ae80fe99a7021c2b784fb157532d6037855d01460b764fc80fe83ab0b74293810103a925ee16d8a950e1922661cd8cc107820ea41da83bf198625ec2c6813309d2000c29389971306023c1288cbb113214144d5861b0a3922660478527132e09442748133006202bc05d88990a4e334c4b248998a4e265c09984e9011e094401880bb017214ec05780a1026613a40018527196a22644a0885b0a4e25744b289730e92018c10085b501fe185c2ad89c4996b29e44c4841d0571143e28c80370a1d25ee293897b09d6000c66381311992023c01880bb153607940578ccb199e05a40c98cb50bca182c6668cd119a625742ad8807014202e42c5852700c603fc42f891f137e25cc483862b0d15334e29382f306360c3c15086d11315334629389aa999f149c4ce4ccd8a4e2712665c52712c933262938982998f149c4cb497b84ba09544bd4cc580c603fc42f891f120e217449888e30b1617943058519137e2d7c4e24cc38a4e25b25f3cbe70a2d330629389ca997f166428c4cbd8e921af265dc5310a5600c259dc579167532e638f852f0e4927ce4f981b0996f02545d14cb58c1e02440c94a01860603341068063140127e64fc851883ab075407748a7923e229c16b4cb38eb21e22658c7590c221e22657c58f0b1923d641687828b9b173447a868493d319544f486889893000c6244cad81c230a2655c20f191532a61058182994f09bc07282ee92a327fc07f49019216242434448f78b9a1a2447ac90111e9003e28b800f0a1d1f0e2e687c312a223da652c0e31851328e0af8ca1891a03940f04c9f809a155264ec931120a1a2a510c5cd144221aa64dc1810032145264cc017003606044ec8514992f0a3450e85169477201c3bb491d923a28ec3bb47138e26145a5d7c0d9175d32560b0818c9927119c2574c918e0a1c82647c309191b10d42584c8b825a0632644cb07095132061938c80990f15c42b28528942310845084c85815a042a641c20d062a1a2455484ae9903037c0834c7f9496042263ec28f13ae0612611c07f184531ee2b685790a5122be58a870a86bb0d341d1875306ba22bc3b94c798106023c0024c778f4231d65f5890298e7033407e4c7180a20012637c1ff0c5a1a124a5c459059d213e427894b0f7d31b60c289f781fe21be4fb886e98bb31740c24c6b8a6a1c9a518c01d1462240a634c26100b5319e345887b90f606c2442c88503a53196481868a98c709441504c6188da129a62fc5690aea14a2587cb0f03a5221e4368887030600cc0e94c5d93b2146262dc0dd021d316607581e098af13cc28a4c55915e0d8a629c5c30ee5314650384b0989f08d4626c33d021d312e19580df1851312629384df167d311e20e84c6988b0d8c621ca5d10d920ee0f5842f096120e641d8839003931060278049021d30fe0d081da966f022459b4c3d923e239261dc04b00420012608cc11030930e60de81c108ba051261bca1501e9212e4258874986b05ac5404c33840e060a618c3c9032130be485887297cb15d45f24c2d8d4e150c3504c2b860e033c07e4c29821a007c0874c27803a28c44364c2594762392611c08b000930864388182983f171c3bb4c1d913225044364c1b918612ba60cc0ab0211303605a8c0c982f28d44464c15964a03f2609c5050a3530462578a07940e21ba607c7a1141a12c2568c091010a0012457cad1115d2836506893e9257279c4954c0d81b60c840854c0b93662b1e29389c095172a2c4474937926e2b1c2584c098a261c4e5468712980f02c40834c05947a0a32601c91f11213006146800d050d2ffe1eb8bfb82ca065241fc83f17f52ff640e86650d492a4e549894a97f7223c1464bf990621a9a5edc5230a4a014c5ed4bf793ce225a5fac0fb001203f25f9c46f075212ba5f8c8210c821a9a5f7c6490f65211e430828f108e224a5b4cb69127d2fb642d8beb928224fa426c84d00892a7e54f838297d315bc2b1852892a324c44a84853808a211c4294be793f203fa5f2c63f0d4d2f8e3e18be193ce)) (q (ReplayFast.packedGroup 6 0x37344c48ddf135a333c134898e925f200c49742e38daa330440186bf04aa02bc593852f067a2d54064829704c20b8c4c48975135b263c17d8b030e2925d636a8cc110061afc057825519022ccc497c9ab000625744df85f9199e25b44bc806702960ebc0f981831b7e1c2a148c52912ea0f94497858d153600141488167177629dc0ca85e50ba6174457e89c913e625844d64afd84e235d454080ee92c30bcc4b082a1049e26224f9c9cb08131b044d5429188120a4419282f30d7e0f942c68a9b12ea24bc00286d502ce06542f285d30ba2016c0778c351359271e49088e70a3126b64e289c9138e04b44df8959135625944d689728813272449789750b0a10224d6c4d5040632d2204c3e50b1a00140b381950ba2179436a86bf1536259c6ba805b0d5a1abc35586a904de10244c48961138a26b409689c7937e331c66789cb0e1e200c4e1c72f07462c5a4d6c9c5081226244b080bf028e14fc313864d08aa1344263836b10220d5424189ab12e625944bc89cf0406196457e496186260bec4b044098812051c4ccc457132302f4167440988a2131c163836b08120aa24bac3e5125e0cf42c189750a51160e19e829f1316160c6ed8004931731c45aa497596aa259e00280510d5e0a5a4afc24b08a20b3a497c3e5137e1624001892f187633144af89c3138e26b44b38a9b00c6044c095802b026225d41508999040618ac1798325066226444c580cd0872029c4f980fc998b0f946f183e5025600ac150829d064a0cc4294858d1bb23304666858d000609ec4c48d891bbe200c66286c119a130ee1f2833d054200ac6f1492f80060f944df8589187637841798331125e257c4e189c7135a259c4c58a9b00c6044c095813112ea2664101862b0872029c4f980fe925f37841488c3b0b0a0f94294892f1bc72a6c2c6492f805a009c098812b0daa33042c68de3199a1afc354892f1bcb189c29f4de387ca05a46c485d3178f0e5c5e383949bc3272461d85850a521afc1f2858d0daa2a6c660812b0056009c01686a90a7e189c326894b131233341f2858d153604c40958803125e377c6628d889bbf000c4ae4cc58b1a3344665831312e6080c0538cc4925f200c4df85f51996333c66383a30e5e1de44978931120a1a2c1018972987727241f2858d18762a6c0138b27199a160a61dc33d0d7e000c1f289bf0b1a2a6c095802b0262009c14b8107164e160c36a8cc10bea377c078827b02c630ec6c485d3000603c4459c27b116612241c981a107fe131a6efc26d137e200c6638ccf1bbb0e8c457c72f115e1de24e8caa70d15110e498891b0e150b8e19e89d10592110c17182a89bb70cf46268051053d327664e88e29bb30f9454d802b0006184436a8d8905420a74192827a90a314a4428858c9baf010c1464dd584ce0e7c1464dd384ce0eb41464dcb8a5216346e585770c162df40b18d43098206525e1c6b3178537462bb860b032a063c1ed814701662a2426081108967130425987dc9b9f04840d848518c1e35ea022c91f053621440224dcd88ae2742577c0af15dd372e2bb80af022137264188d449b8f114c6e2c1370389370e41885810d4531ae2bc86cf18d5011613080449b83060c6dfcc2f124136f602081809b77010428b4db9878a131a631c3d918c52cce1928b329b6f2c9407f4db5905e187c6974cd38c0e334a437c1ef0196060c43780f693ef27dc0c142c588860a8c1624db388b613326d8c49103bd36be41885750d45223e50e80f910ba24c444788e3051e006c28c4a1d802600541478a1d0a31342e68580fe9b5b198c0b68ca085bb006400882dc9123247c4484dab93ee36426d4c333015a041a603c333180d2c5658a870c987302c461c4da7923e21440224a6594ca074a4f1c5eb0cae278c0c148b7916e21ca420c91f1081369632a86889b47210400e4da190261d8a6cfc29d00aa064a6cec89f1b372c7407f4d99806603ea6cbc00309ca2cfa6cac0ff14e212c26c9c6d30a4136460c285bf02f5363e2bb866301b21a7c29d81089a6b198c69a4d8d8bbe059c28e84df0009362e05780b3000a059c0c7819507be051a5f7c78d17dd36260b483d30329361e3038d858ade35926bdc6cf1af5360e05e81c49b03198c4158d2e9aff20ac5f24d7d84a6051a6bdc5711ac92dc623b8b709af30f240988192921b1d6452d484b921a212c0c24d77878e0e5a659c3d5196535d6138805a90bf2314463891f1216217c43980fd007230ca6b9c4751a5535c63688329169e1ad43934d6f90e206126b6c63d168135ae12a86bc9ad3050c0184d67822600c26b2c5250a46137c27d80049ac7116c32481c49ac316040864d5f8296060a6aec7370d7922ee4a088ba951318fc5448d5b8b9e1a8a6acc28d0086145a6abc163043219ba6aac6210d39354e06580fc94331b9c50c4acf85922b3c1674d518e7e2c6a6a7c663044205bc68b4d4d891e1f6a6a5c03b0519352607e8d478072060a6a2c6d10e4d33b60d78ced0f39350e33182210d4935062ad85169a7f23243ce89499196252269ec63d0dd214fa69dc74d0bc534e631e8d378dda14fa691c2151a4524fe4a0893f0f3934d631f82150d3d19e63ac85e3150219e2697c6a519ba1a82484c9091a5e1eea699c82d0e4d34c63aa87370f0130fe33182211a4607842418c3e9a5f242c4a94d2d911a) (q (ReplayFast.packedGroup 6 0x1764578877293d727ac3444e0f816638362bc83431481382e2c4862916b2169447089470a3214443cb84f50ffa382646b890f0d91381e1f3882f0f11381610380a5061e31b25c6c0bd1719380e0598df89c0315dc5444dff8d1627fc07b4dfd8c220f8c0c84afb8d122bec3854dfb88ee34aa6fcc579068229026fbc519184a2c2a6fac9e70f7931965ac8c649be718ac05188cb10c603da6f8c0c918d133de2f98b59120633da6f7c62b0146232c6f6c86301fd37ae1df8b0a953b089454e4bb7976e35926f4c3df1535379e3fd87789bc7051c0c74de180fe059c11883df0329377e0b38a989bb71ebc34887b29ba31b5c04d85209b9b0cec6724dc3942a03fa6e0c57d149614726d9c0870dbd368e023804b05d536760f780fc9ab715ec6864d3d86821b4441287269a53181c2be8a4b09f6147268fc0b108ba0b3a67ac8050ef120f641e889b057933ae6ad86a6997f1b3c2bf851e98fb083418a80fe971329a428d4281823a2d6449c885b10da03fc1408184929b0ef418b820b18f924ee5348520927323c447649319742061236fca690dbe1482494c81f0f15247e11788ea922b18444d389cf07d22e22485c16303b523fe2f9870b12422a9c4738cbf0d1523ce3058169032923be24586610eb61f7245ecc2f11ce06042d0851890af22f442b4869917a21a246ac8ff11a9234e48a88d291b7245446d48d192522342432c92910c9236649488d8919f24ec4674877927221da42ac93910a9232e46588ee8b4b242c2d2484592162112478c91f1b4521264988848907b24c441e484d929a21322d2c8f10b4923be47985a491db23bc2d2484991da169200ec84900392116422801c907b20f400e490d87962432666c2331ba119e61e8867890df052c43749e3829e278a500c55b1401221e0a5888696fb149c5be48e38bfa238a665c7551a3d2f6e2b98bda95d707e45754ae18ada2b8255ac1f9156927f640389fc94870c545214a8984562a2229ac0810a692a6604a8a98978302045e049d385ee274a53ac21b14e9257e198895e998b08d46e14b33879a2cca162c31f0589328e2ba8d3c9923059c675468784461a1a638c3db1a51312e0b48cf4987708646514c27843a312a5e7c0e1179d2c8e1958b22950b1b3c5424a03810a280a5a8c07f16a12d2603f8b489653022c5944a5b87c2296a528c3dd14a1292626d8a48948f138c5234add80061394282852091c71cbc1dd88e315ba1de25aec16712cd2cd654d860f12ce00b42ef851c9607309c0c24afd891a07624b3c60f032925464a8868a86eb1b5c4df8005177613744e2858d12ce13ec542851f0a4215cc2f285d30c1e29a457e896d139627244b0880312b226744b2898f023a01ac10483750e21259e2ea85df0a412506416878a91d70a442944841803a210449942e795a61e62148c29105ce1b44002833f11d6272c1f3882d17760a8465c84cf0e0a1ae43ea878291d726fc1738291135627144b3896d0be61b94368833f12b2135408e807316060e6c1e683d9133a05144cb872f162e2cec39389650a6208240c2886d128223ac471862b0c5225cc6b189cc962f1f8440d8827139e27343a886290f2e2c4e56987729607256400288730b062eec15089891316263c120896505f2082443049e18dca15e45588c9092cf26fc36880050b1a0cfc1f288730b062eec54d82a11312262c089824112b2263c4b284d505f201bc491c0a511cb007441e8b5d056d238e397811f0b490b9e2948291067e1b4463180030dca13ac12a829b05421af41f283cd07ce1d2c13d88270e4e1c7c65d82e71b66050a148c2910a5122ae64e851890e70cc412782a085230a444e44861814a110e6ce82b68813146440182e38886238a148c2e3052226fc2c68005138a25b42fb840912ce1afc4f983e712b225945dd806b023a08244c7896106ee1c4449083751216333c43082710eb230ac61a897886ef1f843f887fd139e23944e643759242248c48588cb10e622ac0c2817d06ee0dd416b4967937e26ac4e285f712ce0f9c4e5895912ca200c03584d5138f271c3854967937e26ac4e285f712b2259403584d50a32238c498891b0e161c3c3f087f105e60c1c4e784cf091e263a472c7550e6e1e0a2c1c2970d5e0a7a204c9ab138a0cf45aa82e30522001406c896d08120e6c1ec83e7028a160c0598a610a5a2c9a2c1c9bf0be625644bc89cb12e6045403981f3100618ac4f0818488130cf45aa89670b050b8e294829113920b8c0018ccd135623941e683d907ce330440186c112ba26fc6678cc70812332a472c2550006239435f82a1053a25b44b2895d05e60c9413080670412263c552c0cd135b2c4c07e48e5800623944ae492f88b6192455248e584aa16340018ccb11ca0a8414e83250662098413d8989125e1f8440187fd19821d643c189758e6e2732497c9ad019a263a472c06304aa1b543548cc1100623944978989062625b44c78209019a305438a492f866202ec56748e59006018c4df85f3064a2ccc6678409198e23944c4831312da1c5410483af02a23702472c0bb12bd102603185f30e5e0e8c3bc8933123e239428c8b35041225b2171c0af067a000c12a8ccd05c60a8414d83cd07ce09ec6608c81081224ba171c0af164e095465d852f067a2d5406486bf0daa330440182e3079a0f640a1892f1902) (ReplayFast.packedGroup 6 0x25cc1208e3e838300142c689c512b20a0c74c89ab1d2e07044df84d50be616340b38965134e01bc13589cb1d3a2314483868b0d12166c315865312e63a6c1cd83bf076a0ea44c18cc7199e020c194827119553a6e1798df7095e1b1c233898303c20ca44bc8aeb131d09ae4df85f30dca1c1c2c686110d9a09ac34586270c5618a44b989cd0f731cdc40f87ad0f6a1e0422787550f2507064df82831d36272c2c680051d3226ac26a85f312ca269c0378e9d118a241c499868b0d12189c2cd862b0c5225cc4e681c107360efc1da8983198e020c368825305410706329858d000a3a644d581670dca1de43b986bf0d8e260c0418e55096212bc20e84670f7207844e7880d0e4e14c40e087b11d3f1e340d14e55800a0c0c187898f1caa262274ec58d02ce2bcc61e85190a221b1c2788983010635d402d8ccf04c209bc4c783031c713a6e36689bf0b1a18440028e99135617cc0b386e50e0e25944d3826b0d16189c315862912e6273439b881f0e4e1cec3c587b50a560fac23182d584be1af2135c06f137e16242c686110eca13542f98001120e2a9c50a8c03187a231c28c851109ea237446b883710ae243c364831518fa03f400980a312e6035c1cd83b1032204b466340d7895e0a1416a80d708de09aa74bc959137e16340028e99135613544e285f302ce1b9474b89cb0c220fa4366882d03221e2c08987291d16319274cc4fb010a2a1274bc9bf0bea141c26a88eb13061b1c03a851913be30f448289330d16166c31586290ef20ee474accc71cb31b944b989cd104e3962141c6e5137e00142c6896d0bee047414182f3171238244e58e93135613ec26e8a850ae21b3c502805d12fe06144388875142a286c34586270a7e028407f89649d2701cc4df84d5023a25944d38c5d078238143638989066a260a5c4c2f3137e04742fb8339067e26245c489cb130601c41e18245030a21c443a8a1b0d1616644b280a511e12e2637280050b1a1b344168b89137e17dc0398e93120e3a2c3454e93942a212e4b280a501fd0a0e4df896d023a17dc37280050b1a212c70489cb1d2226ac27d84dd150a15c43678a0500ba25fc0c2887110ea285450d8b4d0d16189c2cc859b0a7e1de405088f112ca260c14180fe92ff0f041e1897e9d2326fc2fb876b0c5618a403989bf09aa04744b289a712e6273462e83c10d8e38144c18989017a093c23182ce9c1300142c686cd17121d944df811d0bee1c1c000858909aa01cc4be868b0c4e18ac31489bf023a1b944b289a712e6273439b881f0f6a1cec2318cc713120ecc702497d920e241461e8ba10a3214440c289a709ea0ef4704484b937e25b408e85f70dca00142c6884b0a6e14c469989cb1d1e26ac27d8a850d9e281428d805d0092012c39387210ba6209c40d870512fa061443a8a1b0d1618a44e64e8f8dca34cc4e5876b0c5618a44b989cd104e395c746c6ab0e4d34ce3668d32909726fc4b6811d0bee1b94002858d109626ac27d84dd150a15c4367805d0092012c678853f0e42146c393862714d2174c40d868b13961c144828ba1030a25f61cd83c3075e2dfc4be484b937e25b408e86e5000a163426a80731096272c3b5862b0c5225cc4e68d63104e39640a2476b89aa04742fb868b0ed63192425c5f70dca1b344168cb9109639dc745c62b0c5224be4b9892f139939de2fb868b18ca24143948ba102fa06144bc814d073639dc4ce484b82da19bc382848d1942133c329839b10961a22744c1630cdd3a1e04b81089d0b1e04741c7550e09399e04a83410c220fac73382a10bc21ae473e4e8184a61d1473fc6e30d7939f61f5878692531cdc4944d999b3203fa73dc2931a8939e6127894a9cef1d643c14aad955a061273ac889051939ce26e8573140539c603e822f15612b562fa8ad49cdf08a470e493b89f6137452586d312752d4e03f86d504a62d4a736c24f16a1395e22d8e569a2702d46894e6b8b3e1452734c3410da201f40b38e630216062c0288cb69ccf1b341a083eb054235f40c94e65985e0612731c6d100fe0d0459d87210216398602980db0e0a1f2c3e285e293c30d0c37286d100fe2cec390881b0e0a27842618bba9cbf13ec5258a8495ab16642cf8ad49cbb1d543c04e5b868634ca72cc4550e8a395e32487b49cab093c5a74e53843223aa5c4c9ab09f613742b88b889ca3094c6874e4f88b61ed2726c7831c97174c3c54e498eaa176465087049c8f181c6ad4e45868608a40864e43823238cc70d4e4180fe3032465c5a5128e1e5a441c8cb110606c2696c8391a5938fe05188f09c7b08d441786a69c7738cc0bf4e3988da0b5a645c223191538de3de895592aa21d271ac6c71bd528f651e828e8cff2d34465867f0ef138ce5ac886c9c6317f470d4e2f816a29026f1c167046201f40ca8167046201f41f18de29c5b18fc5c64b1185b62c4407a4e0794d6381a531c47514c5383e1148e0e9c5701d44e34e2980e20612713c4710f79317603983c118b91dae039876a9c4b1e043c286bf073631723b5c907120a30f45d085190ed60612711cc3d0a3123d64838905187a2e8428c81850d7e1b141cd88f51391363e10f8d8e9c43036410881089c3f059c03e8aec97af03945eb48eb810623aa70ec07f11d5386e08c81849c332c4416d4e17900a272270ac6c31c27200c3854e118e9a)))) (q (q (ReplayFast.packedGroup 6 0xa4474789830a623824314876b0d1631944e587290d9a20b447a8e771c9232e206bc9c512b2035c4df800512fa25b403e858d1cbe26ac2f984d50d0615e44d385a519ee272c633810b02120bcc1a0832f0676088c10b8983131e26244b98979077e091409180a915d6230403a883898cf26fc05080b3016a25cc4c4862b024610cc6334cf7937e16244be896d0d0616944d3800500fa16340b38e5f135617cc26a80f30dca0004366844f0d16241c4818af3187a2fac5f782f3065e263c06983410a22215e03a898281a713c427a805b11ba098442b82d905ae11cc0694bef8af21c9c085881f016627344b98b57886e1e72508c58d0c22044c093819307c6331a4bec9bf0b1a001472f89ab00e604742fb84d50d0615e437289a712fa1f8440388010fea272c4e689cf0d9a1cdc3aa8b3b0e4e1e0c4c182f3065e0cec1cd898f13120614122887111e2227405489d3056a25cc4d0841d17dd25f634189a7137e04742fb858d000a397c4d584d50af21cec62e876b0d8e18ac4c1897300fe0d045ab473b934e26fc2fb858d000a397c4d5870713961cec227868a8e770474000858909aa01cc4be444f8d9a26fc2bc86e50c4e18ac3148973139a1cdc40f87b516761c9c39d844f08c6260c1978cc7134226244c7824708d22842341c5790dca0014707834313c234cc4c189cb039625b40e08972839701f4117810e838326fc091862b0bea1b9403883c3030a21d450d868b0fc21c9c36789ab09aa33da06bc9c501ae07040e585a58fc216344d3880710021fd44e589cd139e18443668d30839725644df858d000a070474c89ab09aa27142f980d70fc22594037876913961fe43f689cd139e212c71a8e0b043208944bc89730c56028c2d286bf0a3223844ef89f110ba24140d580f703961a0a2d2c0a30c561b9465c87270df216944c78729019e37ca705c58d11d6260c36385191d12277c4bc885d121e263c37c848f099a0bb42238459054d243e06782ff01f9212e4df8123024e3a523b4c4a10fc218441f486cd16ea24543f389cc8383035c4e2895912da212c4d58e19121e05164df896d109626ac03984d5023a17dc3f086e512ca38d40e089cb0ff21fb44e689cf0ed218ac4b98e590426116c72b81451d1a14b429887b11d3e070a3b4c9bf19ee06143b4876d1bdf388c4764cf790e221b461e8b590ece14620e0c7e10dca26fc3668d3319723a2c36689bf00e6135408e87e10dca07044e6892f0e6e028c2d241c18eca01cc4df84d5023a17dc3f0858d00021f9c4e787550df207044c788ed16b233dc70582ff142a21b46f780fd02fa25cc0e7821312f1212e4df811d0bee1f8437280050b1a13ec26e8a850ae21b3c502851b00ba1c9c4c18a6905e6272c40383c3030a21c450a884b1c4b262419c89a69c3308fc487c9bf0b1225b403984d50a0e04742fb87e10e0e00142c6800112ca269c40388010fea272c4e689cf0d9a1cdc3aa8e250f0617442ea839b030a21c450a8c03187a146428884f511ae243c364827d062a31f404f801300b609841424d6f93960f0c4c1476987361f842c687290ed2272c3668e4c847f26fc4b6807309aa04743f086e512ca38d411f862b0c5225cc4e68e571c121aac2988726847f26fc4b6807309aa04742fb87e1047e272c3fc8e190d7e1b4428c8983187a0f0c6b74e19937e25b408e84d500e638d43728e190e4d38d61798339067e26244c18245124538664e689bf12da01cc26a811d0dca14c470489730146169439487451c860eec6634e09939a06946b18e59028908fe4df807309aa04743f086e50d9a08fc4e6892f0e6e028c2d28d3305e60ce419f80ff1312260c42d82451bcb28d415b45a58a5614b435e87b504821074140c8f110fe06c211fc6cd0eca26fc03984d5023a17dc3f0858d00021f9c4e7875503822d642d28e0b10da251c14081850f3e0e6c20e84d1014a0ce44c441c18e521cc43c183dd198d035e37280050b1a27144ac81c1047e3a644d58537044a083c37289bf0b1a001474c89ab0a6e13542f9870712ca269c4bc806f01ae189c2cd8629139a1ee44e58e9d120e24cc3448659139e2034655898f0df2379465c83291c6a260a6f2c6bf0da237ac4c14cab8606033c23988379c3203f23dcc6110d9a1ee206bc9bf0b1201bc26a85f3000a1634000868b120e2a9c50a8c03187a3a7446385190a22272c35f84f50c22237446b883710ae243c364831518fa03f4008801318ca035c394839b074a1e1c3ac8cce8a6f26fc26a85f312ca25cc037862b0246028c3458c65120e240c3948a15187a23c44f880ff0a3209040d882f30d7e1af420e82ab0a6e0b3c4c4423f8dca27144ac896d0506382411f89cb171226ac26e8571137e04742fb8965134e01ac1e081851c0a21d44c48a1b017a37943454b89937e38244e585f70dca3a4c7484b178c521cac6324283937e25b45c485f70dca00142c68965050626ac27d84dd150a15c43678a050a3601240258d330e4e260c2e989cb104e130c25c83c3139a0e5c3958b17199d0a0e4df896d00d604742fb86e50b1a0a0c4e5876b0c4e18ac3148973139a3964109882708b6395c663814512f21ec435583bb0e4e061429888750386286c0d186890f1a19644e742838dca1b344168d330a563a2c26a806b023a17dc3458c651cee241c39482130d7a) (ReplayFast.packedGroup 6 0x9bc5a7829f00b6094c1cd85d70bba331c0e0872f14bd00762ab814504d616944df80050b1a059c4d38e5f135613542f9801d05e60d04197833b1306263c4c482450ece113c4e583bf0d8e0a3c44a8c030cfe166c447444f937e00142c68e5f135617cc13589a70b4a0074179834113060cbc4c7833b13121d9c12284d50dca1844366844f0fa6227447882b5015210d44b989cd0c921ee23e9c94511da1ca43b589cd103e3a1438e476b886a1e723b3c24500fa26fc2c681670b3a004450882b7139622741df888e803b09ac2d289bf000a01f42c68167134e397c4d584d50be61b9400e89cb0ece260c1df86c70ed625cc31581230e7627343e9898f05fa20dc357888f18060a3c122824713122754663488f918a241c2578aeb0d0a119c4bc8653042e03640f048378e4e1c8440687048fa7001406d8c0d021626240508245061223923b5c22317891d9e03e89bf0dca1b446a287210cba25cc31581230e76273429b880d11da1c143978b4f04a6331a39dc72b01ca1a0e42489428cbb088c701401d84d616944df800500fa16340b389a71cbe26ac26a86e50c221b34508844f003a1c9c3908983102639843828bef021630344a280a113120914478446992b226fc4e280d70aae051413589a70b1a001472f89ab0be61b944b6811d00e611a43f0880710021fd44e589cd139e1b3439b87550e4e2cec3c182f3065e0cec4c1839b131e26240c2824510e2227415a89d3083a33e44d04469937e16340028959138a035c0a28e5f135625b4039811d0aae09ac4d385f308d20bcc1a0832f0676260c4c78989077a09140c288711742300c44e88c3051e0a1415a84af0d8e0984131842d08ce272c6678cc702e21d641e5839688d326fc2c6800512b2271406b81451cbe26ac4b68073023a155c13589a709aa17cc3728469139618941e0818510e221b443a8c3d17d6286c5a680e5139a14dc4c186c71bd6145451d859b09e21d3434286530bc6013c0b680491766310229bc07f0da22cec390880d0e0a036c5a7810b048202844784469937e16340028e5f135601cc08e826b134e13542f986e50d9a113c393881f139a00744c183bd030a21b45d08beb16b2230c3ce8731191e10746638d1313110076390872710261c1406d807f04de0a6c0858bef048202844a4801c84d726fc2c680051cbe26ac26a85f31c1e0d0c4f08973130618ac0918075047e25b403e822f1ce22efc706898f1312028417a824511c908fe4df81230dca34cc4e583c3030a390c43887290e5e1cac66389cd1416209c29d87270d5e252c4c48245015223c20a2c5570dca26fc002858d12ca156c4d584fb09ba2a143678a051d32146c02e80470092012c4c1896d0bca29a42e785d3023a272c1e1818510e221b45d0889d17d6230c0a289a7062a201c25780e508ce27340e081c713120c8c4c7847508d2273c4d0880d0f1a1f620e3c0a5048a0ada0e0c4670e4e1c8440689cf0e0a11dc235847105d225e44d08ccf03c6103c1cc4145937e1b940a287270fc2209c07289cc828b0bcc19c8e3513120054077c01b056d0396314872b0f2d035e4ac89bf138a001406b804700a62a144d580e501b603bc06c857909aa17cc06486e50b1a25e44c789a708e605142d28c67038237e4520898305e601d416d88a9154e239c3458519089e1b1c4e541c18af2088c7348973130618ac17e868b05b62bcc483414581ae26fc00280e501b225e44ac89c5008e014c54289ab01b603bc4d3898f08e615e42f980c90dca16344b6811d00e605143f0880710021fd44e589cd139e1b3439b87550e4e1e0c179839b05b62c7c0c2414592b226fc4b6811d138a001406b804700a62a144d580e501de269c2bc84d50be6013c372858d0e76319c3b28c5d0c4a1b1c731898281df15e44df84d50be61b94002834313c234cc4c189cb00ea1b1c28c89df187a24144df86e50af20d0c69989cb000a27844c18e0f12e618ac09181c10d1623b44b687f90e521cbc11789cd198e383429d8a0a81cb25644df8589000a035c0298047150a26ac26a89c50be6013c06486e5000225940378145134e08fc4b685a50a6e09ac4e586830ece03944e78b17139a20343b58cb905e603f442e886313be286c28885190d1213d436388d9130623ec194865d038e03ba3b5c06f0d7e1b444c18315077e223a072c0c9052225e4072898f060611d441b476781921d9c3db86f9131e0c0c65580fd10ba218c4ef8a1b0a221a2427a865d11b623f23b3c9cf0e0a0a4407289788d0716740088dfe84d726fc4b285f30dca163430886cd04d6083c07789790522273c3aa881319c61e242f1832907360f5c3298983199e11bc64142918cb211dc4f5423f934e259403789bf0be61b942c6811d17121f8440388010fea272c4e689cf0d9a1cdc3aa8783073606144388a1501fa0bcc1818ce3131d05164df8959000a035c0298047150a26ac4b2806f09aa27142f980c90b1a051411f87e10ed2272c3fc87ed139a212c4e78e35050625cc0518df301ee1d9c4fc42838dca089422d86491cae1ec426686ab0fa632e211fc00501ae014c0238a8513561b944e289591d2e089429b4145800a035c0298047150a26ac4e289590506051411f428392b226fc00280d700a6011c54289ab09aa2594037896d023a38d44e285f3009e1b942c682830a6e)) (q (ReplayFast.packedGroup 6 0x33aa476c3e50dae21ca475c24f0d7923961a186cf0afe043c02980db178632fa46dc25319c1212642489430f41236637086bc803b00744d748af81ca0a3a441c3eb0539215e1f58cd6909706540c98225028d1ee61f2833f04d519e6659827a86ef18443668d33105a34241968e830e390dd63088b4281cb2b0444a40d38dda1cdc4118e56803b00744e480050b1a27144ac80e512da0dd44d38377139619e402e80d3135613ec3078e73176e259436b806d1305034e02e89bf0bea20242c4858d02ce00042ac86c100de01d438589651306248448d8917154e239c55188a1001e1ee40f2820503f225cc4bc80b301b232045aa898f05e6034a3dcc9bf0bea20243458af70c560e6c1da89731916331a33cc9bf06ee272c40480050b1a19e44d58e7312ca08343dc46798bea156439d4377901226fc002858d02ce184433c89ab0ab217cc1bb805d00de01d44b2898307d61b540ca884b03ca215a1bbc9bf0b1a001433c89ab09aa17cc2ac86111012059c4e386bf0d8a260c04183eb032a064c0f2837712ca212c42bc2230e2225cc490862b13a10dde0f28559137e135440485f3138e1b144c180830b1a059c18d871112422be458e88e7118a03fc07e85110146032427889731aea083c0968ccf12f2331c1ce8ab486eb26fc002858d01ca25b40b38959003a27244e2837512ca01f47398aed1356272c2ac85f31006247c42b873a86eb0dd40f289bf01ca25b44ac801d139200144e2855f040625cc1bb89cb0bea200c44189ab111f01bc39d48838b1a059c27d80850c1e259c5db8c7107361afc4578cc68e77135436089c686ef26fc4e2801d1392157c1ba81e5000a1634072896d02ce256433c8a77135623ac02e85f309aa19fc4c14375937e00142c680e512da059c4ac801d139227141ba807d15da272c73989ab0ab20ddc48f885686ef156439d437581ca25b44ac801d139227144b2855f06ee272c3dc805d00de01b44d5898307ca0dd23dcc8030abe26fc002858d02ce1cec4d584fb010a183c5db86bf0dae1c2c4c1892112360c6458e89f501fe03f400980c918d20a221bbc96501ca25b4002858d12b219e44d5806f06ed19e630884fb09ba02146c94377937e03944b683e9138a00744e489650abe2564002858d0a0e17cc26a867f1306020c72986d5177625e41bb8961131e1c445928c2a81cb00744e480050b1a271407281e50412082c0f981ff12ca269c4bc897302da036433780b3139e1fc433c857318fd19e64df89c50bee00744e4800512b226ac2ac84d500e6271c70e86c5130503964ac89bf023a00744e480050b1a271407289a70cf225943dc867912ca20244df811d0bee00142c6893b1356156403988ff0d7e1b144c1884b0e222484617818507360ecc1d38cc716a6333a425c005060a0c444c78e6d131119e640489bf023a17dc2af806b06361c444908b1d185e2a9c07f81850d160284052839b07820ecc1de86270c5226244e58cc713062734378824f08be0b3c166873f06d61ecc18e841188220aa2072c959137e047400e89c9000a16344e280e512ca19e43dcc9cb0f7201cc03889ab130613ec26e85730dae28123dcc803137e17dc002858d0f72155c2ac89ab09f61374525851f0d7e1b5c4c183c3030a21c457c87d38e1a0c04186898f181a26223dcc803137e17dc002858d0e7626ac27d84dd0ae6292c28f86bf0dae1c2c3dc89828cf303944b2801d139200142c689c512b224ec4d5855900e603944b28959137e04744e285f7003a27242c684d50cf2260c36289c70a321ff44ef8c3d139a246c43886ed0e1e0614179830d073626241bb80b508b21abc167467992b226fc26a850701ca259408e89c50bee00744e480050b1a01fc737833d07ce1b544b9826b06ee21cc315824113121a2c0548a3081cb25644df811d138a17dc00e89c90abe01ac33c89cb01ca260c70a87b987861ede732892081cb26fc4e2801d139225642af806b0cf2272c39d89ab09ba163400284fb100604742fb86d7010e28141ba853107360614438886d15f22fac38880e505e60c4c4e68e7913111cee40186c111fd19e64ac806b137e271400e89c90abe04742fb80050b1a1cec4d584fb09ba1b4c5348bb71b66146c024804b130614bc33c8319199e0eac0c28871142a2be43b3c0ff0e221f843fe80a3125d1cee035855f137e04742fb84d50cfe260c1f386d505060ddc17983310e22262449080a51b3519fe36283190b4b1464234ca8d0e1d0a0e00283e70daa09ac120824f13120c4c491426b8542012c14c401d803a079400289c504d625942bc828312da01f423489a7040a07e44b98baf12f111a62bc8e0f0686072c4b980d903da25e2141c20b03fe269c707897284d726fc4ac801d03ca1b94002858d138a08240fb8203041a25b44bc8973134e3a644d5855b0be613540378e53130609ac4e586c70a3223845f5844f139a212c22d8649104e38d43d884cd0506120c3c9444f8ff20392135c9bf0b1a001474c89ab00de13540b389a70c221b34416891507d234240c887b70bb2044c6508e350e0a32e20e0c72b086e220a0a2c9d70519035e10881a103c500764ac89bf0b1a00144e280d7028a397c4d584d50be6155c372826b134e11a40b3807d0b4a007403a800d0016260c1a086d10cba399c4b989cb0c561cec4e6883701b6) (q (ReplayFast.packedGroup 6 0x9aa11fc41b03ca25944ac89bf12da0474002801d047e269c2958983077a0c545e18d29000a007466686e5137e25b44b28959083614ac4c18bc3047e269c18a83bd03ca0474002801d09aa17ec714887110da2e8450a8c03113a30f446181c713121a344e58c8b02da17542ed817112f208dc6678bf30c7e2bc2346ca6b19ca1b3441583230e3a1c1433087550d3a1e04313872916b114ae11f89a7137e25640f28965000a00746698991135617ec34a89c90aba14ac63f89bf023a29ac34b88710d191a5e50a8af901fe1c4405187e10fe625cc4e7863f168114ae4df801d000a334c4d58695139215742fd895909aa079408e852b0a5e1a5c34d8bb70daa32cc66783a7030a3814438898915f2093c38886bd0ffe25d234ac9bf003a001466989ab0bf6256426a81e5023a1b942ba828313960f040c2887110ea2e8444e8b4d11862b043f086990d2a209440c84af096227344e7846708e21cac2188ccf1c22331c0b882711aed2b0600e85750dca25644fc8989014a0ae420e842d086a331c4e6874519050a0e4df86d10aea29ac672882b06521c746598705199e19843aa83a70d3a1e040c286270e5238ca11fc9bf12b207944b2811d000a007411689730506260c5e18ac1047e27245f789ab09f6181c26e851b0a661afc35586a9139617f41e18e2910e2300c57c828f0e1a091c3f087f7198e273422a8c838c7a1ed211fc96512b22f0c002801d199a007441886e512e626fc08e84d5047e38d4313862f0e4e273435586ad19461ed422c80be958326fc4ac8bc3003a0bcc18583191312272437888310e4e1b3c35589ab047e189c3178a31939a284622c87b48507256405189bf023a001400e8cd3135613542fd82830e7627242ae8cb501fe1afc4f9885d14d620bc61f8ba11246333c0c283a1198d1cee2ba8a30850726fc00e800519a626ac2fd895909aa04741798a111462272418983070aba0a0c4c4898f139627cc39d85190fc21fac3fb8c3d139e2734438848f08b206141cd84c88a6729ac369851a883725944df896d158214cc1038959023a001400e841b13060ef45e18c831a5327245f789ab09f6181c26e851b0d7e1b4c4e585fd100a344e7148cf79b7e1c32641c9bf12da25944ac8ac10a66106c4c18bc3077a081c08e8005003a27444e585fd1c5221c45d08a15180630f44618c83191633364d584fb0c0e13746ad4c8b8a0e1354363809f0a2a290c14684f10026098407a80c900b5320e0b685d50bb605c44bc86a5199e1f845f949d194d63604415897919d634bc31e86530cc227344e787e91bf5106e4df8959040e0474002801d19a626ac2fd841b139215744e88c7f9396201439d49d194d61b545d987e10e222484617868d830a0ecc1d38cc7121a333a20dc2070d1a26fc00e800519a626ac2fd8959023a1b944e889cb078206144388ba1113a230c63f87e1104a206425884af139a1e3c4e7841d084610dc218847508e210d423b89a112e6331c4c78ccf131225e40cf834f0546106a63fc959003a27e467589890c7e029415c8c69886625ca4e8c6d113a11a364df801d000a334c4d585fb12b2135408e85570aea2edc4e48a6b0daa2ecc3f0868d0e22248461788e7030a05f428883a7029213c46678c678eb2178a5d9ca6b1a5e32cc32986630cc2333c4bc89cf074e11bc3f98d2a8a6725b45d98533130530fe535882f07a21d64615c789156b1aac3c2453392b226fc08e8005003a269c5e1853313922fbc4d584fb0c0e137428d8abb0d7e1b4c0238049139630fc2fe83c312f207bc0c2887115f21c343f087f7156a33aa5f7c4d50bf62f162ae867e8a6725645e18005003a20c447a8ceb12e6189c299823f135613ec723423f83f626fc08e84d50bf638d411f4bc392b200744df85570aea15bc4e489ab09aa17ec33f4bb392b226fc4b6811d000a007466989ab0bf62eca518c33f14612ece4ac89bf003a001466989ab09aa269c5d88bb7178627242ae8bb2978700743728e351b912ede4d5801d0aae15d44e48bb393e616925d8ca6b105e0f9c36a8d2f175f17643c44ac192ca25b45608991062a260a4c8c9bf003a001466989ab0bf6256426a82f3023a2594103830f063626244e486f1049e15d43688ce51a8a09ac4e587e1104a0e6c4e681850e5621b45f58b590f3218bc20e899112e52b064b68ac113060bcc4ac801d137e25944d3830b063226244e486f10aea20c447a8ce519d61c9c4b989cb0c4e1b3c0fd85fd047e13544d54ac192b226fc4b6811d000a007466989ab0bf62b025c4c62f03612b064ac89bf003a001466989ab09aa0bcc4b289a71582284451889c90aba0a0c4f989cb138e1f843f58b439a5e19844e74a11937e256400e800519a626ac26a82f30aea28444e4828313952b064df8959003a001466989ab05e618242e789cb142228c44e4855d0e761f843fb86a3156b18f44e64a318dca3722508c9bf12b200740028cd313560bcc2ab85750a622724189873b13121fdc73c89cc94071bbc16649f98dca0cd46a249eb8cc6076a4eacb1d01f9274e2d0851493a329ac4158ce51a5e25f638e83290cc21c124b0cba115462ab249dc33f1a8915f62be8e8692470f745d8491f82ce01f4666491589ba15bc50148ff810629fa47ec4dd1a5123ee4188575046a33ac29d8e0c91eb20c42ba863f045a) (ReplayFast.packedGroup 6 0xe6c42089a711d215dc6f18bff07c62a245f88ccf198e1f842378247051e27d446184a90862273241dc321137e00140e0807d003a182c0b381950736063c08989591082269c34a89c90a5223f44d585771bbe362c6f089cb13e6290466385f9100a0ccc39789890ef20924256c42d18a90c864df89591082269c4748695139214a400e81c1000a23f44d5857712da17ec25689830d8a0ef441d86090baa173c4e58805158207c40fe897912e6036431f81e108ce0c840ed8989033e091414789f5118612a421089a086431bc405a8a41064230e429f819f0d760aa4166841d08ba12a466388c30e5e2d8a560c6c50bf6047468948cb95f21c3241dc529107607c40fe88ca90770ef436285fb023a38a44388af90e1a1f843f98b42895b26fc294801d0382001447e89ab0bf6256408e8841134e23a426a8577095a028429d80b3016a33ac4b989890fc207f4219883b13960f046288184907714a42bb8ceb0fc226fc611811d14d6363c34f89790bb2296c66383b3049220ec41c88c0895b26fc0e08c230a52007400288fd135617ec4ac811d1082269c4748695139215dc520810906660c9c0648053009e03644c4897903e212b44e58805078206145d088c3095e11cc4c744ad92f207c436a8ccb0a52263c4bc89cf176611cc3f9882105b627344508435117e12b247dcb070e1923a634a89c9003a07042948577000a0bcc1888a41016a2622420c9bf0d2a27244ac8529003a070400288fd135613542bb891f177a25b44c4811d0bf6235c474898318462ec419e898b164e272c4f98583014214ec1cd83d919d6331c3f0872f049221043bc48e9937e17ec08e84d50a5215dc362824511d2272c1e18d2d051e02a4601897312662a243f08829168123a612289bf023a14a42bb8a6b1c7a30fc31f8ccf12e60eac0548d2c91af14a418682fb1306308c558898e8d2b14a400e81c1000a23f44d589590d2a0174039807512da260c3058d8b1bf11a564df8959003a070429485770dca27444e5800511f6269c47e89ab09aa1a544b6860b02ce01f40c7819502260e6c5ac88d7014202d46c58989130609143638d2c91af26fc2c48959003a0704294800511f6269c34a896d16b201f43058167032a0e6c47e89ab0aee1b944e889cb0bf21c1c26a80f3000219f46fc8ac11306224c36388e70ac3146428a856111d2235c27a4b59800a070403e801d0c1614a42bb82f3148202d46c589890612260a34ac529137e00740e0800511fa26ac2bb86e513a2272c2fc88fb134e26bc1e0869503fa25cc0598e03151229044c187e105e61b1c5608895169a2d063bc872b13991a564df8959003a070429485770dca27444e5800511f6269c1e0811d11fa26ac2fc8695030a21c45d08c0311862b0429d80b3016a33ac4c487e118d212c2560c959003a070429485770dca27444e5800511fa26ac5208df90676260c4c486c7048a0a3a4e8ca6b10561b346728377122b1c7419787048d2b26fc294801d0382001447e89ab0bf6256408e88fb134e1b9426a857705e6339452089cb014202d41e08989030a0c2417b8871130623c461186d104822d3c4c745918eb6126c3ee43778cc22064352423f8c160fa441783770d49070600e823f0c160014294896502ce24544d58695130607040f282330436089c4d389d10b2227224e8c01d0a5215d418a895900de26fc26a897912e6048c05189d113960efc2fc8ac1139a18f4412869d0ca619844e787ef1bf527464ac80a3137e048c00e85290aea1b9418a882b0d9a33944e8887f15e2273431e87370d3a17643c04af1886e2e224e8c959142a227407a81c7019e262447ac323131d07064df89590a521a544c1801d000a24544d5806f09aa059c0e089c911ea16444d347ad825a37f22c8c55d0d8a0c644ac806f137e1354294801d0cfe1c3c2ca85910bf2248448c89cb11ce28d45f58513038e13c44c48ccb0de2273c3f98797139a18f439b88210f5a1ed4226879291eb157447a89cb0bf219fa47ac60b07d220bc69783778bb230aa0e0c5290c1615d41bb89a7038207d410088cb92f234d44b941c1937e14a44d7831509aa273446588f512e6272c09180a30c5e17e40e049af8aea18f44128cea91eb15d441589d10d9a1a941cd8bae919715d431f8d7f17ca1a7c4e587e11032194c33183bf139e37ec4bc43778a5215d437289bf09aa29f447a883106ee33ac4e586270c7a17e434bc973139e273409187e30e56232a34ac9590a5226fc00e8005122a26ac03784d50d2a0794119821b044e269c34b89c90aba0c6c041897912e6048c0518cab01fe263c42d886304de20e455f82410e1e1afc44189f28d2f26fc4ac801d0d2a08cc4d382270436079400280830a5224544d5806f09aa059c30586d10d2e272c2fc8959003a26fc4bc89730246028c4d78825139a2b0631781c0935f1b4472a801d0aea35c4560898f113e033c4c8cb1d01e91a5e1f5882b03261e2c39f81468d2b26fc002808312b214a400e8915135601bc26a81670c160dd40c788ff032a36244e5839b07be333c66381470e5e18fc4d38697139215d434a869f03ea198c4bc4697937e26ac2fc855d13e6201428c8c250ef11a5600e85290c7e15d45f2869f1032194c3688e5517c6273a11fc23f12b22594035896c847f08fc4d7452b8bfa0f0c0c2441b849e))))) (q (q (q (ReplayFast.packedGroup 6 0x263c109890f12f128c64d586e500da15ec2d585a70bca2d64179830b05fe26244c78d3113961b1c69a896d0c2e27142ad8ad70fc21fe45184ad7944e003c2e085c715ad34d62bd8b59139616ac2d385a90bca162c0bc86230aea20c45c6872312e61be408a89cf030a1d3c43a8b4d0eee1f8c5184d318af616ac2d385a90bca2d64535861d105a1b346998ce3138a25b435e8557139e096432a89970236061443a8a1b0d121f9c5184d29980630f4147801b0a29342e035889110e2342a663ca1d191637b2641c06b01fe27dc42e85c91742277c0c280190a212f9e0358c69002200540c2887110ea30f450d8cc70a212f4e185828e8d9715ec5ac8965000a1794365861b0c2e18744e589c51356156c03784431392200c4f98bd28887020c1f286d10f72335c5dd82411312263c05282f908852f4e3858921154e239c34485c1001d289e4ef8c3d120a24cc5e946cb8af62d644b685ab0b5217940358be70c2629a436b89cb0d9627244e28803119e244605280a3131220ec4b948cf8abe31a466983131a521af2365c57b16b229a44e586d719e2141c13e80050b4e16a42f2858f0e0e15c419f8a0500b22a0c14d83cd07b2090435a8993132e24ec29f887110ea046c3f080a111e22d3426b88cf12221b2c513899c97cf2d644b6806b0bca320c4e48d3114d6272c4f989ab0aba34d45f389889a6b15ec2d585a70b5a179412586f1132e1a5c4388af90e161f843fb8a3097cf02941898be69a6315ec5ac8c83139225b403580050b56169c2d485e50b16188c2c286d507ce26ac4e2855d1a260284052853f1a531bc44c44d1399a609ac35e82f30dda31a43fe89cc99a7090412789890626110a663c5c10d11320e2bd858b19061cec3114c83867e1b444b6800507ce09ac1278c83014a2622641c73b1905264e34b818302aa264a641c06b067e15ec36880050b5617942c5862307ce20b4641826b04821b941278253198e04540c28ccf90e222744cb8ccd931210e415d4cc796b225cc1098979029e060c438889d1312265c497843b0575322e50d8b4d17a5092e1ec824b1579320e1f3833f105a32e426787830faa1d8c243870498ff200c34449919322224a63bc37306e20f141aa4c6981fe27dc43185c517352f9e4fb85c917cd317663b85b898ab05940c94c398166191429f4bad8de22eb25fdc7390f692fe609f85b497471b445d14afd8aee036466288311c1a0d0c334853d16aa3104391804b0e0a2bf424681a1099a100c1744bf1984631325f7c5790d9a1b9472d4be5904a1ed2448c06d1121048e3668122978711843da4bb78ec612240ec84cb07220ffc0d04bb3827616d25d8c57517f10b76363806d0786181416e8a1d18d92ebe2b886cf16a52e2626d861b010a04bc1128b41031e1aac02b8b7f8c3602142904b598af6162c4e04b538a4a013428d4b4389ce1cf430e8b418c8a04bc2da4b0988ae360a560c3e90c3a2a26097822514eb064402481969333118c3da497b840e0f0430282dd030a317443880151b85247e5ad872091bb185c2ba86370b16089c0978be50d3e29d440c867a90d3185c113812f032d057646e886902b923f60248451090e2dfc26482ef0f8a1d72475ca930f751116222845b0f2123a6535882f07ce210639e878a90771bc4198824f13311a5e08d83bb03091a5637888ea8d1b1e242d587828af700742c6456184e20f1c14e44ad87ce2c22226c3d317f50c864178922850720c419c86e703831b3c2bd8726803b0074002412390561e2a00ec9bf050627240e0801d064208c4294896d12b223f44d58577046a269c0f284ad0246260c1de8ac10fc220143f987ff1396273c4e68a6b1ad9048e2568283139200740e085290aee0c8410f8979046a269c611812313121bc405a8333049e2ea460682cf0592032402882a90536113435f89cd0ffe25ea091c4ad137e25640e0801d064208c4294896d11fa26ac2fd807309aa08ac4b98123046a269c0f2843301520ae444f8c2f108a386c124839b074e0f046638ccf16a6272a256c283139200740e085290aee0c8411a89a7062e0c441828983131239044c74283937e070400e832104621624294896d11fa26ac2fd895900e613541158973024615dc11a89a703ca03cc000867d0e0e1b94256828313060ef4714887110da227461e85610d8e272c3468989086602a415c4283937e25cc09185290aee0d046a28283104a20644e589cd0c5e1a5a256c9bf064207940e0801d04621624294896d12b208d44d385770dca0bcc67289cb078223f44d58073045625cc718886d13e221c461e87070bf6135407980010cfa12b44c48561016a1b1c4c1853798461b44127810b00a20a6a256c2f302460c24054898315e214dc4e6434786863582190c1c112b200744df80050a5223f42bb89ab0d2a2724190805d001a002c039807512da260c3058167123e377c6c58de1032a269c4e589f31482331c1cd85f9100a0ccc3978989095a1de2190c9bf0d2a27244ac8529003a070400288fd135613542bb8841134e23a4190860b02ce01f40c781951b1e044c1cd89791076260c3628a89139620145a08989048a34b40508a410212036c1a34b418a5202d46068109019225ee4c7847312f52a26294801d0382001447e89ab0d2a27244ac883b13061b14190860b00fa363c4bc8167032a) (ReplayFast.packedGroup 6 0x16402b8983102e16d435e819500da0c643b18113026a090425c80ff0722265c519885b0696135c52e835b06c2234c21e89250e651d9e2bd84db000a2d642f585f1138a1f544e545318af6001426d8baf12b227244b285070b1e162c29885570abe2d4c35f86d7138a260c36986a90d5618dc0368319139614fc2da80a102261d9c4b68085171208cc09a851d12e61a9c34f899700ae014c3f0881d048e065433d828f1a5a12d4449889509ae07644408b4d11a206643bc88f903561cb43184767822615ec4b2831900da1d9c0c2891b10e2300c1478247132e04ec05f870d0fc21fdc6b889cc908f123c17747679742211a298c57b000a136c5d789c90a6225b45c4897301461d9c4e588cf130601b418c86c301fe224442e887f13ea0a3c1208017048e265c1ed81350e920dcc2da841d0c4e06c2467c57b16b21d9c4e58005171225cc051808509b62ebc4e483e50dae23b45a98b7f0ade016402b89c5053a0654401824104a608644cb89790cae1a24483889d19991d9e5ac857b000a2e244b980a3010a136c5d789c90b161b4c39e83e916a62dfc641878b0ade015c4c187e1138a06540368319043203fc4bc88630cae2e6a298c57b000a136c5d789c900d61d9c4e58531143a260a298c57b0ece272c00284db175e272436b8b530ade2714488880300d62d6463488cf05e614c23b3c57b00d6001426d8baf13921b4c39e8b530a5a14bc2b785b5138a044c0c2887110ea285457c8a1b17ce260c18c87669a171f843fe892e97cf27142bd873d0da600145ac858b19e20f9c6d9878b00b2015c02987e1102e160c3448673098a12dc32b81e112f1287618c86c31a16224442e8871108f27d468e47d58ade16ee3698b5288331b2c4d389650af62d644ac89ab0832155c2ae855b139206cc4e589c50bda34844b6857b0366272c372896500de139c2c587d5138a260c31b883117621a7429f822d044219ec05080bf12e625e419c81150e46061437c8871131e285417f80cf01e906ce4a081b2883315ec4ac89ab00de00145ac858b083216ec2f785ed12da272c5a1873d128225cc64189c90146260c18c86c501fe21744fa89df051e006c289441992b22d64037841912da211c4e58be713921b0456b89c50466344c4c183191439344e2bd800507ca020c47f8a8900aa25cc2c180a305e628c25f3c57b12b2211c4e5841912da01bc3728d1313061b1c69089c517ce36064c48d31814a34c26b8c6431421344e2218004908f15ec20c896d12b201bc002858b16861cf44a089731392028c641898306321b1433f80ff0036211a641c3e901061b5473e878b102e1d8c2268271098a160a20cc95900de2d6420c89cb1a2627244f98c83131235c44c1831905b935c641d8d7112e61f8408a87b70e1535c62bd8b5915ae271431b86f1107625cc08a818510e221d461e8af9169a003c38585c70fee1dd44e6872914212b5e4018ad69a2701bc2bd858b0dca1f544c186c705ba0c2c17f82f31312263c5f389c50c6e20c45d8857504421a7439186f90cf52f9e5ac857b15ae1f843fc89cd0c8611643a187b48fab15ec37284e70da20cfc39d89c50a621af41208253049e265c4c4869710e2227405289890dca333415d8973087627344138e568a6315ec0028b590e521d243a186b9132e273413586970ff20f3443a899d169a1d4c3b9441982f215ec4ac806f16b206cc4e484191ae2260a20cc57b16b205e40d989c90e7a01bc27380050daa0f9c474878b138a1f846898be7014a0bcc20d898885971b5447441b38e7a139c2c586e50d9a20b435e87810f16248c1f383d104be1d8c1a8833919c634cc65c852d0a621f443ea85b5027e115c26682cb0366106415449418e7a1b341f489409a4308cc45cc6371761109e3878921163a239c690419b884e0d340cd835b07f222b645c88ac9aef04bc5844c83814a0c4c6414d718cfe0c6400a8c829a6301b41858a2c9213242434446cb8d9614a24aacc8b10e9243e0a981828d9725644d3857b12ca17943658983121e184c30d8a6912da272c4aa89c906321b0c4e2855f0e1e2c9468549558af6243c53489cb0c2616ac2d385a90ae21b3c372853f138a25543f087f90e4e273419c8e57017d25562f2857b16b225943658983121e186c4b68a69139615c436786e50b5616a435e8613138a25542d3853f00da34c419c8b8d04b21c9c4b98997104e206c34b89cd139e358643a862d1a6b195450d86849a6309040508b59131202fc12f82b708a6227c44b8c2f13ce060c0a781550b8a172c4bc899d0f76084c24483c5139e206c265495580da2d64179830b0e4e26243f0881b04b2273c4cb874f0caa1eec4aa8696921f2594365898300da179448789c9063226ac2ae86c5143b2874518cdb70e1d243e2bd8b5912ca1b2c4c1806d0b56169c2f286e5135628c448789cb0d8e34c430b89c50ab62b5c50e87e10ff228b44e68a11131134c62bd89650d9626ac4c18a31121e272c36386e50b1613fc03680050b4e16a42f2896d013e188c2ba853f014228b44c483391a6a2e344c78973022a06144388a15180603d414680c9019e0984131805b12f205ac4ce4a2d848a28b415b4c218b8e172c6948c20921f1b94036857b0b4e16b42f28b5914d618744e2896d0ab6320c00880a5014606144c4897310e20ce46988b09142a)) (q (ReplayFast.packedGroup 6 0x14a403f8b5903b217ac19e8ab116aa262c4c780c901b2160c4bc839b07ce0f341ec8657029e272c4ce899308f22c3a0ecc33d0af600142948c2312da08bc1f2804f96aa013c5ec41c7829e05fa0d5c33d000a2f0429440ef95161c3a05ec1ab134e25644b280ef130615ec29487c7138a18dc27381e516b2162c05e896d0c2e22e44e4831903b2071c4d5856f08321a9c34f86d30fc2207432989cb0e1a273c3a788ea838f15ec29487c7138a2d6405e896d03ca185c45c89c903b20c6431b80050aba1c3c4908919122e239c51a89e7038e26246bb897303d225e43c289111396273c2f6874f0fd6003c2e087ba83b315ec30b86bf0d861b144e589ab0ade076205ec57b16b214a43e389c50c6e139c00281e503f625cc46788e9117227245158d3113121bc405e853f0ade26ac2f7867e945715ec29484e707860edc4e589970e7a2eca474c57b000a14a446786370b5a12d45848d80919f15ec27386bf119e26ac3098a1c919f1b1c36289cb139229ac6bf47c783ca08240fb820312da25e44b9857b000a2b044e58529171226ac3638645025e2c240af858b131234c41cd83b9075a2f644cb899d008e012c2298489186a110e0f084cb0f8e1d72077c965088603bc4b64443919e27142bd800503ca0f94041861710d229fc4b9815f03d225e2077c57b12b214a44b288cf138a1cec4e484e7000a07ec03589731076262422188e901de109e36b8a1c81df259418980a500d62d6421389ab0e1e17bc07748e989ce1afc47489f3143b15bc5a9444392ca0c4c052857b0bca184c5358427135627cc22148cf8af600140f2820903ee25b44678978924b19a46d84911903a2a1a484c4e11ba11e160af86170b161cf41f4882f0f0a06546978047009619a45db48cf87ca020c0af8bd891230184490891b163a27d46a580f890ff23ac386467f8aba1b1418c806d0e1e19fc48d801b1455110e38780ef924224644738a3501de14621fecbeb0f3106ce1198a74835706ac4d3839b0af6162c4b283fd0aae06cc270844310fe106436786d30d5627244e5855f138a14a42bd8983096e29241dc8135132d21fe467857a896f21fc4c144438af613842ab89650b161b5c20c8613138a157c4e48529000a33c4221441996a6304a0d9c3fd12ca15ec2138529135612dc4c1855d0ab627244e281b31a42106243fc3c312d912de4d589830ab612d44e2442792ca14a44d5855d0ab6272439d89c487fb25941fe842712b215ec2708891073600142948983096e272c1e183b912da265c0428749026a064c2da876780ae14b455d44b78af613842948005175e272418c806d0da61cf45a9878b0f0e15bc3f088170e9a271443f876712da2e244b980a30fa9109e4b283fd12b222442bd839b16b200144d5898300de109c2f785ed12da272c4a08a89139225cc18c86c5014628c2213c57b073612dc21389cb07860ee44b688fd132d109e2bd85290366272418c86c5084d23f63a4813510c1233e30d8a691ade25b2448c57b0b5616b41cd8959130612dc4308997076e0ee44b6861d1395218612c8abc896f01b44c4830b0a610ff64b283fd0af60e6c5ac858b000a14a427388610dae33c45a985210ade016414e86b912b2271425b896d119e320c2f489ca896f15ec1cd88610dae33c4002852909ce148402c829d04a62d4c35c858312b2265c29685b50226014c02b856f16b2162c3b383bb00d6272c5f3878b120a205c25b84c5174219cc0be81e1029e25e2430c57b000a0e6c5ac886112b226ac4e48891139617b436088fd12da020c5448973014601bc0028cd3084e0bcc183829704de263a47ec86112b227244d5839b1122272c1dd83af132e15ec1298b5913961b042f680050b162674138842705e60c4c18382971312263c02388fc912315ec0028b590b161cf436a8c830f161e1c474896d0fc2205c3a689c50bde21fe5ac89cf0caa2422430c57b0a5200141cd86d1067e06cc13582531396265c1d183bb12da020c541827113391cce1298a7904961af422a86f487fb15ec1fe86d714d2186c2d585ad07360014678896d13960eec4cb825314f20dbc14e844104e20d52221c6d7150a016454143fd92ca15ec2d585a90bca0e6c002852907fa25644d589c900de110c39984270d7e27cc13586bd14d60cc437689c51312273405287fd0fab03fc5928710884f01bc21347338482093c4308988888715ec29480050b5616b42d4839b06260c1c4c4898f0de2093c12586bd1726265c36a808313960eec4b643fd8af614a4002839b0b161b4419f873b04d60904127825312b226ac4cb806f1312110c430896d0c460be41d0882d131e26741378bbb090e011c02484c905d20e441fe82a68d970c2c0e34631867e1b4465c4531848a218226bc135032512d62bd861714d610664b683c313950d86130828a835706ac29441d987d220bc119878b0b5e1a9a0d5c6cb0832269c2bd800509b62ebc2838b590b1e162c4ac8965139214c43b3896d010a2e244b980a306c217a44e286370ade08cc5a9851d0d4e1a7c35f86d70d56015c029881d130629240ca867b00da0c640898135096a265c0ec8247033234b414784d71126234444088f9035206ac21e863086c315ec0028b8912e6028c04284db175e2724283858f0b16272c369873d07d22d4c5bf8c830f161e1c2ab852d0a5e) (q (ReplayFast.packedGroup 6 0xb3a530c6111cb928ce1e682710b0528c65cd8874945713ac69c49e19052190435146eb8dd625024ecc6170266065a1a3c235068d264e40283c1095d262e31b84e70a7d25be21b84b092ab036c193810a928313a431b853e927b29ac41086a6925f11846e248e5901a1c9246bc24d016e00c2467c2ef05e20c7c15347d38c7229ac34e467581d612340f044b795e60b6223cc5f510061a2a169c45b08b2031a0ecc5eb03e60b4a0d5c959035607942bd858b000a14a40ec85770c6e074c5de89cb08f225b42738675096e260c4678071135602043098419175e2ac44c789890d7e272418087d2919f15ec4ac85290cea260c0ec81d3139606ac0f2800508f212dc273896d0aee2ef431b80730d8e233c179834313921f4c4c448cf8af6256429481d903a6272c33a89830d8e06ac0f2800508f225b403984b70aee2ef431b8a4118820284059897303ce25e406c8afd16aa272402588cf131e26241808a2c919f2f5c65086690dfd19d62bd81ab03ca001429481d908f225b42bb8c23189e2c9c06c80b312f2079c4b944798c6e15dc2c5867485a330bc47381810b9214520eccb5903b211e44d585e7138907660ec857b0a5206ac0f2857309b6271425a82d1139511e60ec857b0a5200140d581e50b1613fc4e2847912da01f473888cf01b2057c5ec805b079e09d2467c57b0a5206ac0f2897903da233c4b9447992b226ac5ac81d90a52260c03a89c5000a06ac0f281ff12e6383c05989c90ab21b1446b88e508f2272c1e189119c2a248461788e712220602472c6c512b201d4179833711ca146400a801b13122de438748e585e611a223cc1ab03ca25645ac857b138a07fc4b985290166235c4d581d91306001470789c90d8a15640f9897900ea162c520852f08f226741d5815511ca06044ec800e88f30f4423c48e58ab214a45ac85c9030221c457c8d0b0e15235e2bd85290c8a044c08d81c508a6265a467c0b30c8a04bc53048b9947a1dda0ecc529000a06ac0f2833d03b2308c5aa80d9138a07cc4bc483f8c3a250225ac58b0da629a420c404f80fa013a23cc0d9091205ac0f084cf102e19ca169c14f030506ae2bd81ab046a2564000895d0a52139c2bb8637177a262416989ab0c262d4c5d786a70d7e1b5c35489c90fc2260c29f88d70e1a09140508b7885a706ac4ac800112ba08d42bd85290aee2ef44c481d3139618dc27382d3130601d436384791392235c3e984b5075a12dc4ce807d02ca2ba23e9c245145a0a3c05088950a7e2afc376870d0cf71fdc4e6447992b200044ae82350af614a42bb8bbd131218dc2c58e0f06862bf441888b90dca36bc7068723096a19ec05086f9145a0bd44c742d396b215ec0d589590002257429481d3139617b411a8577177a262419e81d91846233c5f88a41131601cc55889c9019203640598583131e235c4bc839b079a0b4c4ce887108f22e9233ac07d0c2e1a9c34f881d0cf6057c06c8bd909822d522ddc245051e28b44498011185e38a2169c1831b22053c08a896e83a708d44178a4e83572d640d58959138a260c000895d0a5216ec4e585e903a615cc52582d1045e08a410e896d096e25cc4bc8071022a195c0c2887110ea2be450d82d313921b0c40187d285a72564000895d14960d0c63587e1104e31bc4e642d18af62564000895d149614a42b98983177a23944c489c9061a091436188030e1a246c48c89f5146a0adc00480a9051e25cc5c484b683a72d640d589c50b76272c2f4857b12b214a427389830b1626ac03a86c7107e08bc114821d12da188c25b897312f219d429a81150cae053c4e481850dca21c44358875180629b45a6892f0e9a171c3a9874f184232644ce89cf0516122c40d87dd0df2263c16982d103a524be5ac85e90af61ddc3ba87f90e5227343218a0b17f120fe0d589830b76272c363895900ea2d644e285e90af600044ae8529107e01f449789c90a6a0e6c1d68bd902ca2672497c00112ba39c44c7807d0af20d0c7068bbf188202844c48bd905ea0e6c516483f8356260c2dd89cb0d8e256403a8b59138a17a42bd800112ba14a44b684b70a6a27242bc8e0f0dca38345de8973014214ec4c48115048a0614438889d199a0aec4cb843f0e92282c4e645bb835615ec4ac800112ba14a42738983138a2fbc4e4883f045e25b449789ab0ae629a42dd483f92b200044ae8529107e26ac5258a690da62f6a41fc1ab0af62564000895d0a522fbc4e48983138a01d42ac86c5125e25b403e8e710c3a2a444c78bff132e0c044ce870f04c60e7c41f891a925f1b142ac895900ea2d642f3857b0e7a14a449e87e10ffa273432186ed0f6a35c449784551312265c18680a9076e28b249ec9c70e1600644908c2f11ce05f4488c5c9001d23ae4aa890e8f8f279c49e47858caa1d3c3dd45358ab22b5a0d5cb590af6162c19e8959138a076400085eb12ba01fc29484e70f0a1b5c29a8573035630e420c8a05043a25cc2d385ab00b2014c4bc81150a7e1af42c18ba9029e028412082530736333c0bf478592b200044ae8529119e27245ac81d90bd626ac0398785045208744b98979022a053c0be8871113a2be43e389cb11d315644f98e12919f15e44f047c792b200044ae852900fe0cf41f386d5095a21cc5dd8bef0482094c4c4898f1392265c21c82fb05691e164ac800112ba) (ReplayFast.packedGroup 6 0xa12744c05f041217ac487448389063a22789ca6901021b4c5ef85229e2310c43ff84b095c701f45714f0f944e145a77dc82b1df52a7e2368303153d3c3633287629e17059c0418e8784de3a1a784c3e50662131a783c33715413c1619285829e071b9c35e4f018686072a77fc2ff00f53bf63ac8a5880f701ec1464efb98be086c77cc6210d492fa65668be9157529fe1368a7e9def09bc06d8c2300b5295e36a83d514ad3bd632f8ef38df603a46794ef1883a3bbe1918d929ddb05c42f14eeb8e9e1fbc5114ee9909a21aa6cec0cb1b393b9e1f38817099d3b961e081fd030505ae0b582710721375e2b1854b0a35333e129836e806f00dc6eb477184a61cfc1b7475b867a2d5204cc6d70132147a2dec7710b7a1de210ac75b093a333c1cc87d903c608542c3c413034116162c385270b093b8e24181e0850f0ee41868243050d3b8612c86bc9dbf20a432086a09dbb197c766419187d208cc31081909d0f13f474340fb862603ea76dc4fd01ba197c02d83890bc53b6637d8d3896cb317c5b24c05980a1dda76bc3431d61255603f89549dab08c45ee8eb4976b19ac5da49598a4e256272ac73707ce3952769c1711ae93b4613283010519299e36984e514cd3b3e33586f710263ab2766c8310ad21a926d7c6fb1d91181633682191b5d01e603c86050a2d3b2e1998c849a9330bc58e8d48804b159427b8a69004a3a92764c32d106234e2763c6cd10563b163c086b10e39356e2728d5a98cf18246334ec383ca133a760c06b18653afe2ae80630a2d3af63c18ebb8d62366a75cc6d7010e0a725cfc7ef078211d46084a4794962e7a0e3c1f3038d03666438a4681af036406b81e0926f1fdc21b83c103fa24dc67a4eb78ace2aea75ac65f0c161a92759cac301221482758cc7b0e451116114844509993abe32f8a6b045615ac3524cf5878233d270ec6a51c3a1a72756c7550fb93aae53486d31619027e11580b10219027604f800301393aa62f48a3a8b2f060c2cb817a9d4f081c0bd859718653a9636c8a669d47123c3ee4ea18b420612143ca3f050d39662298e589d3f146c012c0250a453a762cf87789b87083c6e14e73841a39ca74dc45104ae0dca0b0c16115013a664178e978c7608b43534b2f8c8e2cba74ac6530bc53a4e39c8e918c723a3e0998e8d8c2e16d2271c4e30a41352e0238d4a9d1704c454d4d2587ca08cc4ec4d1b8fae1f7424287908d1b0f9c346424d8662093414c4a839506008c68d4669844219a469240fb814e03ea744c2131b853a1e074805a9d0b057c073805a9d071d1c1b94e77953605a411e860b03252af61078abc9ce7201c2574e718bfe1a22583cb07096139be3f787728cef0ca433b49018caa2402526c63f01722932736c30f096139a62d68a789ccf1cbc1da8b0a9ccb029c0d84e638c9a14fa730c13106de0dcc0c9844102d20d5272fc52f0a51397672e819494ef29dc72ec0210321396610981c48cf30a7419284c50cf1395636a8e471046394e2e9878295bb2c3456e4e4989ca02440184d1d88aa347247fc23302ce182c47f4b7390422dca723c6d507ce2dd2720c7371c7f1d5440587809c6b2be43884e238e5e0e8c3bc4bcb87ce2f2a26bc61b09ad01de10480769c3b08b4328407780ee03f25cec6e31739284e37d8a12997b094c65e4c818652320220dc335083538662a7871c9c2718ec333869e9c230cd46cd4e0f8d9e2b346fc4e0d8cc6182c34f4e0b8aa6016a704c2091c0718a43454dff8daa37fa6fdc3e51bf537fe12783e7066209aa6fec2ed054606826fdc083172537e626e8a1c95930c7c5644df38182252a6f6ca691619378e29380bc890320a4320848096bb02145ae48118f6a1ecc4088792978709cc17747b18e8a2f0a240c45b045a1ec42668481091e1e4a6f0c46106e5377e36a86bc9ba31b5c5864dc98bc2064a6e2c44906a92f6e1198bda880f1f6c0d08407099521de43b819c9b87067c0ee4dbf840225ba6aec6cd1ab936de332848f0dfa20743ed4db18c7616d26d7c1630ce92eae2ba8baa9b471b8c4138d9b8e4e151438f4d938dce0b3a6c7c81d099d2f6e30583e9105e2f6c53b4d8b8c56080c23c4d838fee1cb43bc4d8184b602b44a54d7f8dea1af26bbc6ef059d35be0878223018d2b262408ac8990309bc2c14a7f8dfa126c53f47cf843a3202175c7410b690a9e15382ea8cef126417741d783ae1a3c3e786769a97368c153c2ef09020a9a69cc7230d521c92206c2c7099a1ebc20682a89a5b1bdc3924ac58d822b1268ec7450f69344e08781090676031a687c34f08920daa685c66b0aa933ce27e855498b7316c2944bcd81b22f32669c2310c1606520b9c17300b5333e3348cf2999b16a42914aa995521a2265cc18b0bc5326640083bd0416323a64ac21d1959320e32c81f30d09313e3c086b9152d30d633286a2984329ac0914c138d9a2c9a5fcc34304b602b43738ace952f02bc54b4bf191420b5a5f3c20b0d152f6e2f08c2a97af2dac3884bbf84ba2ede3a286bc976716c429f4baf946205fa5cdc42d05692e263a2837297030a6c15083d504f52de6371881f0e392c9e12e8d0e961f08bc584c08902212bf63088b8095af10b42584abd87a63252558c8c51523227415a4a898fc21322543c0db065e042a52ac3d314a929fe19382ee94df29bc16b4a6d849e)))) (q (q (ReplayFast.packedGroup 6 0x28227d6c57301313eae122891b123227d451a828f00120af27d4c5730969025e26d8573012d2e1e04482230d0e058c5c34fa789d609546ae4aab900218a455584b0850302a41404f2781523c9a609c6e509d6304a0dcc0af0af23e0c37284eb184614fc0dc81429f4b02a45814d878c1618fc113812b0d3e176c0c74a258126361a254ca2509513e360448f8c9f47001c00248b980e217c445c4c2384aa308c54b487b815218b408a887b18dd3e862ab86a68387191c23081c2812f025c28e4f9f89b6186c2da4f9d8af202bc29f4d6b8d9e138435e46e98dd2139c3a186d11ad6001243ec87d06b513a64a084e9004e3e427cdc0290d792f9631c8be49f3320242dc4f9789c210620e1c13b0385242630d89089f2b10cc1594f938bd630bc553820b0d1217140c14e5b8ffa25426b8c6cd1cb52d160448b448e73208c39c8d709f2329ac31b85b4968b0fa45a28133045e065a047c255011d372e0448dca9f1f156c4a84b7d81122df27c6c13104ba2a5a3e7c0af0f9d291609e84e9015e2912622cc4503093e2e04582a090fb21f40d44f8989d61bc412d8cef0d7a16cc0a149db88b2276a7c3c57916112cc605c8b3093db18f44f64f85817225027c1c3411f03022c0884f7f8aee28aa7bec32701e133be05d84eb19dd3dee05d86f104b60b3a55cc56f15713dc63fd8dbe85d729ac09e82ea8dd715d4375408f8266023c0184a7194e203d2292c08d0a493db62f385590d11137e26f808d0a393d0663a86849e7302244ec493d8c7224f2793c11d1c5221b44f88071086609140d885991605318617b8c609573184c55c4f2387ca0cfc150473387b21cca29bc3350a6d22160f988849e431b447a04df787723c9a42bcc7910ad2ab62fe8aac8bff17fc6fb485f80be217a017c0b9005d30963058c24915b1cbc4564cb187ae32c276dc0951e4536ae0358daa842b05bc10a42878d860a1a6a4c05f1a9139860b88eda9c0b0f6c730453180da14c229ac5e90a69322e2f48c8a944f17a4513429183f20a4258bc7f9162d34a603a8d289b1b01ac7024c6b810231aa45ec5fb1179148e2ea8d8c84af095c291460180e6180236cc0031e41071e32b81c6804b1b640124ebd8d9a3af253bc61114ed237629388dc995707d4655486f80be21ba4f1c1f313c52f8e1d48be29c771b3c71d4e4d8daa3932794c4771e51367602f8d9c9a97012c6a54ac58ab22b1233bc26d0ced2b762728adc896b138425a46eb81761baa6b8c6f31ae108fe119823e966b024459a4ef5827a3dc276fc6d11ed93b2e3668f389b5b08846d64ea58ad23bd273cc22d1dbd39460458eca94ab059452a4e0d8aca3a920b0c3cf02c136a610d8e0c9abb1b8c6ae4d25811e3492690c6d51ca12bf61eb8afc93c308b44f0492584422492476c6171a411136041844c86630cc473c409b813623b22bec2310af92a760458da891df20744774a99825a2a72310c62115310e1e02a8386803b162c00e4f6984de3da2612c58b0a4e058c10d818f1d6a383409588250ca121462fc8779184a143a291c451058e0b3c151802718ed03665618c870d9e148c00280d901223a7c2c684f710a1148e5618c87010a148c29284f90a52136c4284f7998f630a20bdc3bd03fa05ea719cc23052d239637b88e49c231b447084af19c6606123d0c205100218bc21b88c7118222045f58af10b461e827bbc6d11e6d3dd65ee898a9ee707fc5044f718e9209741b948858cb2320c0a588848dbb180c1d786dc986305a46184f6f8bea28ea67cc80d19f1337e1ed8cde9edb0cfc6d149618d1625844824d4780be241c4828a151742351c07b4385870a127c13d4387870e05d27b5c139015600c250bc6e3142d1b763f687510ee515fe36e857f1e6d3da618e829a9c77159427b84e50a3d22b608f83bb1c751096124842506b622b41fb4cd580de335227dc4fb17d119a607386689ecf1fcc3dd4b4b8dde20845a5497b863601ac2ae86c112f5180608d860103093d9604188569c9b0cfc41683e704d61ae47264f63867e0f942c14f6181060f9454d4ebb9d761e2a7afc08304e20f4c14f4f4d9e9a21c2337c66d0cde178c0f084890ebd3d761db81849eb71cdc5304f59810e2fa252bc75914ad3d5e3ac83d1178d32c63668cb09e4f091c3638a3d1e4d2f862578be10f793d560428ac315753d261dd82091e9124ae3bb892b0f753d4e37b881b1a713d463058edc9aab20ac6aa4f4f8be21a5a7a6cc0314853d260358f489e9702945814f498c061a5c5958772837b14f429c81bc98ff17a463f4f478df63cf26d5c11b0766081c6d54f4582363d0e1d982071b213d063738cd7049e0cd45098f3f87a609ec14d4f3584923cd279ec6e706461c82634c5eb18d127a623589e89e77046c1d98c451b213ce6371881f0e4d3cde1a087209e6b10b415e4f1f97ba20ac78f41c78bd6053c51081c69e6724cc61e85149e631bdc69c4f2f8daa0fac1504f2d8df62f5619d8bd49e57046c1d08155030126c64df85271361319e32f8c669e531fd40fc84ae9e4f1b1c3ba400f8bce003a790c3d702ca01f45ff8f210325124e24983529e4b230c6474f238c220dd45c58f218446051a1b1c42f02420d8a52bc27114ad3c7e3728f1d8682351278dc431100212aa78ccbdf01313c5e19b809e89bb137420c4405880a1e4278ac2f50486) (q (ReplayFast.packedGroup 6 0x261c4db8971062210cc25848cb8a82152c2f8820b07820e1c4878ba1118621c457988070d9e232c4c08b670dce2f5479e872112c60bcc736c98d1bbf0994676c0cd05b12d9e10585b70b1a13b44c38309193212c44dd842d0dc62efc4ca48cb8be2082c1e08387121e2e84461886d17d6201c2db858d04aa3fbc04985ab1ad61b8c37388cb12c626ec4c384351cd9232e12a88070b6e16342768f6b1376261c4b8862d0ed50e1e2db858d09da019402f838712c63c644c048798aca1b3c28f438780be019402e880704160f042db858d09da15342a089631302394412a8fef070e3dac2d680310142261c4b889b7062210cc432cb6705710e1e2a086cf0a96017c4b18bd50b6e1634276805d161a16b42a68549100e082c00182550c3215fc1a080311ed61b8c7bc8d390536028411d8835070e0e140f181991376261c4b884350c5a33b23a0c5f7041621744318ba1143606960c2859d17cd0676774859681df270429480ef0a0a25742c6858f09d60e6c00088cb12da269c4e2873d167e054c1de85eb04160ecc1d389ab1306019c12a8ad70dda1bc437289c90ab220244e68997133a262421a813d148a3bd43a083110e2225941a5834f124224644d08465185e2c7445d83f9034a05f46ce819d0252219443c40ef81de270256bc2551bbd03be4ae850501de14a456b858c9acf1b947ce4a85950a16ac26e4ad78b1e13ac00089cb12da269c4e2873d167e082c2f589ab00ce13cc487887110ea2e8444e8c3d15f2286c4618d670a2e144426c88d512262b5c3f088091002272436489cd0dca190c6ae87b51f3a090412d841d12ca262418a82b495af1afc2f5820b139613ac5f386271e1e260c36289c918261b944cb8f9d0d7a259412d831515ae2622787c6bf09d609f412a86c90d7a1c4437883111311359e2f5820b00ce243c5d088c30e7a13ac2ab855b0ab225944e480af0d9a1b9429f86bd0c86096c12a8983139a32644c449318b4224c26a3c9051742017c6a38185134b02846b340ef800a14a43b280ef119722644d340ef81de257429489a509d627044b68983134e27142f8815300ca082c403818310e221d461e8a1b169a26ac36384f311963aa428b89c90b86156c372868512ca189c7ce49a581de2574294858d0eca27044b689a7138a17c41058807134a27244f989ab00ce13cc2ac8f0e934b201c10581530be2095427586e50da21af439485af1f3a259402f8c3310ea286c5a687730b8626ac2ad868881df257428285290b1a138c294858d138225b44c185f1134e27144bf880701de13744e486c31197019418b820b19ee243a26ec6cf09b903be2d685ab150a03bc4e48803100a2692077c5e512da27244c180650d86232c7f882410d5e31242ab857312ca0c64077828e919701940a985e51496259418c88cb10e23a2461989a49fe313ac54b803112ca02847f88207041226927f8c31900ca054c4fb855f1389138e27582550dae138a7f7c6d701262b727f6cad10a39302660485930e253fae2b786d315a2365a6b4c4eb0c12162c2ba8c130d9a20ac09186e5156a1c7439386b90eaa17742ec87051d3e1a74197809d0a7618fc6b445398c1613ac2c580af1f1a15dc7bf808904621d2c6698a9b166a176c01586e10d3e14e435e4fe981722eaa7f3c607149635ea512c6d714493e960fe8fa49fcb09040184f3984623ce27e0c3b1051d1bce3798998949329242b78acd1f8104b6111812d153517fe2cd85fe94ef058c10b8e5c843308640b18a769ac704ac05c8d629167095463c8f228f9f0224117833d0f9e22cc2c14b358ae62cd230cc6d10c312c6e22c84c884a3094458d47418e820dba41cc249014a20e27e9c22f0112065a791c6d11e45024656180911d6614743578cba9a331b6c68c4cff8da633fa5dcc11d00e6135457844d1905a0d0c26849618c0606144b088750b362ee2671cce304f5183639f84eb0da618347e94fe38da618343c34fdd800a13ac7ee4fe188a604dc1b94fd3964e1e1c2978fd28fb30cf468144018eb21b544168a83067e18c4659826d0e0a17542e7848b07261f64264840106a52ebe37286cf0d79002e34489051742060c0058bae9d0720b436687828e8f1d1c5054a318bd628c46c84cdd827a3372541c6d11505337622a8e82967f1cf42738cdc89c7024c59f84e30b5a32ea26ecc8709b93f7e0498b3e9fbb1b4c21c4fdb990e024c62446198682340a292c6190a492a163728a85004635aa681c2551f152ad655a8d029bdf01d42fc8dee9fb308d419e84d09faf089c3284fd580d60c4c0528c6c81cb03941464fd1924218ac7e84bb784a62eda7e9c5dd0a353f4655384789f9f07ec0518b02812b0254193829e9f9b006c66c48418c3a21027e5c6190da61e2a7e4c75710261e0a7e3c8030bea1de27e2caa718fd025e561809695df08bc0448aee949b114c5264439949615cc59f428188720a027e1c5cb030121ee0ff887a99bb29a425a8cdd14d21b4c2714cdd804233742da4fc18d563a7a5e9c24317a5310e62181809f7f1bb45df4a6d816a0ccc5364fbd8efe16d27ddc08b1ed529b63788a6c93af275c6c8468782c61a1a7dcc06d062a28546018c7d00260a124fcc57513f127764ee845d0c993ede3988c44949f08c45274b838c862e0a7dac45d03893ece22f87b49f6329ac3c04faf83fa) (ReplayFast.packedGroup 6 0x10544d48fcb07ea0f44196899b131a099c6764415861609f4001895b0a0e156c04e80ff01fa0284053803b12e20a1409c8fe4871b1afc57c8a150412000c4ad805f0b6e1634276855f06321b0c36280fd1b3a1c444dc89a9019a25dc3f887fd0e7a29a4755898d137a26ec01180210dfa19c435e85b50f4623321c3c1c712c6000c4ad8e8910e22be461e8a150412017c2f582e3136e0e1c4dc838d135215945b389bd1ea60bcc196814504ca26321c6c4f30ab601e21c3c00312b6017c2db858d09da1cf441681a7130e0c2c0a2803b04ca03f44c68557065a3b62171c55f06321c3a0e3c5eb0006256c0e3839b070e260412a833d01161f6430c84ad0d7e1b5c4db89b91352200c2ac84f300ce0b8c28b4387873617ac001895b02a616dc2c6806507860edc4dc89950e7a149409e825d06e6337474d89a908a626ec4c384f312e218b40ff838d136e1b141c3438d868631ec7a98e83137a1d341c643878ab21ff41868712838f000c4ad85b70b1a13b420a89b90e4a260412a833d01163eec4b883870d7e1f6463183cd132a266c08b8753144226a427986c1038e26dc5e7897694430cf42db858d09da2f7c04c8c9509e2071c4bb43878e4a260419e8415137217ac1c389b718f63b7c7a989bb137a1fe45974387867a10544dc85eb0006256c0a985b70b1a13b4401838713522f7c36b8099192a1f642788977079a195c4cd875314451c9620a89b90bd6000c4ad81530b6e163427680650e4a1b1c36189a9136e2f7c0468cbf06862f3c2788f5312ee26f432b81d90e9e2882392c415137217ac39289b7068631ec60ccf53137a2d9e3f68b2f8e9e195449547258006256c0328415137216dc2c68803070e26a45ef808d0e4a0bcc195870d131a246c4fa8ed08e4b000c4ad8065192a25dc0ec887118062be4768870d131a0c340718c85130d105620a800312b616dc2c685251352019c59786bf0d8a26dc1a18c7b105a368c7a98725192a26ec4de855312ee1f9c7bc89e304523c3a597c00312b616dc2c685251352019c39e85eb09da0e1c4db834318f620b40d386cd0e4a32544c386fb12ee26340f982f504ca05121c3c00312b6019c27985eb02a6156428b8c3d13be21c448d890f03021c2c0f281ff02261ff44b88387137523ae1958ca4919b205c6a6424b84aa1d2409e824b06e6337422980c50c9e00c42da80930c4521de596890e90ab18b462e47ab8dee285a2e6c5eb11d511ae0708c1888cb31ec64a441593020fe61f382550daa0cf47c543f58d9a29a42b28e9f0a9634e21c6c7e70caa17320a2c145121d0e1e0558b2e808b01144b541a78d9a3c0a022c045136903563ed81e305e210543c840459d520e1c2db858d09da011402e80671d5626a2022c9a30b6e163439e84ed000e01141cd83b3074e0ef44ca899b130204f412e8d2106e60dbc36a8ff3083a0d2c1a789a9133e0e344b1855b041617ac06a89b71aba3f244dd89bd10023694235890311760fd206ac4f30416054c2f5858910120c6c3888921123230bc4738aa7163a22ec0be851101aa03fc6ce83f909b2069c43b88cc871b1b5439e84ed1a06022c7dd8333053a11941c687aa808b082c2f585b70b1a1cf4276890f10ea2e8450d88c3008a26a43698a691d5614947f980230042258c4c085b50c4e03542af89b71e0635744c38c991375035610585eb17ce3e6440089b71aba26ea022c5eb0416243c5d088c310e2227460185b70b1a1cf427680450ab2156c4db89630d9a3c0c78c898713020c2464c8b6713760a3c1208d5c808b13cc2f5820b121e2e844618875143621c457c8c3d113a054c3b28589000e144428b84d90d7e233446a885512262d9c4c086c904aa20243888f6d05e60c6c182865712c60354045804496cf1afc2db858d0e7a13b436289b71e062d9c4c38801061226ec6ae824104ba0ad421689949e07096c7814ff58f221f7a7f9ca691fdd3fc6193827b0539149627686d317be14923d5c7ab0f053ef63668fc89017202c3ab87829e3313b404582551ed61b5439e80030c320d0463d8d5d1702193c07186fb021634e40138fbc870f0e1c754c00312b539fe1878864991712c4219863494e329c425843878b6e0e1c31189a3191626e26d3c7431cfd322e4da83c10be2054c10588071352019c487887110ea2e8457c88c3191626dc36085590e15322e5a68a1b100e16dc2c684ed1b4e26043638ea919161de42e1874f0ab61ca434289bd12c6189c37b85b5027204f44b889950c5a10bc4dd89fd0dc620341798eb09b4f13cc40385b70b1a13b412a86d11b4e258c2ad86890d16170c31387730e521af42da86e3027226ec787c62d12e1369e368825509da022c63d83411ed60a6c4b882611b4e0324728810b130e009c21984b105ee263450986b10dc6232e32785b4870f268c4dc83871369147e18a814518650e1e1e085f10416201c1c3890f10e22e8450a8af91186232c7878f19041616dc2c684ed04aa1b5c7f780930b5a147c01885570ace02844b180ff063626da787c5b70b1a13b42b286cf10f23a7c01180930b561af44c086e716cd232e2f8820b07820e1c487887115f2201c2a6854111963c3c78cc981136e1b0c18b870c9e1f17c410583c1121e2e84461887115f2201c0498f0f12c626dc2af831b0e213c3e12a820b0b6e16342768e511ed6))) (q (ReplayFast.packedGroup 6 0xf4408b89771336364406582671dd1118618c806502a611844dc83c30d1a1fac3fb8c5c8d1b17c43868921123630bc55181830eee07943a78ab313791186032882f0e7a1b4c74b8fcb124625c41cd83d1132a07ec4cd811713ae37521acc5ef09e60c762ae89f6849716dc2c683590f4a2634180800312b609942db858d046a2acc4de806502a6092c4dc85f107861d3c3f58a3f1da1092e2db858d046a2acc4de87a5131a000c4ad8a6b105e149449e86a5135226ec33384f30fca25dc38680d1109a245a09ec7070d22000c4ad81530b6e1634276813d12c6017c103831b0496260412a8387135217bc279855d08d21afc36089b914d61cf456b882312e21b243c5878716e61f8440a87630dea1c44466892105322c7418e80fd019a2632125c691027a258c18d800312b616dc2c684ed077a092c4d48acd08c21afc3618b0d1372008439e85b51046189c31c897113761ffc21b8d3f1b7d118618d800312b6017c0a985b70b1a11844dc85f1100a33dc6194461959a0c6c276873d1d56208c01089710b6a18e44dd87ff11f636fa125c5ef038b15745e8413d8006256c0a985b70b1a13b40e2898104aa0e1c7dd8503135225c42f78067057e04f44dc88051dca21d455f86c10e1904f627682551f7625c40fe808b0e0e29ac39e824b15ae194c33286670d1a26f44bb813d0fe611dc4ca83b31a550afe1888305130e0afc4c641c58b6e16340e283598d8a1b0c4d485251371071618b800312b601941de81530b6e163463189b90be220143868921123630bc4fa8aa3030606047728ed1051e33d43bb81e503e2044c1ac8971131a1d343a78977132a18ec05581c5137a199c24f846108961bf47fa4c63862e000c4ad8065077a16dc2c684ed14d61cf42928823135225c42f781fd121e21c457c870d0fe61ffc62ec9bd1376199440746918006256c2db858d0aae158c2b585691352258c4db85ef09e61a444d189f713020b2c4dc86c100f230d623489df0626246c4c3870b0fc21fdc4dd87430c721bbc50849f78d8a0c6423446918006256c03384f30bde155c0a985b70b1a13b418d8bd11302095423486bf0d8226e4535873d15ae208c4b886c90f161e1c40a86910ec616d4466802105391b2618d820707360f844fb885f132a029c78886c888d311a475f4bd18636081c1de86c51a9224843874b6d906208d41a18c290aa634e2529c15914a52cbe37d80eb0ced2c9e40c8f3095bb2b3404686cf15b9203e31c880f0d39294e06581e914a5211e32d847d0f85207619288468f4b08d447544058a8e151440e848f1b6e1a8426682ed0f4a1012559cbfd0b4e288640e8c34922704f474d80c5006123de0bf8ab30361208e09c8db0852b15a427681390c7616d434e86b11c3105d62c6873d0d9a29ac4158781024613b40d3856902ea1e142d8863b018a1b342c684ed04aa0f540188763052a34b23c2c5b50d3a30b409c8667046d05d61ea83411a5a1d8a06ac17504f21d8c24f80d48e2f1c5c2aa43cd909a28bc0648b6c849713b439e8ad7079a154c125468d8b6a00c431c80ad0de90f365ee8e510dea20843e94387959a3fba125c08b17ba13b439e8ad70daa0954001824b0aaa2e041998101127a1bd2125cbdd04950afe0718e508497038c2aa4045808a25aa0e3c33f0da20954001808b0c32071c14d83cd0df609ea0e3c33f0da20954001808b18f6186414d8d39079a130c475827a808b01142db858d09da26d40e382bf07360e1c4dc83c3077626041258994870f0e6c0e38963041217ac001895b02a616dc2c6873d070e26dc4168e830d9a3f2c3c5874d1352169c2d684f30ab609447de89bd0caa23dc3f389bb1dbe1b8c3a38981076e2652128c39b13360eac1d0898104a226521c3c5b70b1a1cf41cd82090006256c02f85eb02a613b4383855f070e1afc3c28995076e0e844c0899b04aa2b5c7f989a909e6233414c824d05e60c9437a898d1046202c066868d137a03f43a68655145e2162466c26104da263418380cd0f47214c45482d88f0b1cf4276813d04ba337474d86f5164d0e1e2af85b70b1a1cf4001895b00be17ac276838713022b5c7f989a9071a277c48d870b0e1e1ff418986c9937617363778986870f157c1cd82090006256c1db831905c62654490813d04ba0dcc74d8b1d08a6261c6cc80a712e10afe4da81c712c60824001895b00be17ac0a985b70b1a13b4744887110d621d450a8c3d15f2279c50d83871302173435f86c913721c944de82bf136e3b7c19f86f7103626ec7a9871f0ff2155c2b286b10b72188c313862d0b6a04e44b842bf8d7e09542db858d09da157c360880318fe26a4388865701263fbc1798307062625dc2d685ab131a261c24880310d7a1bf407582bf05d91b2635f8981136a000c4ad85b70b1a162400387651fe6140c4d484f30ab6144426c88d512261b2438385850f0a26f440b868d0e9a28bc32b89770f4626341838c728f4703ac5e847858fe236922e6c00312b63a244388c3d00be17ac2db838d13523fcc4dc8b67137a10544db833f0aca3d4a20ac20900be157c40185cc871b13cc6a04387838e258c001895b1d1221ac4f3887115e6300c50a820900be16dc2c68387071a26dc20a89b90d8e26a42b28725137a3d4c179832d1cd91c963f68784882b000c4ad84ed0e7a20b40d389870616) (q (ReplayFast.packedGroup 6 0x17b42db858d026613b43c2898718f60224001895b09e6268c2818aaf0d2208c4539824b137605244de874f0d911c5e0018c7904aa1b4414d82a107a609ec37d84ed026631ec7dd85af01c61c5c79b40c5957a031247dc5b70b1a13b40228133136e268c47d831106361e8e3d1898691f7000c4ad89b70b6e16342768045026624944c08255011e045c0ba80a1137226a440284f30d8217b438689211232239c51a8ebf12c61e147dd88fb130d2496001895b0b6e16342768045026624944b1893d13721cf430e83cd0d1a26a431386c509e61574234870f0bce24644da8beb0d22208c4dd89710ffe2d5a49ec00312b624944b186c3077e201438689211236239c4fa8037127a26a42f68ebe927b201436183bf0006256c386891b154616f4394892512c601844fa828d007627ec1208921163a16dc2c684ed008a04cc5618e490142224407a855f040226d44118970924b000c4ad85b70b1a13b4022813301121e144c3892513720f3417689a9136a1b142798069101215642f38712924b000c4ad86c3077e2014386891b123227d451a89fb048200c47b580a111f72cf44b848d981c629fa466caaf0ad208cc4188b651197153c69c44078ad236ba1c7c3e90b1a187439e84ed0266000c41781910466208c55a84cf080e0e3c3b1484d8c8e393a423c4531de91e8e4b187858112035238cc6cd0e7a13b412a8c7907d62b5c797871910811df62b48aaf0b1a13b4099800318f23c8404780c510d218ec11383d30d3e063c333817685df1b340cb89290446193a0ebcc7b01c60cbc37d8555185234e40eb82ee85db000c2c684ed079a140c30e873d17ba3ce417683d704961b3441587630f011c5e7bc86b10dc6062c46546c98ff61ddc511892d0ca62fac34f86270ed516be044800304aa1b441a083d305362c8413d438388e20e0a014c58d0266022453982311e722f7455784ed000630b436486a50b5e1544333810902ee00a41e988d8880f2acc2a28ab30a8e20bc332875702ee2494248840685873bd422882c28d932abc568856317d2152435246a3951a145a348c4ed0e863a4224bc4970f21100e0348c9685db163427681330112035453982311e722f7455780030e7a3a4c1eb86f502ee199c07086a502121df47cd411798f2045a0efc543166605dc24681df098e0bb420181a0858713b41ed874904ba33746bf41178e7a13b412a808f022e2b5c1618f2e8d1b1cf430e85b4879b2b44755417595863fba08bc13309da1cf430e86d515ae0fac2da88410f521bd2080c2551e5d035612d8ada808b16dc2c68003008a25ac4ad81530d22045c4db80d5106236bc5b6898d12c6033402f8101137217c40ba838713023b7c19f893b13763d4c69c86e7137a153c4c3874f0fc60be41e685a71a2a08844238976879b20c474b8ecd0d3a25c40f28627014e10fc3ce8bed01e90e1e066826505fe1e8a0bac00312b613c427989a9159a356a080c00312b6033441884ed14d60b2c39e86cd034e048c4918981130e0e6c4ca826505fe222478a40d58006256c0a985b70b1a13b44d180d5130209541c381750da226a44dc85ef00ce0f040808963040e30cc43a8ba1169a230c09c83cd0b563c0c35e89870dc626ec3fd8c8c879b16dc2c683cd07eb1fbc3fd8c5c879b16dc2c684ed095e12c4233829507ea1dca14ac74d0e9e26f440c86650dee1f7209cc30f0606261c7a3898c8203000c4ad85b7070e26a403384f30bde140c368825502a61634276808b06823eec593829b12e226f41308ee50fde1d3c43589e7079a1ef437d8475131903564d1800312b6054c2db858d077a01940808963040e0c5409c8acd1ab6152406a89b90be230cc43a8ba1169a230c14a84b10fc21fec34e863913750a563678acd0b6e16342768295137a1d3c73783f58e52208c78189710866261a14acacd1ab615243678819101e0a544dd843712e103565668d5b0a9a15242c684ed0d9e375c18a827d00061cf40d3882b07ea04f476387d31046261c3528345113a26ec11b80d5118a323c3f48757137904e618a82070202000c4ad8065077a09f40a985b70b1a13b44d4809d0bde30cc4388ba1142a300c44e88c3027a26e4363851f051e00ec12080f5014200c409c85b30b6216b44b887850a4b3dc4230c825137504f62768a6b0e7a069c411898712e210cc05382b8820316dc09e89b915ba16dc2c680030a0611843f787fb137a26ec31c810088c326a4363800312b613cc2db85030be201941de81530b1a11842d38101137a1d3c77588770ca6196c0f289770d46038438b8c288203206433286f7164e040435144618be201941de8153049626f43a78eeb10ee194c0f281fd0d3e18ec4b8424b9032199437b8b270d4a04060808554827b000c4ad8065077a054c2db858d09da29ac39e85250d9a069c4158123104626a43c0898712e217bc279874d061210cc0fe890f10e221ac5d0889d145e230c15a8653094e090c3528995043e0f2c4bb846f1335045e348800312b6054c2db858d027a268c08b898105960e1c4dc89a90be21b04279824b12c6157461a8ebe849708d43d2833d1566263464a89bd12ee1d3c3f58846822f04f44d186910006256c0a985b70b1a0194125896306b226a456684610d7e1b0c74f89b909e21524417873d12461a9474b878b132a079411089710736) (ReplayFast.packedGroup 6 0x2b4570484d8112000c12a83410da23cfc30c480f865e038c7bc47db86aa0dc23d2c25d02621d123d1c0ad1e0d19e612a8c790cf11e5663c860f09ca37423c8c60f1ba11e161e788f28efb19d413b8160832320bc0c847458e8a337a39ac027153519e636a81010cf237620c8c3e90c222ad42f081908e3308bc19e83e51536009c55043cd89ca0f3228ec0890c1e139427b8bdf0a391c5e117808907b63a2a38ac60b09ee2b442b18aba8d9304c41f18a9a8c6b04c46f4445d88ba0dca319c49918b1177e0fa8d528a9b02242ef854d031e009c0844603823e3d7223fc47f172916fe3878b251b3900a6014858b136506be5ee8235156506b60d789a5035916f612d84570a0702dc6c944ed8e861b8c413884c8917180c3b9438f83e6357a18fc6fb0aca1b3c79e42ef8dc62efa176c659109d0b0e10881e0851302345ef810a849719942b18acd101d077e05b833083af1bf4751417597ba08d4510415984ba337209ecbdd0f49045e19b8d80818b2c1c38a4045886e303a014c0290a5100d604684e5197d00a62db8003008a163409984ed018a00a4179895b006a20fc06c88b3119a26e44d48981136a1b1c03485ed022e258c17f830b071a26344c388df0df6279c39289bd10363d4c24785430a8e1f6c3ee8ac90ec21e441e78b1a822f08bc63d878511d6261c17a898c806b000c4ad802905e603142db858d09da011409989b7006a26041f28d2504aa31e408b8175054226d44dc89a90d7e200c2f4855909e61c2c490891711ce279c75f872512c626f411787851f7606344c382fb131a23ac07186fd03bd00d601485b70b1a13b4022813306320c343d14029818a16dc2c680450266000c4ad8029107e036445989b91352260436384f300d217b401a8963027a26d41c6855b11c2237c4ef88e717d6279c42e88930e4a374c4de899b10360f3c245815908060a241dc8241132a1d2466f88471dea26ec4b88177883a18b43fc879c82b3099401d898d01fa0cb4761413d8006256c01a8963008a031401488b3130203644d4806909e616dc2c68aaf0ad208cc4188407119a2d9474b898d0672199c4b88265130e25dc0538a52806b031402285b70b1a00a441f89b901b226a42f6800312b613cc044822f068631ec5e788cd11d63d4c4bb89b5131a26f40ac865708fa1fb43a787c28053000c4ad80c50b6e16342768045026626dc014898107ca3494047811702ea26d405089b91352200c2f48ac509e61b042ac8919122e11a43898a351142279c4b18033006a1c94117833d0f0a0b644de8987131a123c62382b8805326dc001895b018a16dc2c684ed008a00a44dc873d0c3a0f345a289a912c613cc03486c50aba1c3c4fb89190b7e179c51a8387136a2634348838f104626ec18f8971130e029c21f82b8805309f406285b70b1a13b402281330eca00a41cd83b9132a1d2412e82c3108e1b845688ac31fa6244a014c9b70d861d94001895b018a16dc2c68045026600a44da88030bd21c34490891b11ce27d4551803713f61ddc120875313360f3c09e89630abe3afc44889a90142392209ec27d09da04cc3c28fd3130e186c12186e105862652014c9b70d861d9413e800312b603142db858d008a1a4411980291376258c3fb80610e1a246c4fa8aa31ba616f44cd872d079e26544ec8ad10dc20b0a014c58d026613b43c28b450112000c3488bdd1e7229cc37a83cf02ee00a42608c94818b16dc2c684ed008a04cc47d89a3018a0bcc09e898104aa31e4368871903ae0a844dc89630efa0f7c1878139136a26544c38557041a201c46b8f0312e21ca43a1842f10aa26ea09ec0c5134616dc2c684ed008a04cc18483150f450316001895b008a23ec06c89a909e6268c2db858d09da04cc2c48007027a260463c808f0e3202844dc85ed03ae258c3be8063136a156c10688071b32254442e8863142a277c5518a1b118a144473884d90b86195c46888d512ee23e4493824b07360ea466b80c51335092e25887730f2a18d4217873483af0d0438b413d8006256c02288fb01b226a44d185b70b1a13b4099806903ae258c12589b90e7a1a340d3898705da26d4610839b02790bb6366855b0bce083417687e1100221044dd83e31aba191c4ca824112e210b40538a3885db083431385b912a2240c0538beb12e21dac32389ba827b13b439e81a7130e03644d4800312b601a4610813d07c60f5c44d8995133627d4121829584ce0a12125c00312b6075c4b1804511f603644d4806913460efc36385ed049626d42ad820d100e289c1c6424b808a23ec06c89a90bda1b1c4d183bf0006256c0eb896300d213cc2db858d09da1624003867d155e1a444dd87fb049624cc4968aa3187a2fac46185151b7e13644b888d1104623e439486330f2d092e1df8a290eee266c2e5874f052a0e1c4de849b1319075e02288fb01b226a4001895b00d2268c2db85030b1a13b409980890f0a261c0eb824b1372187434682ed05de0e6c1f18995048610b41428c170569092e2db88fb0006011406c850303ae163409984ed0f0a261c63d89a912b601a427989a30b12001c1df86c70bda092c4da880716ce26f437b828d180a224c60185cb0b86239c5538853118a145406484d90aaa234433888f912ee07e46478c8b0d09075e001895b04c209940eb898c8497011447d80d91352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa44d8858d0a52022428e822f0e2e26a43d18995130e090c03d89b50be60a1c3c289b90e6a26dc4c8c6c50ab2230638787a98d0e246a3c2c6c713f6223444a8a35157e0adc56280a1136e0d0c55042878a520c3417a89b7101e263203dc529011208bc3d189870052163438b89950a3a26a44d8860b11be064409e856b1daa1e144db89b9131a2ff43f0899b0bf209944de8751050d00b60148981136216344d187a9135200b44b1807b136a08342ad854d136e18cc4dc86cd11821f843fa8801137a3d6c4dd48c1805216344d887a9135201ec4da820d0ab618cc4dc86110a9a26dc18a80690a52029c4b8899112ee058c336820f118126462ef8b71142a26f44628c931d9d029e2ad820d0be618ac500868b12a2263450d80a1014e23244c384b104b63bc2460c3151cba0f8c1eb89951336099c1fb88bb954a26321fbc0eb03b607840cc8467092a12bc4cf88c1083e0d3445d83f6880701a4343885d01fa00f401d84028d0f01a44ef89f51ab118ce2f98069100e1b1c56a88510a32166c64e407b80d226c4294865f0d0e26e403d86bf0d8a26dc415856911aa3bec65886e312ee266c38e81570df62634655850b070d01ee29489b10d0e26e432f831500f626dc41585690d9a235477d86e312ee1c7406586fb1112263203dc65f062a01a42ae870f1242246c58e89f50bbe3b4403d8977131a099c0b1821b0c66266a343c65f062a01a42fc86c701ca26dc2b486870fc21fbc75a89bd03ca086c11386f7164e25dc4b880cb111226342c883231336261c6e980a71321222613288891dfd1a1e2b486c70bf20c540348c89131a1bec34388550436089c4bb897101961b244c383231a7220944dd80458c5e011242ac5690c16197c34f8eb50c4e32b2364c433014e29c2343c5690c16197c18a81e503ea0ddc4bb89bd02c618cc4cd826708d71d4460240e58d8e0c5403488050aba0394234402d805226044d187a9135226c42c68529011200b44da846b13721844343854d136e1b3463d889110a6213c4de8995130e1fd4216824306122ac4258454d80d21b1418b88090a9911ae01489b10f5226a42f980890a52201c36489b718f621540fc846b0d0a32244c6880f124e249410b8223015a25dc4b889870cb20c244de8045101a26ea644c6c700d20bf4132828d1116322c450803d05b111ae36385f3011201a42cd85990c562c2c4b88933044602ac6018c3d15421454179803683f3079410281f912e211ac4bb48558d8e17cc0348907120a300c61e8aa317a2399c6f589bb132a167c12e8515006e0bcc1848987015a117c6c94687840a07e44b8868712ed1b26363880700d20c5c2a6c5591812039602180e4805b0224014898113461ea44d489b10b1a14a432f860b0ad63b54118854d0fc21a7c01689b910aa038440a88210d9226dc4bb89bd13762654362831708ee10c4644870c805b189c3f089a9134626042fc86c7005a26dc656c82513761cac5e8884395a61e5a016c98113521b1c3b287e100d2268c38383170dc21c34016891b133627d46e947a9805226c42c6852909ca036427b87150a3a0f3475987a9136e26d44b189b90d7e155c18b8803041a018442180fd0076039210fc5690682087c65640e18ad6087c07081090d4a1a7c05588210ca1346e2b18a6697b708c41938d8904f51b7e27284f701261b7a45bc8b70305274e2fd8c2f11ce274c0c2467987d21844001867883232f6c010819099db07fc315847899bf13dc0498be899bb13dc2b28a10990b17f466e887110ea30f46424cdd8bfa061455685a11e65329628a859f19e9325e27b8bdf142132360a581ef0b2d322e2fc8893112a239c642cb4d18ff3a7428a45af8b5e1862126c26d04ae0932639c7551d0529ce32f856914e5318e37e859096e32dc42ef4b1b87ba2c6a5a5c73708c62d2a01ac4f700693176272808d1d5529ce41886cd14d629cc3524c598df60ca469c4c4b905a1b3439f89230ba63a0a477cd4f0aa623ba623c1371bc1280e2318d76892f197c3aa88150dfa1e0475687d70e6e125a05bc0b708c6280a61ac03902f92fb63fc877897a31cac6f34acd868635c4366882d15992b862fd806715c12f3e055822b1f052efe3208cea972b07f470d4b578cbe29ac4158ecb0d3a3abc3284b4594d620bc36a878a967b09747f04b1b84ba1cfc7f04b0783fe386a582c44b06a92bfe0a8859695c3241c4828c3d1742144456ec0410b2d2b6e0458003066639440718b80947f197c535856b147d2b3675e86b11c9529fe3ac8e8294e7387449484bf1d95294e04586d504aa000c1f08ce1121a3fc251fc82f046a1a92517c0e11a4d288e19c85bc9443206c37b8a171a35095e35486ab04ad28462728093160927de2fe8893112a30bc5a681850306168c0a48d3b0ee927662d1818093af181c27b8d5a934b224c44a8c2f169a2ab249ec60709ca13dc6e04927865e3b62022c72b00891ea630784e509ee3fb2016c60b02d2312c0c78833005a00ac3d487a70d7924961978afe9227079425848fb8c221b344168eba91f31b9c6cd473587d21cd2475c6ab14211cd61178c7b0686022439a8b0e91bf08cc7a848d7807a144246ac8cd11a315a44158eb4919b15a432f82270ca23552448c6cd0eaa1bdc4098ec490ab20ac76a48538c221cfc09883e31b921e1a427c6e70676) (ReplayFast.packedGroup 6 0x30bc5f58603089e265417789ba841f1bec2aa80eb12ee32344368ba117d6230c2278f291376285c4de41f9877a1d0403b41e9819203342aa86fb131902de1de8065016d062e01f8596825b00b44b583bd00ca00a44d8858d0a5200d449e8bdf011a26dc4da81f9016f201436189a50e1a0a34490803f185e165a016c0290b1a14a4016825518f21e544d481e9134602dc1cd818b13720ea4096899b05e60a8414b86d104da26dc182898c831707a405b839b134600a42c68529005a1e544d48c7904aa26c400186110daa3cbc429829d132a09841ce818b133626d457e8cb304da17cc107812b0fc226344b189710c562802096c39b18f2095401489b107520ed44cd899502d218d46bc81e50c1626d4096896300c6156c13489b70da20a8414e832904c222ea096cc790c6a079401489b10c3204b44db89710ab23f4456241e980521634294802d0f2a26a463c8255136222cc33c83e50e3226dc4dc89630d8215742fc81e905e60c1c18982a1131a261c12b8b33132a266c6ee88030fd626d44de865f0c1608cc2028bfc83d3018c2ae84690e1e010c01e8921122e239c58e88a10a1e03e407e82d909a602844c680310c0a04ac4bb81e912e102de014858d0a5200b43ca89a918f209544d88003134602dc4dc861107d61b54797829d10a60bcc1308995031626d42f9820f12c608342ad8269136e215c4948987137610b455542698ab6083403185f310121c4449088e7154e2c7434580fd0b32235a107c2f30c3229dc19389b712ee2634404855901a20b6454a871083170bcc36a83eb0c2226c45b98bdb137623544b184310e6226dc2ae87ff0f322da438840b7934600a42c68529005a1e544d48c7904aa26c43b285f904fe258c28e86bf0d8226dc13482f3061e0c0c09c82a10536261c4c685570a8215a42a285430a8e0f4c1ef86e71c2226d44cd89950fc2083405b8977052211bc4de880d1376113c5068f1a816f058c05b818b041e178c3af87c91bfa078a05bc1630006242c0f08385092a0b8441a80b7034109a6014858d0a5200b43ca89a90a3a1b044db86bf04fe258c0318c7904aa26c438a89b5041a201c2ad80a712e209a44bb85df195628544c688c506522fcc15083d3133509a609581630cda2af4107899b0c6a26541fb898d019a09a44d6471580521634294802d0f2a26a428e86c1136e1afc13f896300c631e44d880030cbe15a46128f2112ee261c0fa80cb0e2a182c3648971044e18d434f89950c4e1904397842d181e26ea28ec0290b1a14a40168795135209fc4b18063136211f44db86d10e2e26d42b481390a391c5e031820d100e156c56a88ab0b36214228ec02d005226c42c685290f2a26a413f896300c611f44db86d10bf231e40018569184a3c844bb898703ea032c28e87158ff61fbc340c9bb0b5f1eac4de451d90aa1b24113897088fb17e418d88050aba1c34176c9c71236167c5b1427f80521634294802d0f2a26a463c89b104fe26d417686bf0d8226dc30c8c7b109a284c1e983df03f2203c49286e31336265410b8223014226ec4bb897108de1e8478d42ed805a09fc4da8807005226c42c685290f2a26a42fc8c7904aa0bb41e689b70da2186463d884d14262ce41ef86e3133626544dd8e2315a6113a1e6c8070bf20afc18885590a8e261c3858a9d124207944738ad50a1d0bb6016827f136a201c014858d0a521e544d48c7913620a1c4db86d118f6213450981f9101e1b8c11189bb008a25c2143c8070bf2156438689211236239c551850f0b3e2c2a13fc029136216342948795135217e463c860b0ad63b542d782310fc226dc31a8d890d820afc38689951386266a016c029136216342948981005a0e6c14389a305da26a403483cd1372064410c89b512ee17cc23e89630ab607dc065871501fa1a0442c86c504fe228428e471585e60c6447d89b68d03156c03480fd10b2217443188a113be2afc28b82e3008614764db82d911f60cb44c6447d81121c5c576899502d20e7c4cd43cd8052260417689a9136216342948003075a0ee42fc86c7133626540b4825d02621c5c3a2896313761cac1e689b50ab61fe4314844f128e250c5538aa30d161a043b781e503ee194c3a6877d12ed0f36305823318610bb6014858d0a52183c27284f715a20f3475989b90d5e1aac1dc8e0513290a1e016839b005226044d8858d0a520ec41df83a5132a26e44cd81310e7e18441e6875918622bf44d48c2b0f0e079402e80890fc21afc3668963136e0c542ae870b181201ee490803d13a900b6014898113621634294802d00f6258c0308287135214744da85f30ab623ac4dc861107d208644bb81f701961c5435f86c516ea26dc4dd88fb1a120bcc196874d0eaa03f44c689bd10b211f43f382ec8e2b0fa438a8a71136e0bcc47d48eb80f6258c14389a90a3a26d42ad8029136217cc030858d0a521b1c38a89b714e20bcc17f830b131a261c37d86050dce16f44bb89710c9607dc31588ab0fc21fe438f88eb137522ae2f98ad5115529c62ad840303ee25dc3028785931a1cd606688888e2b156c17183190f51147603d8963050e26a401489b10b1a14a446f8191136e26e4362855d063217e44604287805226c42c685290c1e139406c84f715a21c541e68eb3136e26d44dc86bf0d5e1aac1718e05123626545518ab680f7)) (q (ReplayFast.packedGroup 6 0x260409689a3005a25ac03289b10a520c64186830112c6261c4c68117015a04f407189bb136a0a2431487fd0bee26a436285590e16271c48c859f17d61e5a012c029130204b44d1802d12d601944d8858d004a0e6c1e183b7075626e44ca899b0e7e2c6c6258c3f0eb23f8c4b889b7136a26a408c81ff0bee156436280eb8e1e248461788e71b7605f2012c029130204b44d1802d12d626c42c68529000607144db80eb137200943668a73105a26a44da85fb096e15044b182090ab635244548ddf131a0cb437d81e90e3e368c2a185470dce26ec15387e704f216444de45418a5231ec1a18f53173a26f43f389ba896f00b44b58029136216344c081c5136e14a407589b9004a26a42fd812d134629cc4da882d0d9a03444b1809d0412156c6a488a91bbe263419686fb0e3e368c35986b51376351c70141e9865a2dda068c02d12d600a44d8858d0a5200944d485fb14e626d44168c7b06862b344938ecb192a3d4c1e8898d137625dc4de899b0c52034423d888481d707144db812d134600b44b58029136214a42fe80eb0fc207a44d486c7096e26d43f687f9137a26ec37b86e31dae258c104851f8ab6100a25bc4070ad226345b6873512c507a6014858d0a5213dc4eb85650d9e26d474f87ed0ba6173c51089bc81d707144db812d134600b44b580291362163429480eb13521b1c17781e50706258c10489b50cbe3b7420385690ba226340f48888870700b44b5852918f60d0c5b68c95136a07cc4bb40eb805a25ac01489b10bfa07144db812d134601942c6852909ee00d44eb85650d9e38ec4b189b51d3e008c01082090ba6173c51081e9137a0e0c075898d05b222a44518c2f17d62c1c2cb8603089e25c40a889951376116c4cd83c5171103ae2fe832d0df62e742aa89bb01d618a42278977128e2a9c641438380ca00fc1328597131a21b41968beb173a113c4dd41c5825a268c016896b005226c42c68529038a258c1c189b9096e147c4d485fb0d8a1574460451f805216342948d1b14d21b4c4da851d8ffa1fc4287c9bb1c8226f225bc529005216344d8802d12d604b44d181c512c60e0c4dc84b7135217ec362855d0f521c3225bc02d12d600a44d8858d0a52346c53389b50aae17dc251c20905c10e0e03286c305621f8440187eb136a26f432f8383112622546178abf191a1c3c4bb85570aba350c30389a887071b0c7688dd3131a318c4cd42b18d8617f4032870d1242246c61789f515460a343bc803f13b1071609689a3005a25ac01489b10b1a14a40e289b9147e31744da89a90bee26420e2c12d134600b44b58065005226c42c685290bfa1b0c0e289a903f21f8440187f70fd626d44dd89bd0cbe08d409e856b13c21a944c689710baa09945178385041f079c4bb41f98d861c34490891b11ce27d4551803718fd0716361802d12d600a44d885fd025a268c032858d0a5224f45ef89b510061c34490891b185e27d41c78ed112ee309c4c6412d805a25ac03280291362163429483bd025a0bcc18b831506120bf44db8963130e263401a8c7b04b61b9c05682cf0df6203c0718927135210745ea81e50fc21afc36689b9190a13c4020803d0aaa194c336866b12ee26f423b8a64825b00b44b583bd005226c42c68529025a26e41078963040e07144db80250d9a26a42fd8383136a156c6a4885f112607e43f087f5100226f44dd86f71d9e19ac3aa86e30e6e119c3eb8783094e1e3420e899f0f6a107c325899504ba0f2c09b87da83f3081c1de80650e8207e425880ff0076033420e80a1050a263412082b11dde261a1c1c6cd040e0ef4032865f105615a4535869d112226f41c187e913761b8c320871d12e2152c37d8b9503d226344388265096d0e0e2b48891137a0ef41c1898d04ca101623a8a6e870715a444889bd10561b341de86fb1e7a1c7476389870dc61d343ac89bb133610d40a88267070507161078963025a26e4016896b077a00a44d88405135217ec0e24405805a25ac1038029136216342948d1b14ce26d42ab85f710120b863888d491241083e09689b9005a25ac01489b10b1a14a462e89a90bf6083c4db8c7b0d9a0b844da8405092b1fd44008680880b082c1de83f7131a0994537846708ea3b3c4de438580ca0e121fbc6cd0df60cbc79e8ecb130e26ec314876b141a3262170c3bd00ca20ac5358eaf124e22444b8898d137a2e541328475114e21c2107c5fb077a0194362854d136a197c2b58a6b041e08ac4b88b9510e2300c57c8ed1051a1c344c682670fc21fcc4cd8c631379083e36286a50d3e1f8441086270e1a26ec490891b1232239c4fa8beb006e39ac3cb412d805a25ac1de80291362163429485fd025a26a4363820f136e0b844b182070e2e0bbc4da87e10fde197c4de86f707ee266c2c8878487ef0ef4032815104ce147a170c029136200b44b5812d1352083c4db86c7077a01942948c7b05c20bbc3f08927131a09941c2c28d112630bc56e89d285df1b1c0328c85134a00da170c029136200b44b5812d1352083c4db86c7077a019429481e5101e26341328c89051a128c13fcbf11115083e36385fd077a0194402870d1242246c47389f5154600dc652412d805a25ac01489b10bfa0ef4032858d0a52139427b812d12c6081c05b89b713ae159436789b51d3e173c0f4820f131a099416c88a91146) (q (ReplayFast.packedGroup 6 0x2f3c4bb897103e22e542198c50806b0094016896b005226c42948035015a09344d182871372200c0ef89b507360eec1d78279132a266c0d28962850f14a40128035015a09344d180290b1a1b541fc8e5512c626ec18387fd0fca26344da89bd14d6125a126c31b1012258c4da856b057d077e38487e105e617f440288030fee1fac4d189b5137626f413c8963060e0c4c4c68987091e0cc422c84cd014208844378976815b00d4179802504aa00b44b580ad0736077c4dc86d50532340c150896300420c6c18389a3131a09b44cd8d51050d077e056839b006a0bcc012802d12d600a44d8858d0a520f041dd83af134626544cd81a512c6325c13c8d03135226d435f86ab0ab21c2c59e892112e22a9c67641a585e60c1c189898d049a261a056c03505e6009412a802d12d600a44d8858d0a5206944dc86d50dbe26a403385fb015a268c1fc8e5507ce12b44b189bb0532008400f8307062626344c3826d058a266c6a8899f02a226541a68429023e1cc4621835e815b00b44b58029136214a42c68025034a26e436f89a90bf6019c36a803505e6095418d831112c6261c04582bf19c202b42ab8bdd132a2a844da811f03ca061443a8a1b0d1618a431589bb140625c20d2c035004a0954016896b005226c42c685290bfa06944d18289136a0a9c4d484e509ee284464b80930aae258c1898209130e351c3458ced0c5225c40ef89ba854f17f403386c10ab21c2c4e3891b0b3e2a8c7e34289834a268c016896b005226c42fe8035004a16342948cdf1352019c360827912c61574176870a84f3022c5918235131a1e8c17d8986834b00d4012802913621634294831b12c6325c15f89a917ba1b041e689b4806b0094016896b0052163401a81a504f226e436a82a71346395414489bb0ffa26d2153c39b07660e9c3f987ff132a266c4de89bb0e7e202a13cc1a50fc200d41cd8025005a25ac014858d0a520f041dd83af10061fdc3f5876d134626544cd89b5137626f466f845511de26a47ec897712c615742df41a5806a0094016896b005226c42c68529034a268c13c89b90daa1b7c1fc8e551352258c4dd85fb0aba1c444908aa7051238244da4289987e20bc535899b12460a1e1d0899484f300d4016896b005226c42fe83af133609e44b1805f050e26d42af82090e2224846178aa7163a11e40a5c14b01f90a1e016896b006a0ebc4cd827912c600a44d885fd034a268c012858d0a52197c66f89a90d82157438685bf08d2245c4bb8043007a2284110816f0cea0b644c64279834a268c01a839b004a0954016896b005226c42c68529067a325c04587d91c6626a459986bf04c2019c4c6870d122e228416c80c9007a2d1c60485591369069601a839b004a0954016896b005226c42c6852907660e9c1e08995133626e439f87590daa1b7c3c389a90bca29ac03389b5041609a42ac89630e22022c59c8921122e0a744c68c2f154e2284130868b05b2052e2ce8c34806b0094014858d006a268c0d2814b13721b5472a89bb0ffa1f944da89bd0eaa381a0a5c1a50fc200d44d18025005a25ac01489b10b1a14a42fe88030fee1fac4da89bb137a337c4d480670d82052c4b1855d02eb1c3c2348921008222f20a5c5290052163432f8025005a25ac4d8833d011608d42b5811702ea2d1c5508c9517fa27844c386270aa602844bb85d312e2052c3ee811903ce23dc242842b133d069601a89a3004a00b44b580291362163429481a513721b7c1fc83e71caa26a44b189bb00ce17ec2ae8711124224646178d4917d632340f2820912ee26d4336882f14d62d1435087290c4e1e5a0d2c025005a25ac01489b10b1a14a42fe813d135213dc5088c9719be155c4b184a3136904f62fe80670d821c34490891b185e239c55187790b3e168c6de8514806b0094014858d006a1f8440287f30ffe20244dc89bd137626d436a87550e6e3ec201ac025005a25ac01489b10b1a14a401a89b90dbe26a403385fb025a26d40708963040e1574170412d8bf6082c2ac8711124230bc55381a481c30094045802d12d614a4014858d0dbe26a403386d504aa26c432f8a6b0ad603845298adb12ee26544c381f1029610b46288596806b0094016896b005226c42c685290bfa00d44b1805f040e02ac4d484f71422155c17040d192421c42055c6c108f900d6016896b005226c42fe80250b1a14a464b89a900ce1b04143870d136a248448d8c2f15462e5467a8aad17a225c439781e5137602ac320892f13290096016896b005216344c0812d1346009409e89b701a200d41cd83c3076e26e40f4cc4b1329034617980290b1a14a43f080d113721b345398d9b136a1b9c2a089870616258a068c7e105e614a401480d112c60bfc185898d130e1bec20386e70b7a34e44da871f0c96151c3fc86ab159226ec22c881081a314a463d8b6d1ea626d43f689bc806b04f44db802505e6260409689a30a5200d44dc80d10d9a20b44b18d9b061607163738986806b04f44db802505e600a44c0812d134600b44b58065136214a401a896305fe0c2c4c68987080e0c7c2de89b5135225c4104855b0d8e18ac4554035805a25ac01489b10bfa04f44db802505e6260409689a300ca1634294803518f60e0c23289a916da3d4c4bb86c7136a26f41c7865910ea286c5a68af50d0904f601282f30052) (ReplayFast.packedGroup 6 0x25cc21a82b9141e3dc213cc02504a3149c4d341e98bda000c012852712ba13cc4e486c103d2259418d855d08d107a612a802509d6149c0578a451f76023c7ba8f7f132e25cc4b686f1139a26243968311126d077e00180250a4e2574275806700c625b44b280af011d0396012858d014e039456341c78e8616d2072c0250c6e000c293895d09d6039437286eb18be3e744c58f850142077c0e380e10bda269c4c18965131225cc3fd8069062a10cc4e682b90d22227c4b68c2f02a63b920efccc10049071e01280e50dca317c4c580a11f0a18dc2758f9d0dd6149c4d3898312ca26244b983bf062a10cc10088648253080436440e5804a149c07289cb004a149c70b89a681cb04a4012852701c2272c2f68003004a149c4ae89a71392260c4b2889901c904a601286370b1e149c27580af0aee3dd451586b11d1e272c07081290d8e1b044c2412981c217b400180250a4e257400389a71392260c4b689cd11320c5c03481530e1a248448d8c2f11ce2a8c0c08ee518ae360c09484d911a6219a070ccd10049029e00180250a4e14142c684eb1492008455c40398782321201ac6f91a710096001802512b500b62c98512805322ac56a85fe804b00a42c68529004a00d44db86d100720bcc01687e11b361ac437189bb014e268c0c589b50ff21f9c4dc89bd07ce31ca053c035136e14a401c82f3004a1b4401687e11b361b9c4c380a7061e258a016c039005a25ac01489b10a5216340128035136e33744d485fb0da203844d181c71dbe258c4dd81df136a08242ad86290d16240c5f5821f089e1e5c1cd89b90e6207a210fc905174217ec0338ea115c1077e1798831080e366c4c686e705f2261a070c529005216340128035136e33744d4802d12d626c40ef839b01c218644b141df807200b44b58029136214a42c68025006a26dc66e89a90bf6019c0ef89b50416087c4dd862904a2258c2ad8be7120a24c457042518da20954045884f130e0bdc3b5898d128e2ce46178aff1335087e2948029136200b44b58025006a26dc2c68cdd1352019c2fd803903be26d417986d10dc6366c40f880d137226f410f8963060604e42ad898d0a8a151c14889770cee266c0a884710ea238dc753421f8072009401a89b70da214a40458c7b109e284c4c382f71319077e17986d10ad22c9c09c89bd12c6022c427821f179e261c4bb897103e211dc5ca84331a0900e629480290b1a009401a89b719ba26a43688255005a25ac4d88039073618644b180e113460cfc76f82a1137600840ef87e10316366c4da86b10ff2094453f89b883bf00942948035136e00a42c689b1005a25ac66e89a900720e6c30c896301c2268c76f89bb0bf6019c0ef89b50ab60824314868b120e240c50a8c3d17d603f43cb803d0b3e14420efc0390736009401a89b70a5200a42c689b1005a25ac66e89a90c32258c07089a31506098476f89bb067e1b445398831080e26e46cd898d0e561ac437380cd130e0b640ef83fd114503861cd85fb0da20ecc1d383c1132a266c4dc873f0eb230847e48783136a26f43f0881f0ab60a444dd89770c522804597898c807300d44db802500521634294803913460cfc76f89bb01c21f840c589b50ff21f9c4dc89bd07ce1d5475e418b94e615a459389b90fc626f2070c0250a5200d44db803913463b7c4dd81c712c600b44b580291362163466e89a90bf603844da855b041218a46a4868b128e2b842cf879681c300942948035136e00e44d18edf1376071c4b1833f005a25ac014858d19ba26a403389b10cbe29cc41884070ad226e449d898d1a72387439586b10dce03342a985d5130e03840ef8799128a251c5798c2f03160b620efc43f087625c44ca83d9167906960668d4901fa22a442e82d91742062a070c1e503de34544bb862703c21e5c2338ba5128900e6016896b005226c4294858d004a00d44db8cdd135217ec03386d100721f840538963040e02b44dc80e1136a1fd4400855b137a26ec42f86f71d9e19ac3aa86e308ce1f5c70884a70f1a261c210899e81c31b4405689b9040e1f8432f856914d62244659869d137a266c31387e902a226ec75386e30c8221b4708897113e2261c08c84331cc902b63f087fb0fde201c4dd89bd136a1b8c37b85690e39029e3f08025006a26dc36882550a52000c0458c7b06823c7449386e3170226ec3fd89b8807300b44b58029136214a42c68025006a26dc66e89a90bf6019c3688039137202b44b1820701c226d4053855b12e21d0442f80fd096203340d2898d13761bec19486e3103e1c7a070c2070da220ac2b48a6b112232cc4de899b08e205442578a071d4d02b601c89b9004a00d44db86d1005a25ac01489b10a52022c63d884f01c218641a08987136a0f84765820b132a26ec216873103bd00e6016896b005226c4294858d004a00d44db8cdd135217ec03386d1015a258c103827913761b8c14389b50ab61d0407e803d00723a9c4388875187a286c5af8510850f15a44128a130e3a263437b80cd14c626f213cc0450e5625c40d2824d896228343cc41a584aa107421a8987066a140a056c02d12d600a44d885290b1a009401a89b719ba26a42fd80670da209540458c7b109e0d0414d898704c202b44da820b034a26ec21a872b03bf18a460741a58da21b8c4728a13137a10144c640ad843e)))) (q (q (ReplayFast.packedGroup 6 0x7ec7184027811e009c010858b004a149c27589bf139627144e486e518be3fa44d58973144a181c7f38d7b0232260c4b2805d0046007c0fd8baf194614fc2958729139a189c4368beb0f2e1e7c3f087fb087e38940e040b981761bc44af40a78ffe07f44b7408f804e00842c58003004a149c4ae89bf139627142fe89ab144a181c2b789830786023c4b2831905621f843f587f7139e35b44e6408f804a149c0108a2513061b0c2b7858b137e13ac00180af1efe10e44e686a90fee1cac29f87790c4e210a013c0270089023612a86d118f21af4046821b011e1d2c31e88251a8a25f434e408f800604c41ef8e7705420a74194827a811b162c4d786350e950116012852712da272406c89aa804f1c1c0108003004a149c4ae89c5139625b430589ab144a2b442b7898317d2361c29186c30bba175c4b9802712ca018418c8045134e29f457489cf133a1fac6e9807795161c32022c31900060094293895d00c200842c589bf13961b0c44c880504021c3402289211236273458e89f514560a34050803b01e9009e01285270042361c4b9858b137e000c30589cb015e14e41188f7f1f1a2cdc084839b1b9634bc4e682f3134e0fbc3f08833008a009c0f58978804f037c24e870304ee07743ef8587073100860108ac7004900860108003004a149c282858d12ba13ac013898309c603840ef80770e7a0b2c1fc8ad7138a259437686f10dca14f42f3855b139a26244e4808f0ffa0c4c4b68711041224845538b1d0b7236946ce80fd0c5a273c4bc80cd12e61244109898f064a3b9a03bc0250b1a149c01389830006141427180e103be25742798255004213ac4e585ed00ee271404689650ab602444e486e511661b443748cbd12da1af44e6899702a6082439487f90776060c43a8a1b169a314c738409193e61a8c474408d81c20094001852712ba272c2f681df09d602bc6118a45011e044c2d8899712da0eec0a9818110e22be44748d67139101de00180250a4e14142c680271306138c070895d139617b4279825500423494594873b12da25944e4855d13e611a403c82f30626277c4c4891b0176276c33d870a804f0084012858d0006149c4ae84eb004e272404880e100d202344e5873d17de304c0d38287107e25944cb8989138a25b42ad83b704860c2c2f382091d1235244388893142a0a1401d8076811b000c012852712ba009c4e4809101c201a4010858d0bda1b1c04689c5014e25941c688e117d602e41cd83b9132e211c0ac8ef512e605dc4e640b980060094293895d004e272404880e100d202344e286c70bda029c4b2838d0ab6008405c8403144e0bcc18587f913122734072c0bb04b6276a05cc003004a149c4ae8027139202440708069011a271436385ed014e25941c688e7112600842c681e5040625cc05c86451446371c4c48bd3132d029e00180250a4e257404689c5004e272404880e10d8e17b403486e5004216342758aef1f3a25b4322864302a60f0c4b989cd03fe1fe40c1887710ea170c50d8c6e811b0094293800312ba009c4e4809101c21b1c2f680690dca00842c688ed0dd6317c072896d131225047c2896502a60f0c18580a112e607ec0c1814510e200ec61b40278042000c01285270a0a16344ae802713962cfc07084f300d21b1404689c50bce156428b89df12361c3c385830d0ffa262439c89cc811b0094293858d0006141401389cb167e038439e802112ba13ac31b81d31d1e25941ac896c804f000c012852712ba1b0c05389c501de26ac013808d12da25941e1841481df17a436184f300d2156428b8a8d1c29029e00180250a4e257405380e109e617b4077831d12c903be05380e10bda000c012852712ba01a42c686370d86008427580af01ca08d47bf86f10d6227344c48e8f0fee0c344b6870d0786246c4fa8aa31ba63b443bb8d83133a263c3a78997090e0cac4e783c51b1d023600180250a4e14142c68573011a312426f86af0b5a2a5a072c025015e3dd2048c003004a149c2828a850b19009e00180250a4e14142c684eb02660242010c003004a149c282858d01ca2cfc01080ef1382009427581330d1a14ec04786270c3a2e0c5a1873d01c209e4012852709d6260c4e28973139a179c102843710021e744a38949154e232434585591392304c0d3899713120ec46474021804a149c2c680030a0a039459f89c1050e0094275873d1f22008401381130c2a208c31b82eb1d1e038413c817b0daa2b5c7c486ed00060094293895d03be25cc4b689c9132e26244e685ef03fa0ecc1888f11140e243a0bdc003004a149c4ae81e9130625cc4b689c9132e054c1de81fd06b205ec18b896517423dfc4618f1113990a1e39e80250dca317c27441e980ce01a44b440e5804a163407280030a4e03bc28284eb026602444e08133004a149c27581e904aa31e40478c2319de2cc405089cb004a149c13c89c5113225944b98989100e08342198e7e83d3009429389cb0266000c012852712ba038413c85ed138a260c44c86c701aa25942ad8315041a100a06ac003004a149c4ae84eb011203547c68a971312265c1208309085a0ad460b89fa822302bc04482170af20cbc08840e5804a163405380e5158e009429389cb01c209e401286370006149c275889903d21b943758c5f1f3a1ba44c4898b1f0a25944e6830f0142) (ReplayFast.packedGroup 6 0x1b94609882b1fd21c9c05d8d01175e3b1c29f89971a5e25cc17989a707da1ca4313842f03ca08dc60780e10fd2273a016c0250a4e00842c589bf007e1824001895d09d603b40c889a7023e27242ae831b005a260c12a86d518f20fac598885316e625cc4cb89cd087a080439887ff0c5e303a016c6c50e1e248448d88e713ea1a1c01b802c823f00843048003004a149c4ae84eb0dca304c366882b1fd2265c6588973085e2674100811f0ca6176433186610f0225e44e78737019611bc0ab89cd0fd2299208fc0250a4e00844158cb1133a13ac3728fe912e6304c4cb842f0d9a317c39382f30b1626fc6aa8efb0c4e18f44bc89cd08de1cc42538a0d0f3d03b628380250a4e00842c589bf007e1824001895d12da17ec09989c90aba03b44c186d5023e269c18d82071a92248438887ff0fe604de4e68e41139d047e36a80250a4e00842c589bf0c1230fc4178e071c8e2674491874d0eaa17644e68997139e34bc08f87e503ca08840c2897910d611ec6fa40ed8d8a03b2099c0250a4e00842c589bf12da00fc079860909d61b9460986cd18be20ac7f487270176265c4b982f3134e10bc0fd8b9510e22e8444e88c30266260c4fc8cb3065226244ce8c61131d04ce0128527132e09f404e8f891312090c15a40bb804a1cec05d41038bc639743478ab4807f000c012852712ba00fc02e80cd12ca040c0788069135503c66648024819b008430480250da6361201fc003004a149c0668965134e3f7407889c91356040c01280af1efe149c010858b137e000c4ae89cd13061ffc36283170e1a248448d8c2f11ce27d41468037007e099c4ce813312da022411883d711e504ce2fd85150b420602081c0210c12000c12a86d50116040c1f5810117b60a72078c0250aee008429386e501e208c44e84103804a15dc05780210c12162c29380031846022c52981430c7e08ac34f8f810212198c7be40f1804a15dc01086090b1613ac29386e518261b3478f882b1ad23fa439389d102860fb40818759189d033601086090b16000c012852712ba30fc0c8882f137e25944b680af1fba2fbc2bb8f7f046a38044e48d431a5e194c2ec866118560f744d589cd133a25cc4bc89cf132e17ec398843d03ce1f9423d879917d6221a05dc82f0042064430480250a4e1b943668c5f1ad234cc38e84bf065a0ddc38240ab804a02bc6118619068206247c3408d804a02ec198403b81e2174c2e787ce804f009c28380210b16000c012852712ba13ac4df89cb138a17e4046896d00ce02ac4d380cd13921b9462f8fe90e7620c44c186c7078604cc4b2809d00760bcc18582ff0e4e26244c78257028633ba01dc0250a4e13ac3728fe912e6000c4ae80670042162c4df873b13060f0c047887115e628540fd86c718be0e141778ddf0076263c07a8ec90df202844e78ca30fc62732099c0250a4e1cec4c188310dca00842c589bf0006257427580af1efe3e741a383431d62273431380c90e5603bc3f189cf0df2263c5fc812984ca262417a8e7481df210c3bc40cd80060094293895d00ce00842c589bf0bf21b0406683c30776260c4cb8b2912ca02e44c4831300f607ec0948972817302e4012407b8aba11a403d870e819b1b0400180250a4e257403380210b1626fc2fc80cd12ca1574076898301de25cc41d8989062605d2077c0250a4e000c4ae80210b1626fc2fc86c101da260c2ae806703f6023c4388a15187a2be475f870b0e1e00f43fb831301ee27344c480a1066103b62ae8067063a0c640208037117a224a066c6c1004a149c010858b137e17e4001895d015e3dfc59489cd13061cac3fb81f90ef20bcc186892d13122fac7bd841d0f3102ae00180250a4e257403380210b1626fc4e585f909d622640668965015627243728fe912e603bc438886d142a22745f580ed1306095436886bd0e5204cc4e687fb0c5e1e5a099c6d1004a149c27586e51fd225cc62f8ca3104a2edc05080bb1a8a265c4c482f3085e0ae2076c20700ce149c363831501da0e144e6803b1946028407a40cd804a2264001852712ba019c010858b137e272c2fc84eb015e3dfc4e6872b0ff603344e486e51fd23e744b9862701de1e5c5f5886c819b009429380af1efe27343fd85770006257403380210b1626fc360813d019a0bcc18b8973130608ac7c04129826e2932077c8991729023601380250a4e00842c589bf000625744e585f9138a182c07789c902662594031808d14fa08cc45989cf135e2ec45b28983139a189c2ed86c70e561f8c3cb8e5d12860e6c5b1408d804a149c010858b12ca13ac3728fe912e6317c30589cb134e2264094808d130504a630585270b1626fc001895d062a03b44e6863d194620946d4869d017625e433089890196273c3f7812881db1cac31780ec8267009462f80030a4e00842c589bf12ba272c0578f7f04622cdc57789cd1f060cbc4d387fb1306263c44c8c8881df008430580250a4e162c4df800312ba272c2fc86c101de2594031855d0266269c53e8233139e1fac38589c71236167c55187790ede0e6c3a88e5d02d22672099c0030a4e25740318899015503be01285270042162c4df80af01123e342bb8f7f166e361c4cb89cd05e625cc39787f7087a1c345b4879881db0c543fd84370f363dc2070c6f901da09dc10a40cd8bfa2e545958bd0811f)) (q (ReplayFast.packedGroup 6 0x94293801f1396304c4cb860310e221b444e8beb0046273440086290081008e01285271826265c27587371aba069c1208b9b1311007e01286e5062a0ef4013820b0042162c4d885f70006149c4ae84eb100e03344d585710d9e365c011801f175e14fc394862700f6023c4e680ed0c92265c4b98603085e2e8446189fc811f201c18a844f181e251421a8af31312377c47a407b8c4e1ca401286e50a4e1c9c3d389cd181e107421a80399ef62622017c3bd004e082c010858b1362000c012852712ba00bc4e483170a9a02dc4d58fdd139500be1de8027041600842c589b10bee000c012852712ba13ac3728f9d0af2189c01789cb18261b344cb860310e221b46018beb00723b2c39389cd0fc20106398879680730cbc19d898f1312099478a402f804a1b942758f9d0c4e149c05d89ab077a009c10585f70cfa00842c5800312ba201c31986c705de00e41798309008214244c488ad1ef627744cb402d81e200842c589b1004e0094293896d0bee000c4ae802f12ca082401689c90632157c03d89ab011e272c09986d314d2265c1db8d4912421c443f887fd026d023e40183c3056101ee18c86c500f500b601280030a4e25744b680f1005e2594010858b1362009c27586e5005a272c1e180d3006226ac2b886cf1b2e008c00f86bd0a7e037c070832d131e377c45488a3185e2fac047844f12e619244e640e18e52009437280270bee19f4010858b0006149c4ae8727173a1c8440d89cd0e9619344e78705089e114c4a38943185e2a8c1c786dd12f2267424682131b71037e013867d0042162c012852705e60c2c02180e1131100c61e182090d8e156c4b0859d115500b601286e50a4e25b4001895d023e1b344ce8151005a26ac53485711d3e34cc278832d070e263a016c0250a4e25b401382090042162c4d885f71826265c301887115e6300c50a811f133a0e7c001895d04ce13ac283855b013a00b46cc82851bbe02841208243131e00c44c4832d0b7a050a016c6cd004a304c29382f3061600b44c440d38fc200943728027041200842c589b10bee000c293895d07861fe43f689cd139e010c06689ab0ae21b3c38e80ed0df2265c4c78603163e377a066c6c70a3d010e012852705e60c2c0728988805f00842c589b1004e17dc00180250a4e00bc4e48043019a272c7ee89ab0ab21b144e3870b0b32167c4908919154e2fac345879703fe27340698972819b009405780210b1626c4013867d0006149c4ae84eb07860ac415382f3061a26ac4c485730de2045c0668e62808700842c589b1004e17dc00180250a4e25743f088030ffa272c4e68fdd0dda1cdc08b89ab1cae26242ac86c512e60c340ff811901d500be010858b1362009c2fb8003004a149c4ae84eb0dca2fbc05d8f9d0af2272c4d586270d8e0f0c0ba80df190a22ac4d282ef00860104284828b115a060c4cb886d10ea27c45f58b4d089e1de44e687290b46045c017898912e60ab415581b081bf00942bc8343004e000c293895d03ca07cc0ff8c2912f225cc06480df144604a44c741758786009429380bb13561b1c2bc83430dca00842c589b1004e000c4ae87e10ff21fb476b8727139a273c35581171cae1be44c48973131e07fc13282f5070905be368802509d6095437286bd0042162c611861906d206e20b4c8010c520ecc10f8be6806f00843088025015e009c33e8036811710c4555403b98f20954599802102d200942758b3107ca149c001822f15ce00ec04541598eaa205c6154153845e008401283cf02a62cd4370415787722ada0a9c021079e05a472e85d30b1600942758003015e02247c68a9b00562f1c13b832b090e2c2426383930a5e0d4c35e84470e9505164098704827b0f9c19f8ce31a3100fe1f3803e8267008401283dd0c19047e1e880210eb220b408f8cff0139047e1e880210eb2009c33e802500061b94609882d023e3a0c61586b90baa3d5c13b832d090e34cc26484cf197606dc11c40cd819a009208fc82d004a2fbc3668c130dca00842c580030eb20f44244816f1d0633fc540878907261ae404e82770b9e0d4c19684831a66050c65d4103804a13ac29380030dae15cc7ef408b81161d6a076c02509d63efa070c5bd0c99033622b8f7a81770094275852700061b3c21c4027804a149c01389c4807f008401285271826100201bc58b09d6149c00186e50d9a15e47ce8b870c9a1cdc765881f1c7e2452016c5bd1f11009e013802d0736008400180250a4e02ec4b681911fd6269c2808037133a0e741d28997007e03c205dc0250a4e008430480bb01e21b5406689a707660e9c4cb890d133903360108609004a149c61f882f133a248c1d08996817700942938021077a0eac4d38c3f133900fe36a8c7910a500de01086090eb205a4081402d804e000c012852712ba00fc016805d00c603344d5402d804e00fc01086090b16000c012852712ba13ac4df802d13563fac3698a250ade35944b680f1003e28ac4e6803713920c6405d89a7040e1ffc07089730c7e348c29f89790de232344c48ba11e4903863ff8437014e18bc69f40bb8042182436980250ade3a7c2eb84f10a4e162c4df800312ba30fc4178d431b6a26744bc81e502a2099c065819c806f0094293856f0da600843048d65003e28ac4e68e9f0bae17740118a251fd600fc079800309d6) (q (ReplayFast.packedGroup 6 0x25cc315802b139200bc4b2855f040600e44d38809063609a438889ab1242246436b8fdf154e2fac297868b08f21af42ca89cb0f2e25d201cc0250a4e007c275802318f209545988973004e00bc4b28203005627242af80210b1626c431586791396200c2fa84790072241c4e68af9011a00f2017c0250a4e00ac4e480270042162c4d8801f09d6008c63c8255166225cc3158103135617cc2ac802f0077269c40482050d16241c57c87110e160bcc08089f2805f009c012852700562724011810313561564010858b136217cc00f8f8d132e00b633c803b139627cc4ce88031bb900ae01380210b1626c40128527003e13ac0118c7904aa2cc44b9862b02f2000c4ae87070dca22cc05586d1008a269c4b286bd0be6156c106802f14021ca4345898f120a286c19488b115462324080829b054222644e5826d07be1dcc4ce8997024a10bc1af837b0955008e00f80210b1626c40138003004a149c4ae84eb01e2008c4e4802b12ca0c642af802d134e202410682690e2226ac490891b15f22b445538b1d154623142ef897902c600fc4e586d310a63acc4cb85d7076212c4257842f083e119c4b98dc3134100fe1df86c315ed00b6013855f063200842c589b100060094293895d005a272c30883e902b208644e789790fe2032c0fb8c150e2100b601380250a4e1b0c70a891b12322a8c5f58157089e265c3d289cc80570094293800312ba008c4e480f1003e00842c589b1004e13ac7c689970056269c4048317076215344d58fdd0872272c35f8b1502ad00ae010858b1362009c0128527000600ac4e5861107d23f747e98159043226ac09589cf12f217cc2ac86c512e61fc432c81ed15f500ae01285271f1a265c013800312ba1d9440185f50d860ee40a98157133a24cc6ee8c030aae3b445be8c27131d008e078801f02f200842c589b1004e000c012852712ba13ac38380450be600ac4b2855b005a269c1068315007e272c3088c130d9a265c1d8808b139a3574494802304820f5c44d899d13ea0a5201fc3bf0d8e1c5a017c02700420094293880710021fd44e589cd139e18443668e40805b00842c589b1004e0094293802f005a272c30883e9105a1b346848159043224a43c5874d139e25e44e687290cb21eec31487c70f2d00b601781790e0e0114013855b0042162c4d885f3004a149c00186c7005a0e6c1dc83ad132e267412e81310e8a2734314872b089e251c4a18aa715461a2c3b781e5040607dc3a6897312f20584229848904ee0cb4263402d8d8e009c2ad80210b1626c42f98003004a149c4ae8037139a010c0168402806f18a439580ee805f05e43838045004e00840128527005e1da44e5402f804e00842c589b10be6000c012852712ba1fe44e68043005a03341dc87a5132d00b629381e50406358c4b9402b804e00842c589b1003e05e438380450be6009437280030a4e25742758aef01123e347ce8037134e265c313889913961cbc40386c7191237ac06a898f126a2a8c015812b0222220455388c312e625e4102842f0d0a06b40e684aa803f00842c589b1004e000c012852712ba25b42fb801f005a2594104802f1392157c01c89cd007e269c404831b04d21c444d589210dae352407683b3132d00fe01285270042162c4d880270bee082401c89cd007e39544e54039804e157c010858b1362009429386290ffa1a2c483890315f22fac388879d05e60c4c20e8038807f009c2af82090bee000c012852712ba200c01f83bb132e02e44c483130e2224846178aa7163a052c345403f804e200c2af820904aa17dc00180250a4e257427582a71356024c36b8fdf1976351c0898ced030a25cc438883b15f200f64c483130e2100be01380250a4e25b4001895d005a2594104801f0042162c4d885f70da23f6c4d5855b005e269c01e89cb1f4e304c4e68169132d00f6013855b041217dc00180250a4e257440383c10e82087c345859d0c5618a42cc818512e627344388c3d0a2200f407e82f3061e26242318f7a805f009c01285270da23f6c4d5855b0dca082412a80210b1626c42fb800312ba00bc4e58fa7182600fc09e89cd132e26744e7862907421f9c10f868a805f009c01285270da23f6c4d5855b041217dc01780410776265c07689cd0c52113c63a868a8083009c01285270da23f6c4d5855b09d6095437286bd0e5208242fb800312ba087c345859d0c5618a42cc818512e62734438883b01da285461e8989132e144401e80f701fa0abc1568c44805f009c01285270da23f6c4d5855b041217dc001895d0fc21fe43f68631139a273c04680ed0df226244cb898f07760be40d2402d803e0094293896d0042162c4d8802700062574081816f135627242ac802d134e202401789cb0daa01041cd83b31a06265c179833301da1c444c489cd123218a45f5876a80831b5401388090416009429381031356156461182550bee00842c5800312ba04b410f82f306221a2c67089890c52050c5368463139900be40483c1054d00b601380250a4e040c4d5855904aa00842c589b1000625741fc89cb11d2200c4908919054e2a9c5f5839b077633b422787d9132e25cc4e686ab188d007e010858b1362009c012852712da17dc001895d01e200b44d3820b077a00bc4b28315003e2724404855f05c1007e18a8027041600842c589b10bee) (ReplayFast.packedGroup 6 0x1ac04d807b067e368c72689bb13721cac05589a919e23d640478a33136a134c4cd82090c520ebc57840ab8a4e163c2c6808d12d6026c03d8e4d13720cfc3688da313761cac4b1806b023a135405589b518be20c40c5893b0d6a1b9c01e8987132a0294124843b108a251c3cc40ab8ab6082458b409b8b1e163427e85270bf617dc4d48f59136901ee293808d12d6258c4d1820700d60474368858f0b1a000c04d89b900f613bc4d484d5015626ec05789b514d6317c752882b1966224409c898d133626f423a83a70fd23042057c2070ab620043148c6517ce1cc4481899517d634843b581c481571b4440f87370dc635746cd82931ca624a204dc527011a25ac4b189a3040e01ac08e86d10b1e163427e83c1030a2e8446180ab13761b8c04d89a9190e3d645098139136a26345758b9f12ee26f4073802c8157081c1e0818510da2fac3688527015a163c2c6872b089e1e644da843518be3a944c38139131a0cd45cf8b271379026e2c780030a4e141c27784d5011a25ac08e89631346081c03583c1030a21d45a68a1b10da1b4405687650b1a13f43718e81132a1cbc41c8773130e1d3412783351c2209ac41283f1136a18940b8855b1d2a39c2046c52712c61b442c7858d02ce020c06c89a900de02ac4d1808d013626e42f285f307d60dd44da8929119902ae293896301b226a403784d501061b442c7858d067e368c72683e511be3c8c4dd89b910e626d41208253089e261c4ca8945014a049c478409b8a4e258c06c89a900de163c2c68f0b131a020c0b386d1060602344dc861107d63d941ba8929130e079446689bb014a26d440086291f1d0236293858d1e16263418180d91352020c36884fd0eca02b404689b5041a156c65589771d0a0984138899b012711b41d48a6e811f33c443c408d810616340b386d109fa000c32f860b0bc602343af827107a6362414e8193044e35f2046c60b0cbe317c29388190dee0ddc34e8a171fad02265358c5f0cbe20ac352407b8b1a13f45348cf1190e2aea034c1410c96031c22f87b3058e27bc1b840678ebe047427e85270da2000c28384d500e613bc3128b03048209ac14d83f100aa3a042f188351195019629386d1000608a406386e71c22130c4394029900e00a2030c9b100430084020c0410a4e26da021c6ef0d7900860208527004226e2018c475095d0086012802f0082149c010896b1302047403883c30086268c10588070a5621c44368ba1113a2fac461844f137601844b1831500621b2c73989a9130e321c367831f131a11d42d74061841614ac43a8b4d14360f0c2fa84fd0a4e31ec06e802d137a01944d480811d6e173c77980611319019640385f50cfa13f429385070d8e18943bc8f6f0b361d343a886851336194c776404380e204742fa85270086258c104852b10e221b444e8c3d17d61b2c227898713760ce46d186cf1352156c01f4043878604742fa84fd0a4e31ec06e8343005a26f43f680430d7e1b1c6d189a91376020465f86290e561e5c26986828087149c4de87ed068617d433e803713761b8c4138da30d5e1aac36789a909aa018c4718995143e282c22a87930c96391422281bb0085018e313862b0f6a116c4b8406185fa2e7a02fc0b114810086020852712d600bc012804109fa149c08e85fd004201ac4c089b51d4a15a44c682ff00be268c103852b173e21c44de8af3005a032407382db08e625da02fc5691d4a197c1e1806b0bfa0474293805f13521b3c30382831dba2d4c4c381e509a609147a5405f906215a40798527000613543638d31130e1b9c19c8b270e4e26f43578acf018208b44f08d151376189c02f40218bfa009408e802f008213f42938981136a258c03883c30cbe3a942b480dd0056263401689a9137a1354363802113460bf43f78475173e07940f881fd12ee25c40b681db033e267c03089bb104a2efa030c72b084612a2010c5690a4e08d466283470686189c01089bb00bf1cac3f18ade808b0dc420887ae8087102c1b84041800615ea01fc4d50d8e146201ec33f07b209aa01dcb5116762d6c79b40398dce3842019c5690cbe13f429386d1000601fc1a080dd164e043c0858ed30456031c3af824f0dce384414d869900aa178a017c003000900b637b8d0a805702045f4402781662eaa012c0030af6149c4ab40219062000c3718da313c20b4c35786ab081a031a00fc8070915000e01380210b16000c012852712ba13ac00f805d005609544df802d12ca018c02f896d008a2cc42af89ab12e61b5c7ef862b0a5e32ec35e8131132e00bc4d3831b101210bc388892112322a9c5f58d8b0f3a25d44e5402f804a000c293895d005a2594013802b04aa13ac00f805d00be25b459889730406018c4d580450abe00842c589bf006619e404d89cb1312362c4ff80fa805b009429380210b1626fc0158255003e0174013800312ba13ac08189ab00ce17cc4b68b31015625cc4e4862b0ab200ec013802b0206009429389ab0006257400f806712da02ac4e485591f1a265c010858b137e17cc016402b803e009c010858b00060094293895d09d626fc078806900ca01844b6804512ca02bc7c689ab132e3f742b9843913961afc401815712662be438682f3062e2c3c4d34023885e27f200fc0270042162c00180250a4e257427589b1003e008c12a8c791662))))) (q (q (q (ReplayFast.packedGroup 6 0x44c32584c5162e34744dd40f78b1e000c2bd85271345019e4e58527137101862fa81e50042163c001857b0a4e13f44db880300c2037403f833d1da6041c626899b0aae2f7c01884d50d82271c6ee8073132a25ac54c80671ec1018629381e50cfa258c0fb820912ee25ac0b6866d0cea0394030860f0b0903b61378f0481cb13f40b680e70cdd01a639783bb15e1019e1f28003018e051c127887308a23c2435586a9172e0daa030c0e71aae038201bc67d0b1e000c2bd8527000a13f4076806101d6019c072803112d6268c4dc811d00e217f41e180f110061b0c4b0803710e221d42ab855f13762be45a689630e1a055c7e380dd14963adc179830d0602265439485cf021e042c4c3898d19e608a437782590dfa01a2033c003000a149c0f2896b134626e403885fd078608240f988030d86258c4bb80dd02da19b40338ca1145e266c4c689bd04c60c0423540f1823a0f0c71440ed8006163c2bd800509fa149c01080eb01da03940188ac315a22aec2ab854319221d344db89b91c2a1b0c40185f51242246c5538aa308f2166c3b740ed800600140b384fd0a4e0794076803115862b440718b5d1576150c2a38c9100b60e2413a875f19b6258c0fb897681db0394075c527130103962f984d50a4e008403a89b713721b0c2ac840881c7000c002807d09fa2b0c75b40e18e0233ca06fc25307be09aa010c0030b1e00842bd40d58d9a15e4372833b181a2f540a2872681a7000c46d8eda819b15e405a853681971b4420d40c988ce107454440bb8af20cec71740b981b60cbc087408d8e7e0f8c610408b83f6028c6364035903600d2044c6cd16f100ce2b6852701c635bc49240218042163c012402180060084002402d87c21dc2014c6e31a7900862938033005200b40188021130100c629389a8805b163c2c684fd0e0e03647898060804300a42b680330b1e16342938707004226d4045806112d61b345398b5714d620ac04485fb13460cec04d8eaf03ca261c7938970804301d42c7858d0052037427e856d005a00cc29385f3137a0084018896b023a02e404689a30fea0ef41fb8e29131a2e8417e84751835023608e86cd005215b42c7858d0a4e0d0c6b88acd011a368c373839b132a26ec4c3824708763eda05cc0dd0ada149c0f2820b03e6268c4bb8d71159a02340b6866d1dc6076c03381e10dce0e6c4ca899f0332266c2338987069a1092010c5f300ea1c1c2c78021137201f478086c70fda268c1df80b703ca088c10b897112ee18ac32c84771a0d02de087810905e60cec0508a2d130d022e06e816709fa01f402d8ea5007e09d2022c231021d00c606e858d02ce13f403e805b0ada149c00186110d9a00c4111804504ea1bec5438bd5018d011630883d70eb2296436c403f80fa059c3058e6119a500c603e810f17fe0cbc13a40298066163c2c684fd0a4e1c1c001803f1302258c4d1806d062a00a4030896b0d9a081c1de8031136a317c752865f14d620ac448898d0d3a26f43138475011626a47068abb0d761adc359804902463394633834513360fb4131804514de19043f489ba8117047428385fb013a06145dc88710e522bcc3c082db05ae17846f840318a4e00fc4d18033130200a44b583bd12c6081c08e858f0b1a1c1c030831500da13f42fb818510e22e8444e88c30d96261c04589a914d2321c18f8891131a26f43fa803081171b9c50a858f0e0e0184366898112c6268c18a80030a0e156c277809d1f722fd405582610192265402d808b0baa05c42f089bb07da207c3c440298066149c4c08963007e268c18a806d0b1e163400180d909de26a401489b518be3a9432f860b131a02bc46886a513721f842fc83bf0d8e2152057c1e50436089c4bb8971019e11cc0518b1080530c540368527041a17cc2ad8531130e1b9c01489b90c221b3404d80ab132a022c4dd881f0e6e32c46cd8a6113360c8c4de8471131a1fd41318a6e81571cfc770409b87360e941d8808f93363bf44ca4029877e1b1c014403f8066163c2c685270e0e26044b1806d007e01844b586cd14e620b404689b5132a17dc104860310e22274365898700c70ce447c403f8a4e258c036858f0b1a036446f89a9136a13542f9803f13721844366882d011a0fa44ca8b7511f61e2c093824713760ce43948629130e029449c403f8a4e258c2ad85f309aa01b400186c7007e238451a8beb0d96113c4c389bb06721b9c41384591b461abc355894b00c61ed406081bb0e8a2654093872f1bdd011632880c10282117c02282cc811b0f74625407b890e09cc46740678cda345a019c58f0b1a01ec046803300cb149c04d896a8067163c2c6807b011a01fc2b6834101ba043c085806503ca13f476986d10a4e00cc7898b571d96236c4b589b51336268c4d489bb132a0e9c314808e8067163c2c6807b011a01fc2b6834101ba043c08580650142079427e802d1da61b442938003006625ac4da899b137a268c4dc83af08e21d443f780670f7a26a44a789e7197e2e445f588bf0d6e1acc5a8826b089e12bc4c683f113760bdc0348d1f130d023e3988bb8811b15b427e80dd005a01fc1a0810b1da6043c29380030446023406388570ebd02362b6807f06820374085810f0da213f4293800302ce088c0638bd519ae153c65c407b8da2163c2c684fd0a4e258c046896b023a) (ReplayFast.packedGroup 6 0x1c3413187f3131a1bf44de40e583ca07c40fe869f0d4a25dc072897081cf1b1426a85f310120182069c05b0006163c2bd852709aa00bc0208037147e387c4da896b0be6047403980d301d61b5472a8dff067a26ec4c388db0c521ff44ca843b0e622122069c5590a4e1b1428c89c713be1f843f8891b137a1c3c3aa866b060202be0eb898c80b7000c2c7857b0a4e13542838001005e010401b802112c61574037805b01ee0c6c08c80eb0daa02bc4b58065023a081c06989b514d603c44cd83a7030a21c457c87110ffe1fcc28740d3840e0c6c2ae8589101204b438883a7124230bc4738aa7163a05f4288868901fa13d40e7815c815f149c4b1802f09fa059c30880d31e162ed44c68701015e32ac2c289770cda039c67941198636157427e85270d8a2f1438785e50be617ec48b89b512d6279c32f80f102ce178c4cd8ccb0e9a26f43f98e2680b701bc2c780030a0e15ec29384ef09aa00bc02080370042016c0758e551bfe040c4dd89870dea25ac05283131a4204744ca843b049220f202dc06f005e01042ae80030b1e15ec27e852709aa00dc3628bc506321c3c2f985fb123624644da896b13ea28d461f882f0cbe059c11986cb133633a4665898700b62654123839f051d045e13883d50b0504463698df8820b093c199826a82070f9c36a800302ce184463c80d31096037c26289228203332c77b870081e313f40b88c6681c3197c27e816701c2178a069c16701e1010e1278042812701fc06e84fd006e00842c7800302ce18447858edb06ea034c5da8a5b020a024a07dc7fd014a0c4c035895081a71b5406940f198f20dd2072c81502da27ac0f08701036a0b7c52040e386de37141b940e182ce01f476a877b19a5024e2ec80e080b708fc1f48233105e29ac39f87ad04b2248c22886510d52132c6ed836b08161e4a01bc58f004a163c001802f006e019c02088050af6149c27e805b136a197c0498f590062135436085f901c625ac08e83c112f601cc4b18bdd01ba01fc7698cf31336039438689211236245c6178aa3114206043bb814906fe0df474382d71319039606e83c10a4e20141798305179a043c4c6897703ca1bf42378185137a21ac3a88df481c71b0432f802f09fa149c40281670c1631e478585e3131a1d34182870d12362a8c3bb839b032a334c0f2822712c632d44b840938006163c2bd8527006e019c02d89b5005e13f4020880501d60efc36183170e1a248448d8c2f13ea2a8c0498031013200ac4b58963023a17f41038e2881271b0c010858f0006141c2fc807509de1b845728779051e26ec394810280b700bc001858f0af613f42938041100a039407580f100621b5c678809312d60f04105803f01c6155c2af8abb1722258c2ea8b5101ba2634769805b1336098407d40e384160f0408e85f50a4e2014388892115f230bc55388c502fe06143448ced13260524035865312e2119c0e8896312ee0374161403f86220c144c3803f1319024e67880030af613f4293880502ce3c2c0718ac3131a258c55d8305041a151c769805b1336098404940fb88da29ba078c5f509fa149c40284d50d82156444789c70e16258c02e8073122e03744b588a11da6059c785899b00b6263413083051c7103962fa80030b1e15ec293802f008220141df86c3062e1c34490891b185e2a8c6f58f6f0b46167c3a68061006201a44b5820b1c5101a627e8ac315a232442a18aba80c3156471540418042163c020403f849e3da201bc02f0042163c001803700ce03dc01f857b0a4e13f44db89b51eb223fc5a4803112d601944b184d50d821574039888f0a321fdc4ef89bb12361c3c1798313060e261c4c683310dde1204060403f81ee019c01b802f0042163c001857b0a4e03ac27e89b7136a1b0c32f803f12d6047403885fd078603944b18bdd046a03740158cf30dc200c427784d500c225dc07d80f110e221d46018b4d15ca26ec41489e119d625c43138e4300d21ca44ca8101051e040e12082450b9a1af2080c45505e60c3418084cd130e263417286ef04b20b1a07dc3c30bfa01c436180fb03ce25c478b89e1130e26ec1228a3d15c9018632f816d00c103ee11a82f3061a0c045208987131a02c46d6820f12e10396001858f0af603ac033852701ee00dc4da803f12d60f0c2fe80710cbe00844db86c3005e13f418c867f1a6200c44c385630c0e13ec023804919e6178c3a680e501e227dc4388875051e2be45a682470e1a2b943ba89950fc21fac4dd872908a226f437787d10f5d039629381e503de03944bb403f8042000c2c7857b0a4e26dc075802f007e02644b1803100da13542fc8bc481332b4427d40618cd219d4380403f89fa03740b3807d00b600fc5918274806f00bc010858f000600dc03385f501ee01842bd852709fa26dc07d896301ba01fc19e8ed31336040401886d701c62f7c4b58c4d01322e44114821d09a609ac4b8897707b218ac0a688ad1329040640185f509aa1564360870b138e37744908073132a2a9c4b58a9908f218ac4b840fb8042000c2c7857b0a4e26dc40185f5005e157c44780310dae33c407d896b023a01ac080839b1faa06144c38871049e2be47b48711060e2632080c0ed10e626344c38307014a1f5207dccf10dae149c2fa867d0b1e000c0b383e515861e444b3884b0326134c359822501be)) (q (ReplayFast.packedGroup 6 0x1b2c09c8807041a091405288970566279c21984350e4a25c44dd89bd0dc6203404d40c38132040c01a839b04fa0194017806918f6030c29384e70dca30e407385e9020201d4363811912e62d9c09389cf13120cec12c80b50252364c16483f3089201f460682a881870264081803500d2047408c40698042302c08080fd01f500d6017802107b60f143b0803501ca12840018de300ca1384367802f190e2d4c2d385ad011e14a427c887900d203ec06182ff131900d61cd80e700060404363803518f60d0c0578527035502be2f48c190a5100d61ed810104fa02741ed80e7078a12840018de30d8e17a41cd827d0a5203ec4b58b670412156c4de82dd103600d417f8543015d039607080e50a5104ae371809a81cb1b3c1a18c6b09862f02034c32d00d100d637b802f004200d47a98275096615242a8867102e50266033810304fa0194017800301ca31ec04c86cf01b213845a980e1011e25b42d38529035625fc4c486e51872046412283090a7e25cc403820b01423e5204cc1030042039460585e900ca00bc63d8749013204641df811d0a4e139c3728c39135625cc03a86c716ce273c093898904b202d429f85b101c604a619d82591b260b2422482a901b61be424d8bc2824f0c240548a2c823b0efc0818021181617a40178c7b0a5226a403a86c716ce26f408e82f3065e0cec4c68987048a28b414780a9180625c4462811f15d625da08ec065005e14a40108c0b077e040c2f489a90d8e2d9c4de86f700ea03744038c7b0e9234e440689bb023a188c4b5812712e23dcc21b862d127e21b2093c3bf0bd21b1c5b389bd00ea201c09d811f12ee07644f1887110ea189c61e8b4d0b6a28ec26981258b8e145208fc6f701ba08443388c9f016d047603e810f03ca088c10b897112ee10dc31686571e821e7208cc251134502660108c0b0bd201940178c7b00060d0c0d580990a4e3d4c4b589a9137a0f0c3638b668207271429389b481cb01943a4802f004203941798c0b01f6040c3678c8701b213845a9808f0b5a169c06180f1100e0efc10681190a4e1b945d7853f1312090405082b70566225c20e843513ce2734392811d0f69030e07d806d0042302c2f48003094202f429380c3130e25ac12280a5056e0f0c44f8c2f03b23dcc4bb8e5912e1040e07d80211816040c07880f70201040e07d80e50006128419c80bd0a4e26a44c386c70ab6011c69840e580ca1d24017802101ca1b3c64384e116a616b42d38c0b01f6040c0788807077e0c54106808f0232149c3728baf13121c9c12080a5056e0acc44b843513ce2734392811d901a273a08cc31500ca1d2400180c3130e091405282b3083a10cc21a842106e60db44b889bb133e1ad40e184130f65023e3a4808e820701943a480030942218405e85271ea6261c4de82450616029415b8bf70e49039607380e5020333444d440e581f6039407ec0f701e103ee4b2852712c503de1df88070d8e01d42f4855b062a083466340f18006378c4d140e58d8e17a403287490006128405e852712c6156c0238b671a6226f44c3881b01c9011e0328749005e00841e183ad12d6266c09a804710c225c44c3820301d70c2c29840e78042302a072c6e704b2024a070c065005e292c27084f9197d034e21f887a8137191c3d84099845e310409a8ae2812b1b8c3a3404b88a604ec1b9404788a6011c1a7836c808f05941128c71031a169c023804b037e068c24484431501024e228836b058e11fc264408f8dce09646b540698df6352a032c0210b19016e2f888b90eee005c49a8c2f1b210086010858b136100d61968034809311dc3df404184623be201bc33d146500c61958ce6804b09bc04a4021995e163c01280370b1e000c0178041004215ec29384fd00623c4c534896300b603dc18d806912d60474103804900d603ac7ac8cf114ae01944da899b0abe20241d387b70e21012602d80f70006163c2bd8527005e00dc010803109fa3c4c4b1804100d225ac103831b14d21b4c04d808f136a13ec32f80f10092178c4cd8ccb0e9a26f43f9847117c101a629384fd1e26258c18d8a6902ce02640348bb5136a1d343ac89bd0abe20244cd84710e222a4c3de405b8006163c2bd8527005e00dc010803109fa3c4c4b1804100b603ac7ac8e551bfe040c4da89bb130e25ac032855f041218a407d405b8006163c2bd8527005e00dc010803109fa3c4c4b18a690da60104036805b12d6047404789b5105e158c32f89230a66387434e86a5132a134c35d8e7916e6189c0f2824712e2030425f82811296261a047c0370006163c2bd8527004200c43698a69011e047401784fd1e26258c02083190abe17dc1048e2910e22be428e8710811f0e6c1d583b7011d016e0178f1312c60c6453486d30006059c04c83e915a226d40ca884b0a42157c0f2822512461aec35985310182131425e82cf130d00860178041006e00842c780030af6149c27e805b01ba034c07b80e101d61b5403f809300ca00fc769896b1336047403983a701ce26d45358bdd0cbe155408080e50bc205b40c28a5b12ee2e844ca846f1186129c257842f0fc23abc4b840e7901204b2070c0d301ee00bc001858f0af6016c06e84fd0a4e010401b80210d8a0c5c07389b514d62f74070865f01e215544b5899b023a17ec1de80e51c5221c46018af91802) (q (ReplayFast.packedGroup 6 0x4604981190042302c03a8065005e040c00785e70022025436283171012156438580610e262484269801b00321704553894d0346038a04ac9b70a4e2722008c0211816040c2f3800f0126046403a80650e921b3404a83bd002203ec63d80d30a4e139c3728d110d7a30e44c4824112e60c242198f73183a0ad2069c01101f6024c08c8095077a040c10580211816179c007807500ca034c0968987048a05644dd881f02560454093850d1f49056618483bd041620046478435156104b62948c7b0d9a0084605815d067605844b88ecb0fc2204c7b989bb1ac226f2069c0650a5231ec1de81030416003c0108c0b01a6261c1848245034a26ec40f808902561bdc21980a9137a1fd415940d38a521b340108c0b02ba05844b887e11026045451886551379004604981190206025410580211816179c007807500ca156c00881b310e221d450a8c3d143631f400a80a30a22170434487e11002034c095c971025626ea04ac00f0d9a019401787490042025407d815901c725b4293896a812b008460581030bce003c049811900ca156c18a820d0a620254069c52709ce34444c440958d9a1d244b58987026a18741f1884104b2038c3c387e11026343c3a689bd13d2267a049c02118160194017874901b2149c04a89b70d8a034c096896b01e2019c30a83dd14a220bc190874d0d521abc09e804b137625c40b880fb035e2f7411a8093137a1a944c387e50ca60c3443f41718d8a0c642ae81fb0146055e3878131964a3352078c5ef0d8a149c03a83c30cfe03ec0d789bd0fd61d3c3bb892b126624d42e285c1187a30bc64d40d38d8a03642938021181601d40328103001e179c2ac80d312d603c407d8131130e0914186870f0b4a246400a8de482630f743a482590126012c3f0881712e21c2c4de81ff12022482078c6c500ea0b8c1048319178a248400a8b1d19a9034e06c852700ca00bc30e815701e205c44b1898703ca0c64298409580ca1d2404a80d300ce0f7461040d380ca036404a80e50a4e00bc096896b0d8e0f0c06940e59062317c1a188cb0261034e418806518be03642038527000e258c698898704b20ce43738acf1a7203042a7863b045a345204ac0d90a4e00846058065005e001c081800f0bce1b3441f882d124625ac2d485a71a2202544c389bb036603ec1a18c7b01ca15047a98229137a034c4b841b38ab6082407541b180ea300c61e8fcd051d06b63738dcc834f172c2e38c9a834b0ef44008c991f26231a008c20d0bce156c03a83bd1b2230cc00880190b9233f463e41a3826a0f8c0a9868d03ca2b620d0c52714d213720cfc6cd18421b941b386bc833b103c0d0419189ce184c213418b8eee2cac5044189987202cc09d822b037a33ec710844b034505fe5ee80b50de2262a0bec1351d19037e12984e701bd05ee09a8f9e81bf1b5c0438cbd01be0a6a0bcc4e70da21b9465e41778c2a08c40b8417580fe0ccc0718271052d05ce27c84e10ac614ca0b8c13507c629d20b7c25908b9059e36a816682db391c22a8e6882d30f8404181350c3a367a0b3c4e1010e37b20b1c4f909c21b4c5bf409387ba1d2412c833710c2024c2d686a91245058619d88f882bb096419d86e71a3d034e32a80d282b304d403e861d07c6064c3c3878b02ca36820abc3dd026a18741178a7482a704d430e8a7481cb0f741a1856d09a203945204151826a185c1ef823114e9053604181350c2e0f7c6cf414b89f23d620a3c4f909c2021c43c41458d52257a0a1c48f1601050601e874909f2138436b80870e6616b4290413d8c72347209bc6390f6904ce2b484f909c2184c6864131846a33142d38b64825b04d430b83db036504a61ec825300ca1d24017813518f20dbc53c8a3316310476129806509ce00bc36b8eb9197a037e02c852f1409026624f8ca6811f1b4406f404798f60374780403d84a61b4401e403580ca04ec1298749005e31e41ef856114f22c14667400f80ce040c0108035181617a40078527139203643618803134e0c5c1df870d1242246c6178aa3147628a42e5899d008e026408e896c808f008460580d9134e0efc36185e910060c5c386891b154628ec2e3810100ea1564048400f8206008460585e9006a26dc3618803001e040402389a3062e0efc3868921123630bc5518a3b1452172c4cd808f12d604760388ca8811f01940178ad1026a2b0c1e48c54808f040c40186c30042302c2f4808f12d601c41e18b67137a011c3868921123630bc4fa8aa3051e1ddc00b8fc2808f0194017852909f21d2418c830d060203ec4c3898d149603745ef825908a21bf42478abb159616b463b400f90061b0c0108c0b0bd2019401785591c2a248448d88e71546003c2e3877707360efc1e183ad023225ac4cd8047026a059457180fa81fb172c005409987920262078c3db11f9039622980c6811f0f6c04740d98942000c061c1ab0179026e7aa802e813301943a4802f15a204d47cf8ac30ece135a047c065005e14a427c84e10e922b4409a8ac316fe065c2da86af044a1d14327403580ce040c04c839b00ca1d24017803501861b3c64380d909c22d4c04785a70136149c3728baf0a7e09041b280a101ce04644b68989100e082c18482b3056e10d42108897139a26844f38cf90e4a273a04dc065011e1b3c643852901c2039c07d80f1130e) (ReplayFast.packedGroup 6 0x20243888921185e2a9c58e8f6d00b703fc2e28a7a8097081c2f78073005e30840658103130e156c052801701fe0e9c42d8863133628d450d8fbd057226f42528da4804f019401780110036002c36a825307c209ac17980e7006a17bc039874905960cf4013805b01b2012c08180fb0aba149c4b882091376028c3168e5a806b002c0088065005e006c12986d502d2038a00dccc91301002e073801100ca00bc03385ed003601cc005852709ce260c1298179006a01fc06c89c9134e1b041e08805007a040c5ee818912e63ebc438887515f22d343868a2906220c144ce8989131e0f1c5c9403d87821b041058534806b019400580110a4e260c0bc801b00ce001c07d80bd12f62722005c01b00e6039c03385ed002226040058035136e1b0401e811907822014044870d1242246c61788e71546069c3bb4089806a26dc40283c1005e01fc12982f306220c1401f8987131a1aa468f8b9312e20f1c7d7899b174e21d201ec06501ce019c2f6801b00e600444c0800b006a26dc360802f00fe094c294874916920cf41ec81031466012c4cd8971075e07fc29a4035805e01fc29480dd04a600f463d83410da22d3c08c810f053615841e081e504c226344cd846d0ea6055445b400b80ca00444c082530036019c0178749000e03ec00589b70d8225ec2ae811907b2012c060897103f6028c0ab83d904a60bcc189826b028a261a005c0fb0022039c4c08529003601cc03385ed005e00f436881190782081c056800b0206317c09c8035078e266c0aa81831742230c257847108da26f44c68329164d00d6032802f0196261c0528865083a10cc53c813b12e1005e10380a51b1a03fc00b8b7a801714a400880e713021b44033802f007a046405680fb0036081c1e080730bda156c7c988c712a61c944de86f7001631a425880a1014a107450c89868017081c129802f05e60c0c135898d078e02644cd897702aa195c005401b80ca019c0088507005e1d240448119006a006c293898304a605e44b689c9026a0f7c0a8817514f2040c4c4841d011a23a200dc08902320044032802f0e9226044b58253026a0f7c0a8801b02ea29e4081841d100e26dc4c386c10ab21c2c046c311123228d415c8013056900d603280670e9200d4081808d0a4e139c047c63702fa25b2046c08902320044032802f0e9214a44c0896b04a604d41ef80830c2e053453c8a7503261afc35686d1083a07940b2805502fa0a5c34982f301f626dc4cd83f50aba0ea4062403581ce022408c806500ce17b40088507006a149c4c1817901f62724037855b063608343608091011a1c3a01ac0e70112046440385ed12d600d407d809500de156c18d820d0d821c3c389808d924217047e2403580ca00444c086d104a614a433e8119005e1d2409a83df0106023c01a8a79199e158414e82f306aa015402883fb07fe06340f2823d03c6194c33880d281130224008898112d60f64032802f0e9204d4041812914f2333c22084bb06aa05940c6405b80b6022629380d880b700440178981007a0252013c3e102d9006e1a0808e802301d401080650e92302c04981190022009c04a86c5009a019c00d852709ce18dc7c8817d027625b44b983bd024e05c44c4817f01f5006e00880650042302c0498119004e025402680670c2a0c5c3628075005e14a400d80fb17ba05dc4b585ef077a006402d85bb130d016e03286150a522f7400c805b12e228244388ba115f2230c38680a70fc226ec31c845f0dde2fea02dc13b0c7608ac0588fb4803307940fe81f10031006e03280211816024c08c8027012a013403383170d8a01d4017855d0e1e248448d88e7163a27d466c801b002a0a3c66a839b077a07940a9896a809b0c5c3628075077e17b4402870d1242246c47389f515460a3c3bb801b0249009e00880650e920134273802700ce067c7c8402781260464026852700ca1d2427380110c6e05f44b683bd18be1b944c580750d8e016c07d8027016a25cc093898880b71b1c0498119009a149c032874909ce004431b817d12da0ef40108c0b0bde1b9403a8207062a34c4096805b13121f843fd8fb313990136032801118be024c08c802118161d24294804d00ce1854415808d0d9a30844b5878107360f2c2f7899b0ec6055437b866501121c7434e86a513761b9c313863b03ca261c4b88435022a02a447b404d8a52004462f8093023200846058075005e1b1c1df85ed025625ac09b80fb01ba047c0ac815d137a2c9c37b8665067615544c3804d024e02dc115897082bb0efc3f7874f00b505661df852918be0bcc1848b27130e26f40ae87ef0e9e062c4b8411f877e14a40108c0b005e07f40f8897112ee057408f8987137a0c2412287ef0e9e22e209bc12b12d6008460585ed012604641df86c700ca14a40088c5f00ea1d2410383151a62261c373812d00b61f843fd83f51376169c7d9412d862a172c2e38ec11a5221c2095c09302320efc36385290022317c03a802f025603ec06e823100fa02da095c065012604640088c5f0a52185c1fa83bf0d8e00846058749062a34c44c386e700c204ac4b8812d0a4a0c541df812d09623dc420e8137137504b62f686c7118a230c6948aa3183d04ae30b81350e9218ec113816f0d4e1a7c1e488190ca6034e4cd8be3137901860f2820103ea00664b88e1312ed)))) (q (q (ReplayFast.packedGroup 6 0x26f412589ba806303c40538007000a091c179831906020c5c08c816d00ce03ec06c83b90102159c06e80ab0a4e13e455d810f020625ac4c685e503ca057434b89bd10e21bf42478c0306c200c2078c0a70b6e1634123810d020205b4033804d0772046414780d9112a149c55f896b158a03c4081410d814e16dc2c6831702320364080816d00ce149c1dc85ed12d6046c07881030ab22442053c5b70b1a001c00280a7021a29a436984e116a6155c0a78527028a044407d80bd028627120a7c10d0da629a400380050b6e16342708b530aae029c294896b09f2291c0b9811b076e03ec08182090bd631b40c280eb014621c44c3897115f21c443f087fd101226ec4d186ef08b2191c5fd414382d2202471a8870821b029c2db858d048e0404362810d0a4e25b406c811b076e17bc08c828f129a224c44a8103185e2afc53586371b221c3c38681e50fc23e82086c1010d8a029c123852912d6046c1db85ef051e224c44a8c2f157e36440c0870f0e1a07940a785570ab21f844bb89b50cce2f22053c007000a0c6418b80a714d21b4c08c80fb01b213e452381aa814f0c5c186830106320bcc2db858d000e001408c80fb0202036429380dd12d626344c3811b076e17bc0a189b514d615ac4178235013e38f4053810d0d4a25c431389bb0142199c21e8977029e079c47b41438bde0edc08d8007000a037429386c5048e0d5c2ac817113363cac4388c0315f20a2c38582610fe2050c4de417181ba149c1e8848704e600c417486fd0a8a0a8c4de83530fe219541c88a3103ca31020b7c6431a6d05b6361806682d303cc0038b59017a3d144b6415f80ea37da08fc58b023d035629380d482bb17a45b341598d8214d208ac6db0229042636a810880bf021c02f401f8782007a0abc58b1f2d04c630b813082ab15d471640a78c2a029a088c61f0221054e2c081ac8053160401441518ada249a0a6c569164d05162938fa882831b34494413d8a4e137209dc57513d904de2f782d0826b1b5444140cb8196042a069c3e50b06015406941318c76089c616412d900e08342f48303153e11b473985c51551032e11480c70072130c065412b905618543c041298dee204c69c41258d8e019a08ec3eb1ebe047414f411f8682020c1f586db0c3a32dc7af811d801e01542d98b8a822b0fac41588408227232c3524109867e0f9c416826b0d6a366a07ec617025e21a431d8227031e30b40b2882b07dd026e27c8567013500ce1978032806b084401a40e38e5a2fb206fc91d0e1500de03f803681a708bc5ec40c580fa08bc0b283cf17b102de30a882f07d208cc53a85b1185900b630b82330059009e30b8233000e03745ee807d0396009c08480c71d2e130404840ab81ba02045a340a78c722084616409989f22422049c4f909c22dfa048c12f0446065a044c247011101165ee807f01ba001c1f58231008a21a40848333018d023e10583b30c01022618b8fc080bf3334502405b821e07947a7405180e20f0c147404b8bd6170c07e404581ba2f7402240358676017a016c8290c7230b2015c7f50521009e19b8bbd18b5004e0af897680231d3c4de400f8db61e2c6d0878680170194017800b0202138400786d314d22d4c008801b02ce397c690401180ca002c080800f0da613840178a6916a62f7c07d8c87012a155c00880070632004c293856f0a5e02f408180ab041614c44c4401380ca002c0108101001e1b4c270802f14d22d4c5ef80fb190e025418c801100d6155c605852902e6040c2f582090a62261c05586ef13761ff43888921185e2a9c58e805b0d11003e032800b02021384008802f00ce003c00d86d7197a009c29381790322037c08e86ed0de203644e4810305e60e6c4e689890232200c21a820b0962219446280131521009e032802f001e006c005802102021b5c12980870ac2302c00880670be21384294899b09f2052c0a0814702aa0ebc5028103023202542ab8bdf100600fc38880fb124201ac6178c32801f0084605801100ca019c2f8800b02021384017874900e2003c1e18613004e00ac2938e0f1bf203644e489730d7e0464402831719ee3eba015c0650e92002c010810109c2184c0138011078601c460585f1005e14a44b884f90266158c01580950a3603ec36186a9063207ec504887115f21c343f088050fee046409e89ba804f04ec6d8401180160194017810109c2009c008800f0036021c36b802d0a4e04741ef896c805b14a44b5861b1619004627087490da629a45a980110a4e14b40bd896c802314a4008896a804f13843a480270a4e023a013c52912d613e40428be880230214755400b80ca00bc008800b006a006c12986d507c209ac1798027023200b429384e702f234844e4853d0dda14bc37889cd13121ffc02580fb00fe2d442b0829d131e26741308051074e11b408481e514dd012e103855d014a04c4388402d81ce009c08c802f0022006c00586d504a60f8413582f3006a17bc039804b01f601fc5a88561053a26344cd8261074e055423682d71152229461788b503020e04089834b0059012e07380270232019401780110036002c36a825307c209ac17980350bde01cc3a48207009626dc2ae80890206185452d878b0e9a1f8440a8711137a248448b88e7163a279c07f8f67011b00542e085108113157410385ef00e6) (q (ReplayFast.packedGroup 6 0x4c00b861d07d600f436a858b000e001401f8089108204643f080370a52016c2ae855901f601144da405b81ce001c00280830e22248448c88e7154e2c7451a805b01f601e44da886912e208040518cd480f3179c1068689011a335202dc083020a02444c38971049202a415b403787d621043f0873d0b16001c29384e701b22d0c34a89c512e626242ac842f04921c445b582b4802f00f400986d5007e039c02d852912d6046c2f7803702320ecc0588079015626d407d8017040e36ac7a1898701462e844b888c316963c444dd40b187661cf42c585570ab226d453580191b222e844618f1113762dcc41083d50f023c343e940ab876601e44da8a6b0ad600646c8887117422be446187111e221f843f989bb01561f4a03cc8091f26034201bc0e70bde001c0028dff05960f9c4c381030492156401b80fb014a082415b8a3719a900de124807f006e0cf45dd899b0b062634795826110e222745798af9056a0b5c064871080b7039c39e86d50b16001c002852709ce1a544b680a7134e26242f783b3049210b415a889f185e05a47d7808f01f625cc4e28645016100f6009803d0c3a0fac003800501061b542c5873d0112040408c809909c2242420c85290186016402b855716861a5407d8135032a25cc4c4824103ca010e051842f147100f6009803f0daa162c00380050e7a039c0808a6909c2059c20c852912da029c4d385570ade15cc34a83b3138a03ec4c485eb002d004e01e80430a0e001c002803f06ae039c03385ed0d82013c0098119100a0ed4386891b154628a43bb899b0e9a1d3c0b2827107a60e541cb84931379004e003800501060f9402480ed01f626342ae85a50e1e00544908b1d01fe03e40f280cf00262f62027c0830b16149c05389a709fe20141da870d12362a8c5148777133a1d340b2827107a629546ba858303aa2f6201ec043000e001401f80e700ce1b0406d852912d6046c1dd807901f601fc02780dd0232201401e870d016626d449089870ad630bc199805a80f31b042f6855d0e1e248461788e70302172403c40db8d82039c01f80070a4e139c4b680a7134e201401e897b0166271407d89890c6e15dc5d6404381b6162c0038005007e019c08080990dae13845618529014e269c0618a1d083220141da80fb138a155c106871112422be458e88c501fe3c4405289cd13121d0c02140db800e001401f80e700ce040436b80db0a5225ac27c814b00be040c2ab856710061c4407d8921041230bc7a740db81ce001c002803f0a4e06444b680a7134e271408d83bb100a082c6c8887117422be446187110962157c20e842d01f629b44c44031867a00c2058ca6b0161036639e84e70daa1a5430e83eb0f0e21045a18083102a1d8c0b2827117fe188409a869b017e1ad44c540d38dfe19cc3b1849903c60bc40ce816a818b0c9c06240b38766046c3868921123204dc51a80151e6902c603f8577016608ac5c28e21151d012619e804881130f94041873d0daa18744208bcb1cfa1d8c51984c5089900fe013800705e60084017803f0a4e006c60580a7134e02c4188830500fe26244c7824f016a09bc06d8c0d05362e4c08380890aee1b541cd81e5020227140ac89ca818b020c13780db1dee160c0c38b5481871b5c561857316a502de0438db300b2160a058c119063603ea044c6d7010e0a6a03bc7290d2900fe032802f004e14a4073803f0036020c04c804d0202019c04280fb060e0c4c18d898d130e01dc4d1408580ca00bc04182f301ba01244d18311060a0ed44c3898d1642040c0ac81e5040a301c4b84077849e37ea024c08301a500fe0178529004e00fc00d896b01f60c1c189831b131a261c4d1826f01d2093c6ff804900ce26f42f883bb0fd61d3c03b81010dae021c7b440778d82157406f40498dfa207201fc065005e14a4013801b12d601fc0268067007e0104080403f877617c4017807f05e60d5c360804f13460c4401f8805060a00f44c386af131a040c5c9856b07e22f3446c8977137a196c3a78048809f0eec2f8802f169200dc081899b10061d4c5968f2a809b1b5401f89a307ce37fc076898705f62632020c6d709f2159c02f403187ca08bc027402781ce16dc2c680310102009c29380d902320ec40208101009a272c0b6880500ee0222026c52701b2046400380051686051408884b512e603ec4e28557085e080405188091b290106013852701b2046401880810b6e1634362804d0112272c44a8abf0e1e1c342ae85590fc225945278102804f00c404085b70b1a001c00282470a52009c0808ac3010a024c0b184f915761afc03385570ac60ee445788030205009e294803101021b1401389a3009a02240338895157e1c3c38685570aba15643f087f301f6040c02080ab8cca26f2013c6c5000e00142948031010216dc2c682470156019c1dc85ed051e19fc44a80fb157e009c562810281571b140038005048e2b0405b89710206179c2ac85a50e1e0054490891b163a27d4147839f1336031407d820319a9029e25080c2810316dc2c68007000a091c179831906020c3418b811901f6036403e80c5045e03742938aa11336043c4c6898701620e7c2a1854512e230ec564812112ee066c4cf40318b6e163412380a701e200c40b6806707720a3c44a8abf0e1a200c40287eb0fee040c08c80d90a4e) (ReplayFast.packedGroup 6 0x2c744628155014225cc0908201085e3dc40d480f5094e27340e4813b043625e2017c6e509ce1cf4366802f0d79009600680130002149c4ae8357000e16244d8801f0046332437284e70af230e401289cb014e046408089730d8e01d42f68127131202d44c5816f0a7e27144e68627100e1cb407740258dca139c39e86cd004a0b52017c57519ca0b044c5402580fa0352011c0070b1226c400986e509ce0034000852712ba1b4404180230e7a18745a18f6507d6047c08e800f017e21040b2871b17662e2a011c00d0002149c4ae8083000e16244d880130da2007c27f86e509ce272c0538119004a008c07d8103041a201c0178b4f1b4e1af44c789cd0e520c0c018c431049900be120824f1312009e216830f014a0aca012c6d10dca0004293895d0af23c741a080cd0cba3cdc06287e11ebe20dc4c489730e0a263c4ce89cd0492048440c846d0e5a297c081402381061b44372852711ba15d44c580bf049e0cd44fc8b4f123d007e561813c802f10b418482b5182e014200ac0a5005d004e29380051391003660585270b1a139c003800506ae0254372896d0236003401e8983076e004c39e81a10d9a040435e825f002e03ec05e816910e221d450a8c3d1436005402089c4802b081c18a85ef0a4e156c63e808b002a25cc28886450b821a243f088010de6273200bc5ef0d9a1b94000852712ba15e405d80b50676054c0f2853f0e4e040c71486270fc2204c43a8d35139d004e293800712da00344c18247007a163466080130202049400b80fb017a3d340b44017876e091c00280950dca139c00385270af230e405389a712e607f421781271e76262439680b502de2732009c5f10002149c4ae800713060edc08d8005012a1b942c684e706ae0094367813d0ae2383c07d85a70b56040c35e820904be38a45c68ba1118602f44b98315004500362938007000225744b6811b000a0254372858d09ce0d5c368800d0e7a00ec0d086bd0d2a03ec080803f0bde040c2ad80bd006e2622006c005012a1b44293896d02361b942c684e7198200341dd80270202004c08c801701f63d0c438886d10ea22745f58b4d003e271431b8575131602840178989049e1a544fc8b8d1b4e1ca43f08973139a10bc3cc402f849210b418782bc803f081c2f88527100e156c0258d8d003e01dc4c4401786ae001404a8527000e00044ae896d001a33041dd801302320404372858d09ce15e40668c39027e00bc0818623011e00c443689cd14ba26244b9872d04920d8a006c005012a1b44000852712ba163427386e5027a16ac35e82410ae2169c29f80a10d2a383c0818cc102360eec0098119100e082c00680fb131210b418782b2801b046400280950da20004293895d0b1a139c372813d0b561af412085710b4e14fc050805f00ae016402980871c1e0d5c1a08b550afe2cec61c8ba304760fc400688350f9a1f2c3e2839903c60d2c0cc801712e501067c88155027d00fe4158c210aea39ea01dc07f0daa1cf427385270dca0d042bc8f1d0e4230e44098705027e32044aa877f171d00de1d98d8c8063139c32181c6805f15e43728f771e3a1b44273807f0a4e18dc01d88190d7216d438286990171009626d8573027a1b942d385ab1ad614fc05a825e802f10bc43e400d901a20dc3ae867309320e640f180d7081e0ba2004c3a313350016010800d000a00244b1806d00de005c4c08caf13623e8c2948167135100260068005004a0024020807513010026012800d1f46005c002800900ba1b541f58065009a01240828119108201044c387e10a5201144da855917ae3cd2012c00d000a25ac0388981000a00bc006c527000e0074002802500de04040028527004a01b44c18017000a0004293895d0b1a0094079806b19860fac36a861d00ba1c1c26d8521143a014c02c805702061cf45a18089023202dc5ec88090d2a39f411e834901a61d5c4ce839d00190096293803f12ca163400b8005004a149c4c1814500ea0402012c0010a4e25742c680170daa00c41f58025028a0464080898f060a00da01fc52712ca163400b8005028a009a00bc021000a00fc00b896300de01b4035896b130226a47d18caf13620264294403f8a4e001c00e858d0a4e005c0028cc1007e01b44b2403f8a4e001c4c180bd12ca0ed4402800d800a01bc18d80010a4e257400680091356139c36b81910206157c106871116de2be44c488c50d2a3c443a189cc802f00fc0028017130201c44b5807500833e8c4d4809b0a5100fe293800716b23304000852712ba16dc2c6803f000e005c002898309ce0ee403a816d020215cc30d809702ae014c3558b410102029c4d38973100a10bc3868af91f5623144c489fd016a15f44e2403f800a005c01ec527130601c44b64017802e26e4002802f1f4614a4004805d004201944d9809b009204044d186c1010a17b4402870d123624645518a3514523cd44cd898704e20f4c1998582805f0194017896b0a5201cc02089a8802f0004293895d0042019427380170062030c27f80c501ce0194000852712ba001c033810102321b042f6898f060a013a00bc005002e009e293810100e625b200bc52700ce25b403280010a4e25740c881031006001402e84e71f5a014c2b98ba9001a00241dd80130232082c4c4831116dd004e2938007014d0016013801b00ca))) (q (ReplayFast.packedGroup 6 0x210400780fb0fc22ffc0f289a3004e261a008c0010a510036002801506ae00047d1800700ca14a4073800d002e26e44d189b50ad204cc55789a90bda00444c08247024a004c07d8061062a34c45218987112a300c3738b4d118a0fd400e8779096226ec394841d17c9004e2b4807d01ba08c407e8d12802300047d180650a52039c09989a90bda005455785690da2004405680fb00c204e4013801d0026261a00bc0011f46019429480e7137226d42b48133155e08cc418802d13522acc08989bb0bda26f4179833f0e5a1d3c0af8980801b00040738005002e006436886cf0056000400c86cf0da21afc29480e70ada26e44d48981134617a403a824702ba00344de89bb0dee203469c82f306760a3c4c3888d146a2e6a00cc0011f46019429480e7002a024c00c80290ada00ae07d89b91352260407b89a28053006400a80011f460194294809301ce26e44d48981134617a4092800d02ba1a0200cc01500023e8c03285290126039c041801901f626e44d489a3100e156c1068027130e0cd41278f5f169e0a6c4cd898d04c21d4c09640278492009a00ec72d0061006600a80011f46020c03285290126039c00380dd0ada0d040858f5f021e088c10b80c700722f543f086f7137226a44d1899b12ee26f42f4846f0ea6056c32c802b0f86142c0ae401780023e8c2948005002a011c07d80170d7e1abc36886a90d9e00040738fa3137226a44c0815d1a6226f44c3881b0dee0ce469c85430a8e006456481d700f61d8200cc3390ab617a40328001000e263456782ff018206c4276893301c626ea00bc017002a00047d180650a52024c02380fb01ce26e44d48981024a34c40ae8987137a206c0314017802a00047d180650a520d5c07380830f723d8c19f8edf07ca090435a824f04e201541378d9b054a0d445ec87e1103612e425e878f082e26e44dd89871336267c2f4872d08760d7200ac005000225ac0008fa3002e1b340328529004a0d5c073873d0236007408c89a900e600a44da882b0ad229ac610812b00323644438889d006a006c1f6824707120e2c0178963013a00544c386e70e3a152c7054035800200e462c8987131a092417b8b9a805301cc2f7811b00ca1cf40008fa30416023c438886b10ea2e8444e89e71436230c014801b048e00d44b18315003e156c0d9808b1376261c4b886ef103e191c4cc40358ada00bc3f08813103e26f44dd86550f8232646378477130e25c401a8976805f05440b0898d130e0bf45cd4029800200a44b1855b002a261c01c87e1102636944de402980023e8c2b6807f068200bc08b8ecb0df6266c4dd898d08da3c6a00ec11b00023e8c36680650a5200940738109105a006c4d4824700e217bc0318987003a26d42b4840714d603944c68e9912c60bfc4b88d311f9e1434045401d8002018c4c385ef00e2091c08d801d0366258a00ec56d068600740a88161173a26f44c689871376195417a87e708760ad444f8897185e279c0c085cb0f750096534856509c22d4a00ec56d06863d4a00bc021000225ac4dc811b000216347d18529000a26cc00e89a3004a26d409989a900e600a44c08247024a005c4c3803712c63d347a140378ad217c47d180dd0676027c0a68971137a3ebc3a787ef165900a62b485f10236000436880ad0022258c1038f43027221c45d0889d1186005425889870862004e2308038802300a41a089bb029a00440094025800200744d185f1023614a4403820b004a26040388e2910e221ac43a8ba11806279c5a688c30e4a26f437b803712c601a418a86cf0aca12c450b8431137500de00085290dee091c2b680e113520494071828f13760bcc4068d38804b00047d181471352023c438886b113a279c39289bd0dee00bc4b18025002a26ec4c3880d007100be36880011f460d0403f80dd0ada2f5408589870142092421682ba803b17c408d80011f4614a400e8981048e01c401789b50ad2101c0998831131a26a409280e512c60bfc698828f130e224c3738339185e1c8c7a78f2b0302153c2a981e503de266c0a48d1712ed00be0008529003a260403885f10236001c017896304123644438886b10ea22744f38b4d0d961c944c389bd0dce0ce440d8d9b0d7e1abc07189bb09da37ca017c0010a5215b4070834313520494057401d8be200047d180071dbe051c19f89bb13521cb400e8963004a26d4418814d007226f44c3874f0fc60924052843b05762d843b940258e5a1fe41048f490ab6012a00ec33f00fe03742b680cb173100160008005136d00060038527003a149c003800116b1007e106855b0bce0c540378801086212c446288c7142a30f45538c7d011a1a22009c7fb0e5a10c45898798801b201c396843105ce038a000c0070b1226c400680010a4e257400f839b0026029c4d383b1073a0ed44c1899d00ce059436688411686187437284e70106335c08f8f5f171602fc38d8bb28047020c19f8a32803f0d5c00385891362139c006852700261b9400f80231992091c01280fb017a04040378315006e1cf43668b430d7a25cc12f812101460804217802f0206156c63e885b10ba285452e89f5118a0d6c14284b1094e0de43f0899d07ae210201bc527000e02f407d83150b1226c4080806f014e091c37284e7139604940348a431a6227144498c0313122abc2ba898b1102) (q (ReplayFast.packedGroup 4 0x1e1c4098763000204641d8801a8003003c0008fa302ca0194004873d0d9a001c1cd861d107e308400b8529004a00347b2811f0106113413880fb1716079409a806f0ab604bc1208971130e010c4d1400f801200047d18529000e003c084896b076e006a007c007000225ac1d981188013001c0008fa3001e0024008802313720ed44d14011800e00044dc83b9130100260038001001226e2007c007000225ac1dd89b8801b00044d4400780420054006800f002200042c6861d000a1b341ab8fa3000e1cf441f8017105615a408a8013024604ac09880fb07ae1d8c37b86650e3a1a7435286e70c4e07944c089a312e2261c21780a31b9e27943654017800226d2007c00d002a0004008858d0c3a00143668fa302c620fc073800f1352268c4c08075048e005c07d8315041a156c00f80eb1376261c40f86e30282366c1eb832313362634236826304fe0a1200bc0010ada125400080170ada3e8c06e807d048e0064142801d06762f54094810f0df626f40f2898d0caa35ca00ec0011f4601f412380070066261c4c6842d1736098c44e899b118a244c5ff4019802e15b44468c03146a23140178b9b103e261c4dd833b0862244c08740178ada0bf4184898d1e5a261a007c001000a0054006858d107e1cf430e86cd1f46020c1f58f65023e) (ReplayFast.packedGroup 1 0x400189570002000c4ac4001800a00040058994800b002c29389970003008400280070736019400486cd0e7a003c30e883f1082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39833 : (runProg 6 (evenMask 217) (s39833,get4 s39833 0) p39833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3909 := (m.shareC 4 1 52 0 (by decide))
  have Z3935 := (m.shareC 16 0 52 0 (by decide))
  have Z3951 := (m.shareC 52 0 56 0 (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4434 := (m.outerC [2, 37, 50] (by decide))
  have Z4443 := (m.outerC [2, 38, 50] (by decide))
  have Z4444 := (m.outerC [2, 38, 55] (by decide))
  have Z4585 := (m.outerC [7, 22, 38] (by decide))
  have Z4665 := (m.outerC [7, 37, 50] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z4675 := (m.outerC [7, 38, 55] (by decide))
  have Z4767 := (m.outerC [11, 19, 50] (by decide))
  have Z4875 := (m.outerC [11, 37, 50] (by decide))
  have Z4884 := (m.outerC [11, 38, 50] (by decide))
  have Z4934 := (m.outerC [13, 14, 38] (by decide))
  have Z5065 := (m.outerC [13, 37, 50] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5075 := (m.outerC [13, 38, 55] (by decide))
  have Z5236 := (m.outerC [14, 37, 50] (by decide))
  have Z5245 := (m.outerC [14, 38, 50] (by decide))
  have Z5324 := (m.outerC [19, 25, 38] (by decide))
  have Z5338 := (m.outerC [19, 26, 38] (by decide))
  have Z5363 := (m.outerC [19, 31, 38] (by decide))
  have Z5389 := (m.outerC [19, 37, 50] (by decide))
  have Z5398 := (m.outerC [19, 38, 50] (by decide))
  have Z5429 := (m.outerC [19, 50, 55] (by decide))
  have Z5525 := (m.outerC [21, 37, 50] (by decide))
  have Z5534 := (m.outerC [21, 38, 50] (by decide))
  have Z5535 := (m.outerC [21, 38, 55] (by decide))
  have Z5645 := (m.outerC [22, 37, 50] (by decide))
  have Z5654 := (m.outerC [22, 38, 50] (by decide))
  have Z5655 := (m.outerC [22, 38, 55] (by decide))
  have Z5699 := (m.outerC [25, 26, 38] (by decide))
  have Z5750 := (m.outerC [25, 37, 50] (by decide))
  have Z5759 := (m.outerC [25, 38, 50] (by decide))
  have Z5760 := (m.outerC [25, 38, 55] (by decide))
  have Z5841 := (m.outerC [26, 37, 50] (by decide))
  have Z5850 := (m.outerC [26, 38, 50] (by decide))
  have Z5919 := (m.outerC [28, 37, 50] (by decide))
  have Z5928 := (m.outerC [28, 38, 50] (by decide))
  have Z5985 := (m.outerC [31, 37, 50] (by decide))
  have Z5992 := (m.outerC [31, 38, 47] (by decide))
  have Z5994 := (m.outerC [31, 38, 50] (by decide))
  have Z6040 := (m.outerC [35, 37, 50] (by decide))
  have Z6049 := (m.outerC [35, 38, 50] (by decide))
  have Z6050 := (m.outerC [35, 38, 55] (by decide))
  have Z6094 := (m.outerC [37, 38, 50] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6115 := (m.outerC [37, 47, 50] (by decide))
  have Z6125 := (m.outerC [37, 50, 55] (by decide))
  have Z6126 := (m.outerC [37, 50, 59] (by decide))
  have Z6127 := (m.outerC [37, 50, 61] (by decide))
  have Z6128 := (m.outerC [37, 50, 62] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  have Z6151 := (m.outerC [38, 47, 50] (by decide))
  have Z6152 := (m.outerC [38, 47, 55] (by decide))
  have Z6161 := (m.outerC [38, 50, 55] (by decide))
  have Z6162 := (m.outerC [38, 50, 59] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6164 := (m.outerC [38, 50, 62] (by decide))
  intro h5 h9 h45 h53 h73 h81 h109 h115 h117 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have u21 := (R u53 (R u49 (R u37 Z2700 37) 49) 53)
  have u33 := Z3893
  have u97 := Z3894
  have u69 := (R u53 Z3909 53)
  have u17 := (R u53 Z3935 53)
  have u57 := (R u53 Z3951 53)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have good : Claims4 f s39833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,(R u1 Z3 1),(R u1 Z3 1)⟩,Z791,Z1499,Z2241⟩,⟨⟨Z174,Z3456,Z174,Z174⟩,Z1000,Z1600,Z2456⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,Z1208,(R (R Z1833 u97 97) u115 115),(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z589,(R (R (R Z5389 u38 38) u51 51) u115 115),Z589,Z589⟩,Z1381,Z2076,Z3099⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3302,(R u65 Z63 65),(R u65 Z63 65)⟩,Z813,Z1521,Z2268⟩,⟨⟨Z247,Z3536,Z247,Z247⟩,Z1041,Z1625,Z2484⟩,⟨⟨Z476,Z3831,Z476,Z476⟩,Z1230,Z1887,Z2889⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z5928 u39 39) u51 51) u115 115),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1416,(R u41 Z2126 41),(R Z3184 u54 54)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3334,(R u1 Z103 1),(R u1 Z103 1)⟩,Z883,Z1546,Z2371⟩,⟨⟨(R Z295 u69 69),Z3615,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1133,Z1669,Z2645⟩,⟨⟨(R Z507 u73 73),Z3875,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1246,(R u101 Z2004 101),Z2988⟩,⟨⟨Z721,(R (R (R Z6145 u39 39) u51 51) u115 115),Z721,Z721⟩,Z1432,(R u41 Z2181 41),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨⟨Z147,Z3397,Z147,Z147⟩,Z936,Z1564,Z2414⟩,⟨⟨Z335,Z3653,Z335,Z335⟩,Z1185,(R u114 Z1771 114),(R Z2679 u115 115)⟩,⟨⟨Z544,(R Z4585 u39 39),Z544,Z544⟩,Z1331,(R (R Z2054 u38 38) u39 39),(R (R Z3049 u115 115) u121 121)⟩,⟨Z775,Z1454,(R u105 Z2212 105),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3284,(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,Z1503,Z2255⟩,⟨⟨Z178,Z3506,Z178,Z178⟩,Z1012,Z1604,Z2460⟩,⟨⟨Z401,Z3762,Z401,Z401⟩,Z1212,Z1838,Z2860⟩,⟨⟨Z603,(R (R (R Z5534 u39 39) u51 51) u115 115),Z603,Z603⟩,Z1395,(R u41 Z2085 41),Z3103⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3306,(R u65 Z67 65),(R u65 Z67 65)⟩,Z817,Z1526,Z2341⟩,⟨⟨Z264,Z3542,Z264,Z264⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1647,(R u114 (R u113 Z2549 113) 114)⟩,⟨⟨(R Z484 u9 9),Z3854,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1234,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2946⟩,⟨⟨Z692,(R (R (R Z6040 u38 38) u51 51) u115 115),Z692,Z692⟩,Z1420,(R u105 Z2145 105),Z3198⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3338,(R u65 Z116 65),(R u65 Z116 65)⟩,Z900,Z1550,Z2375⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,Z1144,Z1673,(R (R Z2650 u50 50) u51 51)⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,Z1251,(R u101 Z2014 101),(R u114 Z2992 114)⟩,⟨⟨Z738,(R (R (R Z6161 u39 39) u51 51) u115 115),Z738,Z738⟩,Z1442,(R u41 Z2185 41),Z3244⟩⟩,⟨⟨⟨Z151,Z3430,Z151,Z151⟩,Z953,Z1574,Z2418⟩,⟨⟨Z345,Z3689,Z345,Z345⟩,Z1195,Z1775,Z2774⟩,⟨⟨Z548,(R (R Z4767 u51 51) u115 115),Z548,Z548⟩,Z1349,Z2064,Z3065⟩,⟨Z779,Z1458,Z2229,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3294,(R u1 Z40 1),(R u1 Z40 1)⟩,Z805,Z1510,Z2259⟩,⟨⟨Z182,Z3512,Z182,Z182⟩,Z1022,Z1608,Z2475⟩,⟨⟨Z405,Z3794,Z405,Z405⟩,Z1216,Z1859,(R (R Z2864 u54 54) u55 55)⟩,⟨⟨Z614,(R Z5655 u39 39),Z614,Z614⟩,Z1407,(R u41 Z2118 41),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z87,Z3310,Z87,Z87⟩,Z821,Z1532,(R (R Z2350 u38 38) u45 45)⟩,⟨⟨Z287,Z3566,Z287,Z287⟩,Z1112,Z1651,(R u114 (R u113 Z2553 113) 114)⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,Z1238,(R u101 Z1954 101),Z2965⟩,⟨⟨Z697,(R (R (R Z6102 u38 38) u51 51) u115 115),Z697,Z697⟩,Z1424,(R u105 Z2150 105),Z3208⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3345,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,Z1556,(R Z2380 u109 109)⟩,⟨⟨Z317,Z3635,Z317,Z317⟩,Z1153,Z1677,(R u114 Z2667 114)⟩,⟨⟨Z520,Z3883,Z520,Z520⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u101 Z2018 101),Z3006⟩,⟨Z743,Z1446,(R u105 Z2198 105),Z3248⟩⟩,⟨⟨⟨Z155,Z3436,Z155,Z155⟩,Z970,Z1579,Z2428⟩,⟨⟨(R Z352 u69 69),Z3713,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1200,Z1784,(R u114 Z2779 114)⟩,⟨⟨Z558,(R (R (R Z5065 u38 38) u51 51) u115 115),Z558,Z558⟩,Z1358,Z2068,Z3074⟩,⟨Z783,Z1462,Z2233,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3298,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,Z1515,Z2263⟩,⟨⟨Z186,Z3528,Z186,Z186⟩,Z1037,Z1615,Z2480⟩,⟨⟨Z472,Z3827,Z472,Z472⟩,Z1220,Z1863,Z2881⟩,⟨⟨Z618,(R Z5760 u39 39),Z618,Z618⟩,Z1412,(R u41 Z2122 41),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3330,(R u1 Z99 1),(R u1 Z99 1)⟩,Z825,Z1536,Z2367⟩,⟨⟨Z291,Z3589,Z291,Z291⟩,(R (R Z1119 u21 21) u54 54),Z1661,(R u114 (R u113 Z2557 113) 114)⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,Z1242,(R u101 Z1958 101),Z2984⟩,⟨⟨Z710,(R (R (R Z6126 u38 38) u51 51) u115 115),Z710,Z710⟩,Z1428,(R u41 Z2171 41),Z3230⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3392,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u114 Z927 114),Z1560,Z2392⟩,⟨⟨Z331,Z3645,Z331,Z331⟩,(R (R Z1171 u21 21) u55 55),(R (R (R Z1756 u33 33) u38 38) u50 50),Z2671⟩,⟨⟨Z530,(R (R (R Z4190 u39 39) u51 51) u115 115),Z530,Z530⟩,Z1327,Z2047,Z3035⟩,⟨Z771,Z1450,(R u105 Z2208 105),Z3260⟩⟩,⟨⟨⟨Z159,Z3445,Z159,Z159⟩,(R (R Z986 u81 81) u115 115),Z1589,(R Z2432 u109 109)⟩,⟨⟨Z376,Z3745,Z376,Z376⟩,Z1204,Z1817,Z2822⟩,⟨⟨Z565,(R (R (R Z5245 u39 39) u51 51) u115 115),Z565,Z565⟩,Z1371,Z2072,Z3078⟩,⟨Z787,(R (R Z1491 u21 21) u61 61),Z2237,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3281,(R u65 Z19 65),(R u65 Z19 65)⟩,Z792,Z1500,Z2242⟩,⟨⟨Z175,Z3458,Z175,Z175⟩,Z1002,Z1601,Z2457⟩,⟨⟨Z396,Z3759,Z396,Z396⟩,Z1209,(R (R Z1834 u97 97) u115 115),(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z590,(R (R (R Z5398 u39 39) u51 51) u115 115),Z590,Z590⟩,Z1385,Z2077,Z3100⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3303,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,Z1523,Z2274⟩,⟨⟨Z258,Z3538,Z258,Z258⟩,Z1070,Z1635,Z2485⟩,⟨⟨Z477,Z3832,Z477,Z477⟩,Z1231,Z1888,Z2890⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z5985 u38 38) u51 51) u115 115),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1417,(R u41 Z2127 41),Z3192⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,(R u1 Z104 1),(R u1 Z104 1)⟩,Z894,Z1547,Z2372⟩,⟨⟨(R Z296 u69 69),Z3616,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1137,Z1670,Z2646⟩,⟨⟨(R Z508 u73 73),Z3876,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1247,(R u101 Z2005 101),(R u114 Z2989 114)⟩,⟨⟨Z722,(R Z6146 u39 39),Z722,Z722⟩,Z1433,(R u41 Z2182 41),(R Z3236 u55 55)⟩⟩,⟨⟨⟨Z148,Z3399,Z148,Z148⟩,Z941,Z1565,Z2415⟩,⟨⟨Z336,Z3654,Z336,Z336⟩,Z1186,Z1772,(R u114 Z2771 114)⟩,⟨⟨Z545,(R (R (R Z4665 u38 38) u51 51) u115 115),Z545,Z545⟩,Z1333,Z2061,(R (R Z3051 u115 115) u121 121)⟩,⟨Z776,Z1455,Z2221,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3291,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,Z1505,Z2256⟩,⟨⟨Z179,Z3508,Z179,Z179⟩,Z1013,Z1605,Z2461⟩,⟨⟨Z402,Z3763,Z402,Z402⟩,Z1213,Z1843,(R (R Z2861 u54 54) u55 55)⟩,⟨⟨Z610,(R Z5535 u39 39),Z610,Z610⟩,Z1396,(R u105 Z2101 105),Z3104⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3307,(R u65 Z69 65),(R u65 Z69 65)⟩,Z818,Z1527,Z2342⟩,⟨⟨Z284,Z3543,Z284,Z284⟩,Z1106,Z1648,(R u114 (R u113 Z2550 113) 114)⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,Z1235,(R u101 Z1951 101),Z2958⟩,⟨⟨Z693,(R (R (R Z6049 u39 39) u51 51) u115 115),Z693,Z693⟩,Z1421,(R u105 Z2146 105),Z3199⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,(R u65 Z117 65),(R u65 Z117 65)⟩,Z920,Z1551,(R Z2377 u109 109)⟩,⟨⟨Z305,Z3620,Z305,Z305⟩,Z1145,Z1674,(R (R Z2651 u50 50) u51 51)⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,Z1254,(R u101 Z2015 101),(R Z2995 u121 121)⟩,⟨⟨Z739,(R (R (R Z6162 u39 39) u51 51) u115 115),Z739,Z739⟩,Z1443,(R u41 Z2186 41),Z3245⟩⟩,⟨⟨⟨Z152,Z3432,Z152,Z152⟩,(R (R Z962 u17 17) u51 51),Z1576,Z2425⟩,⟨⟨Z346,Z3708,Z346,Z346⟩,Z1197,(R u114 Z1776 114),Z2776⟩,⟨⟨Z555,(R (R (R Z4875 u38 38) u51 51) u115 115),Z555,Z555⟩,Z1355,Z2065,Z3067⟩,⟨Z780,Z1459,Z2230,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3295,(R u1 Z41 1),(R u1 Z41 1)⟩,Z806,Z1511,Z2260⟩,⟨⟨Z183,Z3514,Z183,Z183⟩,Z1026,Z1611,Z2476⟩,⟨⟨Z459,Z3799,Z459,Z459⟩,Z1217,Z1860,(R Z2865 u55 55)⟩,⟨⟨Z615,(R Z5699 u39 39),Z615,Z615⟩,Z1409,(R u41 Z2119 41),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3312,(R u1 Z89 1),(R u1 Z89 1)⟩,Z822,Z1533,(R (R Z2351 u38 38) u45 45)⟩,⟨⟨Z288,Z3572,Z288,Z288⟩,(R Z1116 u21 21),Z1656,(R u114 (R u113 Z2554 113) 114)⟩,⟨⟨Z500,Z3862,Z500,Z500⟩,Z1239,(R u101 Z1955 101),(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z698,(R (R (R Z6109 u38 38) u51 51) u115 115),Z698,Z698⟩,Z1425,(R u105 Z2153 105),Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3347,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z924 114),Z1557,Z2382⟩,⟨⟨(R (R Z322 u5 5) u39 39),Z3637,(R (R Z322 u5 5) u39 39),(R (R Z322 u5 5) u39 39)⟩,Z1154,Z1731,(R u114 Z2668 114)⟩,⟨⟨Z521,Z3885,Z521,Z521⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u101 Z2019 101),Z3009⟩,⟨Z749,Z1447,(R u105 Z2199 105),Z3252⟩⟩,⟨⟨⟨Z156,Z3437,Z156,Z156⟩,Z979,Z1580,(R Z2429 u109 109)⟩,⟨⟨Z353,Z3715,Z353,Z353⟩,Z1201,Z1793,Z2780⟩,⟨⟨(R Z561 u73 73),(R (R (R Z5074 u39 39) u51 51) u115 115),(R Z561 u73 73),(R Z561 u73 73)⟩,Z1359,Z2069,Z3075⟩,⟨Z784,Z1464,Z2234,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3299,(R u1 Z45 1),(R u1 Z45 1)⟩,Z810,Z1517,Z2264⟩,⟨⟨Z187,Z3530,Z187,Z187⟩,Z1038,Z1616,Z2481⟩,⟨⟨Z473,Z3828,Z473,Z473⟩,Z1221,Z1884,Z2886⟩,⟨⟨Z621,(R (R (R Z5841 u38 38) u51 51) u115 115),Z621,Z621⟩,Z1413,(R u41 Z2123 41),(R Z3181 u61 61)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3331,(R u1 Z100 1),(R u1 Z100 1)⟩,Z826,Z1537,Z2368⟩,⟨⟨Z292,Z3591,Z292,Z292⟩,(R (R Z1120 u21 21) u54 54),Z1665,(R u114 (R u113 Z2558 113) 114)⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,Z1243,(R u101 Z1959 101),Z2985⟩,⟨⟨Z715,(R (R (R Z6127 u38 38) u51 51) u115 115),Z715,Z715⟩,Z1429,(R u41 Z2172 41),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨⟨Z139,Z3393,Z139,Z139⟩,(R u114 Z928 114),Z1561,Z2401⟩,⟨⟨Z332,Z3647,Z332,Z332⟩,(R (R Z1172 u21 21) u55 55),Z1768,Z2672⟩,⟨⟨Z531,(R (R (R Z4434 u38 38) u51 51) u115 115),Z531,Z531⟩,Z1328,Z2048,Z3044⟩,⟨Z772,Z1451,(R u105 Z2209 105),Z3261⟩⟩,⟨⟨⟨Z160,Z3452,Z160,Z160⟩,(R (R Z988 u81 81) u115 115),Z1591,(R Z2434 u109 109)⟩,⟨⟨Z377,Z3753,Z377,Z377⟩,Z1205,Z1819,Z2823⟩,⟨⟨Z586,(R Z5324 u39 39),Z586,Z586⟩,Z1373,Z2073,Z3085⟩,⟨Z788,Z1493,Z2238,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3282,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z793,Z1501,Z2243⟩,⟨⟨Z176,Z3460,Z176,Z176⟩,Z1010,Z1602,Z2458⟩,⟨⟨Z399,Z3760,Z399,Z399⟩,Z1210,(R (R Z1836 u97 97) u115 115),(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z591,(R (R Z5429 u51 51) u115 115),Z591,Z591⟩,Z1391,Z2081,Z3101⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3304,(R u65 Z65 65),(R u65 Z65 65)⟩,Z815,Z1524,Z2275⟩,⟨⟨Z259,Z3539,Z259,Z259⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1638,Z2486⟩,⟨⟨Z478,Z3847,Z478,Z478⟩,Z1232,Z1889,Z2891⟩,⟨⟨Z671,(R Z5992 u39 39),Z671,Z671⟩,Z1418,Z2143,Z3194⟩⟩,⟨⟨⟨Z113,Z3336,Z113,Z113⟩,Z895,Z1548,Z2373⟩,⟨⟨(R Z297 u69 69),Z3617,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1142,Z1671,Z2647⟩,⟨⟨(R Z509 u73 73),Z3877,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1248,(R u101 Z2006 101),(R u114 Z2990 114)⟩,⟨⟨Z723,(R (R (R Z6151 u39 39) u51 51) u115 115),Z723,Z723⟩,Z1440,(R u41 Z2183 41),Z3242⟩⟩,⟨⟨⟨Z149,Z3415,Z149,Z149⟩,Z942,Z1569,Z2416⟩,⟨⟨Z343,Z3656,Z343,Z343⟩,Z1189,(R u114 Z1773 114),(R u114 Z2772 114)⟩,⟨⟨Z546,(R (R (R Z4674 u39 39) u51 51) u115 115),Z546,Z546⟩,Z1344,Z2062,Z3052⟩,⟨Z777,Z1456,Z2223,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3292,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,Z1507,Z2257⟩,⟨⟨Z180,Z3509,Z180,Z180⟩,Z1014,Z1606,Z2469⟩,⟨⟨Z403,Z3764,Z403,Z403⟩,Z1214,Z1849,(R (R Z2862 u54 54) u55 55)⟩,⟨⟨Z612,(R (R (R Z5645 u38 38) u51 51) u115 115),Z612,Z612⟩,Z1401,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3135⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3308,(R u65 Z70 65),(R u65 Z70 65)⟩,Z819,Z1530,Z2345⟩,⟨⟨Z285,Z3563,Z285,Z285⟩,Z1107,Z1649,(R u114 (R u113 Z2551 113) 114)⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,Z1236,(R u101 Z1952 101),Z2959⟩,⟨⟨Z694,(R Z6050 u39 39),Z694,Z694⟩,Z1422,(R u105 Z2147 105),Z3205⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3340,(R u65 Z118 65),(R u65 Z118 65)⟩,Z921,Z1554,(R Z2378 u109 109)⟩,⟨⟨Z306,Z3632,Z306,Z306⟩,Z1146,Z1675,(R u114 Z2665 114)⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,Z1255,(R u101 Z2016 101),Z2999⟩,⟨⟨Z740,(R (R (R Z6163 u39 39) u51 51) u115 115),Z740,Z740⟩,Z1444,Z2195,Z3246⟩⟩,⟨⟨⟨Z153,Z3433,Z153,Z153⟩,Z967,Z1577,Z2426⟩,⟨⟨(R Z349 u69 69),Z3710,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1198,(R u114 Z1777 114),(R u114 Z2777 114)⟩,⟨⟨Z556,(R (R (R Z4884 u39 39) u51 51) u115 115),Z556,Z556⟩,Z1356,Z2066,Z3070⟩,⟨Z781,Z1460,Z2231,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3296,(R u1 Z42 1),(R u1 Z42 1)⟩,Z807,Z1512,Z2261⟩,⟨⟨Z184,Z3515,Z184,Z184⟩,Z1032,Z1612,Z2477⟩,⟨⟨Z470,Z3823,Z470,Z470⟩,Z1218,Z1861,(R Z2866 u54 54)⟩,⟨⟨Z616,(R (R (R Z5750 u38 38) u51 51) u115 115),Z616,Z616⟩,Z1410,(R u41 Z2120 41),Z3177⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3313,(R u1 Z91 1),(R u1 Z91 1)⟩,Z823,Z1534,(R (R Z2354 u38 38) u45 45)⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,(R (R Z1117 u21 21) u54 54),Z1658,(R u114 (R u113 Z2555 113) 114)⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,Z1240,(R u101 Z1956 101),(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z706,(R (R (R Z6115 u38 38) u51 51) u115 115),Z706,Z706⟩,Z1426,Z2169,Z3210⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u114 Z925 114),Z1558,Z2388⟩,⟨⟨(R (R Z324 u5 5) u39 39),Z3639,(R (R Z324 u5 5) u39 39),(R (R Z324 u5 5) u39 39)⟩,Z1165,Z1746,(R u114 Z2669 114)⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2028,Z3031⟩,⟨Z758,Z1448,(R u105 Z2200 105),Z3255⟩⟩,⟨⟨⟨Z157,Z3439,Z157,Z157⟩,(R (R Z984 u81 81) u115 115),Z1581,(R Z2430 u109 109)⟩,⟨⟨Z374,Z3716,Z374,Z374⟩,Z1202,(R (R (R Z1810 u33 33) u39 39) u51 51),(R Z2784 u117 117)⟩,⟨⟨(R Z562 u73 73),(R Z5075 u39 39),(R Z562 u73 73),(R Z562 u73 73)⟩,Z1366,Z2070,Z3076⟩,⟨Z785,(R (R Z1488 u21 21) u61 61),Z2235,Z3274⟩⟩⟩,⟨⟨⟨⟨Z61,Z3300,Z61,Z61⟩,Z811,Z1519,Z2265⟩,⟨⟨Z192,Z3531,Z192,Z192⟩,Z1039,Z1617,Z2482⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,Z1228,Z1885,Z2887⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R Z5850 u39 39) u51 51) u115 115),(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R Z640 u5 5) u9 9) u45 45)⟩,Z1414,(R u41 Z2124 41),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3332,(R u1 Z101 1),(R u1 Z101 1)⟩,Z827,Z1538,Z2369⟩,⟨⟨Z293,Z3613,Z293,Z293⟩,(R Z1121 u54 54),Z1667,(R u114 Z2574 114)⟩,⟨⟨Z505,Z3873,Z505,Z505⟩,Z1244,(R u101 Z1960 101),(R u114 Z2986 114)⟩,⟨⟨Z719,(R (R (R Z6128 u38 38) u51 51) u115 115),Z719,Z719⟩,Z1430,(R u41 Z2173 41),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨⟨Z141,Z3394,Z141,Z141⟩,(R u114 Z929 114),Z1562,(R (R Z2408 u39 39) u45 45)⟩,⟨⟨Z333,Z3651,Z333,Z333⟩,Z1182,(R u114 Z1769 114),Z2673⟩,⟨⟨(R Z538 u9 9),(R (R (R Z4443 u39 39) u51 51) u115 115),(R Z538 u9 9),(R Z538 u9 9)⟩,Z1329,Z2049,(R (R Z3046 u115 115) u121 121)⟩,⟨Z773,Z1452,(R u105 Z2210 105),Z3262⟩⟩,⟨⟨⟨Z172,Z3454,Z172,Z172⟩,Z989,Z1592,Z2435⟩,⟨⟨Z378,Z3754,Z378,Z378⟩,Z1206,Z1828,Z2833⟩,⟨⟨Z587,(R Z5338 u39 39),Z587,Z587⟩,Z1379,Z2074,Z3096⟩,⟨Z789,Z1497,Z2239,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3283,Z35,Z35⟩,Z794,Z1502,Z2254⟩,⟨⟨Z177,Z3462,Z177,Z177⟩,Z1011,Z1603,Z2459⟩,⟨⟨Z400,Z3761,Z400,Z400⟩,Z1211,Z1837,Z2840⟩,⟨⟨Z597,(R (R (R Z5525 u38 38) u51 51) u115 115),Z597,Z597⟩,Z1394,Z2082,Z3102⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3305,(R u65 Z66 65),(R u65 Z66 65)⟩,Z816,Z1525,Z2329⟩,⟨⟨Z261,Z3540,Z261,Z261⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1646,Z2487⟩,⟨⟨Z479,Z3848,Z479,Z479⟩,Z1233,(R u101 Z1908 101),Z2892⟩,⟨⟨Z689,(R (R (R Z5994 u39 39) u51 51) u115 115),Z689,Z689⟩,Z1419,(R u105 Z2144 105),Z3196⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,(R u65 Z115 65),(R u65 Z115 65)⟩,Z897,Z1549,Z2374⟩,⟨⟨(R Z298 u69 69),Z3618,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1143,Z1672,Z2648⟩,⟨⟨(R Z510 u73 73),Z3878,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1249,(R u101 Z2007 101),Z2991⟩,⟨⟨Z724,(R Z6152 u39 39),Z724,Z724⟩,Z1441,(R u41 Z2184 41),Z3243⟩⟩,⟨⟨⟨Z150,Z3417,Z150,Z150⟩,Z944,Z1572,Z2417⟩,⟨⟨Z344,Z3658,Z344,Z344⟩,Z1192,(R u114 Z1774 114),(R u114 Z2773 114)⟩,⟨⟨Z547,(R Z4675 u39 39),Z547,Z547⟩,Z1347,Z2063,Z3063⟩,⟨Z778,Z1457,Z2228,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3293,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1509,Z2258⟩,⟨⟨Z181,Z3510,Z181,Z181⟩,Z1015,Z1607,Z2471⟩,⟨⟨Z404,Z3793,Z404,Z404⟩,Z1215,Z1858,(R (R Z2863 u54 54) u55 55)⟩,⟨⟨Z613,(R (R (R Z5654 u39 39) u51 51) u115 115),Z613,Z613⟩,Z1405,Z2117,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3309,(R u65 Z71 65),(R u65 Z71 65)⟩,Z820,Z1531,Z2348⟩,⟨⟨Z286,Z3564,Z286,Z286⟩,Z1109,Z1650,(R u114 (R u113 Z2552 113) 114)⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,Z1237,(R u101 Z1953 101),Z2962⟩,⟨⟨Z695,(R (R (R (R Z6094 u38 38) u39 39) u51 51) u115 115),Z695,Z695⟩,Z1423,(R u105 Z2149 105),Z3206⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u114 Z922 114),Z1555,(R Z2379 u109 109)⟩,⟨⟨Z308,Z3633,Z308,Z308⟩,Z1147,Z1676,(R u114 Z2666 114)⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,Z1281,(R u101 Z2017 101),Z3005⟩,⟨⟨Z742,(R (R (R Z6164 u39 39) u51 51) u115 115),Z742,Z742⟩,Z1445,(R u105 Z2197 105),Z3247⟩⟩,⟨⟨⟨Z154,Z3434,Z154,Z154⟩,Z968,Z1578,Z2427⟩,⟨⟨(R Z350 u69 69),Z3712,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1199,(R Z1779 u97 97),(R u114 Z2778 114)⟩,⟨⟨Z557,(R Z4934 u39 39),Z557,Z557⟩,Z1357,Z2067,Z3073⟩,⟨Z782,Z1461,Z2232,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3297,(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,Z1514,Z2262⟩,⟨⟨Z185,Z3527,Z185,Z185⟩,Z1036,Z1613,Z2479⟩,⟨⟨Z471,Z3826,Z471,Z471⟩,Z1219,Z1862,Z2875⟩,⟨⟨Z617,(R (R (R Z5759 u39 39) u51 51) u115 115),Z617,Z617⟩,Z1411,(R u41 Z2121 41),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R u1 Z92 1),(R u1 Z92 1)⟩,Z824,Z1535,Z2366⟩,⟨⟨Z290,Z3578,Z290,Z290⟩,(R (R Z1118 u21 21) u54 54),Z1660,(R u114 (R u113 Z2556 113) 114)⟩,⟨⟨Z502,Z3864,Z502,Z502⟩,Z1241,(R u101 Z1957 101),(R u114 Z2983 114)⟩,⟨⟨Z709,(R (R (R Z6125 u38 38) u51 51) u115 115),Z709,Z709⟩,Z1427,Z2170,Z3211⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3390,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1559,Z2389⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3642,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R (R Z1170 u21 21) u55 55),(R (R (R Z1752 u33 33) u38 38) u50 50),(R u114 Z2670 114)⟩,⟨⟨Z529,(R (R (R Z4181 u38 38) u51 51) u115 115),Z529,Z529⟩,Z1307,Z2030,Z3032⟩,⟨Z760,Z1449,(R u105 Z2207 105),Z3258⟩⟩,⟨⟨⟨Z158,Z3441,Z158,Z158⟩,(R (R Z985 u81 81) u115 115),Z1582,(R Z2431 u109 109)⟩,⟨⟨Z375,Z3719,Z375,Z375⟩,Z1203,Z1815,Z2821⟩,⟨⟨(R Z564 u73 73),(R (R (R Z5236 u38 38) u51 51) u115 115),(R Z564 u73 73),(R Z564 u73 73)⟩,Z1368,Z2071,Z3077⟩,⟨Z786,(R Z1489 u61 61),Z2236,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3301,(R u65 Z62 65),(R u65 Z62 65)⟩,Z812,Z1520,Z2266⟩,⟨⟨Z193,Z3533,Z193,Z193⟩,Z1040,Z1618,Z2483⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,Z1229,Z1886,Z2888⟩,⟨⟨Z647,(R (R (R Z5919 u38 38) u51 51) u115 115),Z647,Z647⟩,Z1415,(R u41 Z2125 41),(R (R Z3183 u54 54) u61 61)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,(R u1 Z102 1),(R u1 Z102 1)⟩,Z829,Z1539,Z2370⟩,⟨⟨(R Z294 u69 69),Z3614,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1131,Z1668,Z2628⟩,⟨⟨(R Z506 u73 73),Z3874,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1245,Z1976,(R u114 Z2987 114)⟩,⟨⟨Z720,(R (R (R Z6138 u39 39) u51 51) u115 115),Z720,Z720⟩,Z1431,(R u41 Z2174 41),(R Z3234 u61 61)⟩⟩,⟨⟨⟨Z146,Z3395,Z146,Z146⟩,(R Z930 u81 81),Z1563,Z2413⟩,⟨⟨Z334,Z3652,Z334,Z334⟩,Z1183,Z1770,Z2674⟩,⟨⟨Z543,(R Z4444 u39 39),Z543,Z543⟩,Z1330,Z2050,(R (R Z3047 u115 115) u121 121)⟩,⟨Z774,Z1453,(R u105 Z2211 105),Z3263⟩⟩,⟨⟨⟨Z173,Z3455,Z173,Z173⟩,Z998,Z1599,Z2449⟩,⟨⟨Z379,Z3756,Z379,Z379⟩,Z1207,(R (R Z1831 u97 97) u115 115),(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z588,(R Z5363 u39 39),Z588,Z588⟩,Z1380,Z2075,Z3097⟩,⟨Z790,Z1498,Z2240,Z3279⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39833 ok39833)
