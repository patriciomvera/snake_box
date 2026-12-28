import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38746 : Store4 := (node (node (node (node (node (node (lf 69253) (lf 211217) (lf 69253) (lf 69253)) (lf 31048683143) (lf 34275679903) (lf 31247943)) (node (node (lf 11840725785220) (lf 211273) (lf 11840725785220) (lf 11840725785220)) (lf 15183667759) (lf 8177644761352328) (lf 32408718029)) (node (node (lf 37589365256) (lf 40962076) (lf 37589365256) (lf 37589365256)) (lf 25684176551) (lf 13040390673) (lf 33484556981)) (node (lf 13036175903) (lf 8740166173) (lf 34015124125) (lf 34291445487))) (node (node (node (lf 52236935) (lf 218397) (lf 52236935) (lf 52236935)) (lf 24876765861) (lf 25952608929) (lf 16270021223)) (node (node (lf 27829019279) (lf 211297) (lf 27829019279) (lf 27829019279)) (lf 25950510761) (lf 28613133) (lf 15195754063)) (node (node (lf 7612490269928584) (lf 65079416) (lf 7612490269928584) (lf 7612490269928584)) (lf 33468804789) (lf 30253879953) (lf 34156441318)) (node (lf 25946308249) (lf 34006726301) (lf 13044071001) (lf 17347441249))) (node (node (node (lf 27015844487) (lf 216365) (lf 27015844487) (lf 27015844487)) (lf 14641547789) (lf 60134085) (lf 33483510503)) (node (node (lf 4902734447180519432) (lf 207213) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 8457467243092136) (lf 24944199) (lf 34288291503)) (node (node (lf 21650287245) (lf 48827450) (lf 21650287245) (lf 21650287245)) (lf 33468797593) (lf 111193) (lf 9024343486083256)) (node (lf 7894515137984664) (lf 8740697647) (lf 9022690721636512) (lf 34560932593))) (node (node (node (lf 72205) (lf 212283) (lf 72205) (lf 72205)) (lf 5444222897855679502) (lf 27701382790) (lf 8742248285587624)) (node (node (lf 47526549) (lf 221561) (lf 47526549) (lf 47526549)) (lf 32931932837) (lf 62758543) (lf 34557239985)) (node (lf 6696047194221710) (lf 33737762475) (lf 17072551989400) (lf 34560400093)) (node (lf 30781295237) (lf 25954186927) (lf 62247653) (lf 34559353537)))) (node (node (node (node (lf 43324037) (lf 218385) (lf 43324037) (lf 43324037)) (lf 31052353159) (lf 17331157553) (lf 62771943)) (node (node (lf 14041899670148) (lf 218441) (lf 14041899670148) (lf 14041899670148)) (lf 15179471401) (lf 106189) (lf 32408705709)) (node (node (lf 19253273047560) (lf 45680686) (lf 19253273047560) (lf 19253273047560)) (lf 33201942195) (lf 32401366729) (lf 66448053)) (node (lf 8732817937) (lf 16793233965) (lf 13044063775) (lf 9024756340350174))) (node (node (node (lf 43855495) (lf 215327) (lf 43855495) (lf 43855495)) (lf 8175442375036068) (lf 6803665794982048) (lf 16267922985)) (node (node (lf 27829026447) (lf 218465) (lf 27829026447) (lf 27829026447)) (lf 32397157039) (lf 62235341) (lf 15195741743)) (node (node (lf 48838811) (lf 39914520) (lf 48838811) (lf 48838811)) (lf 24878338713) (lf 8459670569193616) (lf 127609)) (node (lf 30249665183) (lf 25953655453) (lf 6345578553393848352) (lf 17347428929))) (node (node (node (lf 20573393541) (lf 212277) (lf 20573393541) (lf 20573393541)) (lf 31855040141) (lf 53840517) (lf 33481412265)) (node (node (lf 28097979017) (lf 215409) (lf 28097979017) (lf 28097979017)) (lf 47802547) (lf 24944143) (lf 17487022116014)) (node (node (lf 7751578088450188) (lf 53546060) (lf 7751578088450188) (lf 7751578088450188)) (lf 21586252953130) (lf 16263713305) (lf 128635)) (node (lf 7125357093) (lf 8740695583) (lf 117349) (lf 34560930529))) (node (node (node (lf 10346576397) (lf 213313) (lf 10346576397) (lf 10346576397)) (lf 8386960926004366) (lf 14116229641) (lf 16806894181)) (node (node (lf 47524485) (lf 212349) (lf 47524485) (lf 47524485)) (lf 8597655513548948) (lf 15187877449) (lf 9023792654426288)) (node (lf 7824008820894862) (lf 8809175004828826) (lf 16802691613) (lf 9024618900871356)) (node (lf 15691170269828) (lf 25954184863) (lf 64346853) (lf 9059872259817664)))) (node (node (node (node (lf 51714693) (lf 214297) (lf 51714693) (lf 51714693)) (lf 15829952974470) (lf 11267803901884448) (lf 64872167)) (node (node (lf 10615529999) (lf 218445) (lf 10615529999) (lf 10615529999)) (lf 8737018385) (lf 24420941) (lf 34019318445)) (node (node (lf 24872563349) (lf 50399296) (lf 24872563349) (lf 24872563349)) (lf 6697699689188502) (lf 32401366673) (lf 17077431911)) (node (lf 13027783185) (lf 25953662637) (lf 30257553055) (lf 9024755801373886))) (node (node (node (lf 70153) (lf 211241) (lf 70153) (lf 70153)) (lf 8175442375035016) (lf 9020487663444128) (lf 15194180137)) (node (node (lf 14179607584390) (lf 216421) (lf 14179607584390) (lf 14179607584390)) (lf 32392960681) (lf 58038925) (lf 12886153763527726)) (node (node (lf 12490914317) (lf 41487390) (lf 12490914317) (lf 12490914317)) (lf 25952610969) (lf 111253) (lf 13238136269754456)) (node (lf 25946307217) (lf 34006723245) (lf 34553051809) (lf 17346912865))) (node (node (node (lf 27017941637) (lf 220469) (lf 27017941637) (lf 27017941637)) (lf 25413638797) (lf 101959) (lf 32407669417)) (node (node (lf 7330465535302796) (lf 221553) (lf 7330465535302796) (lf 7330465535302796)) (lf 21181183846948) (lf 58565327) (lf 6633810031209926704)) (node (node (lf 81439) (lf 60361830) (lf 81439) (lf 81439)) (lf 25416263323) (lf 59093657) (lf 66188986)) (node (lf 24338846373) (lf 17062723103) (lf 27576869) (lf 34560918209))) (node (node (node (lf 27552717445) (lf 220481) (lf 27552717445) (lf 27552717445)) (lf 6589012521) (lf 5912387942937561096) (lf 16806894125)) (node (node (lf 24602029703) (lf 221565) (lf 24602029703) (lf 24602029703)) (lf 15988452903) (lf 15187877393) (lf 16808995429)) (node (lf 4437326353) (lf 8740173341) (lf 66437853) (lf 130687)) (node (lf 13836767783) (lf 34276212383) (lf 8601235784829092) (lf 218023)))) (node (node (node (node (lf 6907426824589445) (lf 211229) (lf 6907426824589445) (lf 6907426824589445)) (lf 5335924437551695880) (lf 25954185889) (lf 64868007)) (node (node (lf 23526186631) (lf 221519) (lf 23526186631) (lf 23526186631)) (lf 23802501801) (lf 28613189) (lf 17349582624940)) (node (node (lf 6484940155332744) (lf 58787936) (lf 6484940155332744) (lf 6484940155332744)) (lf 8668436843023510) (lf 32405562061) (lf 34290921191)) (node (lf 21650815633) (lf 25416264349) (lf 30123334814) (lf 17347443313))) (node (node (node (lf 9808654857) (lf 219433) (lf 9808654857) (lf 9808654857)) (lf 45701291) (lf 43512797253) (lf 16270021193)) (node (node (lf 4902733345654839304) (lf 214375) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 25950507665) (lf 21274183) (lf 34288819919)) (node (node (lf 19528695169053) (lf 45681710) (lf 19528695169053) (lf 19528695169053)) (lf 33468803737) (lf 125637) (lf 34559341241)) (node (lf 30241272465) (lf 8879681321920684) (lf 7931769028452512) (lf 17345864257))) (node (node (node (lf 27022140041) (lf 217399) (lf 27022140041) (lf 27022140041)) (lf 8315629705185420) (lf 27835862663) (lf 33483510473)) (node (node (lf 24334643861) (lf 214393) (lf 24334643861) (lf 24334643861)) (lf 21181183846948) (lf 62758599) (lf 6633810030940430384)) (node (node (lf 10069198378122766) (lf 66653310) (lf 10069198378122766) (lf 10069198378122766)) (lf 25684698779) (lf 33479307977) (lf 6849983639570143292)) (node (lf 30783394469) (lf 17062194735) (lf 30722629) (lf 34560402145))) (node (node (node (lf 23260895877) (lf 197959) (lf 23260895877) (lf 23260895877)) (lf 8737021481) (lf 31329718921) (lf 14656248365)) (node (node (lf 24467549830) (lf 221567) (lf 24467549830) (lf 24467549830)) (lf 41638456870) (lf 15192072781) (lf 34022484709)) (node (lf 8732818969) (lf 16793237045) (lf 34016180893) (lf 6886012574026480702)) (node (lf 23532490375) (lf 34275686063) (lf 27577895) (lf 198921))))) (node (node (node (node (node (lf 68740) (lf 213265) (lf 68740) (lf 68740)) (lf 24607805063) (lf 98881) (lf 31247911)) (node (node (lf 14039749040772) (lf 213321) (lf 14039749040772) (lf 14039749040772)) (lf 15179472401) (lf 8177645701663880) (lf 32408717997)) (node (node (lf 19253273047560) (lf 41486366) (lf 19253273047560) (lf 19253273047560)) (lf 25684176535) (lf 15187874321) (lf 65399477)) (node (lf 4436800017) (lf 16794286637) (lf 17347430946972) (lf 34291441375))) (node (node (node (lf 39657095) (lf 220445) (lf 39657095) (lf 39657095)) (lf 24876765833) (lf 34544644785) (lf 15194181193)) (node (node (lf 23529856647) (lf 213345) (lf 23529856647) (lf 23529856647)) (lf 23802499729) (lf 5984586550283110412) (lf 15195754031)) (node (node (lf 7612490269927560) (lf 66127996) (lf 7612490269927560) (lf 7612490269927560)) (lf 25952612009) (lf 32401363601) (lf 34156441270)) (node (lf 30241275545) (lf 25953659565) (lf 6345578553394901072) (lf 17347441217))) (node (node (node (lf 22722974343) (lf 220461) (lf 22722974343) (lf 22722974343)) (lf 5408123594653062180) (lf 52791941) (lf 32407670473)) (node (node (lf 23798817423) (lf 203119) (lf 23798817423) (lf 23798817423)) (lf 8456436047761552) (lf 29138503) (lf 32138698415)) (node (node (lf 29704403597) (lf 17342307825722) (lf 29704403597) (lf 29704403597)) (lf 8738943295645864) (lf 16265818697) (lf 8777846451450040)) (node (lf 7894515137984656) (lf 8740697631) (lf 52837) (lf 34560932577))) (node (node (node (lf 6047408653) (lf 215355) (lf 6047408653) (lf 6047408653)) (lf 6697148857535630) (lf 30922608262) (lf 8742248285573288)) (node (node (lf 24334641797) (lf 199555) (lf 24334641797) (lf 24334641797)) (lf 6627330676574356) (lf 8389164252630158) (lf 9023792654438608)) (node (lf 7821947101064334) (lf 33737762459) (lf 113245) (lf 34560400061)) (node (lf 30783392389) (lf 25954186911) (lf 64344805) (lf 34559345345)))) (node (node (node (node (lf 51712645) (lf 220433) (lf 51712645) (lf 51712645)) (lf 12530342776454) (lf 17331157537) (lf 64869095)) (node (node (lf 73231) (lf 221513) (lf 73231) (lf 73231)) (lf 8737020433) (lf 105676) (lf 34019330765)) (node (node (lf 19253273047560) (lf 47253556) (lf 19253273047560) (lf 19253273047560)) (lf 24608853655) (lf 28105872017) (lf 64342709)) (node (lf 13027785233) (lf 16793233949) (lf 17071128095) (lf 9024756340350142))) (node (node (node (lf 52244103) (lf 217375) (lf 52244103) (lf 52244103)) (lf 8174891678910600) (lf 9020487664496816) (lf 14119899689)) (node (node (lf 14177456430726) (lf 220075) (lf 14177456430726) (lf 14177456430726)) (lf 32392961681) (lf 54893197) (lf 17074802255)) (node (node (lf 48839835) (lf 15688476968984) (lf 48839835) (lf 48839835)) (lf 33468804777) (lf 113369) (lf 13238136269760616)) (node (lf 21650289297) (lf 34007775917) (lf 6345578553125412896) (lf 17346916977))) (node (node (node (lf 22720877189) (lf 214325) (lf 22720877189) (lf 22720877189)) (lf 25413638821) (lf 30789700229) (lf 31333388969)) (node (node (lf 6203464102779016) (lf 216433) (lf 6203464102779016) (lf 6203464102779016)) (lf 48851123) (lf 29138447) (lf 17486885526702)) (node (node (lf 7753502637241492) (lf 54070350) (lf 7753502637241492) (lf 7753502637241492)) (lf 21594306541627) (lf 23655631335960) (lf 17078482491)) (node (lf 13567808037) (lf 17062723127) (lf 28627557) (lf 34560930497))) (node (node (node (lf 18422732693517) (lf 215361) (lf 18422732693517) (lf 18422732693517)) (lf 8386960926002318) (lf 5912387943877872708) (lf 15195228749)) (node (node (lf 12390483700356) (lf 213919) (lf 12390483700356) (lf 12390483700356)) (lf 8597930391455892) (lf 10892382737) (lf 9023792653377712)) (node (lf 7824008685366414) (lf 96829) (lf 16801634845) (lf 9024618900863164)) (node (lf 15692245060228) (lf 34276212407) (lf 62245573) (lf 9059734283993280)))) (node (node (node (node (lf 43330181) (lf 217369) (lf 43330181) (lf 43330181)) (lf 86569) (lf 5769115597764845600) (lf 62770887)) (node (node (lf 10615537167) (lf 221517) (lf 10615537167) (lf 10615537167)) (lf 15183667753) (lf 28615245) (lf 17349582637260)) (node (node (lf 24872563337) (lf 52496456) (lf 24872563337) (lf 24872563337)) (lf 8668436978558118) (lf 30253882057) (lf 17077431863)) (node (lf 13036175897) (lf 25953662621) (lf 34284617375) (lf 8989227831901374))) (node (node (node (lf 5509489161) (lf 213289) (lf 5509489161) (lf 5509489161)) (lf 87595) (lf 9020487395008672) (lf 16267921993)) (node (node (lf 74257) (lf 219493) (lf 74257) (lf 74257)) (lf 25950509713) (lf 62233229) (lf 34288819943)) (node (node (lf 12498256413) (lf 44108840) (lf 12498256413) (lf 12498256413)) (lf 33470902965) (lf 113349) (lf 13238136269230168)) (node (lf 30241274513) (lf 34006723229) (lf 34553049761) (lf 17346912833))) (node (node (node (lf 27022135941) (lf 210231) (lf 27022135941) (lf 27022135941)) (lf 31856089741) (lf 13845172807) (lf 33481411273)) (node (node (lf 7330465535302792) (lf 203659) (lf 7330465535302792) (lf 7330465535302792)) (lf 41369499701) (lf 62759631) (lf 6633282059200667696)) (node (node (lf 19662100250126) (lf 62983280) (lf 19662100250126) (lf 19662100250126)) (lf 25416259227) (lf 65385161) (lf 66713274)) (node (lf 23264053893) (lf 8471211551) (lf 30726757) (lf 34560406257))) (node (node (node (lf 23260897933) (lf 222127) (lf 23260897933) (lf 23260897933)) (lf 8737021485) (lf 5912387943877872648) (lf 15195216429)) (node (node (lf 24603602567) (lf 210303) (lf 24603602567) (lf 24603602567)) (lf 41623776806) (lf 13040392777) (lf 16808995381)) (node (lf 8732818973) (lf 16794286651) (lf 59095709) (lf 17077956191)) (node (lf 13838864935) (lf 25684700831) (lf 29151847) (lf 220075)))) (node (node (node (node (lf 37556871) (lf 212253) (lf 37556871) (lf 37556871)) (lf 10421726476781576) (lf 25954181793) (lf 60657319)) (node (node (lf 27821153927) (lf 199001) (lf 27821153927) (lf 27821153927)) (lf 25950510765) (lf 20220429) (lf 17349177612460)) (node (node (lf 7610840062175368) (lf 59836516) (lf 7610840062175368) (lf 7610840062175368)) (lf 25952612021) (lf 30253882001) (lf 34290921143)) (node (lf 25946308253) (lf 34006726325) (lf 34150137502) (lf 17347443297))) (node (node (node (lf 18147316867081) (lf 220457) (lf 18147316867081) (lf 18147316867081)) (lf 48847019) (lf 53842629) (lf 16270021161)) (node (node (lf 4902734445166467080) (lf 216423) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 32397157033) (lf 24945231) (lf 34288819887)) (node (node (lf 19528695167500) (lf 16516063485998) (lf 19528695167500) (lf 19528695167500)) (lf 25952604825) (lf 101013) (lf 33481405113)) (node (lf 30249665177) (lf 8879681320343708) (lf 9022690991124640) (lf 17345856065))) (node (node (node (lf 27022144137) (lf 219447) (lf 27022144137) (lf 27022144137)) (lf 8316454742348940) (lf 31057088135) (lf 33483510441)) (node (node (lf 41235093) (lf 215971) (lf 41235093) (lf 41235093)) (lf 25415740069) (lf 54365839) (lf 34557254377)) (node (node (lf 19666403081742) (lf 17484847053920) (lf 19666403081742) (lf 19666403081742)) (lf 33738815155) (lf 30255977113) (lf 6849983639568037948)) (node (lf 30780246661) (lf 17062194719) (lf 30722597) (lf 34560402113))) (node (node (node (lf 27555863173) (lf 201031) (lf 27555863173) (lf 27555863173)) (lf 6589010449) (lf 8177645701663940) (lf 16805829165)) (node (node (lf 24469122694) (lf 68740) (lf 24469122694) (lf 24469122694)) (lf 21318891761190) (lf 13040392721) (lf 66450165)) (node (lf 13027786265) (lf 8740170285) (lf 66435789) (lf 6886012573489609790)) (node (lf 31050257063) (lf 25683648159) (lf 31252071) (lf 208137))))) (node (node (node (node (node (lf 37032581) (lf 215313) (lf 37032581) (lf 37032581)) (lf 31052357287) (lf 8740698673) (lf 27037223)) (node (node (lf 14041896524420) (lf 214345) (lf 14041896524420) (lf 14041896524420)) (lf 8737020457) (lf 8177645701662856) (lf 34020383437)) (node (node (lf 37604048921) (lf 44107816) (lf 37604048921) (lf 37604048921)) (lf 33200369303) (lf 15192072721) (lf 66448101)) (node (lf 8732817945) (lf 16794286621) (lf 114271) (lf 34290392767))) (node (node (node (lf 43851399) (lf 210207) (lf 43851399) (lf 43851399)) (lf 31321318057) (lf 34544644769) (lf 15194181161)) (node (node (lf 27824823943) (lf 215393) (lf 27824823943) (lf 27824823943)) (lf 32392961705) (lf 54893253) (lf 17075330639)) (node (node (lf 25140476571) (lf 66652286) (lf 25140476571) (lf 25140476571)) (lf 25952611993) (lf 32405562001) (lf 33350864054)) (node (lf 25946308241) (lf 25953659549) (lf 6345578553394901024) (lf 17347437153))) (node (node (node (lf 27017941639) (lf 210223) (lf 27017941639) (lf 27017941639)) (lf 5408123594653062156) (lf 30788651653) (lf 32407670441)) (node (node (lf 23798817417) (lf 211313) (lf 23798817417) (lf 23798817417)) (lf 8457467243092112) (lf 20745743) (lf 34288279215)) (node (node (lf 29711745693) (lf 50400320) (lf 29711745693) (lf 29711745693)) (lf 8738943295639704) (lf 13042487833) (lf 9024343482937528)) (node (lf 7894515137982608) (lf 17062723131) (lf 118501) (lf 34560932545))) (node (node (node (lf 10342375949) (lf 209815) (lf 10342375949) (lf 10342375949)) (lf 8386960926004390) (lf 30924181126) (lf 8742248285049000)) (node (node (lf 41233029) (lf 200059) (lf 41233029) (lf 41233029)) (lf 8597930794902692) (lf 107089) (lf 9023792654438576)) (node (lf 7824008820896918) (lf 33737758363) (lf 16802691661) (lf 34560391869)) (node (lf 12392635386500) (lf 34276212411) (lf 61196997) (lf 34557248193)))) (node (node (node (node (lf 39131781) (lf 211225) (lf 39131781) (lf 39131781)) (lf 15829952975015) (lf 11263474171666464) (lf 61198023)) (node (node (lf 6316368399) (lf 212301) (lf 6316368399) (lf 6316368399)) (lf 15183667757) (lf 105037) (lf 34019330733)) (node (node (lf 24872563351) (lf 47777846) (lf 24872563351) (lf 24872563351)) (lf 33199842967) (lf 32405562063) (lf 17350658476212)) (node (lf 13036175901) (lf 16793229853) (lf 17070595615) (lf 9024756340341950))) (node (node (node (lf 52252295) (lf 218399) (lf 52252295) (lf 52252295)) (lf 8175441434724488) (lf 9020487664496800) (lf 16270021221)) (node (node (lf 14179603914374) (lf 221537) (lf 14179603914374) (lf 14179603914374)) (lf 25950509737) (lf 62233285) (lf 17074802223)) (node (node (lf 80413) (lf 15825915923480) (lf 80413) (lf 80413)) (lf 33468804761) (lf 111301) (lf 13238136269760600)) (node (lf 25946307225) (lf 34007775901) (lf 30257558177) (lf 17346916961))) (node (node (node (lf 27015844485) (lf 217397) (lf 27015844485) (lf 27015844485)) (lf 23801973389) (lf 60131973) (lf 33483510501)) (node (node (lf 7329364009621640) (lf 218023) (lf 7329364009621640) (lf 7329364009621640)) (lf 48852147) (lf 6020685853485730830) (lf 123505)) (node (node (lf 7753502233798796) (lf 58788960) (lf 7753502233798796) (lf 7753502233798796)) (lf 21594306016810) (lf 59093705) (lf 50767394939)) (node (lf 13569905189) (lf 8740691487) (lf 30724709) (lf 34560926433))) (node (node (node (lf 21110266501) (lf 217409) (lf 21110266501) (lf 21110266501)) (lf 8386960790473870) (lf 5911824443228325896) (lf 15195228717)) (node (node (lf 21380804231) (lf 217469) (lf 21380804231) (lf 21380804231)) (lf 8597930794895508) (lf 15192072783) (lf 9023792384942256)) (node (lf 82465) (lf 8740173365) (lf 23931046115868) (lf 8918858818762940)) (node (lf 85543) (lf 25954180767) (lf 62245541) (lf 213919)))) (node (node (node (node (lf 51718789) (lf 218393) (lf 51718789) (lf 51718789)) (lf 10417878186084360) (lf 11267803901878304) (lf 62770855)) (node (node (lf 18564739768335) (lf 210255) (lf 18564739768335) (lf 18564739768335)) (lf 15179469329) (lf 21273101) (lf 17349582637228)) (node (node (lf 29173826201) (lf 53545036) (lf 29173826201) (lf 29173826201)) (lf 8668024526163094) (lf 32401365705) (lf 16271593015)) (node (lf 13036175889) (lf 34007775931) (lf 34284084895) (lf 131713))) (node (node (node (lf 9804456457) (lf 214313) (lf 9804456457) (lf 9804456457)) (lf 7931189803) (lf 100933) (lf 16267921961)) (node (node (lf 6585328137) (lf 221541) (lf 6585328137) (lf 6585328137)) (lf 32397157037) (lf 8318658068973708) (lf 32409243343)) (node (node (lf 19524392860172) (lf 45157420) (lf 19524392860172) (lf 19524392860172)) (lf 24877814425) (lf 125661) (lf 34559355577)) (node (lf 30249665181) (lf 34006719133) (lf 34553045665) (lf 17346904641))) (node (node (node (lf 22722978441) (lf 213303) (lf 22722978441) (lf 22722978441)) (lf 6626779844921484) (lf 43781758023) (lf 33481411241)) (node (node (lf 7330465535301768) (lf 211321) (lf 7330465535301768) (lf 7330465535301768)) (lf 41369496100) (lf 54894223) (lf 6633810031209914416)) (node (node (lf 19666395217422) (lf 65080440) (lf 19666395217422) (lf 19666395217422)) (lf 33738290859) (lf 56988313) (lf 129661)) (node (lf 30781297317) (lf 17062196783) (lf 28625477) (lf 34560406241))) (node (node (node (lf 27555865229) (lf 206149) (lf 27555865229) (lf 27555865229)) (lf 6589012497) (lf 5912387943877871624) (lf 16805841485)) (node (node (lf 21246324358) (lf 211867) (lf 21246324358) (lf 21246324358)) (lf 21318891761190) (lf 15187876425) (lf 16271067701)) (node (lf 13027786269) (lf 8202775085) (lf 34016180941) (lf 17077956159)) (node (lf 13838868007) (lf 34275686071) (lf 31248999) (lf 222127)))) (node (node (node (node (lf 39654023) (lf 215325) (lf 39654023) (lf 39654023)) (lf 10421727417093128) (lf 25953657505) (lf 8671741968485542)) (node (node (lf 23529857679) (lf 200029) (lf 23529857679) (lf 23529857679)) (lf 23802501777) (lf 28621389) (lf 122479)) (node (node (lf 7612490269928596) (lf 60360806) (lf 7612490269928596) (lf 7612490269928596)) (lf 24878344873) (lf 32401365649) (lf 33485082295)) (node (lf 30241275549) (lf 25416260253) (lf 34149866654) (lf 17347443265))) (node (node (node (lf 20573393543) (lf 212269) (lf 20573393543) (lf 20573393543)) (lf 48848043) (lf 30789702341) (lf 15194165801)) (node (node (lf 4902734447180520460) (lf 219495) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 32392958609) (lf 29139535) (lf 32409231023)) (node (node (lf 9998691926555148) (lf 47254580) (lf 9998691926555148) (lf 9998691926555148)) (lf 33470902953) (lf 125589) (lf 9024343486091480)) (node (lf 30249665169) (lf 97855) (lf 9022690991120544) (lf 17343758913))) (node (node (node (lf 7048439728771718) (lf 220471) (lf 7048439728771718) (lf 7048439728771718)) (lf 8316454338906252) (lf 31058660999) (lf 32407655081)) (node (node (lf 24333593221) (lf 217465) (lf 24333593221) (lf 24333593221)) (lf 32932983477) (lf 62766799) (lf 34557254321)) (node (node (lf 21381328527) (lf 24200112156) (lf 21381328527) (lf 21381328527)) (lf 33738815131) (lf 33479307929) (lf 6849983638762731580)) (node (lf 24338844293) (lf 17062190623) (lf 26511909) (lf 34560393921))) (node (node (node (lf 27560057477) (lf 202055) (lf 27560057477) (lf 27560057477)) (lf 15179472425) (lf 7614145052117128) (lf 12815647311435820)) (node (node (lf 78361) (lf 37816336) (lf 78361) (lf 78361)) (lf 21318891761190) (lf 15187876369) (lf 34022484661)) (node (lf 8732818961) (lf 8740170269) (lf 58038941) (lf 34560929503)) (node (lf 24606232199) (lf 34275684015) (lf 29150791) (lf 203021))))) (node (node (node (node (node (lf 39129733) (lf 216337) (lf 39129733) (lf 39129733)) (lf 31050256007) (lf 17331158589) (lf 6453313995429153830)) (node (node (lf 14041899671693) (lf 216393) (lf 14041899671693) (lf 14041899671693)) (lf 6588486161) (lf 40525) (lf 34020383405)) (node (node (lf 37604045320) (lf 45156396) (lf 37604045320) (lf 37604045320)) (lf 25683650199) (lf 30253883081) (lf 34021427893)) (node (lf 13027785241) (lf 8201198109) (lf 17071128143) (lf 34288287423))) (node (node (node (lf 52240007) (lf 213279) (lf 52240007) (lf 52240007)) (lf 6486041818646664) (lf 34544640673) (lf 16267923017)) (node (node (lf 27829018247) (lf 217441) (lf 27829018247) (lf 27829018247)) (lf 25950510737) (lf 58041037) (lf 17075330607)) (node (node (lf 41498779) (lf 37817360) (lf 41498779) (lf 41498779)) (lf 33470902967) (lf 8459670569717904) (lf 34156170422)) (node (lf 30241275537) (lf 34007775925) (lf 6345578553394896928) (lf 17347437121))) (node (node (node (lf 27022135943) (lf 211253) (lf 27022135943) (lf 27022135943)) (lf 5408123594653059084) (lf 60136133) (lf 33481412297)) (node (node (lf 28093784713) (lf 213361) (lf 28093784713) (lf 28093784713)) (lf 25146780339) (lf 29146703) (lf 17487022116046)) (node (node (lf 6625678181607564) (lf 52497480) (lf 6625678181607564) (lf 6625678181607564)) (lf 8738943295115416) (lf 16265818649) (lf 9024343214502072)) (node (lf 84517) (lf 8740695599) (lf 117988) (lf 34560930545))) (node (node (node (lf 10346570253) (lf 211265) (lf 10346570253) (lf 10346570253)) (lf 8385998717799566) (lf 102985) (lf 121453)) (node (node (lf 47528597) (lf 201607) (lf 47528597) (lf 47528597)) (lf 8597930794902676) (lf 13040393801) (lf 8495820645179568)) (node (lf 7824008820896910) (lf 8809175004832922) (lf 13043538461) (lf 9024618900871388)) (node (lf 15692245061797) (lf 25954184879) (lf 61196965) (lf 9059872261923008)))) (node (node (node (node (lf 43326085) (lf 213273) (lf 43326085) (lf 43326085)) (lf 15829951401606) (lf 11267803901884464) (lf 61197991)) (node (node (lf 10611335695) (lf 216397) (lf 10611335695) (lf 10611335695)) (lf 15179471377) (lf 21273157) (lf 31869737645)) (node (node (lf 21649238665) (lf 48826426) (lf 21649238665) (lf 21649238665)) (lf 33201942167) (lf 30253883025) (lf 126583)) (node (lf 8732815889) (lf 25953662645) (lf 34284617423) (lf 9024756338244798))) (node (node (node (lf 6977933276680327) (lf 220447) (lf 6977933276680327) (lf 6977933276680327)) (lf 8175442375036040) (lf 9020487664492704) (lf 15194180169)) (node (node (lf 14179607584911) (lf 212325) (lf 14179607584911) (lf 14179607584911)) (lf 23801975441) (lf 62241485) (lf 14925209135)) (node (node (lf 8195947021) (lf 40963100) (lf 8195947021) (lf 8195947021)) (lf 25952610985) (lf 125657) (lf 13237654830239832)) (node (lf 30241274521) (lf 25414687389) (lf 34553052833) (lf 17346916929))) (node (node (node (lf 22722974341) (lf 219445) (lf 22722974341) (lf 22722974341)) (lf 31856089765) (lf 15695473642116) (lf 32407669449)) (node (node (lf 7330463521249416) (lf 219505) (lf 7330463521249416) (lf 7330463521249416)) (lf 41354816036) (lf 54894279) (lf 6633810031209926736)) (node (node (lf 7753502637238412) (lf 59837540) (lf 7753502637238412) (lf 7753502637238412)) (lf 21594306541098) (lf 65389273) (lf 34291971771)) (node (lf 13569907237) (lf 17062723119) (lf 27576901) (lf 34560926401))) (node (node (node (lf 23257750149) (lf 219457) (lf 23257750149) (lf 23257750149)) (lf 90673) (lf 5912387393181747208) (lf 16806894157)) (node (node (lf 24603603607) (lf 219517) (lf 24603603607) (lf 24603603607)) (lf 93751) (lf 13040393745) (lf 125557)) (node (lf 4437326361) (lf 8740173357) (lf 59095757) (lf 9024618093459644)) (node (lf 7394316839) (lf 34276212399) (lf 60132005) (lf 215971)))) (node (node (node (node (lf 51726981) (lf 220441) (lf 51726981) (lf 51726981)) (lf 10421727417093156) (lf 11267803901354016) (lf 64868039)) (node (node (lf 21378702983) (lf 216399) (lf 21378702983) (lf 21378702983)) (lf 15183667729) (lf 24418885) (lf 16524543891628)) (node (node (lf 29173822089) (lf 54069326) (lf 29173822089) (lf 29173822089)) (lf 8668436978551958) (lf 28105347729) (lf 17076899383)) (node (lf 21650815641) (lf 25416264365) (lf 34150137550) (lf 17347443321))) (node (node (node (lf 9808650761) (lf 216361) (lf 9808650761) (lf 9808650761)) (lf 25144679083) (lf 13576213061) (lf 14119375401)) (node (node (lf 4901607445747996680) (lf 210279) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 32392960657) (lf 106063) (lf 32409243311)) (node (node (lf 19528687827468) (lf 12530333805614) (lf 19528687827468) (lf 19528687827468)) (lf 33468803753) (lf 113301) (lf 34559349433)) (node (lf 25946305169) (lf 6768412433930396) (lf 9022690991124688) (lf 17345864289))) (node (node (node (lf 27017945737) (lf 214327) (lf 27017945737) (lf 27017945737)) (lf 8316454742348964) (lf 31058662087) (lf 31332864681)) (node (node (lf 21112367749) (lf 213369) (lf 21112367749) (lf 21112367749)) (lf 21181183846948) (lf 58564295) (lf 6633810031208865840)) (node (node (lf 19666403082271) (lf 66129020) (lf 19666403082271) (lf 19666403082271)) (lf 33738290843) (lf 65385113) (lf 6849983639570143324)) (node (lf 24337795717) (lf 8470158879) (lf 28625445) (lf 34560406209))) (node (node (node (lf 27560059533) (lf 209221) (lf 27560059533) (lf 27560059533)) (lf 15179472429) (lf 29180138121) (lf 16805841453)) (node (node (lf 24469123223) (lf 219519) (lf 24469123223) (lf 24469123223)) (lf 41638460471) (lf 10891858449) (lf 16807938613)) (node (lf 4437324305) (lf 8202775069) (lf 30257027741) (lf 17074798143)) (node (lf 24607806119) (lf 25684696735) (lf 27577927) (lf 211867)))) (node (node (node (node (lf 43848327) (lf 217373) (lf 43848327) (lf 43848327)) (lf 10421727417092104) (lf 34544646817) (lf 119401)) (node (node (lf 27824824975) (lf 207763) (lf 27824824975) (lf 27824824975)) (lf 32392961709) (lf 24418829) (lf 17075330663)) (node (node (lf 7612489329617032) (lf 62982256) (lf 7612489329617032) (lf 7612489329617032)) (lf 24878344857) (lf 32405562057) (lf 34290388663)) (node (lf 21650813585) (lf 34006726317) (lf 115297) (lf 17347441265))) (node (node (node (lf 22720877191) (lf 215341) (lf 22720877191) (lf 22720877191)) (lf 88621) (lf 27567426181) (lf 16267907625)) (node (node (lf 4902734447180520456) (lf 221543) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 32397157009) (lf 21274127) (lf 34288291535)) (node (node (lf 21650290325) (lf 47778870) (lf 21650290325) (lf 21650290325)) (lf 33470902937) (lf 16797136947348) (lf 9024343486091448)) (node (lf 6766484524183696) (lf 8740697655) (lf 9022690990071968) (lf 34560932601))) (node (node (node (lf 7048439728771716) (lf 210235) (lf 7048439728771716) (lf 7048439728771716)) (lf 8316454742345868) (lf 30924181703) (lf 33481396905)) (node (node (lf 40184453) (lf 219513) (lf 40184453) (lf 40184453)) (lf 24877812373) (lf 58564239) (lf 34557252273)) (node (node (lf 29972313751) (lf 33870116916) (lf 29972313751) (lf 29972313751)) (lf 25145726619) (lf 33477202585) (lf 34560407285)) (node (lf 30783396517) (lf 25954186935) (lf 6417214692226533412) (lf 34559353569))) (node (node (node (lf 27560065677) (lf 209223) (lf 27560065677) (lf 27560065677)) (lf 8737021457) (lf 8177095005538440) (lf 34020383461)) (node (node (lf 11954041353) (lf 39913496) (lf 11954041353) (lf 11954041353)) (lf 33200369331) (lf 15192072777) (lf 65399525)) (node (lf 13027786257) (lf 16794286645) (lf 66435741) (lf 34560925407)) (node (lf 31052354215) (lf 34275683999) (lf 29150759) (lf 208143))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c98b7d5b3cdb253f8b4d5b2d3be05f56c751885f55b0ca2628389155afcc0e36b945645b56bb10e96b7303906247a916d5acc01e06756af4c781815aaca265a9caee2e056a32858a2e245569f2878a36245507f41a907e123569b08c8a6209056971f684d55a4cd06373568f2ca89c55a2cae62dc56872ca8d8a27156830d2962559fc66e0e8846159ec34e06956773e58e8d59cce3230e566f46e94fa36b566b4fd908d599c1e257e47bf1ef8595598c0ea4e6565f15f8a3a06a565b03b9659256ca2e259895a067804e23f565b1599399595c132153947a25581a5594c5420fc845d593d1c2399545f1a0945d592cf2a37656473808e8d590cc06398563f03b855e0675633524963158ec57a11756370828fdf3f7902158cca12241562f2858905514caae51450373ed8dd93f6cfda40d562b4db8b51589c57e588ca22069561f3818e85586cd1225a56171a0823d584c19a06a8556058560f4d5882d50ecaee50e560b37d8a7d581d3d220b55df577826d580d37e39955ff307844d57ec7ce18b55f74578bbd57ccd7a37555ef3eb8df23a355eb38e8c39579c3a611555bb15c86760db95ba11855e33ec8d35577d046576d36e2d555d70aa904b2d48ccb41291ea4504cc73328b8a33155d3475918d573c3ba00c55cb3f28b7d571ca1623e55c34fd918946ad1aa429d1ea4295493321949156fc77a21655bb007946541fd1b641f55b70d89465568c54a56855b33f9905956bcf9a36555ab069895606555a715195a30fc8455470cfea470559f2bc8edd566c13615c95970de8a1e06955934df8e55563c8ca23f558b54982094dacd0a4da50433f99041561c57a3765583038837228d81a955fc3ee113557b06b803155dc75a0a7557338a820a55bce6255ad02a45591bd559c90a558cc9632b8b8d557c0e2556ca36555c37a554c57206a554f1be8269422d08a40c55432878372550554b41490af46d90ad551ca1e0de954305081a554fcfe6404553b17685d254dc71e16651c74688dad43cd1c643c5533036946554bce6654ad46a46455274fd9019548c9022678909547cc9232a8b8d546cf76399551732a8461544cdae543d4fa436550b36284d5541c14206755032d58db253fd14e53ed19a46554f719583fe324845953cc14236189c553bc82e4d5826953acc8e3298b8d539c132101805d422d1ea42254e31f5862d47ccfea47c54df22e841201754db3dd879a20a54d70dd864a09054d30db8231531d4c62d4503740d826d46cc9fe3db91b23988bf63008dae44288d546cd1b246e8fde3f891924438dae2fe88d5533c0de00c54cb2c58b51531ce62530d46a45254bf3ae8e6647494bb47591ad52dc72211e54b311b84d137ecdfa17654af3db8db152ac66209154a736c91a33fa91a1528d1ea46a549f23e8bca241549b1d185d9525c8fa2428c1a23254933278b8d523c7923de8829522c20a521c26e520d30e407547f4fb82a551ec132153819551dce2a39854732d5946f4379153455915151ad1b646c546706589aa06a546320a93eb4fa90a54d5d35640d53fb0dc93f9517c37209054530709451516c89600c545747a9189514c672091544f2dc944b3e48b39511c43608392d74b5906d510c8ea36c910b442943f46d919150ec36628d8b8150dc33a50ccb262dd542f3228ca22e3542b3208c9a2e3542728a887a23f542315d845d507c7d218b541b325941723f94132968905132c7c214d846e132540f03c875e12a540b38583b217654070a782921d08255500c9ae2678b714ffc1da02193fb2a882354fdd1ea41253f320a93ef41293eb47a90cd4f9c2ee0aa53e31eb82b54f7c2920a7872609553db0c686fa20893d716c93d343493cf47590914f2ccaa3808e854f1c3fa18b53c305f899a40091ea44a53bf41291ea40053bb28d8ade2a78b814edc16e25f81814ecc36a0a753af020809a00153ab2b78a9a29f53a72aa80a224253a30eb809600c539f28e887622d8c8602088fd4e6c1aa00d81a14e5d06e4e4d19a46e538f14989794b9cd224b9538b14581824e1c48e401907b47590794e0c3fe117537f4d091b14dec3fe11653771d38fb63b5537341c911345591114dbcfea456536b35993673e08dc5403d19a403536340d91d6451535f3228d6e4d6c54a373535747590d14d4cede3b38dc61cd8d663a9534f1d38fb63b7534b10f882a4d1d06a4d0d1b6435533f02388fd4ced00e466914d4cdcb4a25d8b554ccc57e4bb532f0c6882d4cad0d620b53273ec8b814c8c17e237931f442931b46d90094c5d1b641a5313401930f47590354bfc7024bf530b4be8b5542fd1ea42f530747a91e5420cfe242053031158c2a37352ff0c480c6123826a420919a40f52fb40891b645252f745292f346d91094bbc74e3ed8d0a3b7894e4bacdda3048dd14b9c0fa0ee876212f52e334884bd4b7c20e4b6d10e4b5d19a40952d313392cf13587c211d52cb146897b36c897a36852c71408d5236b52c315783a603784bd) (ReplayFast.packedGroup 6 0x12f57f75fd95a91efc62e1ef862966fc57650b94223f284623758dda30a99bd00ac002009802a116890230d88c9458d1622ef55ff57f846156fc6d656f54e707894e54d8d36209b5a330468179597c0e25975a2f1f3885168aca3603881a9689cfca6665a233378db1687c74a686c1c60a75a173f08dd5684cfca2928b79256ca3a5248959683d02a4675a0b55b82115f6c65e5f65a074be8209680c54267fc3f6117557f150957d4c6d31a08459fb03281811c8c72211b84a967dc7e20b3537310f937223a59f33348db167bd0923995717157971567acfb22db59e74b688e5678c45e11883f20e98005677c37209159db3e38e4d675c45a674c05208f537b18e9379673c0022e2888a56359cb3598b8d671c0fe0a757934d58271456d15a5e48215549d52608059c30fe805d648c56264859bf2f68b8d66ed02608559b70ed8be166ccc162e359af1d68b020a759ab37c8be1430d1d643059a73488969668c35e5a954b712c94b612f4e033809539667c7de3c7416f05f892a05b599b50b8dd9593d64e40b51e343991e1665caea34289695b2d6ca0aa59932ba998f3458969662cb7e63f8b7547bcfc2376505b416915647b598719f8fc250a8e89660c35a06c82395aac36a5aa597f1f882d165ed42e15d845165dc7d20b459733f28b7965bce022f851974658dad65acc9e23d59672a78e89658cbfe10e595f1d2836a214595b1d28295655c0ea2bb83660a759533a78ed1653cc6a5ba594b1ff82d1651c08e0298005650ca3a5ca593f09c993b167993740e909746d909564cc3c200c592f3088b8d64accde367592717d93ea207592350b98f611783aa0e98b8e1008005647d4c239958bf19698bd646c796208591727b886e5cbd72e06059133ef942a376515f346915d643cf7a0ca990b36c894206059073e38d7637259031d385d963fc94e24558fb4c4818163dd42e158846163ccf7240458ef3e48f2163acfe243658e73488ed1638cfe240f56af5ab88e5637ce162f858db255894a00c558728e9585635c9de0ca8179634c54a35b98cf372895237558cb34d8dc5631c45e630c01211458bf38e8e8962ec57a375583f3da983d62dc40262cc0aa58e58af15b8d35503c3ba50358ab475911a25157ab00097a9629c14a22c97c5628c57a069589f04f9765626cf9e3c558970cb98395dfcd7a5df58930fc8146135533b4ce8181618c5f6303986242c57df0c097de2d4588f46a85ed622d1424628b4624e8d9d621c1425d9588334f8d9d5b5c122141899a5b58dad61fc1da61ec7da05182d1528c3ea45bcc0e39894a245b51e73bd91e6368587746a8e6161cc746219586f10e9372239586b3dd8e61619c8e224788e5618d19a45d585f15f8dd9616cd5a3bd53933db8dad465d1964e48e61540ccde2b2950153fd4fe2d5571b5c688e5615c70620958530778231613cd96373584b14298471c1882d610c396142848d60fcaca33a97e62d5567f157967d60ec1b208c4fe33f8919636c583733698331bd982f36c950e2075817151981560aca2a2848915609c0de067582341a843d607cd524b1981b2e58da9605c13a065581341b843916cc6fa16c575b01f9759603cace2d5580b2888a3a245546f51b882d601ce622e68e59600cc6a5ffcdea39957fb021809e00157f701280055fcc30e2b48b4952ec36e519515f1d584bd445cbbe39994ba4574feb3fa91155fbcbbe426916346691614c6c182408d31a40857eb5f38215256c95a37657e7453911f2518fe244757e337b85ad5f7ccca0ac57db0eb84615f5c78e20657d32868a3224557cf4b688e95f2c74e21957c72c889c55f0d56a39757bf05482d15eec0e606a45b316c97a208257b733692c95ecc37a15c81a55ebc54e04e97655eac91221f958d5e9c5b25e8d3ce407579f0b986fa20b579b011803a069558302495815e5d762239510f466910d5e4cfea40b578f079941d5e2c31e084578734484bd5e0c7da5dfc1521354cbb32e80a6242502b45590295a9ca325a9577b2e089a22dd57773d38d4a36b57730e6843d5dbc506046817d5dac8e62e788d95d9c1a200281a55d8d392443575f41b843d5d6c096001575737b96e55d4d2d610f574f03681995cfd73e10f572b03b972941fd07e10f574b23288f55d1c20220a93434d090215d0c9be066573f4b582015cec0a202280055cdce56424d4ba424573319481f55cbc94640191d6446572b04c853a06756e736c8bbe5b9918d5c9d71210f5723011823550fc3921bd85b141ad43e41a571f0b682355c6d10a36b571703981955c4d092475906559bc52e3108d42278966e395570f4e5843941bd19a41b570b4c3918d5c1c65a5c0c1e20904fef3fb916e30356ff3e88b1e2df56fb2768d425af54572498dad479d45647956f73f28b815bcc3e61e496c55bbccd237b96eb10f8bbe41996e7475915d404c79220a4fe7404843e3f990715b8c1da0cb8235474d5d247456df19f8e815b6d1d647456d751591295b4cf92)) (q (ReplayFast.packedGroup 6 0x67dcb2667d54333e89431691c8826915c1f07782c110ccc4a10c5c1b0dd9b855d2c0425d25c170778239704ce16070949b0ef9499703c57650b98cd702ce123b75c075478e323a25c03070823d6ffcc6e23a5bfb3f0942a38e8e7d6fdc7524ec5bf32b993b16fbcfca3745b232b59b216face626e9d52a5154d771f78d75641cc26359990657d5b633a38e8a29c8c2e23d59072999ba5591c43a2e884293c2c7de1354f0302288f909fda3a09f46cf2bd9b1512dd51e6d8427f37f888e3408c9a3f08be239e8e8e591867a19383ca393859215a990647b98ce25389563c08f0a29f81d61d4885e12d827e1b3847968ecdfe326867e68e5be70dd9bab2b79ba96f8d0be42359c706d99c56d1c6760219b4535dcd7613457f34be97f16f7c50e10f5bdb17685d618d85996f5c1e208f5bd30dc8a3601e80ea06d97235c881996f3d3ee0ab4ffb43e8ff96f2c0ea2be89696f1cd223b759cb50a99126338d026725bc337d8edd58ed42e58e5bbf0d78b820a78f2a1b5882d6eece1229f5b2f50a9b2d6edcbc225a5b9f21d9b9d6ecc7663b75baf1ca8ea5608d82236b5bab28c96f56e9cb826e8cb6e0d48b393f9cfe60605b9f28a94920105b9b21d8aaa02281b60d69b8e08d8bc60159b972aa808a2404043242804223d5b932238dfe2ab9b8f2be81b629f59c71d499c56e2c67e2ab81b60d69b8708e803a0915b8338e8e856dfc76a3b75513544882d6decfde0805b7756b8dcd6dccaa228c8ade0d781b65a98b724ff8f9a2ce5b6f2a8835e6dac1b60915b671c18cee42147271f88b263c7885a1c9875a3a85b632a78fc619e9b5f37f8e8d6d6cc9622d891621d89016bccd1e6bc5b571e482ad6d4c74a0a75b4f3818e8d6d2c45a117855a0f55b4715d9a3d6d0cfc215d867a6338c226cfce8a6ceca5e39f5b370fe863a116551719e95155c0c6525c05b33021845d6cbcfbe3a35b2b5d6942e0ea819e01284556c9cc4a0f88d4610e906a515d4563685b233378f56446531f4c781816c7d0d66465b1b0ea9ae16c5c7563b75b0b28c9b096c4ce8a6c3cbc63a05b0b15d8d026895b0736b8bf63985b03340856266653474d1881d590d64210e56630d996616bfd01e4c382696bec5766665acb2909ac9591c666591565b28d837a5965af736c8be636a5af30ea8be15eec3565ee5aef3318be1529d4a610f5aeb1a08459476d1da3ae427b1c282796b9c68264854a752990756b8c46200f84515f2cfb65f252d74b584396b7c33209482d56b6c33e04b82d16b5cdda3738f823655a4f0d59a4d057c2a20575ad301e836e06944330f884316b3c3ca2f851ef32691ed456d15a2d45acb02b81996b1ccfe2f8572f0338ce65cb5ac340394fa44f5abf1a08e8545acdf245a5abb0ea98f56adc74612a444311099996acc3aa4575aaf01e836e5955aab1d69aa9613c57e3408b8a50b807e5618dce3e78d96613884a594564b13796496aacb023b75aa7313914e452910e51a88d66a8cc023985a9f1d68edd4c7d31e236517f323917d6a6d52a3955a97344856a4ba5a930de9a8f3f18b8160ec35660e5397399939610f5a8b03b93996a1caee6945a5b3f2837a15f9a5a25992e96a0ca9e6955a5f0d89a5d69fcfb24d458b719a98b569eca2a524936969dd10e23a5a7304b83320665a6f46b839645c5a6b10f8bae36c56970519695699c1460175a63100805d697c0ea696ca3a15f9399695c67a3f18e89694c0fe5865a4f03a8a3a15e93995d8c8ea5d89519692ce223985a4755880b6240590f29093ae23e5177023917562ac03600f84cd57dca3e52488f52bccaf21da829947ac57a50b8fb237651d73dc8db1421cbbe421848d473cf7239948db23a8bee23651cb524890946dd49229188fd469c0ce33c98a9466c32a148818145fcaa623d517b2a9890145dcaa632f890145acfa63a3513f14b990d432c3e610e4fff4328ffd3fdd0ca3fd50eb44f90e943ed1a643e515747391c944ed1ce44e50e743991692efd0e62ef512b4399129449d0e644949474558945303d19a303499b466899944cd1b644c517347595f5448d1ea4484c0f45d8c0d45ad17e303516745e8c0d44cd1723034bbf45a8bbd44bd1662ef499b44b899944ad132266512344a8999251d12225151274498945528ce2a528402b0038029678c532678550327c9501622c9f262256d727896d559bcf7259b51b331191b1607c50260754db0c094d9523c302523532f3dd932d62dcc8a62d545f02a945d599c64a59955bb02a95b94bfc5164bf53ff0d193fd539c07a5395a130de9a1155fc64655f472314d8721665ca326655983198998161fc34261f58a728398a5634cc8a63457af0d297ad5a0c13e5a055471539545509cc9e50955a701f95a5566c07e566555f025955d4f2c66e4f253ab21d93a94e9c8864e95a430008b8a22288ca240533b4ce8b5568fcb8e50b84021175a3b3f08e8d613cd022e28a3a595984d574c44e2f3845d446c94636c95d24465a371d480fe) (ReplayFast.packedGroup 6 0x606d81a36b5ef33dc8e6152dc3a615694b56e8cfca50a8a9e6e88e8a2a789123f28ade6ea8b6e21083526728b396e8ca9e2448fca3088e32371895e6e89ba958bd3ae58b5eef3528f3e36b57773d38d4a60697754e9d82a4e95adf04b9ade0b457df3d487a25f75eeb2aa80a22405ee72e28c166338d3637259b375b99b23754dd36028dd17b8caa632995217b7c36603981a15b3c31a3de96cd7b6c6c21ad84d902fcbea39640bb02f800202e5ed7000929d7b4cc46239910e4bc91ba4649b0506cc1b20cb8239540cf625405e371d29e357b3ca9a7b2c8f60058905795c32a7955ec72b380ca4ce5ec31d183ba1765ebf35987c91acc6b2166541f077941d767c35a7675ebb3f19eb72b9836a2e055772bf95757acce3239e5eaf37d9eab2b89ea1538c41238f81e219294e17a9c0f26fd5ea306f9e9f2a88a7d7a6c88624052cf00d92cd7a5c9ee7a4c0ce0605e8f15683a257f5e8b3f09e817a1c67676ec37673055e715695e53c4c9f676e47cb3c48f221f28ea17a0c67a6cf5e7f0e9855a19d809e57f58c319198c24e05a031509a01114c55a0e98451508d422004997979ec3425a65e7715084d565fc3522c9997d79cc0c605e5e6f0c1820979ac1da052805d799c3467305e6338485d9797c32e6145e5b343856212f5e573dd8829794caea06e8aa22249bb9793ca862d45a670769a65792d00e4439cce0605e47543882d74cd10e74c53b324d81812bbcaee03d93b1790c0fa12f5e3f262817d78ec242003823978dc3360a75e3303c84bd690d5226905e2f22280a200c5d5b2ba8d161d39d5978accaa19e95ed5b5cd525b55e272c48b5168cc2fe68c567719e9675788caaa7005e1f0c8806605f503733f903557ec40657e535b35e9359637c3b26375d771529d75786c6f61675b1b1589b19785cb6e784c9ba3715e0f2b98b222dc5e0b1589d95781cf527805cfb73e85a9780cb0e2d45dff32a83aa19e855a6b85dfb21e9c211f0c5361f05df719e9ae177ccaa65485def3b78eda3e28ea577ac1e66705de72648179383ce0e6ec5de31d985d9777ccaa2f85ddb0729c8d1cbc72e1665dd74f385a91abcf1e09486ae2165dd30c49ca9773c66a1765dcb09282cd771c06e06059ab32699a9770cae229f5dbf3d58db176ecaca2d55db719e8e8d76cd14a402832276bdcde0605dab2b98a7d769cad22d35da35c4859d767c7520a75d9b33f8fb6765cdda2698dc9764cb0e3d08b51763cd0612f5d8b3d58de63995d870f080de4575d8341b842d75fcd322f85d7b069835604447c31f094b175dc3f257458170cf981575cce0629f58ab1d184754b3d2ce62a5d6f3748bc23755d6b35c8dd5759cf7e3a78ed5758c566039946552bcc7252b5d5f069819a1598111756ce0e3b75a1715f9a15755c1a6066856e0445d3f27c9d3d754c58e1cb85c9526ce165265d4f1f88f21752c756217567b04b9679652cb266525d4735f89c5750c0ea69c54df07894dd74fd07241d91524688b5624e8db174ed80a4da5d372c789c55acdc7626d96b174cd0da20b5d2f3da8326612589f0d2989d74acb1e2de5d272a79b2d65bcc9a65b545b0389459748cb1e71f5d1f0c98b55746c1ca00c51c74719075745c3c63838be1744c20a743d7a21675cbb72e882d742ca8e58ad62a0825d071158462195842165bc3c665b5d030db9cff02481a973ed7a208553030e98d124c05cf70f3803173ccd860509ce1614c6526144c1b4e98aaa2218c1a23e5cef454909d532cb165328cca0ab54cb3d294c94bec20a4be9cdd105cfae1055ceb15f9c39739c132155819d4f1c6524f15ce315184d5737c92a24f8b55736caa624254733dd94725365cd719183fa574562b58a902d664c8966645cd32748d523695ccf24a893623a5ccb4688da5731cd1271c5cc32a881be09152eb34392e972fc1160675cbb43590961675cb73dc882972cc57e3f292e972bcade223896972ac70a20b5ca704b834e0665ca304c85460675c732248ade25a4163244819e71c8161727c0da0a75c9b2a78faa2e05a1b1d99a19725cf823755c9322188ae23f48e325c88e1723c3a603c8031722cade2898a9a2e05c8726b89ba30e441737d8e7e193867a1055c8313584da14d847571fcae22a78b6d71ec5720eb95fd4e0c6464e05c7730d8c1a11545eb1e58e2617a5c730d39a29680da020fd98c16c9c4fa6c95c6f33a8de245c5c6b5a5987a2c98d8d711cade28d9c45719caa63e58e36329864e3a25c6319181f169ad06e53e9a69717caa237f8fc619f8a7e2f28e8d68ecaae68e5c5b3298aa65d25c3301e9c316d4cafa6d45c5735183e25ae5c5344388e5713d3f64405c4b3a38c163a05c4701e8aa22e08b723e88b3a076812e5a6884656a5c430de8fc64ee51ef28e857e34091ed70fc07a2aa88b628b887623e5c3b3428fb64ba5c371f78d82135584f28e984d70cd5aa70bc0465a65c2b2a9867a1178c3630c890229c8e855bdca3e5bd5c2719183fa5e35c232898041))) (q (q (ReplayFast.packedGroup 6 0xce87256b0ca0a6b051b32a191b1826ccb68525c933219c917c4c7a28265ef71449ef57b9cc227b95a433109f114b3c03e4b354af27f94ad222c88a6905c7b1979c79716c88271659c70d699c5731c0fa73146cf34886cd10cc4fa10c5bd32a89bd1696ca326965b5b0239b59855c1d285660d3328a155813c3168136063326a0d17e5c2fe8185e8f03a9f9533ecbaa33e582702598256b6c1da6b6566328d96614f1c1e24f1541f192941d7a2c65e7a35d630d89d6166accfe66a5e870279e8572cccb67a2581702a981550cc35250c4d771548d7567dc35267d5be72a89be5306c0a23065acb2929cb15c0c0865c05ab31569ab1517c3726b24abb2ae945d599c406599617f244929185ecb166d554bf3198cee52f61330fca13161bc8a60f9986d4e9d49285e93a6001617b2aa982a022890624288b221d891585dd80a5d95ba328c9ba16d3cfc22ab9b4d85cc30a0805ab70ee9ab585bd75a1135c9735c9c9502fc0be3995e0b50b9e0985acb962e99519859d75a58e6163328a0cd857d69e72b615b38583c617658c30ff98c1396ca8e3964593164873616659533e09951640c662640615715d9d99854cf5a3c4614f07280da00c536733f9365851d492851614b1a08fa637d8e8d851c9167248005850cf8e70145f738987b217da13f46a9805396cf423898e5984ecc8a3738c2630a88fe00b8455724d82a72461370fda13314c845584bc98a7bf612b2a29629849c14a09282d5848c1da0e1611f2a18dea5d8611b31788dd827d016468900a4bc8c4682761170ca8b4d844ccca2d357275c985a9567cd1a3ea959d68dc56a68d610f0219ae569dd0263199a75842c57619d95d1841c0860fe8652117594f37a994d840c08e5b060ff2c58b4d83ecd723e79d6d7afcf9e7af5a373449a3583dc966257829183ccbaa36960ef2ec85a983ac5763755abb35ea0e510ac42a2fc843d4d6cb8a3419aba0ea85624d686521088455839cd06838c53e37358233129821837d02640393b5836cc6e835c5223f960772e2a075834ccfe3e98dd9833c57a37360cb3a7876d831cb262de60c331a8e5d82fd4ea2ac88f582ecd7275b60b75478682118569315b969182cc4de10f60af15e8d6a82acfbe37560a745891d9828daa62d5609f2378bfa36b609b3d4830220a609735085263de8dad5d7d09a137975d7c3cc7e3974beb409902e41b91c23988bea7c347eb38d862e18a87ea165609315783d5238c8e223a608f42485a9822cd02821c57a666515b0c98a8a3de9159820d4c22d4607f34095857c6cc427c65edf1599edd81ed10e4c388ea24b826d81dc87a5d2607340793ce81bc59e2ed85a581ac64618860670e3859d818cb1204782a9817db7a05f493f09a893e09c605b1bf8f6620b605730088e5534c07a53460533dd8a861e89049813cace032826d812c3e680560474f39ff55b1c78e13f96c5810cb1e393504b2c5830241282ad80fc6ea80ec3921676037159946580cc542574602f43590ae7dc5be311a839e1a49be2167602b1039a65809c64a18860233418be1807c57e6b4601b13da005805ce2a17c601301c9f55803c2f6802ca8e082600701b84395b0ca9a5b0949d800cf8e3a256cb047852a01b96c95d1d5c27ca512b44a82a95cdc3f204c975a017518314880665d14ef738985ee42d90ba56c91f20ad89963bd50eb1bf8de65cd85a533ec93221c8cfa43a91814f4c82e4f485a544ad12a4175fff02289057fed02641b9f517fdcdea7cf5ff30e5843d7fbc67a3e588617facf6e3995f970d899ad51fc79a13f811a51f9f957ccdf3220a5fe70cf82c57f8c1e60fe86217f7c3b21745fdb4678dad7f5c70209a5fd30d2857256a5fcf44390267d55fcb2a282097e7c26e7e79f7102cd56202c88fd7f1ca8e7e44a53359942e30e4a4f29489122935fc338a98117efc3223db89f2019852a7eed2fa4c65fb73879f157eccc4a14a90c97ebd1a242e5fab03295df2b395dd1f1c7c60b45fa73378de63d59a9b6a68db17e8cace03293622d35f9f42b90397e6c67e0dd8aba08e5e731479e71575cb1227395d57e5c6da2065f9355b820d572d7d25725f8f01882017e2d0260805f8704687ba0bf82a56dedb7a402570f5c38e617e0c17e7dfc98a2378bba10f5f7b1de9f7738985ed7dcc5e630185ed7dbd2de2395f6b409820d7d9cc4e7bf5f6327784f60489e1d562d58a0aa5f5f2c582ad7d6c2064b69bfd7d5ca920835f530f88c5610e5f4f2c08299642d00e53e99097d2c5265235f4715f8dd17d0c40e35b8c397cfc39a16a5f3b0bc952754982ad4fcd3f20ab5ca301f9ca17cdd0121e49f334379f2f56c9f2b0ab89920a95f27018843d4c7cb56737892e4c758137c583e660490b17c8d19242b85ed7c7c91248b583333998317c6ca8e3db95717c5c3e617c5f133cf9a497c3cc0610d5f0b3f28a1a2df5efb35e9ef97c1c40e5a55f03275806e2395eff01a8a92239582715798257bec5523f29d6d7bdcc623368da5) (ReplayFast.packedGroup 6 0xd99262095929a72592b274492ae4569d663a792aa3b58eda3e08cce4a9852631da18a25e89f285f9295744c3664a6833209586d60369d2e1bf926a49e83ba17580321af818a5035c971e89f5d456cf2a3d48ed63a792b112cca8212c926601c820640b936e407930e409910e47da18607e8b3e2338a562978a622b0915a1b587021be870a1b8926a49e92ae4a083ba1768e723b59bc23a78d2234392b24a492a63d29cde522515b24f82724a4a17e2b492964ab89ce23989822298b5245692a23d492a63209d3a4ac44b307e8b3e2338a622968ac22a0891a49784b24ab8ad21c28f6a09c903a41190964dba1962d589e64a4491b5d691f6036a14e72393a20e3926a49e86f674444b32ab92522a7929a0c98aa64a38a622968a8254791f6246929212c924e038975a4e8803249e838e1be9d1112cca9e4a68aa64a3951e37d8a822ab9252246a17e4a589ce4a48326295806a86d9026406901e40b900e42f930e4db9c964a98fa612c9e064ac5c973de852e2d49483264817d12cd1f63428ede3b386d63a48e9e09aa1a24a080c249a869a0e9856211984b1246c32624689e62b39a062458b563de8f524a992b2725924e813948286d5c97602857a7255db73eb9db586dca8a01a820586bc9f6279924e4eb928d702c30e2a28206409901e443930e733826d5f5c4e65f55a2721b8cea4474957002802203092922448ade25580fa25980e24a5926a493a1ae525928e68990064c3826a1b587021c6928a4ab8fba7025a2727580c286d936a137851e14592664a99a264a261b7275800a03093b601b806a05e9266494811e19a9e6649854972a6949586ce18601b8fe586bc2da0c18312494928a1989cc1861cc5631ba18586ac39280f859e4a086d61c4824a4ab8afe0a56147198874a0918a5e1765dc719d8576118536b1439dc54c6d1f6007802203083224c6925e03d80f24a4926a27d936a4a3806a2a28206409901a40390a606084de14384ea145926649c928a115846255f83da0fd867a49f92a280592a94dad292245832285195222e38a822a98a5e2f892aa33f92ae681a1514c6c322030936a4a3948a01a8a022a2a17e2459296080931a255896640984de376900e3ca817226496294dac32247d8022030982a2428a822978a56082901e40b930e4db826a09ba04e1b58ad285f89164a592ae5638966277936a3b792b23ca9e01522ca8a0c38ace5224cc32a68a0e24288fa29f949255894ea22b8e16330538747d81d24e182da0c783220bb8306869928a4a6926249780c203d801e1d28ae64a482960929bda3778e164a7886e421538701a903e40991f607482068688a822a48a8a49792aa4a68e062b98a7e22492927a580ce4e161a747d82da0c783220c1928a4a6925e2b99a1d65ed1f60748b864a8997a420848e03080ce85f8916224803201880a64a38c66869597b13a851e14592724a9928a0fd865e65e61a7443908240391f612380ce031a17e24592964978afa2759efe262817e0b6831e6879289868c0c609a619f2b4a19b7e5925e0cb9261865c00622480e25d693a200c927a0e383b616ba19337b929d863c6d61c2829e497618b0018db26bd8c62861d2a22e29ed5860c006024896e245889203881be00c838e0b6833e0db83720d592624a2929a4978b120aa9056414904e53e90964c3a15a25a8bda4a7a18249a8d220ee92ae49e870a5f86183333896e245870209c8ad24ab8d0a4a98c5e3de92c9856cac62bd8272822c70a4ab593f001896e24580e22e3889a045a08a494809206f819a51682da0db83560e383c20f18bda4a2925e49a927a25a87022b1993d822c99225f899604592a2229800625b89160388b8e226a08a4a68ade71c99923338bd234092ae4a98c46860a15a2a08a9229f92aa074800e710927a066819e4a282da137a05a5438da5860c116001896e24580e20188072066819e499834e15192620499271856c8e644392f240991920818da60b684de5d9608b4a880062a2a08a018800e025a14a49982da0c9830e31597664a2925e137857e7a392a64ab8f625c6608b2a28006038819a06782da8228072499857215e928a4a98f7a58a608b2a292a22e38206409902e443936e2398b523158c463ca926682292a5852c00601880960819266742d0263159c5171acb8e5a89c596f8cf767425b4f0d49c696cac5626ca54bf37894bd61bcc5661b56cb1989b4d4d6cca24d646eb1ba9be1281ca065b260db0e6a0d951cc30251c5ae75fe9ae5672cfbe67257632a19761653c39a6534ef71ed8ef5412cf52412515b27f91592facc522fa5fa327d9fa1642c9fa6425ec70c59ec5792c9ee7925db327d9db14c0cc8a4c0416328d8161715cc4a7155a6b3189a695cbc51e5cb495b020895944fc9f244f45b30c285b184ec0a684e547f0be947d460c31e46060af292a0ad825c9da82557df2c597dd7efca8e7ef56b326796b170acc8e70a5c470dd9c456d8caa66d8427f2e2827d6dcc9126dc4727)) (q (ReplayFast.packedGroup 6 0x28c8ade495a22272ba1c6038801e11c9712001890e25544732e2880650b999a6378be2371854a1dd8a5e36584722db8b263c18f0e09386d249e924e49c926251f9281561cd02223958661d927a499929a4ab8f6a80e9096435984a0ca831a493925e28e9bc961dc006340888e2e28e160f1996e88a8be230f92664a692a24ab92aa4a38f6a2a1a21a494863e49f8e2a61d9f15886dd2e4d0a011561c006340888e50b83b656198de2f88dde4f4d27a4a692ae4938f6a145832a4f4525752492551dbc76e2458d0a8868a32497a1c600159a32a899a1888dcae00180f6497621b2458af6342876e886a2224979bb20f3927a49a929e499839e001850a80e889203d81ca426896a00c906e60a806210fa1864a362232bd8d0a2e2888e001925e6ec80f625a8a3a60a971349e926a49992a2493928e142839280e806e10ad71210a621b4a689163428af61db99b64979bb22e398d2322800656188927b580f625a982a49e926a49c924e4a3839e0ca859e427909640a90d686d97d6494865249f5bb33849bb1870d2da5da52572e28a3e2a6a2191dbd296495a222245876e001593702b88f94d4c8762aa8a7d1dbc76e2bd8d0a2249ed62e3935264d986f28e960703889694d4c8922bd8d0a38481d23b78a7e16d93524a3926a499929a273850a0e5831a581925208b803203080e286c924d581caf638488920748a7e07e84b22b080ba636a1c14d4ce122bd8d0a28a94924d4476f2bd8d0a09688063828ede3b3986e1db8e9e49e926a499929a4ac850a0c68f52581a03961bc006382888e2e28af63429d1607483c6890949229f863e2a0822e516926a499924e4a8928e49f929a142806e277986d890ce0a74581d265b949288fcac229f622b52488822f86223495891600199b62bd8d0a2249ed650b8b8e561993619aa22164dd26a49380c664d622350b8e1219b81d24d48a7e60a8ac166dcd0a2238e0a32899b600152574a5a22249589160018a32243895671c52578888806245925688aa23e001a242245623f2b8888e382a23e0019ea21a3622b001a222245a22a495a24328c9c727b580c264dd27a49a924e0e7831264d859d88fca322239cae001801e66a623b88ba23188dcdf687b62336bf820188bd24e01a928d88aca322238e0a72b8ca2001a2270078be1495e2222458a322b8825a201a22a889925a1a395863228ca2495525b0dc8aa22e052574958b86496622720181fa889868d88acae237d9bc216c9c7e3b3876e0d38e9e2ce622728ca085888cd0a245621f19c8e8d886c8825d262172e288ca69162130738299691caaa691620f091823e11683460ff81f5882cfaa3a35dcf0e89dcd881c3565c5620333a8dee45c5eb337d9eb187fcf9239361fb15c84616ffc0726ff61f73d894fe67c61eb024a1e987ccfae37d86cd67ccf6267c61ef2a78ade29f61eb19f8aae06fa1e70db8245878c3b672654ab06e94a9877c1ba0f19459790cd2279061db074889203893a10cdc29e0a6833609557a75e98215875c096118593764d8269874c89634783c264c8a7a2f857e31d592e11bcc6f25f861cf42485a5872ca3a73f557b03d95794c9c06e6ff4aeb2ba9325871c0f671c61c3381942a2248d0a3e98af674593522e35303158930186fc57a06ac09606a4e8b3e48e361958e89664ca36664593303e889664c61bb03e8d1e0f084bd864c6721766067289949531ccf7231c8e6180fcf5e7745d732a79d3b0749d71744ca327315c9b06f809e00c5c97026890921fc87e02688f9246c09273045b32b89c9912cca82246925e12c92ae1c285b2030826a58d903916cc91a49784b24ab870a2958a6229691f62a085b2499820a409901e3f794fa4c390d624f82724a4a17e2b49c964a5929a25a8a9a2a78cce4a392aa8618f5e612938e49a9cc64a945b347d975a4e8803249e838e0eda19216c44b3246925e2988a5a47d8a8212c92665d6820a407930e4f39d1209a80c24e880328199279744c7021be926a49e80de4e844b3246925e2978a6229691f607e8a822018426082901e4c39d1249a80de74e929224f86d61be86e249e92820ee85d6176803216393ae1a2928e2a784b24a65d3b47d80de2958a5a3489c9625a5d132a0820a3f790d6407930e246925e2958a5a142870220b893e09a92920309c9625a8d0a4a98f723de92aa2a79299725c91a4978a365a8929a12c928d456cd16857896a4a68a3a3de92a5246ca562978a6229691f62a080da2469266082901e40b8fde4f391c2435915a4a68a9a2a783664a392aa0a4829e8619c964ab9a1a1da874249e926a86a8255725cf5e399984a379926a1d79279456c91a499820a40994fa40693f63f790d6744902e4db901e4f391f6036915a4ab9d2e3da926a20b84de14984f24a992726029a524a489162b281422d5a1ae067515b456876a1d9874249a927a80f9281456d1f6036829a0a783324988256725915a4ac882e3a785263b58f824a95d1347d80da1b5829a0a78332) (ReplayFast.packedGroup 6 0x4964ec72b7a1ee3459bc23b39d72072a0c916ec51a79192c9121c0a628b9cd904ed29624584724a992aa001851a3dc88923b181be04e924e121929e3368c5a4b2919253e9096436882e0b6832a0c4929a4978ade03d9ea20a78dde16e87731699279121c9e200181be2248f722018b8a4a8997a53e90da20b82da0ca83120be929a49792622b780f60a49ea20a7824a3858e0a1dc413b00181be2248f7214680e202480320e39d324a78b8e3368c5a4b2919246394fa4c5909642b907a436859e121881e49e84661de866a18f926649f842e1e4879665b83da49892b249c8d8204e84d974cc00606f8892038809200c838e2e294be1b48bda4a8927a499a15e310859e4a6909a53ea0953b1d296245800622492aa11c92a63dc851a4948ec6493831e20b90de40a8202082806288b8a8e74be0664a64ec7494800622492aa4a98f7214680e274b929e3368c5a4b294fa436882e20782da0c283260bc925e4a692622be81ca0a4829e28d824a6f2928234a878a3b1a0c64ac5d2f00180e249488924aa8f7214688062e292a231084821a381d20f1803201893ae4a389d22a488a67b44483224851a87680960ed927a853925e0c2882e43690de43594fa41090964b2826a120859d64dc87628b99356c7cade7a8599b3168dea6a6597b3508c4236b596f0f7878e1794897340889665b593f10aa0395e4cf5e38890e94d0c82e4d082095d4d78a409900e443971384b817d580d602207559314582fa20654bf024a1dd365c32a74c9f01266d1ae4f3a03916dc31a5e4932d11cd29624384723ca926a4a48006224899a4a78d96499850a0e585b62b78fbe3ec8f9a4aa92ae4ac8de231a931a4a393da4949ea2386863e49f8796389959220753db01c9752804531b4a5890e4a48a32142800622493a6525925201893ae10f924e41b831e3c3d0da61245b714280062248f2a4a685b64ab8fa63e08d0a2bd92aa4ac87764a38a863c3927e4c6927a80e937f42498014c6ce12074863e88f4f0f1e58e26207937e601477700193a628a9492494896a038800a4c6924d16dc39600188923ca877649493a64a385b64aa8e6a2ab865a3e386726e3927e4ac927a497879637b93d916dcc6e00181be0e5850a2248de22a1951a52f91ba46b946a2b18ad241b93ce435925e10fa03a61280f6018927a0b685b655e4d974a780062248f2a3c38a322b78fbe3ec8f9a36592aa4ab92b24a38de2319971249e8e1a1699ea242892524708a9239957134a3800619a863a876925249fa22e2a48e267e44f0f00188923ca929a5c492ae3e98af64aa8f0e4a38a86319987649e8dea67b85a561dce1219a81d288f57133ca97124aa866e1a086563e3927a494927e4ac8dee16983264259b1d5c4c0062248de23c3928e2a18c6652f8e662b491be46b925e40a93ce07285a6865927a493866a0caa1b64944f0f00193a628a925232e83262a384b2082924e3f785164ca499b4a5890e49a929200184722e28d023c3899a28c925671ca22203889565c4499b243926a3c392662e292a24a48d0200188923ca88064a698763e98f822bd8e0a4aa92b23148b0e3558e2265e81be4e98a7e4a38a8222989ce39891ba443899a7c0924e28e993d65ee2421a358774a6890e49a8f0e49992923408b8a001889261d92ae49e877680e925242593a643597126128a3a6f2831a4974f0f24392923408006224942e0ed98de66d8be249e92ae3778a7a37f85a64aa909643586d249393d2145a03e28ca2211b4c3b61b4476f4978afa0728a7d1b4d75a51644731db891611c926a1b48a322b7929e4ab8cee3c3926614283964e19252668925a49792fe49353870e580062248ade4e1928e31b807210f9072419902a4f3a01280e92aa561dd7249e538700188922b79c8a52582da018800e08093aa409901e377906e4f385a610f927a31a9d724aa4f0f00188922e392ae4a78ade63493863c392514e1ca320018892365928e4e1839e2ed8ba249e866e87692aa493a22e3d78a920c78e6655a82054e1d2721398a320018892365928e33b938649e8dee168909a427908240a848e030938a493a22e51fc31e080538b001857a5d681614e1c00619b83ae87692aa4938c6665e9385472c9d64e24f0f19a86823869ea1365ca9a32e46d311c89161db86d236583ce49e929e499929a4ab800633b839e142a03a1dd8892426925241b908206f93a6123928e0308c6e7c98031365c76e24584721b4929e499929a4ab80060e5850a3da8892074877649493a619c928e4aa8c6e2a194be3788e662b18ad246e946a497906e43580f610f984a01882da00c85b716d829d1ddc006224832674b90de40a8202082806201980722a0924e4a38a3a47246d31b4927a4a7929a4ab80062e38cee37b839e3da98d216b927242690961399082435848e20b80c20b6832a4938a3a86f46d319a866e18e929a4aa927e4948b8e0c98a8e634820a49c8fde43597d511cc9161db92962e2888e340800649a9586)))) (q (q (q (ReplayFast.packedGroup 6 0x4a6925e06f8aa22b79d120a79b8e4a9876a1d78dde27892ae49e85a63d9909a53ea18a334929e2e29b924a8997a4aa473b14880062248e6a4a78b8e1ce92aa1cf92a64caa21a3de8f664a692ae2b79d727ab927a494839a6c7473f14880062248d12744942a4a689de74c882e2068f2a3da8f524ab92b22bd8df63b78d661cf8dca4a0853e1e0927174cc00643690de403906e443902a74c928e861806e7e05d3350a93a628a8aa62429f8e494473b31a873a4a98f728864e6b1488006224847e2e28d1e0f092a239a92aa37f8be230f942a53a92a64a389e235088a601b95123de8f664a68ade7a89252080902644394fa2378cfa3694e6b1488c521ce92a63dc89e235095111cec5220019d124a689de8328f7620b90da437910e40a91520828b5249489824e99f024a346f3001889266982da87492a6149873a4aa9d324a784861bc929a2b793ba39aa1ee7a881ca494830a4975d3300180fa2248d1e85783c237f929a2f883260c68e764949b8e497473b669a1d24a985260b6800603e88923dc8c7674c929e1bc929a2b78a3671c8cce348938e4ab919246394fa378909651a96da43685a63958e663ac881e49e8a823ba83ba0748b724ac80322c9809249882f249446f387492a60b6800603e889227683260c6925249781be0248afa0a7a14e1da873a1d7838e4ab928249e99f21bc9f274f3918d74ce1d24a9800603e8d1e8579d327c99299874c2da00180fa744856e4a6a1ca7c9c32649459a700180fa224a1d24a9a23e4aa9f264a784868868f7a3d9929a66992ad886c52600180fa224882e43690d641b94fa425897a3338cd22eb92ae10f859e2bd806249e896a0ee81d26365f2700180fa87492a688f92aa1498d1e7c99c6a791a21988fc52600188923dc8c7620b90da43594fa425946a25e8cce886929e3349ff62e992ae49e8e662bd8e120748a8229f621b2e2a15e4a8a0964a661d300180fa2248d12744856e28e929a6f2896a4978ac629a8af685692ae411930e3da936e434933620b84f249ca0ca4aa942a3738d6e2e383c22f860cb2a18a8e4a393a64944497149882e69a90d9065c0ee2be82920a782ba1258195582caf658259a72b78a3666960731d7829d5d6c7623b74163245813a4a5a0ca4a9a1d24a78b864a8800622483a603e9c9a4948162493852e0c7975a4aa866e4ca927a886a22e81c8201886d51e00183a62a980a6242a136289a21a49c575b493831e14b89e200183a62e192a23dc8c5a20b95124368996354900e49c817e14c83f6018a22e3258455058c0060e9889203e9c9a4948b864a8855e5d6a1da71d927a02c928e317a1de4aa951e84d92720588502886cd5273d9299877cc5e37a8a9287391cd874e0ca4a9891604e92962e288ca871cb8a4a88d420ea8d1e223800603e9c9a494a1c649389e214ba1aa0c7951e84e92a9871c3aa223800603e9c9a4948b8a4a88d42347847e11c975a7c9a1da857928e49e929a2748c46229a1d20c98a8a547820a4aa902640b910e53e91c22358d9e7628cf984ecf723109511832c91604e929683293034a78b864a88d121589302001924e22483a603e9c9a84e92524a3a22e0c789d6080902640b900e443936e744929a2a2976a260898a2d4817e3ca84fe6349271832c13a2458d12328a0ca493a1ab0ea888e63780062f8927a03e9c9a3778a7a49485a664c831e4278062865d02a080613b28aa13984bcc4e2759efd4c0cb8e28e80065d69301832cca2001975a87460c72e991cd73dcf7a73d413b04e9269760dd8242649733508e2a0f9842e41890763fb91a225c99797accdea0e785a973dc3264e1c9da5444ec73de832616e4483289a0bd11cc87a02cca2e02c413b4a5891611c813a4a980061468892120929e2e38cda4e1924e278932a3b192660e592fe49780f60729b1e49486722ab9b8e49e83ce37da03a00c92ae42680623d99a696c7c31e019973d4cacc3e3188c5e2e892664a3866e1a080a62a9890a49e9252289859e0c7929a4258f7a4ca53874a589161208b8e4a7800622484724a9813a03884863b192664e1925219c81be0249cf54e1d29624580062248486336851a6c78f2a3de929a28d93856c7c00622485ba4b282da0c283260bc9192497929a49890962be81ca86a95853b1ccda146866e547927a0e7859e42694fa25e8f2a3de8f663d3929a4ab92b22a79eb1121cc3e3188c5e49984864a344834a58916001889211c92a6146813a2e28dfe4a88d42120924e2789c6a3b195120ca831e4a69b1e4944ec737f88922018f2a3de8f663d3929a4ab8ec64ac5c6b2e292a230f8c4a31192664a380a62a98889120d2962e292a23508916146800671a928e2748c467c98dae464909612092521a08672499915b80e9279120c0067c98b8a4a888a631189d23508dfe146848245680724995f270388f7a3d9929a66492ad456c006224971a5448a8a0c2929a49781ca87b448300180e222486d21208a6e3d9915a4ab5cdb2b78a36) (ReplayFast.packedGroup 6 0x4aa84be0558af63848a7e2a08192089829a49a85c22e483962e3820e409906e10f84de14492ee4a945c32248af60748e1229f8a821d392664aa84be4a7822e0f18d167458ede4d38cc623c8f2a00c945a030924e0c1850e4ed900a4c5946a590429b38492e621186cd089c74e3848af6197926619992aa12f81d249780f666b9e8e2bb82da2128842493895e6ec86ce1b79026345926a41b9ff27b541932248af60748e1229f8a8212f8062019807249380e20649e8e00c926a49783c62e39ed64cc928e4a993aa1448cda4a6830e3db820a6838979055d29604e928a197926619992aa12f81d218d889224392ae055829a06e838e0898a8e2a4929a4a38ade25593aa289896a00c8e1633393ae7b5924e0e5830649a820274490264a994fa3d5852a25e422712f927e083901a40b90a6470a04a08b8396378926a3998f5a3d582264a641bb12f889206e8a8e2a4929a4a38a2652593ae4938306080902641b843e143833714a926a089dd124a941bb4ab84be083927e409901a40b906e4fd91c210f843606e84de0f683de08b92a249c8de20898e663878e261788f5a3d592b24a692a670d9ebe0458b0a2c982b6498429b0748892018806601c924e03880320f185c27b5829a2a08a8e29f8ade4a6429b37884be4a393aa4a68f5a0c38ad239994c24cd415704e928a197926619992aa12f81d218d925e1d280f62be8aee1a3829a0cd9e362cc82da0d888322128842055924e01986de257902640b906e470843e10e838e2d986be1b285d637788ee3978e663878f5a3cb8f1a4ad4b670f6940e131926a0e5822e0f983e249b495f08588ef2a392991b7c0f6074874a2be8336143852a13d926a6ad83ba11b9a3649d44bf31a8c5208bd29e2e292a1089cde283041bb0f98c5210d418b03a83560a7413b4a5813a245818a00181ba1b5889249e81be1be925e2be868e0d5822a089832e0d7924e6e3957a377838e16a92624a6909e56c9f9506ec1ba1b5889212f92ae2bd8e1229f822e08a868e497870249a80fa573468f03d829d12fc89206e86d61c28706497926a2be80f60ee829e08980310e2c43e2e685a9063cb1a281418b062891604e929600186d620184be0e2868e49e86fa1bf86f6497818e49a438b12f889205986d60748e0e7b586de49a80fa0ee803201880ba23b92ae1c286e64978afa884829e0e28aa674e438b0b6926a059880649992524aa928214882023d78c6a09290266c7838a53e8bae744938e4a948ef2bd8d22384896a23b8a7d1b7ded6074889205986d620187021b7925e2be80f6884829e2579d720e2824a4a0495f145926649492aa0e58c6a6c744bf22486d6257927a1be86fe1bd925e4ab926a03f81ca7238d220e9844612f495f4b89ed622486d6074866e0eb8b6649a80fa00c8062111994612f92e62578d124ab870a497829e0b692524aa92a64a382023788a92316956a4734b670eb866e18e81d222486d61c0870649792ae2be80f68848e126868a7e00c85d6651859a61d86c62d98ed5383d2e222486d62018e1607483c61758e0e49a8d1e64c8be202e88f253a8a7e1a28afa2bd858e49786e21c29285383c3c60748e1622486d620187021c186de4978afa03d8a7e0a6829e00c80ba4ea8aa60e28e0e09292854b8c6d6639927a1be86f6497926a07292e1639c3b622486d638581d219b92e249a87021c1925e2be80f629f80324ab8e0f03d8d166868e0e25a8b6623b8ac14b8e1ba111993139dcc6a5464e7369a90252c0c326825876f68382011b0c28e49a80ee1b5855e1b0925e1be870a49e92ae0e892e11b0c6d60a6895e2c084be4ab83a21bf92790a3c6d61c087064979f4e4ab418b245813a4a5924e7e3828e1b588061b0818a1a3927a1be86fe4978006063cafa22481ca4ab8d2237d9bc239c8a7d062c0061b080ee1b588927b583ba07480324eb81924ab870a4978afa655829a0a782da0cc818a06382565039a521af85d638192524a392aa4a992664a6a1861bc419322481d203b83ba00c8af634892e606489691b0c6d649a86f61c0870649e925e0738afa03a829e0b6800622492ae3848a7e12ec4b2494428f7e3891604e88062238006890926a34783c20a3868e37f8be239d927a1be876d0a3c0060f086d60388d1e12ea1ba14e847a15b888e0748e1664c8be217593ae0628cc639b86be1b0828e639a08a4976243245813a1b586f61c08706497927a00181ca0388afa0a7888e0f1a14e0639bca34592ad7e3c91604ea1d204e89167e3927a1be925e00188920e9a23f025a14d7d3c0ea7d361d349a86f649e9f8f876800506ac55e06a537f4df9ff57e0c0fa15ba1c9376cd121588cb628c8fbe3765d3328988f96c0c9d601b900e41b910e7e0538740e932b42585a539aca326c046f32768f726f88a8e263820a409902e53e91c285a8d9d058cf7a4e1413b04e929624581621bc92651cfd4264a3473b49f863e49e46f3001889203e86f249385221ce82da0c7832a0c49252)) (q (ReplayFast.packedGroup 6 0x4439efd21fd252001891628e92964998d022e288ca2e488920389bca25a925e29b8af629592ae08b830a21f928e2a497a651688a64a689ce85257a71c2838e0f1927a37997a5641c9164a299064f480055e9c91607c830a2a497a54f4d42e34088920ed99b66378be2493927a37792ae1bf93d286a9269641d42e04e857a00198e70eda1d5422db0e65944c342284c1634d15254f98775208b4d471d1c610e58032608b515e8d11246888de2618dad5cfc9828704a3f28f8a9a64154c302a94c1581cc5a453914a53e946a85a938d573d082123556b3ea9c4954aca7223d54c3151845d525cdf638c8e7d503caae6d7533329292594a8c7d221651f72a994ea3a34aef38d8f8e39f415765e952a02f413b4cc8aee4a58916055813a4a28676499864a198867e49e91f6001929e22492aa06f8c6a0e6924e2e3927e4a989e214a9ff6426909e41b94fa56c843e10b9eee018806e0f792b24a392721f78c1a81998fe636929a4d483ce7e58e1a1d585364988f8a0d0885d47dc916055813a4a2866249e93322bb8676499864a19f8b8a4aa927e47d92a649392a231483e606f852a8129fc242c806241b993210b93b70e492694ccc1564a5813a245928a198867e19286764998aee383d27a383929e4aa8c6a37a839a6f9924e4e9928e01b927e4a6a0ca7fd909a42790a241b95b247085c210d843e7e58e6649a83de13792623ca8f5a49c83421f69d4a4ab4e0f2e292aa49f924e4a88c524e99be6812928e4a690b201b89ce229a0ca7144aef2bb8e0e055813a245928a19d9266198867e001929e49e88924aa80e20248c6a37a81be00c83ce15995827408a2e4a392a64a68f6e2a199ee7fd4aef245815604e8aee4a252ef2aa9935383c9160558e0e00192e728d8892038809271c81be2f68031383c156245929604e928a19f864a19d92662e28aee4aa927e4a8929a47d92a63148f6e02481be64c945a49a838e14489712bbc0060cdc36e024965d055c156494415b1d28aed055c0064a5813a245928a224815649e815a38392aa193927e0cd839a4ad928e2a99286018800e4eb924e4b885aa427902a08082da0c8929a3f19c894b8cdde37b8a7e2bd92ad4adcb864a8839a01c8c6e4ad929a3f18ade2a79ba271092a6493852a10f9072419902a4f3820216a859e0b68dde37b86d62e092ae2548edd4adc9ce2a2820e409901e44393ce83b88e94a1caa653aa066242929a28b8a2a49392a60198322318852a5cf433722492964a7822e2e28dfe07c88ca0cd928e396caa67168e5a49b43372248c5622992762a2929a710a1ee49381ca4978306080902641b90ca170833549dc20e409910e2399f02273924e710929949bcaa653a9e99396c00e63f8a7d383c15a245815649e813a4a284be383839a3969ff6426909e41b902a10fa01208382024a38a822a386de0b693ae4a69baa493852a4a94e5b224806201980721b7924e4a38a2e525929a7fd909e428902a470a00a60082da3db965e4a94e0f4a584be055927a224813a4a2929e08b8b8a23281f220c8a822a38a921b7929a4a3800e2b78a2629f88f32f19ec920cc8920839026407902e44394fa4f391c223b92ae2bd8d163828b664a3883223c4b6722488a62399f02272960649348f338294265b092a64a68d426908f6e2768dae4ac85123e286ce49a48ef3799d8a02f85a64a98f5a1c4929a744926920cc0120038be223c8a7d170c3926f741f32e288ca22480620198072493928e0388a2e52799ce2959bb5056c916055927a04e928a499867a19192aa25581f237a815a170820e20c901e39692ad170c5c22d992ad056d27a4aa8dea499895622480620568e0e49788ee4078e5b4f385a616a9eb21b5838e49a855a7904e0f03d81ca66b9c8e0b6926a08297a27ac4b672e48b8e3168c664a392a615d982a70e41f32459296499813a4a2867a4aa8956191815649e88924a7822e0ed8b3207c92ae34599b63828be230f95624a388a64a989d27db4b334a78b8a23292aa08b92660ed89562248062056829a0648d1666d8e0a4978be2558a22e557927e4a9929a3db830e51d956a80249572a486de651928d20ccde6083901e40b93ce4709eb216a85a6762926a0e386d64a9855a03e9785170cde62e88c664a380a61b785aa5e8820d07ccde64a5822e17082260259946493928e2298c4e2a489d65e58e5d056d27a4aa92ae37981f249980621b785c220c815a4978716169909e40a88ef0829e6e0c3924e5579299056cb922e386de379889203d8afa0729c8e49a9eb242790a240a91c20828e6676282da3ca8f5a3cb92a64f798d24a692b2597815a65f48332e48b8e0188de6499889230f8c5a2e88c6649f928e4a9982a16a949623f90a24a68c264709c0e396873f3e792b1170c6de37988924a7822e2e283b608988ca064829a497871617046df2248a8e2a49d2e4a345c38738e5d0a6cc42313873e4a9422738a927d064c0f67464157224929604e928a199865e0749266) (ReplayFast.packedGroup 6 0x60a901e40b93ce4708e663778de24ab8af6342934e7fd927960ac20e082806201982da597924d5e5ce124d3545b001801e0ee926a1448cda36c919e4548b522d182da0c38ac6687925d508c00638181d217d9ec217692ae49a874a144925e0c38ad287d4b3360a9b6117dc1d22cc448728e9ce900ad296245925204e929e2e385f64aa979654792a600a8f2a3d29e82105ce324ac402b4a58916001813a5479a0249c8d522768892105924e0c8945a50885064a38a82606890a00a91920e383ae425927a4b885a9105c0065479a0249c889215c809687688126308486117927a4a3838e0e98c32105926a4ab8cda13b8dee7349f2616a45f70018b8e4a78a8e17d92a63db8c5a64183a60eb926a64bd27a37a99ee7ac59074a78b8e00198c2641924d600d8027bf59070c88a8e17d92a63db945a508928e49c956268058c315c809657f54230c885063af45f715d942e6309a0249f92721cf8c2a17d8f2a703473f50b942117dc3da30a85f61cf9c0d607c712123490b5478aa6029890a00a98d95e5c91615d8fc232d9cb264b98cd2ccc74e798483318a86221f58e411bcc2124a686f22e4925208b8b3249992a631289164a5800607c8b9208b8b8a232813a20c92aa396928e2a29795563cf624ab4e5b37f888e2e28e592ccd2a64a589da24580060ed888e2e288ca4948b325479c6a563981e2a2928d2ccd296276891600183b62e4822e22392524aa8a8e310981e5588bc24a388a67db929624580064aa8f6e08b8c4235089da109925204e806288b819215ca1da038a16e4978b320fb830e49c94b64c0926a13b8dad607c91600183b64a58b9208b888e2e288ca04e958e4a388a67db97a7018a1fa88b558f029958e7a68a6263646f308492521bc97a649957ab2f38bc617457a72458b8a232813a4a5800607c8b9208b88324aa8fc237f8c9a1dd8e8e4a38a823159797229927520ccb92001822e2a384be0838832407927a4c3a1561b5874e1d292ae497830e2b482711bcc9164a5925204e86f12d9d82a81d46f350b8d022e48b8a22399b663780064ab927a2d984721bc8f5a379822e2a3924e4a3a22e02f89de31388a65e5573f0188e71525c9922d4545b01a8a8a273a1b65cf96294c0ca8e257526f01c89ce229918323992da8044ec7453914a443946a81598691bcd82a02997a911cc57a63942134a2925211c86f208480051ddc87660a8aa632c88f5084c9164a588927b592aa084929a4a983262768f7a1dd92661498ebe2a2928e204924e0198e7339c8201204d4ea2044777245951e3de83264a58b8e7b5889204e8776493852e3af8a822a2928e029926e00a890a30b98fe6368e8674e838e3778df649e85aa4ab9096435a0593afc9da082962a4098b03263889753e98191ddd51e3de89da0c988921dd820a2a2928e204ca2e25547770259ed6409901e53e93ce6078b026789271084c9162e39ed604e929650a929a0c988964998212493852201989de81782022648122409927241b96460f687763ca8f6a3d492ae52592b11ddcd6e0c98066080902e4db8522817811650a88922d48b4e4608a8a2b1877a4a384d660a877636e9b61084c32650a889228e89564a38c6e01c8a8a2738212409906e4439bfe5da8bba260843e58a850a20499a649a48970c989162249296225928e2a289ce32ed28e7b59302082926a409901e44393ce2c0924e88b85165da898a8174b0349a9ed6876a1d249e839e16749572a99c95225d82a2a98cb91bcc0064a592527b5889649984be255929a4a983261bc49574a5891649488964999ed62248e524a6a0ca3dd8326082901e40b93ce4db91c27fd933639d927a2b18dde37881d229f92ae2b08d0a1dd48977b59296225929a4a9832631686f1225c9162558b8e7b5813a4a5929a4c08f760c9926a082901e40b8fde4f3936e47090d67ac980649e8e1e074a1da0eb924e27785166f89e0220b9e562c292b21b587061de8d6617692ae3c88ebe3c94473494928a11c80064a589163b192662e481f24aa822e225929a4a99c6a2c0489737f8b9208b8892340889650a927a2f8838e0f0926a14286f664f542727388e53b1c0064a5891650988920ed92aa5478dfe2f88cce3458d1e4ab926a1c1929a4a99c6a3b154270018b6750b8d0222483b62f8887f37f92a911cd2524a2887e11c92662e4929612f822e4a692a60c98a8e825895f683820911cd29624592522e288ca11c80062e489164a5924e255822e0c7929a4a98f76277852e0829a0e65e4473494800611c8b9222483b6025a1da064927a497928e08b86fa313929a4a98d4273da1c6146926921fd28a641800621f92962459266494813a49384be148831e25792ae3d7945a5e9495f4a58b92245822e49984be49481f23408b8a2328af6382942602e928e1b78b66443902625754273409426004a2295e9d27a493831e49985224ab86fe20b90de40aa00a4a6545b0c78b9208b8d0285583c638586d688a882e4a390da22989d6))) (q (q (ReplayFast.packedGroup 6 0x49a92b24ab8b0e1c186c22d38ac68679d3a29f905249e8dde425839e16b46c30b69146450930e4fda1a2866424f00181be2ab97fa08f8246547889287680e20cf835649e9c9a09381f64b8838e1b08e3a0ff85ae30e845e58e909a34e84de22592a5204c13a2ab891600181be5fe824654788924a593a6253881224292a649e924e0e383a64b8926a1bd8cda4bf85ae497909e0cb95b27e59261266ce0617442bb1bf92ad065c91604e92964aa929e3dd91024a389ce2a18c664d39266065924e0ca806e1489b0245391ba793951a26489822ec9321065d2aa4a5891604e929e440928e2a18c664d3926600181be2248f76038809200c82ba0b6831a0c082465a6925e4988a561a3829207781961b5824a49f926a0f392821429a1a1df92ae37896010aecc662a192962738f760a392a614996062669e4e2ec8ba626088d6442938d0a3c09224580e24a58a3a0a3926a7e0856e72fa1810a3c91628e809203881be04e929614293525a6a1ca066961215582ba07792720a3927e65b93ea5f55353860833e04592620679f321e6855649c534f00188923dd97fa4d3924e0ca93524a988ee14b9c9a55e80fa497926a1c0a1a2336903e4f4d4fa25e5353001934e49397fa648926a64b851622483ae55e925e1c0960e868534f224a1da038927a7268dea0e3a08e3995103245800606f92aa3dd92962e3929e04e8aaa4e9973a30682464a998fe28b98da0b68c5a4d4924e23b9266440927a0f39ff6886909e1be95b2866510300183ba384926a4ab8b03336870616e499b3dd960639d8b522c091b923bcc5a0e983ae49a927a33686f616e46d300a891604e92962e288ca266928a2e4800622381be4d3928e1b492aa68e9b922ab8dfe4978a7e2b189622bda1e24ab926623b8e5a49391023d892a5440c06e08b8c5627392a6350852a6349fd9396c36e25cc09209148ef0b68316091809249346d327386d23ca8f5a3db92ae2bd8d1638286ce3b79aaa49a874e497927a4a98b92001822e31399b60cd9266493839201b831614380c63f946d32a18b92001822e31388a606f86d24998e5a0b6897249383167c082fe4979106443926203d8afa66b93ce46e9e364ab88ee49e49730b68b92001822e06f888e0cd80e202492a664c80325a6824649a838e295851225c927e07793de49882ea4974e5b2e4800608b86d24998a8631389ce2298e5a4a98d42440924e01b928714a9719440cb92001822e1b492662298c4e39692a627381be223836e038809264c80325a6926a0e3851225c997a49f919e07791524988b127934e5b2a189ce0cd924e01b9f02440910e4bc93f6453900a7e59e0250892624ac84de0d087e23e788611b4cb92001822e31389ce06f888e5fe83b61b4a1e264c957a49380c249a925e0c58d964a98d421478dae467915254f9de67934d973289dc5266c02a2668b8a2328b92245813a4a580062238e5a6e48aae37f81be4a3925e29f822e273831a2b189622bd92ae3daa1e24998c56856903e41194fa4dba0962d392a62c38c9a4ac8f8e503499b2668f764aa499b0018b8a2328b9200a891604e929622481be4aa822e4a1926612f934e4a389ce2a188a6365927a4f492ae2bd9426345924e038809261b993249a850a1bd945a0b6831a5a6925e06282921d0825607782262669869516d2a63508161509c8a62a189ce148806e7c08ec64bc900a0ca9423273948279353d32a18de61bf951a46e91ae44393ce239806264ca03a49a4d9785594be1b5924e1488d954d3caaa0289eea23e8bce63652874a5802a24581be22497fa88583b61b4819264c928e4f4924e497926a273832a1c0928679392a6264a1a24c49e714a1d1464c3a1a130ac73e30a9c0d49dc5726394b333408c9e2f846f301c9425084cd66703402b4a686f22459252084813a00a92664a78b8e4d38f2a50892aa49d8a8a4a394ea47d8b3237d958e4a952774a5891600194224aa8f2a224813a49d927a0e692b64a3881247d92864938dde018832273e52774a5891650892aa3ca813a38191f64a389ce31b807200181d23819ec249a945a49d820e4a9898640994fa7bd54230018a8e3d68f6e4ab92a62bd8d0a60a9796407a04649e534f245800622492962e3929e04e934e4aa94222a08a8a4a394ea204924e0198322253927a0e69286080800e40799374b89dd5253ce0674e8e862538c2e45f54234a794222e359073f0942a39f54234a58916001813a4d392aa224942249e839a4ad928e2a988124a1924e018800e0c892e273e5423001934e4aa8e060749ec249a945a4a989da31885125088ebe00782f60c39906498545b00181d23819ec249a83963f0942a2cc982a39f928e4098c2201c8c6e41ba0b2633534f2a3934e4df92794d3ca8e12f934e4a989da00181d2516820e409902e69a91c21448e6649a8dde7b0545b00181d22a384be4d392a62768892018806649380e200c945a0ee898e2c4926a7bd92624c0830e641d25e2be9e354d3c006) (ReplayFast.packedGroup 6 0x49a92a687b8a7e3d988a614689d24aa8a827b4419328d8d023f2985d006c1924a2802a04e80060069dba494401b4a58916001802a23296c24a381924a281f249389d62e4822e2298ade223813a88b801a4a98d42311829a3ca83ee4aa8a9e37f84b64228a7e4998e1e072852a71596ba49783da0f9830649c927e81787ce38d811604792b236392623cc9c820d492ae1ca88590fbc29a3ca92962e48916001822e04e802a22989d600692a631186de3d592ae3458e0a1b39aaa49a925e031851e0c196ad0a6d2962e48916001822e04e802a22989d600692a63118d42223829a4aa8dfe12da1ee49981ca14a925e36b83061db429b4a58b9208b8c4635089d6229891604e86de7d9971a44484de14a851e499926a57480fa34794b60f683ee0899165006cb9208b8ade2238d0228c9cc666f9cae888926a49980c20068306315850e5ab8a822a4887e29f41f34a58916001802a5b0928e2e4822e2299c424b9837a038965e664955e4aa925268a92a64ab92660a686de1378d422748f5607c9719064c8ca00a891604e80065b0888e2b781924949cc26db81be4b99ea20b6925e64c924e3828dfe49a92ae4aa85161c1a03e437904286841934a589164a38b9208b88a600a813a064924e88b831e27585ba4a98d42311852e2048f2a3d38f724aa8a9e37f8e8e422951e38792665ae83e64ac8e3649f48132e4822e311876e36b45bb0c78b92001822e3408a327319cae49a80c2145818240292f27d992aa37f9d25064cb92001822e22380e285799923338d1e3408bda4ab926a0648706497830a4a98c463d985b91b4cc6e4dc45af1459855123cf7a7cd44730bf89de2c4811e44a41af06b80f666b43cf0ed97fa3654267328847100ac02a4a6424f3cd92b1065c11e498402b1b4802a245813a4a581960938aae4a78b8e001889206f8e5a582924e4ab82664a9848e3d883cd123caae00181be396924e277889258292ae78e8246004809e02892664a38c6e14a99f2467919256c90967e59262077848649e92e27cf448738195390f3c9de2ab82da0d6834249792622048b128449f95099c0064e98fc250a8c2a66196ca4a38e8e4998c2249ea18601b8dde0e698ce5d785a9093c1961b4802a245813a4a592aa4a78b8e001824e3ca8f5a3d08f6e4ab92b24a98af61218d0a69e8c2a49397964a3926601b927a31f9ff60e6909a383906e1f585c210f926a1378756215424f245800606f92962e3929e04e83ce49984be16b928e2738a864df927a099924e01b848e258801200285f64ab824e49783162b49336453900e44394fa4c99f022ea89862628d9e05f8b424a9424f2be824d2d0c4de143926a1d19785258ca860018266493848e01b89ce06f82462958a5e7b0926a0e5850e258801e687925e0c580c686c496300181be224803255e85f6030925e4ab83162b49339123c2da0d092620cdc11e575426706f88920db8336038809239692a600c8a560e38a8627384be0ee9a1e49a925e3368512862919e463915241e89622d48b4609982621234963464946a46791122a189ce26088d62ec8e6516bc00606f8b8e4a78aaa4e9973a3068e5a09192a627298da49382da0d6834249792627e5811e4159052403909679c9ff649a83ba49e43cf245800606f88924a5813a79f926a0f3928e2a18c6616b924e258926204782fe57549635fe800606f83426148246297992e1a3c3ae54e45af4a5813a245800622481be0f3928e3198a8679f926a5fe836e87680e2630955249e838e63f8dea1a399ee16b490b2618d9d1a3c6d61c3818a49743cf5fe80062aa8c964e98e5a0919a027ba92a6493834249c88a231692622c496d50a3c1c2174424f1d2868d065c6d200a89164a281962ab800622481be58292ae3da929624581962ab800622481be58292ae4a78b8e09392660f3928e31b89ce04e828e493832a01b852225892a667c919e54f98d24668ac624280c28639e45258c32a2738006224942a22592b22c3894e426914e8458ac674e8a7e49e8dde7cf494f14888c331b9b01225ce32800428f4a589160658aae001889206f960a4ab929e2e3824e49983ce4a38c6e273813a024828e09192a60cf83561498cd2498925e2c496ce204cac62b48a7e37d92ad0a3c00606f8aae04e809209182da0a343cf4a58916065929e2e3824e499800606f88922ab813a53a93a65ce8c1a25392a609198fe636927a0f38f7a31882da29f8df60aea219093caae245813a4a58812230928e0938f2a3d486c370192b1093c006224889649e89ce2ab81be5fe8246093924e1b092a6317852e2588b42242a11645394fa67c97764ab92b23df9c05242c00606f88922ab8ac629f8df64ab890a67c4b430b6898e2c48b426069262467832e410925e1be8271258cc5e2738962453910e53e981a25e89862ea88d5258c2da7808b524cd92b22639c063df981a4ab890b46795b286748972ab83ae74e896272646c32ab800606f97fa09182da2249ae6850a09a)) (q (ReplayFast.packedGroup 5 0x27485263dc8db2467902a804925207cc37224641eb2e280067b58c6622481ea49389d64a9852e3dc83ee4948aa206f97fa0919e660b681f249843ef2758a9201a831e5d441f323b811e72680c203e817a49a901633691a24b241eb2e280067b580e20258a368769c7249e92a607aa1de4948aa206f99dd07ac006876927a87486fe34892ad06ec01a2e289160019ed64a581964a392aa319889200a8ade04e8a32731926a06e92660e5850a4f692527a88dde07a924e01b843e419907641b93ce5b691c24369ff649e9e524ab8f5e1c18cee80f8e562078eb24978eea6688f9a4ac41eb2b7986e4cc8dba56041bb00192aa2248ade2e28c8a06e924e07a928e2758a920c78cb907ad2522a881be5fe9ea2883801e0eb999638641bb00180e285983f64e24197006891600a813a28983ee4a281963f18c8e6d841974a589160fb928a006802a00181f200393aa4eb924e02992662898c1a494800a0188b8a7b592aa06e92a6278852a07a9c8a0b68352065a05d07ac52a3ca8fba69a8e1a409a1a608041bb245801a001802a2898c1a49481f202992660fb928a00280622a68b8a7b588922b7813a3f28c8673195f65bd999628f96aa633926a30b8c360d4925e20d839607a862e06e43ef245801a07c93ae4938006029926600a8a2630692520038a9a2e29ed62248ade04e85220c783ee75c8c8e6d8960a49e8f2a4ab86fe0e69cb90fbd296245801a07c93ae493800600a8a2630692520c780a649985220188b8a7b592aa0fb92a62788f7239c43ef0068b8a24580067b581f202992664aa8c6a00a8a260028892731999649a92ae0e58f5e4c6429b334938d006c01a2e341f300a891621da065006c8ca00a891604e929600680622e480062238ade003822e0a6928e07c928a0fb924e27586de4949be67a19c5e7a892a649992aa3778e0a3508c4614a92ae3d5997a4719192301876f51a8e551b7d28e07c928a0fb924e2758b9208b88a601881fa02e84b64aa8a924b79f650fbcb92001822e229800a0189c424b9809685799924aa92524998d1e34092ae2a4926a4a98f5614489d27b441f32e4800608b800a0038ade223806207c924e27583ee49497fa7a892663778e0a37f8bd231585224ab92aa72b8f5e5f492a635085bb59b8c0647143ef2758b9208b88a6223831e16e92a6350852e2048f723d992aa88d92ad0a6d3aa2898a9a23c41f32e4800608b800a0038ade223806285799924eb8d1e3408bd24ab928e) (ReplayFast.packedGroup 3 0x41c906641d902a4f391a2080859e20589791b7c1be0dc89710fbcb8a324809607a8d2a0e9855e57f41eb37da20906ed296245801a001889200a8ade03d9d7249e8a9e065928e2e29ed604e8c8228c9cc67498fbe225926a37d8b6e2e086f60e792ae2ce82da0ce8cee0d1834e497925249380c601a91c903dd296245801a00181964a38b8a7b5802a2b7813a4aa8c6606e81ea49986de49389d6148806e4a983ee3dc9a6a494909a43681be7fd927a79492ae334a03e36c925e46480f60d793160a7843e1d788130e592691b7c1ea4998b8a0019ed631980e228d9c7233392a6))))) (q (q (ReplayFast.packedGroup 2 0x3d8a9e75c927a06e83ee49389d64a98c5e14b86de499839a01b9b1e20dc43e494906606f99351b7c0062248ade75c927a2a78b8a7b58c9207a92ae3348f6637b86fe36c932a46443ef00188922b79d7249e8a9e2e29ed60388a3671c8cce0fb92660e686de31b925201c92a6149843e) (ReplayFast.packedGroup 1 0x28c9cc64948c2a49a92660e593da137850e138924e49c837a68497ae21887de2ce40f74a589160068006065928e2e29ed6224802a2b7813a)) (ReplayFast.packedGroup 0 0x6ec01a2e289160019ed6065928e31980f64a2802a2b7813a6f98fca)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(6,60398726),(10,58825862),(16,8177645701662855),(44,7226635519611537),(46,13766483845257),(47,13238136269229656),(61,54070337),(78,54096518),(85,605581031476925099449904),(86,4060465748105308293),(87,14179603914271),(88,534643860404090591797280),(91,4902628894064253960),(98,3970393408738240657),(99,1173406660299556142609),(100,4349648582122766993),(101,54104710),(106,3753093421448108165),(107,4564868903552234117),(108,3897596462119596694),(110,32400542841),(122,8918788485787832),(124,15486618509957),(132,4620674625762067113),(137,12524961721959),(139,35179620),(147,17472766147169),(153,8495195174019717),(158,5120493554128402956),(159,4494080428339462788),(163,8597655513548953),(166,1739013713099554983543337),(174,17335310383669),(205,1182342119036219833873),(226,2846134406580244072456),(243,8495196381983365),(261,17144362110078),(266,10879055534770184),(268,5336244877277808648),(272,4620181697863176869),(276,4186143705660738693),(284,3876957340581393),(288,8776398099811524),(289,4492388481533036692),(291,1043991220859564998687),(293,605506973120953231622152),(300,7644991069634585),(301,17141944648361),(302,7645473600471584),(303,18016948777),(304,5137978123194485774),(306,8387168560831142),(356,34006723763),(363,2953789297324352356369),(364,17419506917536),(365,2183161434671702045),(366,21306988341439817034835625292314452488),(368,5335924781686727176),(378,10915898978496038),(381,8914933741078661),(419,2253986042360642218117),(427,620176422264366802772506779),(428,25683388059),(432,2365676969121783549054),(435,9024618085319341),(436,477772115234096685533192),(442,3557890121293357),(444,1549897187571395345273369),(456,6803457888831628),(457,2365785302423132257949),(459,13012456269485),(462,12733673663540),(463,8492721272867973),(475,14821433013758056),(476,21189793212476),(477,17143550022342),(495,4438345286138547350),(496,8387168560831118),(497,4005999924976888974),(498,4620675383698242753),(506,4602445197560859798),(516,11837761671717),(524,2291546380049970711702),(525,70226184737612421884305432508379144),(546,8178540128571525),(549,4602449121161097400),(560,3921755354501107433489),(566,5912352759505782792),(568,5912387943743653896),(578,3396510735841500372551),(591,19526681903133),(593,7731983205702862860),(595,3921755354503389134865),(597,4493762323866002053),(598,4620179566617502343),(599,49549426713),(606,6633810030940429872),(614,8773577373993108),(641,1043937178211909123601),(659,16522794078352),(660,4602343567901938342),(686,8776393255365777),(698,4566137747500276384),(699,4602449328527732919),(700,4565571216201033868),(704,605617870605078990445088),(716,4404008434314610852),(729,4349648580915075785),(751,7768294580437682212),(762,2594077649764356474888),(771,7660278695564446758),(774,15902169182853),(796,6777679272675938881),(816,2079229172968402004104),(817,17074703667368),(818,181023),(830,16671607340),(861,8988602226529422),(869,4349540547578376840),(884,9023792654409873),(886,8777500296829609),(894,4566416675554281620),(896,2300751737688182573204),(918,3897913326819156613),(922,4620181219113786025),(925,3470171716417914700329),(930,4602448501742333609),(943,605506973720670657069081),(945,854073996081949245949903368),(957,2310319752162864671),(960,3898442266683978375),(962,4602058787002338446),(963,7642617166318293536),(964,3248937204706226487313),(1014,28668378233356),(1015,215833),(1016,7660630745980903472),(1017,491864850117557395658760),(1018,221001),(1019,7444105913450662950),(1021,209673),(1022,167693),(1023,209679),(1027,217873),(1028,5769115596822167583),(1032,144145),(1034,219929),(1037,4566138230281437872),(1040,219933),(1042,2291247552865270815),(1046,196383),(1050,189225),(1051,217897),(1054,213805),(1055,510975893397612897769480),(1056,217901),(1057,280981766783286639494187020),(1060,193333),(1061,215861),(1065,211767),(1067,215863),(1071,211771),(1072,213819),(1074,5335928219004588552),(1081,7768365086621338662),(1082,2310249386646471221),(1084,199495),(1086,203591),(1091,217929),(1092,219977),(1093,605581031301073705404452),(1094,310019635234829234078769164),(1095,7659925611664934924),(1096,7443823335734807566),(1097,7768012002721826828),(1099,7714251384909236260),(1100,7588221101526518822),(1102,201565),(1103,1740341662182936347419144),(1108,220001),(1109,201595),(1110,10849174110100009),(1111,4565713330634049676),(1112,7660208189380790308),(1114,4566420324141609144),(1115,605581067400239736982566),(1116,7516093001304934436),(1117,8774747891520135),(1118,8776878598490248),(1119,8776810819325124),(1120,572367163205904496865800),(1125,605581067506205304332336),(1126,2510507409901959256072),(1128,221041),(1129,3847968836088042117649),(1130,193335),(1132,2183725144837752880),(1133,8493272914797192),(1136,221049),(1137,605507136095993928633352),(1139,6777679135241187393),(1140,195441),(1141,3396384635051933991472),(1142,7642617173179938876),(1144,221053),(1145,310085840762074610718506032),(1146,4566138504622461585),(1147,8777500833710737),(1148,221055),(1149,17625670324920),(1173,16592188841161),(1174,9022690719511185),(1179,572367434021048473113113),(1181,4187410963007611525),(1185,158730062684893475718971007496),(1192,4618489546246275231),(1197,603014925825365179746243097),(1200,8316454338634373),(1201,3396510735563400970799),(1203,4294229547231023751),(1204,4294229547231038606),(1205,9893961835760648),(1206,168729),(1207,44180713992),(1210,4620604257018667181),(1211,14114522477201),(1212,215881),(1213,181065),(1214,2309261950963429901),(1215,3804385000831505),(1216,25373752705049),(1217,211839),(1218,5066556258952192032),(1219,213789),(1220,146193),(1221,215849),(1223,223265211462798393395916029567496),(1224,251835034368034866154707976),(1225,3027088584069941842449),(1227,5768871506586132509),(1228,9023790905373329),(1229,6345578553125412384),(1230,309943929508495936385718280),(1231,4186672642835698311),(1232,2308943708789162009),(1233,10458563343841328),(1234,605423313619785717137416),(1237,164637),(1238,1140206228857990427250822),(1239,8495682528829097),(1240,24270331722252),(1241,4602589859455027920),(1242,2510200917462307840524),(1243,221025),(1244,491939214682705621174280),(1245,4566455715877716661),(1246,4187480644154378376),(1247,4511928263141929),(1248,4187481331619418760),(1249,38282491957),(1252,3396384635189377409072),(1253,605581031159229579544584),(1254,7330465535301767),(1255,8495335439934087),(1256,3537202112700422277),(1257,63279769),(1258,16797805154964),(1260,2510201059850003161608),(1261,11837749088805),(1262,9024340657258641),(1263,147217),(1264,266408322059974804597120008),(1265,8668436840657543),(1266,8777844433971881),(1267,213813),(1268,7660630745980902960),(1269,22074537044516),(1270,2183406417319577625),(1271,3969969272263092364),(1272,10069197442530830),(1273,10069194215531022),(1275,164639),(1276,2309154815290130463),(1277,211743),(1278,7927017971458696),(1279,7928118692358279),(1280,7931631050264224),(1281,4565394401122396300),(1282,8070165213565588),(1283,9024341603086489),(1284,8177095005538952),(1285,15970888682632),(1286,8141910633435784),(1287,8668642998304409),(1290,65397481),(1291,63296169),(1292,8987506349539999),(1293,4620673524776910493),(1294,9022690181855889),(1295,10844766800730665),(1296,310019635234688496053542920),(1297,1876596492338213384),(1298,9059525034089630),(1299,1215948866729773530431646),(1300,17135485137544),(1301,6633810031208864304),(1303,7930316908207244),(1304,10951144553078816),(1305,7295281163212936),(1306,215929),(1307,12428888180285472),(1308,572302671941195895168543),(1309,6777925768234971191),(1310,3482947192060186759),(1311,19250184200712),(1313,19322529397260),(1314,3418185297834508),(1315,5768590031608111135),(1316,63296201),(1317,3248936218924259491855),(1318,8070508810951316),(1319,8072092585397384),(1320,605580923073874691124783),(1321,605507100067196909668360),(1322,3897913121601556613),(1323,6633563740333969968),(1324,4294124750164023950),(1326,3735783190477215880),(1328,4185826427298984593),(1329,605581067188651260157984),(1330,1173407294654288248863),(1331,3536920294126325893),(1332,3483263371045839495),(1333,4060852776465673352),(1334,5768871506582986271),(1335,4168621816949575815),(1336,8987915033850503),(1337,6979104866116231),(1338,65393353),(1339,2308134123018926604),(1340,4169151307780284049),(1341,8776807455475848),(1342,217969),(1343,6651823327786606624),(1344,1154960797490736291872),(1345,3754290173148731528),(1346,4600967865309154446),(1347,189249),(1348,605507136095996215320608),(1349,4493655736595073160),(1350,6777679134031392833),(1351,65393321),(1352,8177645567445128),(1353,3311595887014408),(1354,8636143126024902),(1355,12991845664608344),(1356,3735183957176946821),(1357,13288273963699),(1358,4402316488985626772),(1359,219921),(1360,4060534947812024968),(1361,7930734601642632),(1362,159519),(1363,9996835561159180),(1365,4060571299607812232),(1366,4060465746491545736),(1367,7930597161116293),(1368,61182633),(1369,7614145051579016),(1370,4566420530164773048),(1371,9895620921315416),(1372,1182775029201687560217),(1373,8914930513553548),(1375,6803183009876104),(1377,4493516857207753268),(1378,3313382593409550),(1380,5766898775892442641),(1381,4060536116175248520),(1382,7930734600069767),(1383,2338007311306917501597),(1384,4349644863744053383),(1385,8174822958899847),(1386,7224912419036296),(1387,4638196305494383790),(1388,219935),(1389,3735783191014086792),(1390,4186636904804196997),(1391,9020486851788349),(1392,189215),(1393,3898407082311885448),(1394,8494925408731808),(1395,7659923408338307084),(1396,8069889258769544),(1397,1182342119036219833870),(1398,7768716035374489632),(1399,1182342119105476180492),(1400,4638196167786993836),(1401,4186142949208821893),(1402,4493975083393052326),(1403,4566419705260245688),(1404,4620181422991040687),(1405,8494924599495876),(1406,4438345286137228423),(1407,8140258002946184),(1413,4493196687398480008),(1414,4349224923861965452),(1415,8777844836626613),(1416,4348765321948372104),(1417,4348766490179476616),(1418,2309262364769271833),(1419,8177645567446161),(1420,8494304916245640),(1421,56528748569),(1422,8492100783514248),(1423,3754219597440818312),(1424,910511219604159756048028168),(1425,10421521258662920),(1426,8495682663023153),(1427,9895620920791128),(1428,4186143705929158791),(1429,3699754325678297223),(1430,7930597162164871),(1432,7930594876269191),(1433,8668643000660615),(1434,158495),(1435,1118157804649855091217),(1436,4602448915002657958),(1437,4602449327315583657),(1438,4060570130034528391),(1439,4493760464674955912),(1440,8493684550869640),(1441,4601004220865134222),(1442,7931768489459869),(1443,4602059821961264782),(1444,4349859895051377297),(1445,4294229547229462151),(1446,12665898740872),(1447,59089553),(1448,54891153),(1449,4620180943027912861),(1452,2134334934812310442117),(1453,5354435686350752806),(1455,310043293292613951051816998),(1456,15767011953800),(1457,1182719610511605383185),(1459,273728211794458267405803549),(1460,4602448019495927967),(1462,213885),(1463,4620463864874631833),(1464,3896715202742259847),(1465,310033848523619277302947876),(1466,548792513248605105309704),(1467,302766043368763831827580936),(1468,605553125481480137752607),(1469,4349401671833846432),(1470,310043293184491963171758118),(1471,4601602975016518304),(1472,7612422760247943),(1473,4493197650411458695),(1474,189213),(1475,605581067188026598509576),(1476,208231711180029001711127898628616),(1477,3122448117249940616),(1478,310019653681432569763618824),(1479,7610358622654497),(1480,1021952509380669587132551),(1481,2093333050382632968),(1482,3754219735416639623),(1483,534477406657416930533896),(1484,6520743674588806),(1485,6978554304209543),(1486,52769417),(1487,648146838960015969370137),(1488,4024543463453563016),(1489,25368106385439),(1490,4187447731158618820),(1491,3752635197963178117),(1493,158759091108846133304255340580),(1494,4620604463851334317),(1496,572478132499338677486088),(1497,7330465535302789),(1498,5912282390761606152),(1499,2510795639039956099592),(1500,5335928081297199624),(1502,9022690721636000),(1503,4348766286176406687),(1504,4294723296806390943),(1506,9857680229540360),(1507,4438345286134873735),(1508,2292234986257678901),(1509,8918239265522357),(1510,7330465536877191),(1511,5769115596553731613),(1512,534590020792255415426005098504),(1513,1097437181697601077522953),(1514,8213720200471700),(1516,4060571299607813256),(1517,3396510735566219543085),(1518,3753199249041728136),(1519,4006492714358095510),(1520,9895139481800792),(1521,4295357650462916238),(1522,4566135544174960800),(1523,5065711213932218376),(1526,4186143499904946309),(1527,2291247552865254926),(1528,4564868905703917708),(1529,6362888918982232076),(1530,960818778677155213832),(1531,5570537962280880164),(1532,2594077790090345593369),(1533,3699155641596973188),(1534,44380809),(1535,6777925768234446901),(1536,114438584335580736694325101197275665),(1537,13238136269752920),(1538,63283857),(1539,3248936218924258967581),(1540,2129365284316795400),(1541,6168900087915148),(1542,6633810031208079408),(1543,2769267214430890117132),(1544,605507136060809556543496),(1545,7330260584832133),(1547,605507100067199196887088),(1548,310019597908466724041416749),(1549,310019598286874645856804909),(1550,3321028506625319560),(1551,302709310173601821901471756),(1552,2768960724191868637708),(1553,5769119721332955680),(1554,5769119721332167200),(1555,2226965220234763772551),(1556,3302592102615296136),(1558,3525638437625740688431),(1560,1090343150447121428006),(1561,5912387943475219464),(1562,6777679271470346305),(1564,4618489270963886752),(1565,436413154833561254772961452552),(1566,4005999100343168135),(1567,7824216992592519),(1568,3396511228766850174544),(1569,3754290173152666245),(1570,1946797622067483609968717),(1571,50631048247),(1572,4294123994113982087),(1573,3321028644601932936),(1574,4602484650340352702),(1575,3754291341517726341),(1576,4348800025284123784),(1577,8389370275249799),(1578,13288275012267),(1579,4548124175234065041),(1580,4349645482219877009),(1581,4349610091685945991),(1582,4620181838529385105),(1583,4620462901057121945),(1584,4168129306613064325),(1585,8175442375036037),(1586,1211254459227811495385260),(1587,9023792653376176),(1588,1037863712466391569327464968),(1589,2510507374718526692364),(1591,8319485518899881),(1592,5138614954653425712),(1594,5787133300994777136),(1595,4602449465562217662),(1596,2953662774321382178847),(1597,8492101321181320),(1598,5136921627803785224),(1600,4566241096884105876),(1601,8777846453797560),(1602,2008188386131820746383880),(1603,7931354156730513),(1604,8777501778485424),(1605,261605785991437573769402376),(1606,5769119858775060000),(1607,12428895711187032),(1609,1182719610994391015462),(1610,3396511158398374420557),(1614,38267808292),(1616,4348694886229545095),(1618,4601600700818730126),(1619,1117977129800083460616),(1620,4602590066017138875),(1621,7930596486883473),(1622,3969970715640542356),(1623,4060043329890771101),(1624,5336174584771138056),(1626,4349542133370555588),(1627,21311776382505),(1628,4349401809811505824),(1629,4005999650098982030),(1630,3396511017659940249136),(1631,8987502710697102),(1632,7613111564841622),(1634,9022690990070944),(1635,4565715190363293836),(1638,605581067506067460614704),(1639,4620675245181338287),(1642,8918789694785700),(1644,9024205374464176),(1646,29148877697544),(1648,3573301278731210887),(1649,7754675301726873),(1650,4602449120215538352),(1652,3897595499239248007),(1653,1097584592992493517213831),(1654,9059527991610550),(1657,5065711213932219400),(1658,4566137748308734160),(1660,3396456692370695823408),(1661,8987502710699150),(1662,2510201058404745880072),(1663,4187480712204341896),(1664,4187481331753374341),(1665,47401943065),(1666,1182775521851610247688),(1668,8494925409780369),(1669,4494081048963023505),(1670,4565395844499839109),(1671,3969970715640535173),(1672,3396511158397562821168),(1673,3922188475431495438860),(1675,3483406243274514080),(1676,2510507408734537130508),(1678,17143556309657),(1679,4349504745671823495),(1680,13238067548966488),(1681,15763789927065),(1682,6777926182833802840),(1683,4348694471767302791),(1685,4494256557569180329),(1686,4349613120185246343),(1687,8493547111391879),(1688,4168304195125448839),(1689,3573019598806913159),(1690,3922242941457956622856),(1691,3479304735193935403561),(1692,3752600013590564999),(1693,2593950844255490836488),(1695,612870949239060164852687029),(1696,8777844838990505),(1697,4349400845722409629),(1698,3754219804140053127),(1699,4493516859911537312),(1700,4493516859911537297),(1701,4620181354271048365),(1702,605581067611965120094256),(1703,4620604463851340445),(1704,6777925768234971207),(1705,3258160436417910575684),(1706,4620604463847408285),(1707,7226082665505415),(1708,8917408848106124),(1710,4349648579841580717),(1711,4494257383142412953),(1712,3921972408545689477640),(1713,4566244402281154724),(1714,8495682533294737),(1715,1154438325032059789201540),(1716,3753797588986698887),(1717,1196985812403558253420718),(1718,7824008685101703),(1719,4005894303004566151),(1720,8175442375035015),(1722,4493759639100404360),(1723,1173401722303582322118820),(1724,4403691774964488873),(1725,6633810030940168240),(1726,9023792378643113),(1727,19318234429964),(1729,910851229991243100595462192),(1730,8495200686408361),(1732,9024343482151096),(1733,4620604463851340461),(1734,4349648576611439239),(1735,1875787733219160593),(1736,302803905365442180629412364),(1737,2309825931712942600),(1738,2226965288401257175175),(1739,8777708608008376),(1740,4185826496018461319),(1741,4185791655243223175),(1742,9024343482938040),(1743,17625670865080),(1744,4494080636511158953),(1745,8495127662506631),(1746,1097695436115389605023876),(1747,297662779741470264068459539591),(1748,3699754737998309516),(1749,10069198786805791),(1750,8142461061124743),(1753,302780210468213265397991436),(1754,7612490270978696),(1755,15486619562632),(1756,4349400634721907335),(1757,622528142507540027656462510),(1758,36649841160),(1759,4620604463851330205),(1760,4494186189630304439),(1761,7612490269927559),(1762,17137094963847),(1763,8599857762744985),(1764,17141939387033),(1765,8176613566001799),(1766,4132523893509665415),(1767,16590438765191),(1768,8777501107395265),(1769,6795939617794202160),(1771,17488770073277),(1772,9024617015503517),(1774,8916793465858708),(1775,203103165494669000575635054420000),(1776,9024618764548284),(1777,4620604461699922093),(1778,8317833030220433),(1779,22071584768031),(1780,7930592325083783),(1781,3897596598750875783),(1782,4402316764400404628),(1784,2183161574125223961),(1785,16591646720665),(1786,605581067506205304330800),(1787,4349860169392423600),(1788,7929771853162636),(1789,4060993512612898956),(1790,4494186808099565751),(1791,3027088584069941842457),(1792,7612493088500872),(1793,4620675175520759977),(1794,960981330751753826824),(1796,8070508810951321),(1797,3897596599693292180),(1798,4060852776599890055),(1799,3429185473391178382),(1800,4187271808894208135),(1801,8668642999090823),(1802,4493726657378603656),(1803,6484940153491591),(1804,3699437735051076231),(1805,4601812496397716622),(1807,8141704463196807),(1808,17141402534545),(1809,4060501758720680583),(1810,9024343214239928),(1811,168735),(1814,8776744920259785),(1816,6803319639060102),(1817,8989156821009079),(1818,8776663430390377),(1819,3848402203651551299620),(1820,8319001666328709),(1821,8141288795097224),(1822,4168129100449648773),(1823,9024618761665744),(1824,4294230510780894350),(1825,8671329515314854),(1826,17622438875808),(1827,3536920638932455557),(1828,8495335708364933),(1831,3969793350266069637),(1832,7330398023784583),(1833,4060568959923064967),(1834,5769119721332949021),(1835,8319278826756748),(1836,17144230544041),(1837,5768872606098284576),(1838,2308134123694213152),(1840,7929149618720901),(1842,7768189165298032688),(1843,5912387943475190280),(1844,3396240343663762497583),(1845,4132100441815453831),(1846,17622438851217),(1847,6345578552585633805),(1848,4294123924588405390),(1849,4348800435586404487),(1851,181045),(1852,4168622300945796241),(1855,3753198355149559941),(1856,3753797588986697861),(1857,1178013226063178549497990),(1858,2593626127134786867720),(1859,37730937380),(1861,4565962308417841797),(1863,3248936219200211419673),(1864,4620675452816957647),(1865,17143962124984),(1866,4620673524774837920),(1868,4060853603527133320),(1869,4602060990328966286),(1871,1403725476325885929087008),(1872,3754218633757528199),(1873,4601814493565914254),(1875,4620674970303431327),(1876,4402105382887316132),(1877,1140012464332785495642244),(1878,4620603431578862261),(1879,984137278751556180185220),(1880,7296451142296200),(1881,4602590410012981435),(1882,4620674625897078448),(1883,9023792652591280),(1884,8776400111757957),(1885,4349539929909694599),(1886,503878130139539366722474116),(1887,1192291188094323951491236),(1888,10879124254247972),(1889,4565713330634039941),(1891,4349540204922882188),(1892,3248919049570229460512),(1893,9023792384941744),(1894,4566138230281175728),(1895,3969970165481023628),(1896,39878421028),(1897,3248937204707032580125),(1898,8600477714430612),(1899,436413154833489197041484571144),(1900,1984576264924146413347336),(1901,4566420530296619689),(1903,3396456974465089183792),(1904,8918443946510484),(1905,4349646100694643336),(1906,4005894371860626062),(1907,4402140359755641492),(1908,5769119721332947473),(1910,6908048122908805),(1911,4494186464234525348),(1912,4566240478408817300),(1914,3573301279939170439),(1915,4566244057063717050),(1916,8776879404583048),(1917,4493761289711339655),(1918,4187413166335300231),(1919,8776671359750791),(1920,3248937275074971475488),(1921,3248918204525750026784),(1922,9023792378370729),(1923,4060853810480889501),(1924,4620181701094383823),(1925,1211152911851825204928719),(1926,21174336903716),(1927,2510507408733730251278),(1928,7084727507168392),(1929,3248936218924259491871),(1930,8918788080763561),(1931,4132380608029595781),(1932,4258024828081093253),(1933,3969970715506321548),(1934,7612490269928581),(1935,2510201130356186292744),(1937,12991838133706784),(1938,2007966573892720570409480),(1939,3248937063969544245792),(1940,8917135582900869),(1941,5768871506586656785),(1942,4566135199098030220),(1943,3302592033627383944),(1945,7929149484503173),(1946,3735958425950294151),(1948,2510795638902516621838),(1949,4294230509302926478),(1950,6803249577667720),(1951,8140876075577989),(1952,9024343482925737),(1953,15487830667909),(1954,8140877150376584),(1956,2510201058406491496968),(1957,2510146874473474695688),(1958,8177644761321605),(1959,8600478251299476),(1960,8600478251299461),(1961,4060993512612898949),(1962,8918443941245573),(1963,8918787538629253),(1964,21181865683501),(1965,9022690182660765),(1966,8776399578038941),(1967,4602555019082710209),(1968,4402316488849303685),(1969,605359164982005951898120),(1970,8177645701663877),(1971,8178264176954501),(1972,310057460265397238980173832),(1973,59837028),(1974,4530000781050203278),(1975,4060571300147831438),(1976,8776673246152840),(1977,4620569486311645356),(1978,8176613566001797),(1979,3396493003261564984880),(1980,6777679272680140865),(1981,6633282058254834217),(1982,4349542751847416495),(1983,3027449434990085419537),(1984,3027142627196751335953),(1985,4295567721736519303),(1986,4349401809274372768),(1987,6777679273078592041),(1988,11267739478155295),(1989,21318902509097),(1990,2183725144833015833),(1991,53807182),(1992,49557306423),(1993,189237),(1994,19664389816351),(1995,29491274989599),(1997,2308627048769273887),(1998,3311806071976456),(2000,4440037440980868743),(2001,9023792654418577),(2002,5768590031608107551),(2004,5335890972108411400),(2005,19257712980488),(2006,477772115234095743644168),(2007,10071470826340383),(2008,4903334713829372433),(2009,3027449399805713330705),(2010,56931398152),(2011,1876599177104339464),(2012,41634528311),(2013,21320115190839),(2014,21328706728503),(2015,406760509029935321272901967368),(2017,10071470822407697),(2018,56916718088),(2020,2310108441116422664),(2021,19666810191377),(2022,8776396476591252),(2023,1858724276706753036),(2024,2309262363280292369),(2025,591413968057180827707952),(2026,1182342119105476180497),(2027,189239),(2028,5336244878351540744),(2029,21336216596009),(2030,309943892470787047776592392),(2031,2183724729828127249),(2032,2183408479845241352),(2033,2310108441118781960),(2034,19254491758617),(2035,22624967340552),(2036,3699753913227222152),(2037,9996834487417356),(2039,4403583126245823124),(2040,3429222240865304199),(2041,4004801387641250446),(2042,6777679135241192024),(2043,4602445816974627488),(2045,21181865683497),(2046,5065674994466181640),(2047,4186954599251915399),(2049,5335926156478925841),(2050,19257719275545),(2051,19257719275033),(2052,19257712988697),(2053,21319305162278),(2054,5335926156344708113),(2055,4348801673612041351),(2056,4404008643692944036),(2057,3483476542625493654),(2058,4168304608653152391),(2059,43110923319),(2060,4132100510400728200),(2061,3735782985258309768),(2062,21173665815081),(2063,5769013893338774033),(2064,8706375643143862),(2066,21319305162281),(2067,19529370712593),(2068,2292092596272792095),(2070,5769013343584280608),(2071,1442842933001985032),(2072,8918789694791856),(2074,3483476542626286742),(2075,41365567541),(2076,3969547953419659404),(2078,527133252769060041348389017608),(2079,4620181425809085073),(2080,6795938516130897952),(2081,9023792378630801),(2082,17335310383645),(2084,4113628233211388548),(2085,3396240202859972166185),(2086,8918789691363993),(2087,1290388680700659825139720),(2088,310057367923731767560013856),(2089,310076377492081216284817444),(2090,4494081048967487664),(2091,2300969285896401408657),(2093,8773026003890824),(2094,4620674625494425264),(2095,8776398502464708),(2097,3470171611415497191489),(2098,16579410838105),(2099,4349860170331935377),(2100,8918238322590377),(2101,491865156362332056852488),(2102,244581479359746851941390344),(2103,5064828849393768456),(2104,4349860170331938477),(2105,4349859895051378349),(2106,4620181838529397417),(2108,3396240414035461311024),(2109,8352805193856148),(2110,4602166818323137200),(2111,3248937275075508322335),(2112,8072710120362631),(2113,8175373655552647),(2114,4349540547578901128),(2115,8777493308060295),(2118,3027305214248893319176),(2119,293052107771750856566008328),(2120,2069499776194009964679),(2121,2051324270575843880071),(2122,2309262363693695001),(2123,3027449399736993853969),(2124,4185509630510698631),(2125,4187480093324822664),(2126,572450570680724326735904),(2127,10951152083978840),(2128,4602449121022931113),(2129,1783377190496439183496),(2131,6907428033859717),(2132,3248883020773209686033),(2133,15762041432709),(2136,4349860169929282193),(2139,6486041818646673),(2140,19250185253384),(2141,8491549814234245),(2142,5156593063494959135),(2143,54332492),(2145,9226288402985),(2146,3396619350342272835625),(2147,2032029368795381662269),(2148,4494183159248794260),(2149,57587806728),(2152,9996490890033681),(2155,9432578957901),(2156,324620933585447993407971852),(2157,9858299780411921),(2159,4348800025284122757),(2163,50630522933),(2168,8070712948758661),(2169,3897913326819156616),(2170,17137093911173),(2171,8777706455271572),(2172,17419501666989),(2175,9059527988724406),(2176,3848401605307843766820),(2177,3122447910554639496),(2183,4620463725825059481),(2185,4403832721832483461),(2187,13763257840137),(2188,2113265247459336),(2190,1847273199589651657228),(2191,6907772573917829)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38746,get4 s38746 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38746 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8b9208ba04e16d903a1b586fa42b927a812a15618f927d26cc0024a292a614994824aa973a50993ae5a8942249a925e1c085b50b3caaa06f889a5ce888a2f18a7e2b18bce78b80c200094824aa942649985263dc84be2e4822e2e286ca5b0929e4ab89b226b89b6497870a09d903e4c394fa4349456774882e34f8d4649382da0b992b249c93fa0b39261242ccde3ab484718f81f5118c1be226957a87a809200086ca5a781f24fe8d3219281f644a8846627442315e80025fe83b650b84562e28462194842235e889a06f980a88f9552050890a83355cb2a88a1a0dd8fca572960b26e9d6d581ca1a7be56032bf9a9d563dfde185868d560c74a855557b02493ad36ed42a37f889a0ed97fa1a0889282d8dba503535b2868aa222681be00097fa4d6a1e20439b6e2b9835e1948b7208d8b2207d516b50a824645a83562c1555f0008b8a22694822318aae37f969e07c8ec219693a250a8fbe3938e79242e1762f48cfe08a8909554c0920008b8a0ed942e15e8652115954210854cf1e599253c3d4fa3c354bf14b8f5627e8cde22680026a6a03e377929e497512b06f80924fe837207c969e2a8889a000977a52f8b7e29a89be2c8819a07d801e1949aed112c13e44a81a60668582007844a2f846af4ad89a64ad89aa3f18b1e38d81f667d87e21ab47cb2c792b626987c952fcaa25ce8a0e5b089ae2df46cb2268e0a7aa441f04589c50b3c1de20082ce392841e0948f261b284d93b0c89a06f80924eb93fa0dc81f25a78aa20008dfe7ab865a34c81f62c8813e2df819a39ba2251a9d7fa3b044d3442814226989a255f81f61f682ce21484d21a9825117dc89a1988e160f185f675f4ec337f889a0eda1e23b08892129a0b552dcdfe2ab8a7d520d73a7b8545b27c8f6268854272aa82613b0c1be2268dfe2ab951e224868229f940e3b08d31508c0920d580da06694664fac14216053af0f094cd061cae23e68b1e35c932a0618b794e8cf9a2c78d724ca8b7e061c186271538f2b8938b3469b154d4cfca0de857e5d989c275b534f3518c4a13e8fed4cacf9a82e531b2a6809a462d4922224fef3fb918a51552e72b88f862db52e30728ae67a94f0b1508f094b6c38e2f852d70de91094b2df0a29599714add6fe2958fa274a529f0729da94a5ca1a22681ca2b98a7e2db8bd2784437f37f942a2a78fbe39e9b2e2268cba2868b8a4a5837e29b8ae6043942a2268b8a0ed865600c8e4e1119d690dfca7e2db977a0728b220df5297195857a75a8e4d472d03a3f7a171450c89a37f889247289c245051cb5a7982634c8faa71f51672a68261450c0965a7889a37f889254783b60008b8a45089c6741855e06185b234c51435a78142271484b6029a15099c57650b83b60008b8a025826621284561918d7a108484b15d942e0ed80022e2809660282661159d6e191884a442842144ac1525a1510b1539885440cf96667508b14a99093bdce4a3c84eb335c936539fc13e5d34e73602989d35dcf623c4447726889aa1088e4e1f7847635d4e1b3f79db11aacd7a75b44773c788561aa8475383c0da55d4d2b0e3a14d33bcf7a1499af532ed42a31fc3c28084c372a9826130ac30e6034b672ca8d8a2008f21255c89a32996a22554aef50a8aed2d0cf7e38d8e7d28fc5167a54a0b282852e05e497303693a1258c322854491b3829ac5242cb0629f48f324b8b5523bc5224b59789232ca1252488fd224c3b677748375248b65098ccae0298889097cb1a3bd41bb3688e223fb918906bc8a684b419743283e638b96b5056d2da6ff413b1e49f2903ec31e01a820103dc6f672e40b732f80b5038c3121c0a1a102dc0b6116402b0de8566219401b0068b8a00a891604e92960018ade2249ed6065928e03d928a03892aa6e88a9e7109d72493927a27592a631780fa056926601b839a4ad8835056c006710924e6e892a603e8fc62a78b8a7b58c926959c0668081ea3878e3a4ac92724ab927e3528cd21ec9f2236940fb14a850649992723249a01038d29624580f64a2801a00181964a38b8a7b5889200a8ade04e8c6606e80e249389d64a980fa494837606f9e867a89cc24998dde018852a06b919e464918e444953e4c590965b69ff649e9e5205692ae4978f563349f7e05d817e098825e3ae41af06e92a64a5891600680e249380f64a2800600a813a06580fa4949e86499852a2a883764a389d62e29ed63198ade7bb83ee4ac92ae3e8943206b998a498925e2c282e228140fb49380064a38b8a7b58a9288b820e40988ca14a80fa49948cb2a489d6319887f44394fa7bf86df23a898683c40fb2a489d62e280067b58c662b784de147926a03e83a657f97e200392ae6fd8cd23d5925e0c18206409910e53e890a7bf43ef3348f5625e40e306e801a2e289160019ed64a581964a38c6603d928a00a813a0de80e228d955e71c926633381f24948a9201c92a680489d2409901e44394fa4f388e67fd898649e9ef63698d9e49a84de3ca9871) (ReplayFast.packedGroup 6 0x14d9a2d187c0ce0e4981d17dc002089929a2e4822e4a9926631282ce24585f64949fbe2a3924e222830e4978e0e4ab945a467902a804820e4a380625a8861d222ca8e27c80024c0820a862902e24e95d9187c0020b6830e0bd925e39f926117dce5200092a6089929a27c8b9208b926631282ce06f85f6493861e4a38cc601b8a867b1925e0d6888a49a80f255d92ae516919e46491124c59866302a005222c0022e4822e4a98c4a0b38ce64eb906a862461f000924e06f92a64a689f22e4822e31282ce2268aaa5ce888a2f38bc678b8a7e187926a03c925e2c1a04e1d5903e40e94fa42b94568128d3e351927e4ac92721928f8a1f58536215461f11f8ce6043a18a0d6a1462bf919249e92ae425871280e45f706f8e5200092a6089929a27c8b9208b926631282ce245915a49a8ce686291924c590ae51a861e4a38cc62a185f649e83923988c0610b461f0db80025a88aaa4428e5a49c864a0f8a01649f42270008b9208b92a64998c4a0b3891622692d649389fa08992aa37f8a9e4a7925e032861e49480660c1990a060903e405826e468893a862461f000889a2a78dfe4a7925e3f18b8a06f83761b2867e7e694b64ab8e821ab8ac63378e4e862861e467885a41086d609d422700092a649992d649389fa2e4822e31282ce2458e523fb925206f86ca08992ae4a38cc6337806e862919e46490424c593ae49a92e249780ca2b582761c5927a19894994ebc00211f85f617092793fbc0022e4822e31280667f0927e3fb926a4b8925e0c193576429f893fbc06627e80022e4822e3128ce6862919e464902a4c58202170830649e925e18d9581089ca9a28380022e4822e31281be5ce837609196c24ad864a22892b249f822634f83e63fb52d70008b9208b92a631282ce245889a118969e0de92524b592b649c92b23519456467902a56c93564aa8dfe2a78fc64a78b7e4978b0a2c892620b787ba0ab53570008b9208b83e2226a012388928e4d38a9a228990d4b0c3925c9515b22681be55e4e0f072836238351435a792d544ad5ce42c4e1b1599d8512ece1a86d444b0c695dd0b3c0020b392a64a2844a12e92660ed929a3de89ea2e4822e233889a44a92520c98a8a08292fa409902e522910e4db925e747a23e24ba22e236512b00082ce4a9928a11284ba499929a2e4822e22681be1a997fa4aa912a146852e49a957a493512b2a18f7a27a8c4646c893224b94ae4679192454946a2d58e620b68302089985249844bb000929a1498f7a0008b9208b8c4612e925201c83262a2820274f902610e910e302986512ec5263de89ea0008b9208b8c4622681be12e92aa52d8d2a4978afe4ab945a4679192444953e4c5909634c924e01ba0064668c0a24d88dd34cc00206f889a52d8afe4ab809255e835649a94521c1915934ac0020c689b21b586fa49e867285544bb1498f7a27a8c4600091b22a1893224ba18a4679192454931651a8b56398832a0c68c06493925e10b809234a444b24580024a9928a34c926612e844a49482ce450912912ec002137851a140852e49a927212e924d450c002112925234c92664a292a62e282ce23388c6245889a3ca8f663dc8f4e4ab92aa4ac8e0a2b88a9e2c7929e75c977a450925e49e82da493a22e1be935544ac3b600088ce226912a018a22e853925e0c289b21b5870a1c092ae49a8d1a4b0444b0008d3249982ce4a989ea2e4822e311928a23386ca11286a64ab924e4aa8cde3d9852e6bd94fa436852e00086ca4ab8f665fe8aa22e4822e77494be49782261949b6d34cc0024a292a60b38916226852634c925201c912a3ca8f663dc8f4e4ab92aa4ac8e0a2b88a9e2c7929e75c977a71f925e49e82da28786fa4939357032a23144ac00227a8b9208b889a3b092aa37f8a9e4a7925e0c289b21c286fa4ab927a2b89d713b0cc462a49f923009ed134cc0024a292a614982ce27a8b9208b8c4623386ca11292ae4938cde3d9806e862919253e931643680021b292ae3d98aa206f85262e4822e226843a7748c0649794be2b994b64aa4cc37918db112ec0de05080965a7819d112c1be22680924eb80022e288c62458aa21b281f24fe969e0dc8ec234c912a3f38b1e2dc8a6a11281f61948cc62f8801e73f93ea06642cf245889a00082ce49492a64a2928e330929a27c83263de84ba49393564aa9ee271a8062508dac27e2535714b8f7a0c989f20008b9208b889a7ef93024999af60ed826232b8cce2978be112ec002494832622684ba026895622292aa2f38a8e853820a4978f0f40b936e30a4cc30008b9208b91664998c4a1498cc249389fa019831e0809026403906e53e818210e89422ff8da5330c00245992661498a9a226809a255888a4aa8bce3dca14e497830a26c86fa1c2927a4ab81d22b88cc126cc82e4d5893d0b3c89a00081be4a9928a4a38aaa52094265ce92aa499888a12f8f721498bce2f19e2e29f8ac60b3929a26c924e0ca942249780f22bf926a4ab8f0e5165423)) (q (ReplayFast.packedGroup 6 0x4e986ca2a8928e4ab806e7f0927e1a9926a1aba00630190ea49e8e1618f929e855925e1b583c51abc0021b292ae2a881be226906641b93ce4369dd24978ae60d7929e03c8dde385a18e1dc46a700084be22687060f1925e4a78dde38592c249e43c70c489b10b3c002089889a1a9929a0f192aa37f895632e928e49a89e61ab92522a283260b384b2082925e40b81ca4db8a7e2b19d1d1abc00208986a64a683c64aa89564a3a1862268dfe32e926a2e4822e06f80922ab94b645a86721968d2a49e927e49783920f99d8234c43c70008b9208b84be83283c6494832612c820a409902e41b91c261a8c0610e806201c918a4a343c7000a0ca12f8b9208b889a06f93a645680924a3926a27986ae0e383c649e86f680e93ce41991ae10b8c0661a46af000803285380c2112925d1a9c0022e4822e089891622686a64aa8dfe2a784d25578cba4a792ae494926a49787060c289b11a9c0024c6928e861980a1ab932a4ac8e221a9925201c8a927e446a7000931a4a3a186456809249a95421a983e249c46af000931a4a3a18615b855649a92720f886a649480727fea0111a9c0022e2931a231980a1b281f22a892ae4e887064ac8e2243a94ce1ce461f35e8a12524a0e517dca8e3148e2268244d32a78dfe22699aa2b8802629f446354f93b223742cf0c98c2a1c0946d089c91622680020b392a608984de134846249985f6493851e49a87224a68f6e3d892aa4ab8dfe346889117dc3b60008096187951617d4463134822600092a614a846249344d308980024a982ce24586ae49984d2493851e49a87224a686a649487262a08a8a098928d1c9c32227e80022268ec249781ca72380f20189ab208192ae40b936e35d46a700082ce4a9891608986ae49984d2493851e49a87224a689fa226a1e21a9942603c92aa4a3925e2a18ec11c8c00249389fa2e4822e7a1916612d92e2494928e88b92aa4978c462a480ca0c18206409a07a40744d300086ae49983b6137889a025a23e545925e4aa87224a689f22b384d2494830e2a39a062d544d30ed889a88f8096137800219d836e456969a49a84ee13492711c8c096000969e551955649c80de13b92691abc4de0008b9208b8c4a14a84fa144924e49c926a05083c238680de45692ae1c892523378ea2450929a27c8aca1ab928e01c888a702919e4978d9e0d88d3a2fd8d3e4429fc64ac89a244092a91abc09a5a8819d089c0024a982ce24582260ed86ae1c9929a3db8f624aa92ae30d86a65479c6a19e9e2a4a3925249d97a62a0924e0c88e591c9cf2a0008b9208b9e8645984b618792524a3a22e4aa924e3118a923cf92b239682da0bb83064ad926249789a626a997e7188725396de4a66e46af08980024a982ce24586ae4a68e5a493906a494832241e84bb4aa8c364a3a22e2a284b941ec00224582ce4a982261ab929a396924e41a92520c889f20ed8b9208b889a3948c422a38ec2540925e4ab81ca3828afe29f8ac232b8be2333930236c506b00089160b392a608986ae4a68e5a49389f20ed8b9208b889a06fa1e21a997fa509867603092aa4a38c422a18ec2497835a723969a49a8ce652b919e464953e51a947649f81de55f926268c92713b0c3167ea4e5b27c83b60008b9208b889a025857288f951649792aa2b38c4239692520c38a8e5408b564ab914e38694fa49a8ce66bd4e5b00083b6226a23e4978ace025857254592aa06fa1e250986760db915a56e80c24a3a16e5a6926a2f1958e339927a52b870e467904209d46af08983b600092a62e4822e0b389162269e8645984b6494928e4aa89ea31186ae88b8ec11abc0027a19252025857288f969e0de95465ec989e49792b649c811649892b235182de1ee945657082a5089c0024a98b9208b82ce245926631282263ca846249386ae4a68f6e3d292aa4ac8e5a4948322019906a4a38a8a86d9e4a409506b37f80022a98ca67198e7a49f8fef3879811396cdfe22680022ab948219f928e3a0806e3878e36604927d1abc9fa0008b9208b889a1ab92520198e5a4aa8dfe2a7929e49780ca0c18e7f6de8181396c06631280023d58f3e4ab92b21f2928e804902641b910e10e8c0a7d947cb2c78a0e2a692e51abcf2a00081be0dd8aa21b2977a4ab8ae63d58f324aa92b219f9f9a1ab87c9118c0022e4822e4a98c4a0b389161189252187929a3db8f624aa92ae2558e0e4a3925e01c8ace702461f000969e0de92b64ac8f3e3cc92aa16c92ad118c0024a982ce245846287a85f74a68f6e4aa42270008b9208b92a64998c4a0b38916089929a17d92aa1879252396924e0c880664d54e5b27c80022e4822e31289564a3888a467a18a5168ce64ab8e1a49a488b2a2807240a820d187c9f20008b9208b8c4a22681be520a1ea19f94b64a3924e01b861e862945a25089324aba09e2bf81820c5925d187c0022e4822e467919246390424c5907a813925e0d695822bf927a4ab8cde187926a1d4806e312a0066c983e649c927e) (ReplayFast.packedGroup 6 0xf0c3460f046af155950505cd00e4439cce05c469b3419d95118d112118461f14d84d5134c0de80d44c33e29d4d12fce622fd945512ecbfa3009be9099c312099447703c876a0a7444b1d785d9108c3120328ad609b43cf2a191b224c892e53f9af50dfc37e40443c31fd97bd0edc31267e437f1e4a02d0b3c27a11289366a9427b0c6980d09dce2a5bc42670328279093cc4a422422f5c38bf6471418700081864a442272bf8a7d061c9160008b8a089818608b8f2a093926650ba0d215d92ae7658d06099929a3d68f364aa92b272c867a35ca0fa38d84761cf426783492ae15d8a1a12d932a4aa8f2e4ac424f08b8f2a000889a09992aa37f9a3a32e925249a82764ab824e493806614380ce0b3929a27d832239f42cf000889a37f8cba49a8a1a2a79eb60df925d093c002602857e4d4a0fa093929909dc00209992aa2268dfe32e926a68e925250a99aa33f84d212c9d9a74580124a6925e15f927a7b8830e034870e88e426708b8f2a000827612f929a3d68f4283292ae4ac8cfe12c8d724979f4649389f60c5a04e40f903a40c8fde42f826649480660834267403800212c925e33f9f4649380ca38281be4e9928e01b936a792817249a84de13d81160f0875649c87c264084ae3b4928249e84663a486ee1a6422f00082ce4a6822e4aa9a3a49483ce49983b6099a0d215d8c36545924e4ab928e86b83222b2a1b62a293090f3c00208b92aa2268dfe32e926a68e92520b3929a0f3924e27d832214380ce0198e7d0f3c00208b92aa68e925250a82ce4a6980a15f8956212a0624a389c24aba18601ca1762b29c0a0d8925d08bc0020b3929a832822e49983ce099a0d2494924e4ab83221ce422f00082ce4a6a0ca2e4822e12f842249389f63b0925e12c92ae2b284c212e925201983224be933912ec00227da0ca3b0925e13084b24ab93a612e928d130c002137850e49a83c21d480f276344bb01b800227d8ec249784be2e4822e12e92620bf8f12792914d12ec35a07280027f0927e19281de560823278e927a0028a563799d9e4ed972512cce0a33f8fb65804423000980a15f8e7283e92624ac8e22108925255ba00d108cb16000836e740910a036927249787ba0ba82ae41698590b3c0022268a1a3f2935249382ce4aa8dfe12d9a3a2a784d232e92664949eb64ab926a019925e033837f0c1871a88c42cf0008a1a4d48b9208b827649983ce15d9166494932a4a3a22e4ac8c4e2a48e227e442770008a1a4d4924e58192723f28b9208b83e213d84be0b392ae09d9252019843a41c902a080820e0c18a827ad925d09dc0022869352493960649c8fca2e4822e5728aa20dd856a7c29eb64ad8b8249a8b2249792b22b180ce498871a09d8d5a1ee811a13042cf00084be3f28e0a33f86ca2b892523b780661b5875a10e925e41c8306098d04224f41870008226245889a4a2826206182ce49983b650b891a4ab8f6a3d7929a4aa935a0df42cf0008186493889a14882ce4a68f763da8f520ca89f64aa92ae4ac8dfe50a99aa35c8cba4d9838e49a8a12033a1b24a342cf00081864938f2a2e4822e22682ce4aa8dfe50a8a9e1348cba39e92964ab926a387925e3ce87060c4893e4ac903a38d90ae7c5927d0b3c52200084be3d78f464ab92b21b287ca494928e01986ad061c00260281864a68f763da8f524aa92ae4ac942a3ac418760280022e2931a23181864aa8a9e13493a24ab8f3a4ac41873d78f464ab81864ac4263000928a089891622682ce49983b650b891a4ab84ba098924e13f851649c926a35e8d0631fa0e66378dde37f8a1a49e92aa4a686fe169832a832909e4548f11098c002226822650b83b624692ae4a28916108a23e494925e0c2870a24f84b240e82623f7928e0828a8a2a4929a0df92a912ec00222682264a282ce499942e0ed891a4ab861e49387224a6832a1c9925212e832a000a0ca1ceda063c4472727d832a000889a50b83b624692ae06f8dba5fe92aa8328ec23c4925e4db9c8e438984649a4723000924e4a28b9208b822624591664d6837e4a392524aa8c4e01a86af0c78a92396461f000889a08982ce499942e0ed891a4ab8916108a23e494925e0f1c30a1c289b10b3c00208989162268b8a0b384de13c85221429272493926a35e814260283c234180de456861e3738dd285d9d8e06792522318bc60b6800e27184b229f8b5e3b2828a2c142cf0008226245889a0b3924e0f1929a0ca89f61ab92aa37f8cba49a80ce1c89252019820240891991c8c0021ab92aa2268dfe32e926a0ca81be4e994b64a3806e7a59006403930e436a04e4978afe61292ad1abc9f60ca80022e4822e12fa0ca1a9928e4e992520199fb91a9c9f60ca806e3b1931d0f1c00222686a64aa8dfe2a784d232e929e4ab926a49787060f146a70008b9208b889a12f86a649480660c78202409902e3f7906e47090d610e882e30183e27e48e5649c8a822a48dde4a3929e187925e1c092691a9c00212f8b9208b889a))) (q (q (ReplayFast.packedGroup 6 0x1ab56bb5ae98ae375515f2f3915d3bdc9a249b8ef51d5cde61d559a707887bd57ac41257a59a30d69b69667d70a6bd585f22e8d8670d9f06617599753a9b95664c67e2ab9c494e8c07e4e8598b0db9699661c3d611659732ca9d4d65ac4de5b959670769e79655c07a0db81e21929699651ca9e3f1867e0dd9b8629b97795f5caa20dd97d564fca9e3f1867e0dd9c4a29a977964dc136020959502dc68202d42230888a7d64ccae65de592f2b88faa5de592722c9a45648c8b22209b95550c53a550590f06d835609158ff0fa878e61857573d99755639c07e2e28402639422706d8225639c45a824845d636d68a04458ab149843d504ca9e37d8ae216c8a7e0d981d54cfd4124cf588729d8a7a06d811212684a62f84a432aa8082290974a2418a7601593f961cc1362a8837201e94de1a1969a6e1805229b8b722c78e4672145cf01f813653785cd61bdd621acc3d24ef45cf172866a07085720db94ba6e181122978a561d285ce21486b20a5585f2cd89c5615c7621d98111614c4a634b584b12683d141fccf2142870241f582b070807a04d8d6a22e89c656093fa0dc8b1e07880525e6819a391856e30e811236f8ae6496507b15b90795f2cfa634d402b15f837a6b28fca5f2802a34d53770118dc2271474f15b8d0e37346b7381866e72c8fc215d8e327129ee660a8a56298874e4dd86b6173584733591d560ac74e3ed8855506ca0e506580f073980d607ca9e381867207095167128b6a2d88a7e2278c8e7ff551719c951554aca5e54a580f3848225602c6426e053f31e593f15fec03670b57f73818a9e19997e33f19c495f5cfba2b897795f1c14a5f157d32c4a0815efc76606257b33d89da55ebcd6e83857ab293896956eccda13b9cd1172c1c219a83a215795ba1138a5e67445c71728a7a171510331b910132ccfc232c8e8d5e9caae19c9c015e2ca425e1c3725e693f95ddca5e54e575f19881c217157532a68a0e2b9836a50088f95c3ccb65c3573b3439bc15c3ce8e6768e855b5c57e5b548671d28865442c3a2442428f19a828d5b6c57a59e56d72929bed5b2cae678d54bb15c94b95b0c1c22aa866287956bb2928dc55abc1ce76a56ab1b581ce50256a343c88a95a7c1ce2b98366039a0715a1c3da18b565f2448aa620d564303a83620739b5118cc2c218c84da584c6be094560f2238a9a32b9c21580dbca03a81ce0d9a0f66559a721cc825557ccb8a73581e6709803665f8e41577cfba75655db0709e9d573c08608c55cb2238ca234098dd55eccaa55e55832a783725604e8338d8e81570cae650d55bb01f855e17483fa113559f22c8882563ca0e82f558307086726e1557f0ef844955dccaa55d557b19b80860708aae6755577220808e77c556f19081c22ab807a6f54dfb38581c22ab867255b8e822f397aa38d859237e4ca722c88823299b951a6c56e1a6556f19c940d557cc9a2888eb1554c6660708aae0db9b85545c1c22ab9b853c0c8b22208a0e3c055070708aa219a83726e154ff01f9639533ca1a78554c32df8a562de54bf22ca101526c8b2220808e2324d1b3468ae23b7422f314822d00ac74600a548318d814e1f3840621584c61c798a951bca1a22c88822a69969514c1c22a88662706543f2009891509d80a04da01d4fad73a0708aaa18f9bd54f2c51233994ad4f0c66270452cf15492cd4efc74a07385d94edc9f67b152cf35e92cd4ecdb364f2a1fe3a3497f276852a25f490b2b2890912fcc42409902e53e91c212f53af310902640b94fa4709b054e9e17e00653a315c9cd5465c3f2530422f465822d25fde1e0c8949525dc9fe0c997e90acc97e25d82b14d9c3fa19595d14d6d4ea77e53530ea855e6b8472f54f89460608ac60b69779174c5d21cb85d91adc6b63a9533b443911246e9072590531f3108e2a7bc531b0eaa131465cbfe30191954c1c57206186760db93054c2c3f280c53075fd95d12adcab620d52fb0d287e27fb52e328e80ee6ca52d73289b194b0ca3a15b9a894a5c13215581a54a1c67274946af28889120509d7a1ab51eb33f91e949dc56a1a6526f1f38406720518b17685d618f859945ac9e682851673ef8b7d456cf46692510b1589ae1440c9ee23a508b0e385d941ec0e64e64d073419e0941aca8e314926d061c0020618912006505b3f790d64cb4ef3312a0953b4cd162f8442b0e4842a50f4ecb40aa1713b1c6fe1694e7f3d9830a72a4e732a189ce3148d423db9285386cf967a04df30d28861374c0c64da4c7b31e852636b4dbb2c293c135dcbc22f18ecd34cc37273f4d2b1b5826932ec55257c4c7f4c18ef108bcc5208b45f73d085f530dce2e270c79617b495724c8c02235491b51885ed231c3e2806489b37c876a56748933379dbd219c36a219488b1d98df9212c1c677847bb1d282511dccb5624e87211d5cf5a399473b036836686f472735184fa51547233988bf636746cb3108d3e6e99a411aac5561aa42a74ef82a51a9ca863138f7614886a5) (ReplayFast.packedGroup 6 0x6645a7f381942a2aba21d121c48630883d215a98cd4ccce066fe448738184862988e8d342cade28c8d0a3849a7d36fc3724cc93fa3bf8dbe5e65c3b381942a6025287381928570bce0619b9d2553fc40253f535f01f8a3a4d789667395c273848aae19c8fa671257973428af65e546b319886b1706cc86705c8762a69c216f1c7626f1448322d88761205c130f485d9703c57201f845d702dbae07095063318eff2b789120dc9cda01e8a3608d8b7201480560768b3a3bf8efa30e5c030219e896fdc11e5625a531d181ce6945bef22d88762a68a2602088f9573c66a5735bb70208a2e750553b07086620db99565849c326e1856629783d254e46b367186b166ccd6e15498cd632ca9a6d64e6b28c8d022448e695b6c07e5b64a4715f812e0d2808229181a5628ca025d857af286807a04d98ae0dc98a1327cc9e6484493288813601e8d6a103855673986ae5eb84921334e472868d6a22e8b8a322840230e9bb666c8e461588b1e3e692e663256330228aaa58c58af286807a04d837262b9d556cece323e39b3a2255a172889a156fac56a34d85b221081e937cc57e37c5be328694922a69bd637195f61378cce21a994d6f7ca2215fa0f958bca1a3f29bdd46dd49202091b6296962d6f7cc8a83a5bd75248a1237555af3f28a1a15f837a75b960a26e8a5668450873dd89ce421951939ace6a858821a56ba085662c07a28e998a011a01d5c8c07a06d835603a97216edc086194a10611685620f55bb32aa9b9d6ebc08a22d887674c5b7702185767355b730fe9639644cd022238dfe3268be228c99121269cad39ac0863288d022449b7228c9cae04083aa1588e6a5689b756eacaaa20d5ba73448d6e3f08dc91ddc8b61dd5b433229b416e0cc8a22d8a2a4cf44433ef9d2628c84413c1cece3b78f066eb5b7b3a782510acc82a43690de53e95b20ac98196cbcdf63eb99915f4c8766cb50870c097d11c3c4ee1c390856dac6fa0585acf2ab888e37f89122b78a360dc925a2dc8f922ce81da729969a25980ee39b9acd18ccd8e3908b3a1fd86314eaca362238a9a4ea9df96d8c6fa0c4a1396d7c3063f9429b3188f660a6582335098216d4c796207519754786824655b37334975564cc36a64c5ae353a8aa66b855c722c80825715b1f0fc814e6c75b2f53a8aa66cb5b333e599e1636c55e6365b171958e7a8109c7d4e6ca360dc80ee15793995eacaae1a0808607696165a68a7629b83465ea561315c9b1525dca8a25d555b37a91cd2dac07e5564abb37f888e5479af22ab86823a1940e6e480862e28f9239381e20fe97062ae9a2a2da81022f69cad513cd8e2cb8e4e1fd82d613696127f8421b151821950ec07e28d80ea0d9943a69c944d688c572688573719d80862e28dfe5478aae50396766af8e4e735884e5c0421b02183f204c9736574821a56a5b2f28b80416cac08e45d805a5745a230219a216c7cd8a3c24caf32b88b2285933d6c6caaa6d65b1719d836e70c5b0f22d8c9628b933d6c1caa66d65b033348dee44b5aef32484021a09b31187c7ce18746bf19681e22ab83763f194d65fe8b76678803e2ce8d8e1f482c249b86221af84d94eacbc62f093aa6f281d56bac37a595598f2bd998d6b9cd166b35ae322c962d6b2cc8e6e5560328d96014cecc524ce4e7301b8e7123bc06623b4e5b01a8e5905cc9ee05c44bb31084b9634c9de6345ac71489b1d5e2c06e836510321b910100acb8a00a541b22b941902bc0ae5e2442b14284291b2cf3e1b2534f0f8934d1bcca8a1bc5ab7073a1456accc527f05a0f0c59fa15cbc9fa5cb59b721b9a0d258ca8e25855bb32a99b54cfc08e4cf45cb31795b902ac0aa1724dfb3df8df92adc9122ad490b3d889094c1c0aa4c148c731588c53b0c9f63b0472731287250f0cb220f04a0b0ca8a090fbcc5a0fb5aa70c99be143acf5e43a5a87320a0ad5acc0965ac59f72449c4509fc18609f592f2a899f55b0ca326a154bb02a94b94d6c0ae5b0532b2a7992d2accab24d651eb29291e91aaca221aa4b3328693291ceca4a1ce41ab03781a9225cc82225487b21e8b3107aca9e07a483724488356a7c32286d5a8b2bf9bb12baca322ba5a7b0259c79698cb8a716584b0079849614c9666145a570619ed5671cafa6715a5303f9bf15bbcc625bb5a4b1499725665c87622d9995512dca65125a370db867e70c5a2f01e94dd68ad51e6ba573b2bf8fa65ce56bb3ef96b932dc57632d9df5688c67657480526625a0f3358c5e2ef5a0b2aba09967ecb7229b93f967dcae60d7977967bcfb22b89331678c65a3a059df1969c1566ce10666c8f9a39159db3ef8a9e39e59d735c8f8e75b59d301e8aae06d835608d96e201496722cd59cf1a0a106673845d62cc57a021868232d8aae62ca106673d70e0148a7a585560b5828b7d661cb8e100808650b8682843998566fc8ba69859b715d867a3f09ae22f69d9566bc682639d51e63958af2a881b66db8ae60d782365de81e23ef86851abc556)) (q (ReplayFast.packedGroup 6 0x12a84ae04193be3848a5e4918d263a88d6a179924a3cb87b238786121868e56657998251a923247f8a8e76c47b335a800610488ba5e38c3a4818db67e1993248c45e71f58e3e62644c313d88ba31a83de721906241d90a646885e617c87ae1ec8e1e481924a2ca814a35f84c22719ebe49189ca224923d171d75e17191fe18d921a0f79c8641c906240a90a608382021798a822a383060bb87b248c9202481924a2b9943132ec7460018d86053840e13285367c1840a70d84d61669206486924a1de975e38991fe17b80660bba19642d415b8048a920564abf2a482ee396422721b89f62a193264bc9192335852a52b42237168cba48291fa48a92160e6902247f8abe001822622e92322a79d066519226488806e14897263778dee491932a2b8822255a4abf30f8c6231b923e48988ae2af8a1223d422740891fe485800622e8aae45f93f2089806e6b292254fcc00622e89f614a852248f922258c9b8a6cb9226480924621ba04e0328ace33a9373447903d089c39a10f972641c8dde37b9042491a04e089920145fcc3e31b9b964895023485839a0198fd2408922622b934a48c8322080902641b843e318923e284917d4d2c8ae563502301992160e6886e31b89ee4dc843e2a29072419923240aa202491932a0b682013f4c39a137852a148850e48f92224838d6a50a8fc23729bd63758d0e48989ca286924621b8c6e48ca2022a291064c94cbb716920a47e922a76d922631b93f23f491fe408852a14884f648f9222484942a3f08cb9408c9ee01b8e06422902248c508b0c88a8a3964fd348a800676d922627b8c6e01b88ba3818b9207086722ab95166078a7e71282da48c8ac63ca908a48f8cd614a8db2645990a46780ca453953e4808b4e05b9b8a6038b0a0459d463f4508b3818aae19c9c4a3ca82da0709bfa7099c3a22592222c1921a49285221e5828a42293494fcdc5a47e922a0019db622e8e062e49dba47f81c219c8aae545981e29f9c4a0b692322938f2a3e98f8e3f09c3a2c1924a488921a0cb85224818b164fc5dbb47e9db648989ee21b9dba28692326a78a8a409910e4c95dbb47e922627b806e381923e293852a408ca9e5ab97f648092220ed902285c5db700188ba2a98c8e45f89026e589ca2698a12283806200f91fe48f923230e832214a8e32080924a4098f4a69a58976259205222ca0e23e41c707183ae19b888944fcc6244f5dab0e58fe571fd51e71f88ae2a980a67a6401b00080195bbc39a5bb5d7f50a9d7d769c24a4815bbb2bd9bb9767cbaa2375d8f0d392056a3ca9e6a35d8b14494a5739c09e7395d4b08d9d4a09155c35709205761de0e4815d7f3f0926175ec32a3da8f1175ccafe0d580da68641532c881520ce87ee7725d5738c8f966cf55e32a78fc675543470d19205061ca2271f8d6a2448186578589f288857e62743c307783c175bc57e85d89be4b25d6b2858c1954cc0920d59531756c33e4815d577128a6a2879a91753c88622b8a1645f556b37d95691cfdc7e19e873e30c9cb12c9cb26481526338e864e6cf4e1b38c8e19474c6fa169490b0d09205187c90a4749459102c40a1875207498800248159ff15299fd752c65a07d5d4302688ae2218a9a23e55e350ba0ce06a95e2322563b0269c91009c57a0279c7e000868282d963a00983fe07d8aae5855d3f2838c19726c8ae7265cc70289c916a0d51e6a05cc3318839a3d994a5702ccda73155b703695b523fc09671f8a1622b888655888fd5ccc09e06f800208d973273054bb15c94ba19d801e57f58e719e9c0d587c65638e961e639490722e94ea2a9890626995e9576ce165764dbf70281c236f5d3b19f8fc60dd999229e9b85154c55270d57570e6975574cc35265d5d2f28494925055c8713d9c8574ac3da30e44431108be1746c06a23a5c6b2ed9c695f4d7d26b88915707c7d20d09c1d719ca4a7195d1748b890e48a5d1328d83722dc5d070228a0e53a9415674c8ba10086820219e6a2258b35320c07a04d88ba7188a226858d6a3209516069819a5eb856e67481114b2ca1a4b24447158844607a8d356facfbe3719bea3754e831938e8132fcaa632f5cff05084cd73ecc620e694a55a3ca2235c813e5a3517b21d917973dca323ef8b8173aca6a2dd5ce71a08245733ca7229e803132fccbe76d5cc70e7917148edc7e48e507f034907d69bcc6a69b8e7572fc76a72ac5620e98d0e78c5c9b2849ec9725c3a684d5c8f0fd978158bcd6a58b5c870f796454a8c64a4a85c8319d809e08c5c7f0618b8d71ec0920db84d15f2cdce5f28dd571cca8e7fa5c6b2e994a55d3c0920d5974d719c34e0685c6304d9c5d646cf4a35398194f5d3d66465c5f35a8a222715a173208d6a68553973188e664e591ba2eb93d1716cb922e35c574ef874a210829d62eca2215f8dd5322cc8a62e5c533849dc1641c36241e53332a49bfd121c6663818fc24cc942a1219905711c35e81c4dbf2b78a3201e8dbd1acca5e1ac5bfb3818fc2) (ReplayFast.packedGroup 6 0x47e922a001816e4908c8e0e29222148847a48c89f617191fe58c808a48f89063358c623de921a36c919e53e9042436a04e5239202184d6e248145c70ca85220198202409901a403906e53e90a6591913e0f6923e35a95ea30e921a3878e32130c5ee1e5924911ec522323800622b9d0628391fe50580660c78036080902640693f61708c2235a8e7a48f8f2a27e9a690e2cc8e00188ae0e292327418a0e3f191fe6a38e7a2db926201982da0d48e322c2921a481924a1ed95250e2c00611e91fe019832213086660809216409901e0e68fd241b93ce0e244c301991f632c8f2a48f8c6214a935511ecc8e19f9b8a02299926599d564808f2a481924a102cb16683416f48a800647e920a22b8c6a05b9222102923227d847a47f9632022923e335852a3db8db2467919241090968139ff6480921612bc662668447b4828c6a48a91fa0198322080901e40b93ce4709ff648585c62ed839611e9c72483856a48f440b48291fa48a816e48888ae2e4840a47f806612b923e35a8fca5bd9be26f5884220e921615a9c1112bd1fa019922a0018cd614a84ae653838e0e5847a485920e14d87464849bda17584c21639219102cc6a00188ae51496320dd921648f977a0e68dea335852a27e8f2a5b9416f31a800622b85221029232283816e018806674b941647f923e3078cd627e8f7279a8db2481919253e82fa42590da63c9ff6178d21a4fa921505bca0e148800622b816e409909a436947e7fd91fe485963202293ea48f94164868f723079e6a1b4920505bc52231a800622b906e53e843e2eb816e47f963248f89fa475416f40388ae0c7820205b901a04593f61708d6a48f8f7264245c328398a627192062c284cf2c782ae1e89249102c52231a800622b8f76133840a41b9ac210e923e0f68d6a58c8c8647f8c3a3879fc5102c522409903e42690da51fa04e7fd9e5647f9202485808a10244cf3dd89f61488c6a00188ae018806674b91fe48f8cd636c919e46494fa4109096436a04e7fd9e564809216102d6e24fa92061e49219088dc5a088924248291fa48a800622e840a48884ce018806601b861247f922653e96326e58aaa23e90da48f8c1e26a8a0e79a94de48c92067d29219133d20a148924200188ba31a84ce48f8cd627e8f725298db269a8bb6467919243691ba1708e66395953e4c5921a2a08e1e38983b610e924a48083da1788d7e30e9e5620a8cc648c82da2838b1e5a244cf148800622e8d6a133902642690da7fd921651f91fe07085c258c921a489886e27b861a48c8aa27148a1a5f192464818f5e1b4c2fa404461b1488c6a18645c3409947e47f909a7fd9216436852231a93ea18f922621b89ee1709232186d8a22a18bb61b445c30708aa27149b86491835e80f9201133cd6a148800622e8c6a403906e443843e10e8bb62ee839a0f69216133921a170922658c8c8628491fe30e88f60c782023878a825f045c31488c6a27b815a44097620ed91fe2a0923248081c218f835e6e144cf1488c6a41b843e0e5920e10e83da2ee8bb64038d6a00188ba7219212053853e13584ce1de846611b921e104924a20092060be85c23879f42321922627b8abe5d883b647f92324808f9a64b45c314885ee42d90aa42e90a640a90c247090ce08086923959e5647f86e23ca923264b9201104ce263d185ee46a8e55102d22a001920a31a91fa10485c64858dea7fd909a423906e53e90a618485c25c9843648384de14a84f60f6923e4848d6a053855210284d64929f7a486461300188ba31a8062019806e47f92262aa963223e923e2728a0e335852a36c85e73db9231171c00622e920a31a85c648c89f61798062019806e47f92261988aaa58c99a248f9202335852a3db98e281345e748285c648c89f631a85e648f8cd614a8f6e52945e748285c648c89f600188ba31a8b9217991fe0709632489886e2a19326441930e71ba04e49192023848fb66a2990234383d1179cd6a31a8a8e083902640b906e443936e10f910225884de48992463ed9bd5171c00622e8c6a51491fe01984ae48f8d6a2868fca5f192060bb8202409906e443843e1379bd6489886e27b933112bc06631a8cd614a89fa52993da3d58f3e48992461f29249104d22a00188ba31a91fa0e38bb62eb8bba0e5839a48392161d18cba48484f612b847a15a923e27e85c648c945247f815a13092264868a9a283863610488fa010803a00d8c1630489c65e3862e2c292061de82ee54945c727e84f631a82263db922636c91924c5946a721921a4fa9c7247f44af00188ba018806601b91fe489945219881c258c8aaa48c85da48f99a227d8e12480924612ac0ca6c8447b47e922a0e38396483839a4858cba48487462eb8bb62e485c618490724779c864868636163921e11e84aa12b81064ef8e124918d263a88d6a179924a3a58f2e3ab8aca48c8fca219461356c91fa48a80060e3839a4858396483874632e921217184f62ed8c6a2e484c24868636163847a)))) (q (q (q (ReplayFast.packedGroup 6 0x48f8cd614b8f7236c919e53e953e43698f248694de19481166db817a0329201124caa2021840250b8e4619a910a6db845a48392020e38cf24bf434f0c7806a124416f47e802a04d9c5a01f99be287854248a86d210488ba21b8b8648f8cd631786ee53c89c634e8d7e1ed82da0d392064889212140879a36994fa436816e72d9241214d11240a88ea23588aa43f8ff608280751edc19a06980c2137855e3698112467825a44489462b18b722de8a822a78fce2358eaa22a8ada44e90f51bbc13601f99be2878b0a2c78b22488924a481816e3d387a249086ee06984de1518db2484919e35395b247982ae38982f248694de47f46ef0b683720ab91fe4148a9258d46d327289ea27b91fa48f854301f813622e9c6235a857a3228b5e069441356691fa27b886e1b492061048b0a26f89ba56691fa58b840248f854247f808619d94525f5993e6db92461ed8f56490454301a82ee0809026406900e4fd976e0ab92121de9e75104c86e1b4841248144932a497e9104d62e21b959a47e841247f923e31782ee01a84020809026407900e443930e5db88ea12492122a4836a1508d8605392d21f09242480921e5fd80ca09a86ee485441356691fa58b808619d83762a882466db8a6e07084125f5977a3ca87b748f924248092164918cd60328ad637a871668991d91b4d59a47e962e10088ba2c882be47f806a0d4841248f92427f38491104c67a3f18a9e10445670799d31124cc5e23a8a822a492423f1867a104dcea71242bf0219e69098c08e506416f5478a9e58781ee54199ad00adc5a00a816d08cc7a2412402b00188ba2e4920a48a802a5f4889e489886e08c923e33589ea09891fe01c82be488841248c8a8a4b79bfd104c0065f4922631b8a1e5fd8a9e0de92b67ae9a92485941249292022b1839a49183d33cc8dee1c5a0a50afc07231b8136149897648c8a1e2a782be48182f2080902653e9a6a3698f4e34e9d3649242bf28785262c897c60d38b7234e8ae636992023b2919d098d7d248989ea3358c6e21b88ba04d807a537921a098922214983d248c8f7a0af86d236c43d314995820dc932a485975649142bf3de85c5098c07a5f4922631b886e6e2955264f867e6cb9202485923265992460e692061c59b020ba826108cd7d2489922a22e9c6235a9a1650a8b0a57a9222486823247f8c8212482da0cf9212481996e5529b5508ccb0a02b92061e487b102bcb0a2c8968e48c924a2798f520c9a12900ad22a001920a22e924202b922621b841208c91fe056a01227289ea279901a407923e48c90a64f38d6a0de92b65f19ff64929206485802a18d921a1ed9f7508cc4120af80ae489924248a800648288ba04d8b9201e836e509995648f8cc648685ea48586626e18a5e5dd986e0f49d5e159874626988521de823117ac39a37a9ff666d90a108cd452198923208c8a863db805230e8e1e84f85ed104c0ae489924248a800648288ba04d922217a923221989ea48f9c622c28b1e2c8924a48187a2104921a1ec9a2e47f441348a85ea48c88ba7188b224818b1e49287a22878c6a389841217b8dea42d921640a982a80491fd219c006482922a49080ae489922217a923228782be21b8b922278c6a04d815a47f807a53783725e18aa24fe921a6e1819a13781da1a180c24819c5260a8792491923e33a8f5e6c8982e4808706210d69e48345eb21b8c6a22e81362798f7605691fe01e94de48685ea48f8cd614985c652b86d3481919280a90ae65b921117ac07a04d94de4868a8622e9c622c285c24819e6a5a383da49285ea38990ba4709869170cf760c09e4e3329b550afd22a02b922621b9242001920a0af922217092322798f762a1815a4df91fe0709215170d20a490800602b92260af922248a88ba170923e7188b0a2c78b2249292061e886d247f87b301c9f391b4c1c25eb45c3287922621b92424828d9a27a8cc605691fe07098710afca6229b922a21b81360af9232287837a5de8fca48f89ea05691fe01e81b675742bf21b89e62a1815a47f9426070923e4858f6e4df40af00180ae29d8a6257140af00188ba2858136020941630489c6307805e48a91b648f8cd6482924231a8b9202b85c248c89f23db82be36c84de13e985e48442bf2c2919e464902a45490967fd92164d691fe2a3a00e30a820a2d1920648082da2b182be65645c348a8cd6285808231a81365658a9a2c7837a55184de15995c64929d5e484920e21a8f3e64c8d4e0e58fba368924671b918d02bc00622e8a1604d80825058c122718b0a307923e490922a48292221498f7217091fe2aa94de79a95c648692062998a721e485c648c80ae5178b1e0dc925a614984a4929b863f38e261a1985647985d64628eda3539eda48445c714989f263a9f49170cb0a170923227c9aa5170d8a62c7920649282f21e89cb64fb85c111ecb9250a97c90e2d2463cb9249088c9fa36c990a467914e54f9dad05bdc5a2e4822221a8a5a29d889e2998a7222b920a) (ReplayFast.packedGroup 6 0x1cb80ce49a46ef1b483d221486b614a8cd6182806e31b89ee21b80ae006800220485421bb92522a78fc664c927a497839a0329b5d204c3d214a9c5a02b801a00081be64f9b2e19f929a4ab96ee3d8927a5298e067b08811214c3d21828c6e21b9c5a02b801a0008b9235a8fc250a88522279b2e6fe999237792ae49e8cea0e697ee16a489f31b886727b886e02b8002150d2524a68a8a15048532448a1a6fa460b71680ae00687b622b9c7e2218aa63239eea726860a1ad47b702b80024a3460b0f489fa3359c5a02b801a00086d2318852a1bb860a37d8fae494928e49e80662218aa63239cfa4d28e7a4a68e323d292b11bbc3d271680ae00097f638186660749ec2494929a49a80660c880ce76a46d302b8002499460b02b8002499925249e92ae31880660e68dee5c943d371680ae00680021739d4e685860a287837a5788a9e3f197f65bf977a4ca867a7ae8ac619786b60f4928d1adc0ae00092a50f4c86e02b80023358c5e49e92b24ab9266497839a0f4465f006891202b80024a4460b02b801a24480024a49c5a02b801a173a1ea6859d4e00092a6494928e4a689ea2a2886e18292666ff80724b7460b0009d4e4a3a1ea494867a025857263095b60e9925e49a80d252245cf02b8002493401b00680af7c780ad102cb2e1e883836b692050afcade244807a7369d1228d80ee512426328e856e34480ee4b09bca067812e0e041ef59e920505bca3a03b961902bdd1600adc5a00a922a02b922655888ae001840202382624cf9d2e48c89ca28589a626a923e47e8c3a66f8cd61028a5a29d81ee130816e17392422a38c5a47f8db20af94de46794fa481921a41090da0bfa04e4049202488867666845cf5588006098923222b808e74b923e13084024cf89a628591fa26a99be07b8c3a1028a7221a8e1e272890638c921a49285ce488832a1e58919173c08e5588cbe19e9c2a49196521568aca484920e64691a646344c33de8f6e3d292224908e1a492416f33599be3b09202173860a47f84c238e92423168fe205b44c31309219182c4020af99a25379b86481922248682da08c924a38c924231698ea40445cf387860a48684c247f868219a92426669215130ce1e0c8820a58a9026406902e53e90a64708daa17b98063bb9242111ce3249241ef137852e141845e488921219d81ed102ccd64cf89a6272808e45d95226e592422a091fe3168f6e05b94fa36c84de14b8506117922248481ef191978207b416f0c89026082412b701924902bc16e48a802a716840a48880ae47f812a2a08a864908006021840268a838e6bb84de1a0951e22e82be48183022798b3e21b844648f8cd63178f7a36c96e64678dde56c8e8638c8e3a492a17a48644476bb808622e8b9235a998667497a64dd9a7d04adc5a00188ba10080ae47f82be48189e608c924a04a8a523878e3238f92424868c6661a8792623412b716800622e84020af920627982324928d7e0c0886e23384262e1923e3358c5e3de812a47e841e137851a6bb920e490885202a91be5ff9215107cdb2510919e01d91123fc96a2235412b3de8b3e059852e2938db2467915254f8b527378b0a1078a0902bc3262a29c5a00189e621b8b8602b923e3358c5e15091fa04d807e0828f7a279902640b910e53e936e2358db2367827a22a851a140920243f90fa4838ffe461971604a8d620cc97de48140af2a2800610088ba279886e35a942e30e8e1e02b91fa6a785424068c66429924257a8e32130921902bc40222e942e35a8c3a07e813601f94fe71899be18280ae07b440b00188ba2798b3e21b8b92102923e35a942e6d191fe11191fa01f9c6262e96823e78b35111ca8a0019a9e150901e2e68ba231993ce4908cb611185aa485440b001840222e89e62cf886e2338d9a3358c5e10292422a18f6e17391fa2938ec2150920247f81b602186760af835a6e197fa29593de042855a7a295fe61792160e3921237a85065b945cf3db8a863178cd62e488ce227886e01f857219791fe173867648595fe37a838e445465f01f81363db8a863178cd62798b3e21b88ce07e8ac2197921637a9c7246e91be45891520e78c2a4839d62480465f15c807e3db8a863178cd610089e621b865e7a29c0e57f920e304838e4b4921213b94ae5b9919e37891524918c2a6039201150c322150440b3178006100886e54798e647e840222e89e6386924a3d2849210291fe2a2854301a97e9102c2be6e292061029201124c3160c892026e291fd111c3a21ad416f48c816e00144133d1924905bd22a00a9c5a104816e488886e1b484924908542547840222e8b9247f831e01a947e40987b648f8d6a2868fbe1bb8dc61118dd51edccd6317852e53e990a3698f4e34e967249246ef47f831e54788ba35a8a1a3ef97c657a8dd607b84de66f811681745432a7840222e8b9202186826bb9a2a137838e607956a6619216491923e3179b35124c6d221b8c660d38e5210088ba47f808679a92060be8492)) (q (ReplayFast.packedGroup 6 0x72486b6335888622b800a0008c624a28526004870e01985ce7538a164aa88fa3dc8a822a6929a0c989f21a3401300280ae000928a1498c623359c5a006888622b9d3e3068aaa7ba929a2728a1626989a230594ea3de924e4aa8db2467919253e9042425946a436a04e7fd9e56497927a1de980e3f592ae3c88de218792b23ba8e55003c396762400b0d0865e09286d231a80ae000801e1c382261ed8222018800a003809a49380121ad8cd6028929a0a5902642682027fd82ee0c1927a48196ca497429702b8002197834209286d231a801e1c382261ed8222026924e00486b633580a24a6852a27e806200694fa69a88923cf92ae1f292b1028ca8e3db80a1004c0ae000865e08987b6088809a493800e0028012018801a71688ae09286d20d0801e1c38d6a2848c867b2952a2a08a562a6820e4a6901e40b83224c393ce4dba1528139ff64ab925e49e8fb67159bd5089c65e007870e02b801a09286d20d0800221b815a27a89ee27986b617386ee4a64223197824a1b48342007870e71680ae006800222b888672486b6088925e08988fa2858a0e493929a019852a2a38f6e4ed42272a08a9a4a68f6e27c830e6818c29088c65e02b9c5a0069c921ad8cd622188ae007870e0d0824a1b48c6a00097524a68a8e3db937e49e80a21738a16036836223e8a5668740a3019852a0c88221007dc5a02b801a02886b60079cc61ed401f02b8002114924e06f865e09286d20d0806e089929a2a19102441930e4f3a04e7fd925e49e835a198829652a9ab6295801e68742971d2801200285da29a9a1d089c0ae0008452493865e27b886e02886b60068a1a0dd97d62a88fca4b292ae64b8b822c88cea4978ac648180ca44982e20a540a302b8002114924e00681be197834209286d231a8cd627e852a02887b621b822617a929a49e83765f58aa252a92ae0028de23d596e60e588521d19bf212a925d028c0ae0008452493865e09286d214a89fa3359c5a006834231a9d3e2aa80a24a68f6e36c919e4649042425a04e7fd925e12b9279114c65e09286d20d09c5a02b801a71e885211486b61349d6a1ed44d3144839633c8c6a000886e17a89ea49e866207c929a3db93ca5b9919e37892ae383925e2b380d2251445319780ae0069c7a2148cf20249c5a000963a6278a2215f86ee1ed920674095b64a6886e030925e2798ace0ba91260a5d04609b424b0d0801a02b8002716824a173809613494ba494424b1979c5a02b801a0d0800222e824a1c382961ad8d6a15d962e4a68a8e0c8820a40b936e25892ae3ed9bd61ed8c6639642970a5865e092870e22e9c5a02b801a0d0800233589fa31684521ed888602995222048a824a683223db868f2578db1114c342316865e27e870e21b8a9201a9fce23a4297197824a1c388ba71680ae00683420008c3e3058c1250b8c961ad87b633589fa21b8a9201a8abe51092063ca8f3e65c92b1092c8ba1979c5a02b801a0d089120008b9206f86767a1809e79f929a21489f633c80ce1a38c3e3058c1e50b8c961ad8d2e1ed8f6e21b8a864468ec22b18aca49792ae0d699a21d69c82297829677b8eda1ae824a1b184511a3c65e71680ae79f88520338cf20009e864a689f6027867606f88ba0d09a0249c89061ad8c5a3db8db2467918e410953e8139a3249792066689e5e2aa8a5e1ed868e21b889e49e49071979c5a02b9e7e2148cf2027801a0d0800215d9dc672497da0e387b649e886e3198dea5fb9eb122ec0ae0009c5a22e925219d809e79f885214784ea1ad927250b99fd22ec4de1979c5a02b801a0d0800222e86b635a962e4a689f62a38322082902640b910e4dba1524ab8fb66f587b621b8c6674648bb0d080ae00084de71688ba197801a27e8c5a141851e49c885236183f672395e6481806202982ee1ed820221b8a925f348bb137865e71680ae00683420008c3e304942e32586b61ed89fa141886e2a4806a23a92724439c8e40992060bb82050d0c34202b80024aa470f02b800249444d31979c5a02b801a23f87b6319886e025857256d9a7a000886658b9142287837a1ad95561348cd6030870e214489f37a9c091c3d27a497927237a839e1c348672a48c6602b80024a6927a497830e37a948a08280c2034901e40b88524c391c20e9893e1d59c721b592ae79686b5204c8ae5588a0e7b3473f4a892051cbca8e0c38b491bbc37a75b434302b801a24480020d09291189c2da56f460b2a797e1114c62607d43d302b801a29c8dde54887b621b806e45c81820e380c2733434371680ae00086ee547867a0f481be2ab809e739823e0d081f64e0884e62f43d318283d202b8002114806a494445302b9c5a00686ee1cf86b6547867a182886e0f488122a78fc664c9a8207a872e3a38c3229a84525de88520b6839e5cb97f64af8ad64ae485302b800249a481331788651cbc60a02b9c5a00686ee1cf86b63178cd619e951e0f489ee21b80022a78fc66a08e8e30c8dde631845244b84de) (ReplayFast.packedGroup 6 0x4aa81be002928a31b886e07c93fa09192ae33a8de23d7813e07d863e49e839a5fb9ff504fccea0dc801a28780ae2a8800a000928a04f8b225d3819a2dc925e0378ac61c288520e5a0a5091c3720068a1e02b81f22a8800267b8ae21ad8b7217a8b22211927900bc0ae006800200b92ae091929a0dc9329091c0ae000801a00b92ae2ab81be002928a31b89e60918672196927a49f839a0fd9d4a04f833e49795320368afe5d384de0a7847628886d61d088521ad9282088877e33c982d0cfc31a0cf43f70b68356497833f1be993a24f424771680ae37d8aae06f800a000928a091990e712833e4978fa63df92062b386b64ac8cd61498b165b3402f00280ae000928a31b886e33a83f607c929a279802d0fdc67249e839a37b86fe5fb85a100bc00a02b80024a2929a3da8aca33a8eaa716801a2ab81be244823e091990e0b6833e4978b0648181f61c2893e38e90464db91e22d38eba3ad8b0a2c58dde37b8e924ac8a7e49e8d7e3c9802e1838999043c6d200787b6018800a71680ae0068912000928a0fd925206f802617389ee11492aa319847a4ab84d24978312032861e214810e33c92fe14580e21c0838e0e7903e00c9cce49e900e4208a5a0a3866a176817a122823e1cd8592045846618592824de860e11a8c121369271187c0ca00280ae000928a0c49c5a00681be0e9855e1ad8cd614b8f7236c919e410826a1b586fa49e8e12773455f50b856234398f6115a13676586520f692723ca8f8249f96c638992b1134c0ae1348cd633c86b672f8851134c00a02b80024a284d249e8dea2bf8c6627b81be21b855e4289eb216988521b5847672a835e1ad929a14b8f722a1952e52b455f37a80ae4688bbe0e788521da9caa1ad852e47544d30eb866a384884911ec01e1ed80ae00084524aa8c6627b83f6494801a002928a21b806233a8de23d7847a4a68aa212b925e2b9835e64b9b6e12a866a2dc927a28686fe1ad85a614b9f2636c44af03284222b5937112acaa22c88b5e5cc447b3d78de200787b631989ee2a1832a2b2991e2d5445300787b627b80ae71680020fd925206f800a4a2886e0188aae54786825859ce60b681aa1ad9a0a6ce99fe4ab92b249c83fe3ef929a107925e0cb920607d82327e19c3a53d904e49e838e234a201107caca27ba04e0329a2640f43ff68292ae54786826ce92b23ce8aae69f9b3e71298be49e8c32377927e1bf9a2a0e393d506ac68271680ae2ab89ee00280024a2886e31781aa3ca8f4e1b041ab00280ae000928a14b8cd671681be2ab9ce6585868236c919e41081aa07d9e660cb929a813925d06ad51e38e94f66af838e37796e5009c0ae716801a000925206f800a4a286d221b81aa4aa8aae54786825859ce607c833e4a6802607d89e61ad8e3a0ff94f63358c5e0889abe631838e377996906ac16602b8002494800a4a286d221b8b8631981aa1ad8cd627a8f7211488521468db210791922a190964a681f219a9eb249e445300280ae000928a0069c5a0e9855e03795fe54c946619a925e0dc927a4a68dea1be8a8609e9cee16941ab00280ae000928a0069c5a35a942e15e8a228339532375925e3ca84520e9874e06a98f64ab82da19a8de21c2893e4e19279114ccce00280ae000928a21b801a2448b922148d3603499ee4a68a86279827a2b397e50fddc5a02b801a00280024a2801e1ed80622448b9201a85ce02886b635a942e15e8a2283396b237582964aa8c662a4834234d8fb23e0929a4ac89e66a982322c2920604f9c5d0d0c57a3758f2a000874e06a92ae0b68de259382090a5c57a0069c5a35a942e2888dd600280ae000928a2449a8611e8f8e4a698264ac8a8a2798232089c13e48140a300280ae000928a71680a24aa951e089851a14088527259271089c0ae000801a716800a4a2822227a8c5e3358db2467919253e902a454909643682260a592b20ae929a0d0982e20a86d60b6830a49781ca2b99c9d0d0c77a1e5879e49f92720ff9cf10aec3267f24297716951e00280ae000928a21b8e320928f923df929a4ab83262a29cde60f424b6cf866e49e8e7a3778df60ae85a5089ca822a7820a0c99299088cf2a3de8f663d3929a4ab92b22879d21028c9ea3178cd600280ae000928a21b9c5a0068b863dc8a92028802229982223678db234e84de1468502519885249c82da0fd814273f84d60829826119846e1de9026406902e287928244390be4db91c24a688d61a786927938c7222a86e63b990f64558e99088c002467919240a946a08291ce55682da0c28de249e925e68692ad028ca9200280ae000928a3dc89ea3178cd60888db246480a251a81d25569279088c00a02b80024a2801a146850221492720e99dda037814200c98260748a1e21940a3000919e464902a51a820a556830a49e8972497401f018800a71680ae006800222b888672486b6335801e1b49c7e23f956217395227ba89fa2a0870e4a292aa14b831e3dc8c5a1a3401f01880ae716801a))) (q (q (ReplayFast.packedGroup 6 0x928a0078fbe0cf824637d88524a7809f0e5907e49740331978926247801217380ae006800a000928a007994e49e81d271492ae3788f5e5ba8396214969e00c925e0f1870d004c65e71680ae006800200489ee27e89f61ed86b64a688ae2218a9a57d40130fd865e71680ae006800a000928a007809e1b4852202992aa31a81aa49e8012074870e0809ac6409838e2ee8396403906e05688520ed96461ed925e0f688ae1d780f21ad8d6a2848c8654a8c3a17585da17f868903ccf7269a401302b8002197801e02786d2002928a14880a64aa81aa49e8c6a06f80121ed886e186929a2a880f24ab9c522b8802207d86b63358f7236c800e467885254f9c460ed925d03cc0ae000865e02786d2002928a00780121ed886e02992aa186929a06f852206a927a31a8cea37884ae5ba925e0e58ae621480f271141f700680ae000865e02786d2002928a00780121ed886e02992aa186929a2868aa206f852206a927a31a83f60088a6629c81f62eb83962149c4649784ae4ab8fb2343975907dc5223f9843e032906e49790da6ef41ab31a839a37a9725004c65e71680ae0069cc600486b5029dc5a02b801a02981aa1ed88ae2218c8e7ba41ab71680ae0298aae06f800a000928a197809e1b485220fd801e31b81aa1ad8cd607d927a19c8e067128f2a36c919e54f83b67a5925e21483ba11241f71978cd600280ae000928a02786d214883f6007801a73e978a3ca8f7a032929a64b925d06ac65e02786d231b80a600280ae000928a14883f6716801e06a929a072925e07d909a42c824a49e839a5e2972616780ce37b86d6214973a4ab424b50a8aae19c8e0670e9b3a3a1927e4ac8e1e27041f731b9c5a02b8aae06f800a000928a14883f6197801e403906e7a588525dc927a19c8e060ee9c3a17441cb81381c74c483b506ac0a6197809e1b483f600280ae000928a00692863ef927a64b978a032925d029c00a02b80024a2865e02786d214883f60599c5a006801e1c38202409901a407900e4fd81820ed8936250925e02986b650a81c61ed80ba31b8e5a1508a820f481a9071caa672641ab2a78a1a3ef8ae66768b822db8e3a0ce8b0a49f9b5648140a702b8002002928a197809e1b4852200783f6080902640383b649781ca06080ce21480c253e9a6a44f8f2a3d98f4e4a692ae4ac8a9e2b98df61da8af250d9d66095409f0fd865e71680ae006800a000928a06a8c3e2e68b962e78ba207d86b602987b631992aa07192522ab809e1a09a0a0ffa14267f92ae3ca92b249c84ae0d341c71979c5a02b801a02987b60fd800a000928a0078202409901e40b900e4c393ce4db85aa49e83a64a68a8a8139d7a49781c64ab40a70299c9107dc0ae00680023178c5a1ed9c7e4aa41ab0fd865e71680ae006800a000928a00781aa1ed88ae221881255880a67ba929a724870e50886b506ac3f61979c5a02b800a000928a0078b8621b81f64aa951e0928fde4bc947e23a88de4948a8222a809e1a090f206a91361ad8a9668283fe85099fe4ab8f2a4ac9272107834f13f879e497882a4fb834d092c0ae00081f64aa865e402903a414824a027834e06a925e1ada04e0e99299092d1924029c5a02b800207d92aa547865e21b83f6002928a007870e15082022a7901e4f383a61ad8cd614b8db23ca8f4e10582490e9dc5a54783f6197801e0068d6a2868fbe37584de1589e96214434f71680ae072951e19780022ab809e1a09ce606a9b6e0cb86b64a6920622599fe4ac9f8649c41f7197886e0fd80ae006800a000928a007834e494809e07d900a40e90d60e9925e13492ae37898a24a68aa20d7992e2b99b6e12a8b7219a8a1a49e86b614ba0590e9c0ae02783f61979c5a006800a000928a00783b6038842214b88524ab86b60e9855d07dc0ae000800a4a2865e716886e0d3925202781be00792f242588ea2a08a864a68452497846649e83ae19a95fe08f9e6613781f60ed937a405942e46898461ad446737a91d1114c0ae027865e00280024a284d21199b6d0fdc65e71680ae006800a000928a0078b860b6832a0c782fa0c4929a494920649781be0fd9d3e2a88b2264b8ae61ed8f2a2dc886e28686b6335852e3178db2510919e4649112425a11a22a90f244d8a9611486d202784d279984674ab866a3788ec649e44531978cd602b80020079ff649e800e21480f281c43f771680ae27289ee30687b50cfc01a7168d6a2448b9250a96b9091c56e4ba40330dc8a1e02481be03783ba00c8a5a29981f35d08b71043ca862798f7623a92f609e401f018800a71680ae006800200787b60438c6e01c806e4a29252173802e4aa813e4a68a862798f764df927a03592ae3849d72497831a2b3827a452914642b946a4c3986a09c86d607c870221441f306f80020ee85da462863e49f996e38992724ac8d86050853a1fc94b1035cf762798a8631b886e2e18cea3788aca39d9a6e46e91be443911e45488d609e88aa3fe80d504fc0ae000802e) (ReplayFast.packedGroup 3 0x4f870e07c82da0d98202521925d037c0a602b800219780121739c5a006963a1ed89e64a68926248892a002928a2958aa22988a9e1c392aa804902640790824c393ce7fd927a037925e03683665a7829e21486d661040df0c2826d029c0ae000865e00485ce716801a58e87b6279929a35a892a272800a4a2801e1b48096322873a06180263ec925e0b6a08a88c403319780ae00485ce716801a58e87b631b8002279929a272800a4a280a64aa8032137850a13c885249c80de05094f234c9c662c28b1e1c392064ac87a21ec40a719780ae00485ce716801a58e87b631b800a)) (q (ReplayFast.packedGroup 2 0x89e64a6891e24a89ca002928a50097662df8ae2137856e3ef92ae21492aa37883966d9414302b800219780121739c5a006963a1ed89e64a6892224a800a4a2801e0b6837209b91ca1c3402303780a602b800219780121739c5a006963a1ed89e64a6892224a89ca00780160088a66) (ReplayFast.packedGroup 1 0x8c012173865e71680ae006800258e87b6279929a0088366050925d008c01a03780a6008803226b89b619780ae00485ce716963a1ed8c6e)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(2,50645582),(3,605507100068644314698248),(4,26516497),(6,54053454),(7,13576477193),(8,32372990542),(9,1339842462533286121496),(10,14252346755662),(11,1177283047035990074233385),(39,737926980236969896071688),(40,799419778491296475550233),(42,6380282540532359),(43,34654798),(45,8774743991339161),(53,302803794558806580737102352),(56,19525067356689),(60,2008123822422218091024904),(61,2308133641986000928),(62,19251268432401),(67,572367325229937703795208),(74,2365676969121783548030),(78,10068167994654751),(79,1063946251447118589104681),(84,7930733796343453),(86,2183301348602171929),(91,8494579524393617),(92,2007966573892718418992136),(101,600756991374752036704776),(106,4264256816042504),(107,5912987108861293073),(110,158763964637281649298020786214),(113,2630104896054236553736),(114,896110953125538701832),(122,17419508761272),(123,4060570128153120286),(124,1064565498936452110948488),(134,2115852126688492462727),(136,4492878376226579009),(137,27821153822),(139,605580977080853975814664),(140,4475092876689951),(147,2008188386096635434770952),(151,4512343261998623),(152,583761949475271034173460615),(153,5120493555747666449),(157,605580795597590702080031),(158,3248936218924258984477),(159,8777500836600513),(163,8597448950106265),(165,1178095136437456870871577),(166,6633704476878078505),(169,18768747052558),(172,310019653627071682612051999),(174,19254491775513),(175,2300680490776596390535),(179,310057367923590479913189917),(207,2328783833439775541838),(208,78360109558928786389614533398540313),(209,30241272350),(223,2309471473699405855),(224,7824007877692958),(226,17488604627577),(237,2510201059575124468232),(240,7930733259472537),(243,310057460265713898866630688),(251,6633705028250279472),(258,615194029899162921570435647),(260,17472497709633),(266,2093298691316404744),(272,603199542682142994012145833),(273,17144362109054),(280,1037750218603015184589005320),(281,10845115233102365),(288,8776813102076551),(289,1178096256257629630058628),(292,4492385107545702929),(300,17418434216605),(302,1182775345861042146864),(303,2594077650453576849968),(304,4187479675494523489),(307,1352676097312127096995871),(340,4602166953740422286),(345,4061063882699775111),(368,1117778725953197075999),(369,310019635235004948166758943),(370,6633281436824919597),(371,19353869328),(372,4401999692061558932),(376,7082591023819828),(377,15410913407601),(381,1173551621561829569032),(386,8777707265819320),(388,3896644558445940254),(390,293037903472322690939101704),(393,9020486826359329),(396,82585198966438985605825760844655758),(407,26516556),(422,4620181425809611409),(425,1117886917691211797009),(426,9023791438847633),(427,2226567810478902677636),(428,1078704729581015667126916),(429,32241666638),(431,158125138470617128492669721195143),(434,2292093698875365936),(436,22575094824),(439,233654028484174310393176477425672),(444,3027142943856100135449),(451,20427611160),(456,910851229991243375611523152),(457,6633810030262246953),(459,3248937063969547368985),(463,4618489546106024478),(469,6777820215117131829),(476,122252659950961732218139394936183328),(477,8777501102150279),(492,1695926394152042009),(493,26870062152),(494,13288275012251),(525,16592186481353),(528,7928943055538220),(532,23111965740),(542,8601578973270692),(543,137997218305303948604891337740001800),(546,4060853740966086792),(550,8918788083112605),(561,10421662054634001),(562,8493685634861192),(571,1876598142008832529),(572,3248936218924258986528),(575,14251953824389),(578,25946305054),(597,1550035754889331517463113),(600,6345474649944764945),(607,852369443322706173494571537),(620,2308556680696184861),(655,2510146875641705800200),(656,2143973554874438984327),(657,8493272234009223),(684,8776675663123079),(685,8495200686412441),(686,2300752865029446241924),(698,8918237788084896),(699,8989158844756151),(713,34284617246),(716,8988607071493808),(720,4602590410016125111),(729,9024755793223327),(730,4060465746491545735),(781,21320110473783),(798,3396510735975716258345),(799,7444458927820422206),(802,4620181838395167377),(807,8495198269420167),(809,8776673246130823),(811,8071473162166919),(816,605507100067199196356640),(827,3396240343597460783657),(833,9023791438846633),(834,4566138230554335925),(838,4620604462913124525),(842,19541706947084),(861,9024618897984220),(878,539701115156606912404134920),(879,1173281547545786297164423),(884,2510200917462307846673),(892,4620178740509490833),(894,8989434390604441),(902,8989157231526569),(918,960818673121354592785),(922,583790505557973810442210948),(924,572450444368760884711953),(927,5769013343582960153),(928,4620675177265595063),(940,4602589858648924367),(944,4510277247973905),(948,4566243783396919460),(956,6633281576681374249),(957,83238682773752849927650311103388807),(959,1097723683819868214338183),(960,4133228613634175623),(961,2365749485700200118465),(962,4602058786866547854),(963,2594076804307569883673),(1019,4453222692039971336),(1046,5066309964716335133),(1050,2183372886384071193),(1054,4348800300165177991),(1057,572478132499889239917087),(1058,1876915630288941585),(1082,4406377432777269),(1098,5606281978257360908),(1110,6777890583862882369),(1111,4565856544306059916),(1113,4494080154269753504),(1114,310057367923731767157360672),(1118,8776879136148616),(1125,8772957281526407),(1133,8493685634835079),(1146,8918238327296657),(1153,80926),(1166,117862),(1176,9024341603615415),(1179,4294230235500321927),(1181,4620181425809621677),(1189,4348800437600981127),(1197,8987504736567968),(1200,8493544427823751),(1203,4348766492199817863),(1205,8495195175080583),(1206,8601235784828965),(1208,4349541372750275207),(1209,8989431167561936),(1214,4602445815093739153),(1217,8071334649475729),(1218,4132100510400712839),(1222,4187409724580630663),(1223,6777678927736373815),(1226,17419506917024),(1230,3036799507533387551240),(1235,1182721302664035458601),(1236,4187410343055925895),(1238,13838566371985),(1239,4349611741762888327),(1241,4493655049400291463),(1250,4620604462911816365),(1251,4620604462913127085),(1253,310057488116115282031825416),(1254,4060464372104110727),(1256,8070508673573511),(1257,68684),(1258,1083500883321584257142404),(1259,2594077650453576851504),(1260,80960060993454591267823548418297991),(1263,8598274392279197),(1264,15762711730841),(1266,3396384634292394023465),(1274,13837224194695),(1289,8493684549296775),(1294,603109623666951276142600839),(1295,4602057618635439751),(1299,21649048244359946272931181392632175205511),(1300,15487833813639),(1302,6633704477285456432),(1307,8495200686936711),(1312,2364919025110102400647),(1318,8495198269428359),(1325,8776674989650580),(1327,8072710926455431),(1328,17622443335840),(1331,2365533030960596103375),(1345,7928944668254855),(1349,17135485137543),(1358,2106628579139944517252),(1360,4060534878824112776),(1364,8774195842720391),(1367,4602590409612697233),(1370,8918788351570104),(1371,8773508647953031),(1373,8776673246139015),(1374,4493654911020511879),(1375,4403583126244506260),(1376,8776394865975943),(1383,8776675663647367),(1387,8495200686932625),(1390,4494080427128345223),(1392,9024752977000990),(1393,7614076332089991),(1394,16592183585449),(1395,3266563304790239367),(1398,8072712669981337),(1399,8917413151474357),(1404,1173263099990959534194311),(1408,2078958568583033327751),(1409,8495200686932655),(1410,1211152785504124945653920),(1411,8072710658019975),(1412,7226081860199047),(1415,1178013245485570412842628),(1422,8495335708369541),(1424,14113444280977),(1431,17143556315849),(1441,8668436978543655),(1450,8069889929853501),(1451,8600477714442909),(1456,8494923121777309),(1461,8495820643336849),(1462,4349400840880857735),(1475,2301023645681345195177),(1480,3898442536047682183),(1485,8776671358694023),(1501,3915927729229613204),(1509,17418427925173),(1513,17135483301000),(1514,308828470548364772052989712519),(1515,583766690432613646774636164),(1516,3248882739299039068189),(1519,2337483518251960182929),(1521,4295357650462916231),(1524,33472979591),(1525,17416280965785),(1533,17142213083829),(1534,12665898737287),(1538,4494186189630303925),(1544,605507009150710712649736),(1569,2143954799604807309956),(1573,3321028506625314846),(1578,5336244948413204488),(1579,298888545501498188180482231940),(1580,4494080490737050247),(1586,8143079536415367),(1588,2027077563410848149414408),(1590,279074293856422317279930555012),(1593,4493761288771019399),(1599,1090343150447122214447),(1601,4348801676299543175),(1603,7612489867272840),(1604,8777500838959789),(1608,8178538920620679),(1609,8071473162171015),(1611,17622439377561),(1612,9022690182398621),(1613,4060536668220891783),(1617,8776398366126727),(1621,13287461036679),(1625,6803249577660551),(1633,2300969141646689373828),(1634,4348696124658623111),(1635,8917410869774476),(1637,8776810416648839),(1639,5138614954653163568),(1640,7613111967494792),(1641,2272432786502936244871),(1643,2300787308053670465156),(1644,4620181426077532847),(1649,14113442183833),(1651,603185292463693062711087239),(1653,4602449120752410288),(1654,8777846453817569),(1655,4493197650413040276),(1656,4620675177265589913),(1659,17418433147537),(1661,7930597156921991),(1662,1064583945677295066882696),(1672,8070506790331015),(1674,8772544564900488),(1677,4492811311660737159),(1682,1071950446955312990216),(1684,7930597164276381),(1685,68196),(1688,17141940198601),(1695,17625669528217),(1696,17144226349737),(1697,4494080566986887825),(1703,19254491755025),(1705,4263987449463321),(1708,4264394523431432),(1713,3663646975603217),(1715,308801822233941615077094395524),(1720,17138985542279),(1721,612870866101658654312845444),(1722,4060465747296850055),(1723,8776806515946119),(1729,8776810550874759),(1731,8141704467391111),(1733,162573078858612128062212511986345),(1734,8141773186871943),(1735,8986265764319879),(1738,2300752019988060131975),(1739,17419508482713),(1740,4602449325162065561),(1744,8777501102146217),(1748,5769119858775060016),(1752,293094692188530854349257233),(1754,273737656526894382060683293),(1756,4347956563634622599),(1757,4349540549458735751),(1758,17557489531035),(1760,8495335439946375),(1769,1178096274377581254500013),(1770,16592183595673),(1771,4169257410384704135),(1772,16588961297031),(1773,7226630274884231),(1774,8916517111556756),(1777,4620604461699918509),(1783,8988607066768017),(1787,8143079402185351),(1789,1696455117776892433),(1792,4168129100992819847),(1797,15973171434119),(1798,8495338125365895),(1799,6803180858454670),(1803,17143555254953),(1809,2079228256245340514444),(1814,117861),(1818,605544083628784281997832),(1820,6777679135241191961),(1840,302766080262675017018397192),(1853,4494080154001316512),(1854,605507099961644466328072),(1860,4061065742566896273),(1866,8671741968485415),(1870,4493728309737501319),(1872,4169256860897321605),(1875,8776810685080197),(1877,8989157231526584),(1878,21649236510),(1882,8141841902150277),(1884,8914105476129413),(1887,17143556833975),(1889,4060853810480888350),(1891,30241268254),(1895,3027233263652020980744),(1897,25139951134)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59595de3ca8fa22289212491924a0f88ce206e41d731088a627480722a49181050d22e245800601291fa0de8a362e2923a350802e4908c4201f873615c93a2595922607b921a48488a6050404b48b8b8a48e8d42001802e4908c42245804a482873648988a6075818e47f9fce06b418f2e2923a2a886760dd808606341d72e2923a018806a47f8aa219d8376063c5d64c29702484921a050c3ea1eb8225012d22e2788b8a48e8d42310891614a804a019806e47f9226514837672292163ca8fba3e88dae491924a4648de6388876d012c52a109922e27881662e2923a3508c4236689162b79ab2486818e47f819607681de05095de18d92460128f563909686471414308884262e2923a3108d9a2458ade22392160508f2a3d59c8a4918cc6382938a6b9414348b923a3508d9a60891c60e483da0f8920e48485360cf404b07682223e887d62c983ae218885a0a8814201285861d482521a88831065c11e0bba05d063d23a2a894520dd81e2535864a6e1808a00f81b648987be48088a63908fa20d08b7604782e236e402f2458ade2238b8a48e922e37f8fc612d9c422ac8a9e87b920a47e922609f8c5601b89d6229923e350852a1ed8bce2f0802e6c48e1e604921a3a0924a3638196483a1f24918f325af83da0f892121f38536218833a0b6818d065cb8a48e84b648289162ac92263159c4247e806e48f852a604921a48b8d4222989d63f18dfe2b78196485839207591fe1af92120f896b610c41d7245922e07e81d66089aaa3cc9245065cb8a48e95de51493be49191fe480871a3388f320c1999e868402f3f1867e193866647f921a0758196432836a49290722dd802e56c8b0a04793e51edce7a3a38e1e19385bf60492190fcc5be0f2422b07583b219b93b1086c07e2448b8a15183f204c821a57495aa22f822a28b95651dac40602984d51d3cfaa6c581e90aac2f60aa409f04d809e076814612b474727f8d4614097191d0daba1ab473b2a88f011cdd562705470f28783722c78f9253046ef3db96f91b9c1b618446d331d9c6a4e546c72a986c26e789151b0c91225b88b2284802a23d888248d46bb3e499e11add51e2a78e891a7cb8e37f99da7498656393469315e8f8e1a4a07e245469328899d51a3c40232498e51a2cf724b1465f2e48b8e292942e3598f9a375461f1489771186cc5a2788d9d11ac13e06f82222cb41f72a78a1e7638469006c01a07d422738a986107ddd5a07d814608980d9185c14a2869165159c56648141530549205183dc1e48145ff4be920517ad7aa48145d76599205173d6da48145a337c920515bd44e481455f6ed9205150d9de48144d3291920512bd97648144ab5f19205122d5f2481447b50f92050f0c3c248144772d9920511ad6d248144538499205112e02a48144237f99205107c7c648144176b792050ffdfd248143f77c1920506cc1b248143d378d92050f1d41e48143bb69992050ebd94a48143a777a92050e1d97e481435379a92050d3d816481434b69c92050d0d432481433f6d392050ced696481433372992050a8d87a48142570a882550cbd87e48142d762992050b4d89248142cb5df92050b1d68248142c30a883850a5c7da481424b1fb9205091c33248142230d4920507dc7fe48141e71f99205077c7d248141db0799205074c2c648141bf0b59205061c2a22ce414b2c89205051cb2a48141430b2920504fc2c2481412f0a89405043c32e48140df0529205036c2d248140d7200920502bc1da48140a71fd9205028c146481409f0d29205026c12e48140974ff9205024c30a1be934100cc33a481402f50d9205009ca1e5a2402301b8619007c7e2481401b0779205005cbb25464013286a0a9002c00a71680ae0068002197801e4a280121738022005929a00987b622b88860269d4e23f963a2859d6a23e92aa1b486b61c38a8214980f20c999b9009c0ae00080164a6802200485ce197800a4a2801e21b802631b8032494809200b92aa035a11e04392ae49e9d7249740330c98a8a7d64027197886e02b8002005929a0088012173800a4a2801e1b480a202586b600982960ae8a8a69d92a9005c012173865e71680ae00680022448b922879d421ed80161ad8d6a00c86d2025942e8338c8a6a180263ec92aa34d8c662a4834100cc01a716865e00586b635a80ae00485ce2879d421ed886e008800a000928a0078c6e037870e05692aa50a8fbe0cf8dc64ca8d0e0d9809e21440171979c5a02b801a00485ce2879d421ed886e008800a000928a0078cd602980a214980de1c38032056925e4aa80da2b98a9e08881f273e801656140df1979c5a02b801a00485ce2879d421ed809204f40a300485ce19780ae1b480960288025029c65e71680ae00680121738a1e75087b600083720d9870e49780321b480960284033197886e008801217380ae006800a000928a007815a149a1724aa90260889a69008c012173865e71680ae006800227280221ad89ea27c87b67509299) (ReplayFast.packedGroup 6 0x48b923e293858a65e8d1e467896a54f80c263542c306d81c248092161be882e72e90da0e394fa116997a50b923d06ec3fa021865257481e25a691fa2e2923a245888e488922e37f81ba2ab9b922ae951e3a18e8e68a96166bc92020b0923238d8bda29b920e04089de49280e225a8d562c390323709122162811615b40b72e2923a245888e48b802e48880060da92266ea8aaa691960e558923e01692325d2852e2768f7a0ca8952637921611a92426e480b648085870e384731be9cb911ac52e48b8d422458e2a84e966e1be8dde6e392010dac5de00180862e2923a245888e48b802e48888ce22989d622f836a4908c4e38a846a48c8ade2a88e6a576923e4858d4214b966e3dc997a37796be53e9b8e0f683ea4369202484979e0ee446b38a8c4e27588a60ca8f762a194c62638b1245b83da0fa83c70ee92110dad22e2758b8a48e89162238dfe2ab9b921a0951e480970e5039af248f8f2a4838d42311852e36b970a038433f7eba0490cecb12170428f0c68f6a2b48272411930e4db90d22d3882609fcb0a2c4877a0e041930c9a009057c8de3698e7e33e404b278833d00bd22e2e2800648e802e48c804a47f827e198828e486995607881924fa91fa48988be057920a0ce890a07785d65fe813e00f84ae18883c62cb8efa16387ba1cf433b48b9f967138369057c1e265580864c299c205785d50a3c1c23858662177833a48283b20a39536502433b2e2923a4f0920e11c833a198891648b83e611a91fa4d6836e554998a70c9226490923e13788a631586ed11acb8a48e891648b89de04782fe7e5850e415905240390ae05ea04a03192426e492010cec1c2198890a02b85d654594d2573806249091fa4828c52143981109fd2322e2923a245922e09f921a11c833a47e9aae4c1807a484841a4828d5e0f8846a42d90ba56c843202680ae175805e19f88a24908c5243944332c481264f8433b10c833a482867602185d50cec43248b89de11c8b8a48e89160f9846a42c90ba41b910e53e833a175867e4908c521618c0e22992266ea923e14a9391161cb8a48e8c52245922e2fe8d4248f9baa4898a867c0433b022803e48988a631588c680190e648484de34e833911ccb8a48e8e1e38b8e2a49292423e58dfe2ab96dd11acb8a48e83e681285f24908e1e38b8aae19f9b123e5924910ccb8a48e922e7e5905242b843248283e617c8c022fd847110ccb8a48e973619d8086490930a80583ea484427f48c8b8a48e922e65581e219291fa277819209f9f96415905e403910e53e936e10c920a5cd80866dd9242735923e3db84de65e443348b8b120bf811e2778b8a48e89160da92266ea8aaa6e6808a48f823e4808d4214a8a7a29b97b279c8dae491920e3ca93890dad22e2c482fe2e2923a2298a0648f9f0268e8a86490427f19281e224285d607797fa00fa02618b860e03685961a88b2e3be873d064d95647e864a2fb8be611c85d602280864898c56482404b48b802e48c89162238b8a48e8006012920a064923e340984e5728ca215d91fa277836a4908dfe3f0867a597827e72c81ba37292262a08e1e34e806a6a78472409901a44390a62398bf217c921a0fe936607681de2bba06a00d846a21586a2165436b0c8922e27789162a3a00a409902e443936e06b9d92489924a28a8f9e6be419348b804a482802e48c8b8a48e80062768d4206491fa0c8836a4908f6e2a38c4255c921a0ff92260cfc8a60cf43ff0238b8a48e8c423db9cd6137930236b436b48b819247e8b8a48e8d4200b9232276804a4828916223800637f867a54781ba11c833e4898aa66ca917647d8e8659d884e01380562cb84ae393433f3118a8a01a99e66a741bb22888a645d9225064d22e012920a00b92322e2923a001891601f93a248681420bd8b12064924219e97d24c292264848a8a0499589064c2f67c6414301f809a0ff404b48b802e48c8b8a48e8006245804a48f89da312814248981924908f6e2a381ba47e808228b82164eb820a803830e089c55e480421713e8512075d2125ca920d06ec52a019822d064d22e2e2923a00b9232012923e2768c4a0509226245888e0018dfe5f48aa653a9a6247e895214a80662f887b60e38f2a608414348b88a601c8a8a7db404b48b802e48c8b8a48e8006245804a49091ee597827e47e92262a08a0201a88a67429a9d012c916340888e2e2923a48b8a8e41a8c524898a2a20d94922958a5e2f8896a0e380c201291fa01989de0c882163f9964a2fa404b2458a2a2a3922e697857e134920225690368038b123ca97f2491402f2e2923a48b80062458ade00b9242012923e6c28d026f98fca4958a324829cae47f922631480c222980722a4a012409901a407910e42993ce7c0a04a47e921a69781925969a125b592022f1920e3c192461c6a23280e82de48581de18d85a1012d22e001802e4908b8a48e89163108d4201291fa28d837a67d965a47f920e050920a14481d648980824ea8a9a722949e)) (q (ReplayFast.packedGroup 6 0x48f895269892424eb8191024c6f64d0407748b805a47f8916223802e488800601f807648c8326024922602c97d228b804e490963e2a38f764838192406901e40b93f64c3936e4cd80b648080ea1579ca27ca879a48440b7223870209a8ad2030998e491409348b805a47f802e488807648c8326001807e2e2923a2338a8a27388be02492423dd8c4e6a995722c481a1024c9162238dfe5479af248380b648080be485866e5aa809102fc9166bc920e48b89ce2a283262e2923a1bd82ba409901e40b94fa4f3936e1679e060e3924a5698be21a49212333923e0598c4673440b7245888e6bc920e0c9870202492160ae901e4c393ce09c859e2b4838e3b49245024d22e27383262e2923a24595ca48f8d423de8c46146951101dc00601f805a47f8916223802e4888b8a2b7873648980764908dfe2a7951e50e822a87b407701f8b8a48e8916223922e2a48c4e01d9216572960248f92022748f720c2820a55c93ae48684de0fe863a57440772e2923a01d92463d78de61bfa1ce02f407728d888e34591ea6639bca48f80ee4808f72483851a024405b2e2923a245888e48b802e488800602d807648c8aa20dc805a482821a2ae87365c0921249092264868d5e31388a638a98fd016c9162238ade57692167368f2a6f4920201e8b8a48e922210981d66b39242314805a489816248f99ee3e692465e49249058c6fa2458a3648b8d422748c7a84e91920b990960cca03a03b920d016c07a245888e2b795da1099ace48592220759bd248086fa7368f2a2a89d1228d83722e29baa29092ee2f0804e016805625a95aa5a680ee1a1920e160839218c9cba0b98b2501dc00602d807a2e2923a245888e48b802e48880764899baa2aa92ee28b923e5c880565d289da48095620c6920a07582c101dc00602d807a2e2923a245888e48b802e48888ce22989ce22f8162482821a4848d5e05980764908dfe2ab9b9262c951e480923e6bc9abe0c68f7a3118dae4838e1e46494fa1c0913243688260fa879a068d21a02683a501dc916482921201d816714084e648f92e24834077484920a48b89ce2e2923a229816607e8b92245890e01d923e34095ca28e857a3289a4e4859ad648086fa0a3924501dcc4e2a18f7646c874621c80763fd90ed058d22e27388ce00180b601e8b8a48e8916223802e488842631581d606e923e3508f7a3bc91924c5946a058920e34781a24908cc62a18c720558c0637792da10b41a33de807a0758dfe6e492020c695121b586fa0409216070a191058d22e2e2923a48f8d42245922201e81d6315888e11f81a24909b92480831a1c08161068cb8a48e922248b923e3bc94fa436919251a90ae4c58f7a245807a0758c5610988ce22f89ce3948a8631ca04a3318156301921a377842e539838e48485822f894da2548966756809a06841bb245800648b802e48880b601e81d6273888e3408a3a06e9bca49092022a1831a0ee920e1c085b64cb8ac6437896a41080c209a43bb01e994205b92c24848ac651c9d59075c50a13c85264839212650923d06ec9166e4920237f842601e888e48b8d0228e8c9a2f8810206e92460a3850a13c81d506ecaf63e9816e69f83c9040c6fa1c092160ef920d02dcb8a48e922e00b9222001891647e81ba02d920a04092320ee9baa4898c5601b846a4909b9210a920111ac06e31588a61488f762a1933a7c0442b1488b8a48e8dfe2ab8c9a10a8f2a5038e7a1968e1e16f442b2458d0237f888e3268be20e3832a06e922e10a92462bd8fa66f09a7e1b59cba485442b0ca870a2b4827240f9046403936e61d43bb47e92320ca852206e8b8a48e8916223922e48f8f7a3bc919e54f95b27e583ba4898a4e229806e39c919a63492420309b9266392022b492450eec0ae2aa808a0b0836b1b992010b0c08a48b8ef246490ae3128d420b092425e99b6a48542c384ea04a1be85e1040d22e47e802e48881ba02d920a1488b8a48e891622380062b78aa25769216040923e35082c201b92262ac9c224908bc66e39b6248042c32e2923a312922e35089162238aa214881ba0b092026e49b8e4908dde3dc85b90b0cb8a48e8c4a48b8d42245888e2b795da4858aa214881ba0c486fa544a13a3ca8f663d39242491924a37f8d163b386ba3a48e9e486921e0f9877e1a5843a4c590c5040c9162238ade57692162a891fa06e80b64828b8a48e802e4888d022ad8a3272b92260308c5601b82c24909b9264481010b0c2c20b683122ba920249196c2379842a48342c3148a0d60608392401920e4c396c2553920106ec91648b89e227589de48f92262ad923102dd22e001802e47e80b648681ba49083fa021865257484de078969a0b68b8a48e9222245836a48c8aa21cd823e22f82c239a8f7248f436b0fe808619495d213781e25a682da2e2923a245888e488922e3dd82c208f8a822958a5e2aa922622f99c204595d604383ba480836a34095ca3288be216192150dacf762cf84de47e8b8a48e8916) (ReplayFast.packedGroup 6 0x238a8e245922e409902e443936e024814247e832260040930bd9e2501dc02e0169242012920a2e380062459b824898092406902e4fd936e3fa8075024d22e00b923600592220018916023da9e47ea00e050407748b802e48d805a490804a4828b8e24580066e092260059222273942e2a3807626289820aa814247e83227648b524928f2a084407748b89166e09226005922215d89ce3198a8e5da9efe01891fa4e0935e050921a10c9211005c9ce3198a8e6a98192260902640b910e4708016235405b001802e48d8b8e48b804a4828402245951e6c192262a289ce016902640b910e4db807648f9b424888326781924a38c8d663e38a5263388a215e976a01a91f901dc05a40b936e40994fa48b9b0648989ce2a284c23178076488868e38691fa492832278040770c997b678192c62d4920e49292122c485323608479016db064899a9e47e868e0ae9221012c02e48d8b8e00189160129222016923e01d8a822a28a8e489924221d88b65f494ea24091fa01883227e2852a318922e276808e245407700b923648b805a48f8c62276804a488800601d92423db937e48580b2409902e024910e47092266ff8bb271c40b3245820e08280660c391fa5909201024cf6e318891648b902640b900e53e936e470897e71c91fa2e98a2e020821625e407700b923648b8b8e016923e31889da0129222001891601d922621d8aa622d97d253a890247e806214a83220819026023d00e53e9e1e67c89964919ef687c920d01dc0727da8c6248b89da245910e53e976a23889862ea9ef6367920e3d8a1f2491405b00b923601292221098b8e001891601680764909d7e3f0942a1b1848648699b24899216484807231b839a0f7944501dc05a245922e01d922632188b64e78a2a47e941601989de0c8803600f820e409902e403936e7d89d924848552492407731a891648b89ce804815a407902e2ec8bba4f391c216a8e664858f5a5e59245012c02e48d922e2e380062458326012923e016820a409902e41b910e4db91c201d924231a8e762ed8bb26b191fa4e7922601c88e101dc326001942a1b1922601c89ce31b976a2389e062288bba492843638c8d6674a405b2458a8a2a392261dd9241012c32600b923648b8b8e001891614989da3de8ebe2a28a8e489924222d94ea5cf917900bc00648b8b8a00b922248e805a47f804a4828076024923e023922602c92320c98ef22a3919e490902a5f4820201991f902cc08e48985262e2923a3128a82245888e48b8ab22899c224908bc22f18f7272b80c202c920e03b91fa019831e837947d02cc5262a080b201981fe47e9bca480870253b408f1498b8a48e8c4a48b8d422a0891622388a62a280722a489d248c924237f80b63338d1e3458da6483924646791921c1902a425a17280e808e48040b737f80721498b8a48e8c4a22380b248380b6480a1724098fde44394fa435815d02dcdfe2b7888e5ab889a03f9216491896a3d986fe28d95120c791f902ccade02c92025ab92161bd839276898a902cc30a1c0a23203080c625a8a3647e409301d8a82012805a47f89162238d0220d92262a28a9248c924237f9d2632699122f883f287b407748b802e488805a47f804a4828b8a48e8916223800601d91fa02492262298c5601c820e409901e443930e1bc88e648c89ca2748ade48f816e340920e6f29cae48080c20c29fd5024c00600b922201691fe012920a01d91fa2e2923a24597d228b808249081d6314809248f8f7202c919e40a820a0c282f208940b32e2923a245888e48b8ef225e92323339bca72b920203080ee0c2920e08287026bf409324580820758a2e47f888e34092560989bca48c920e48081921c0905901dcb8a48e891648b8066148947e409902e41b910e53e91c201d92260249242314843e23b838e3019f923978f72377887a48f40932e2923a245922e2ac965e48c8ef248f40772298c567c0404b48b805a47f8b8a48e8916223802e488800601d91fa0c7804a48c873648988a6275806a0248206409910e06b88e64908c3e3118dfe48f8d02110409348b807647e805a47f8006245804a48c8736489806a2758b8a223802e4888a822a4924237f951e6bc920e14580fa06580924078f2a4c38e8e39e80e21958e4e5709201024c5160c780fa4078fde4c390d6038882e48086f6023d6ae485404b01691fe00b922201d91fa0c78916223808e0128a8a2a392264909562698965e37f895248f9af22f898de14b920e0e380f6485408f245888e3ca8f763de8f6a490923e4918d02572965e2bd99aa6f09216489838e1b59d0e6a7404b48b807647e89de01691fe00b92220c78b8a48e8916223808e489804a6a7806a48f902640b8ca2443936e06b8b52490899237fa05e6bc8516483408f48b807647e89de01691fe2e2923a245888e00b92220019562023809248383aa6bca1323778dfe2979212490883613f815648f409348b89de0c78b8a48e89162238516024921657298de))) (q (q (ReplayFast.packedGroup 6 0x7369231011c07a0e685262ab891648b805a5c1921a02f8526016807a3de804672e82361be81b6480405b0dc835648c92023de8471005d23624599964898aae48b8016485805a01e99ae4828c6e0e681d602c80b60dc835675692324808b121bea06e72e909e3ca95b262f9b5648640b70e6807a2ab891648b970648680b602fd2326f48a3602f920102dcaae01e97064868916075804608d8a7a06d92021be9cba3ca8f521118e79011c91601e81d648b804602b95aa1e49f2a41493f642b90ce65b948e484855648f40b301e8aae24582da02482363bf80ae0c09231024c2da2ab891648b8a6e06d92020c686fa48ca06e7369cf60af909a3ca923e48394fa3368979016d21648d891666592262ab91fa01682da0ca83120be923248080ae2b79cf606d923e08d8096317852e018920a024839a6e397262528dee16c9245016d23647e921624599964898aae48b804a48280861009aee1a0998611684de48f83d614c849a127921217a8d521e682b23ca8f4e04a404b2758c6e148806e0e697725c990722ec911254f9e3e23740172ab922e5458672381980a0b69c4a3a1921a3ca8e1e38c924a1e585ee42d90a656c90ce7ca882a75684de47e9aee1489209003c02e48d922e2e38006245801648c8ade01292422a78482489805a48f8c5e003920a54780b248880b647e8a3601f943a5879202486830a02f9216381866e59f9c4a55a920e3ca8b0249140bf1bea06e427904256c826a030813a0cc40b72748c5e01a80fa0c7852e409a05e44394fa265898a7678da502cc02e48d922e01292422e3801648c89160018482489805a48f800e482951e2748c5e2a7868e19e8fc66a097f6755860a47e956a4988e1e485924a377806a491921a3528cd23cc8d9e467919240a909642b8202169862617b400f01c922e2748c5e2a789162b7800e4889c425fd91fa485852a065839a0d0843e5c9924a41d8ba63529cc9003d22e2748a9e245852600391fa03e831e2309025003cc5e01c80921498ade28d800e4ee8b6e71282da7638b0a08087b2409879241b921a5dc8642485400f1498f2a3ea9a6a49190263349cc285c800e485884248040933778e06485839a692405b00b8b8e24580060059232012924212092262a78ade6e88a3273d8fbe4888b6e2c2805a47e9d8e0618d666728c8a155920a484879a1ec405b00b92362e3922e012924200592322a789166e892222b79cf60b68006120922603e902640793ce016894e482405b70b8dda485920e0e79e19012d22e00b923600592322e38006245804a48f8a3201691fa70692262758092482840250b806a319922e2758a92245820e409901e40b910e4f391c27bf88e22288bb22ee8e6639785aa38792162948d0a0e240932a48c6a804815a40b8bb22ee91c26b193da39992221438f2a6a5920d016d22e00b9236012923e245801648c8ade2e380066fb9a5a48992222a48c66016920a01ca012409910e238886a2ee816e4f68077142920d016d22e00b923600592322458b8e0019a5a4888a3215e935e173865e48482f249281262c69589012c02e48d801648c8b8e001891601291fa6fb9226245805a01d920a1498512488965a483407724584de598920248b89d22a48a36316807e07b82de0829026406901e53e93f64c39f2a01d8b6a7289222023c68a484407724584de598920248b80c203b826a483880a17292226ba9211016ca92316891648b805a0188072482840201d9026082808e03a92020c282de0509221023ca362da83320bc922101dd22e2748c5a245910e53e9eee49280763368baa48388d659689864888f7260640772748da625e9cd234e8f72484922204c8f09016c9d2083902644394fa1b788e5012d22e00b923600592320018916278804a2a08a924898736482806614a819601682da088820248880f2409405b019852a06a921648b89e206589162898c5a2b79c8a2dc8f2a2c99a6a49290267bb947e080919248883064c5920210f9a520e5920d012c02e48d891648b801648c8ade012922201d82da0bb8306480808e137851e141816a483921208387520a5902640b885e53e91c23ca8059023c00600b923648b801648c80760b689e2245808e4898736722920a3ca80661b4408f2788c5a01a820e21f902501dd22e00b9236012922200592322e3800648b89e231689162b7820a409902e403910e53e91c20168f3e3d5924a491807602392262898a9a4b983422c29bf5023c06a5c440770829026443922e27884de14a8506482921210098ca70d922604580a27bf8982562405b316891648b8e663778ba637a8de225e9216491851e3ee9bc6483404b3168f720c7852e082902640b94fa470a0c625e401700b923648b8b8e0018916012920a01692422a3807648f89da3db8c5a00592266c39b5a47e8a5e0c8808e488852e3af408f2a38322023902e082408f3db922e2768916468936e7648b52492898e1868cda334920e4918f8a1b34017245922e0059222) (ReplayFast.packedGroup 6 0x13d850e48f92124839bb25e58d6e671922649192022a18f5a0fd83160cd40236d19c0248f851e483401700b923600391fe2e3800600592420118022482808619a804e47e805a137852e68f923d016c02e48d8b8e001922e00391fe00592420118022482804e47e866a02181c2245805a48c8aa2025823e0be81e248680927cd923e3d7942e3429245016c02e48d8b8e001922e00391fe00592420118022482804e47e9b1a4898f762a1832a0cd922e001802e48d800e47f80462e38016008920a490804e47e9b1a48989d63dd8a86016919e0ca866a02181c202b989608f920229780aa48380e2031903e411900e4db949663540ab011922e00b923600391fe0018b8e0058022482866a02181c249083a277398f61d8923e023c3ee491405b0ca866a02181c2454953e56c93362d49f9626480ae62598d608f92020318a5e2b4920e4918762773404f6c69226319922e62d80aa541923e48392323dc851a5ed94fa01640234908916023922600891fa01e81d60138aa236f404f00891fa31a891648b92323dd89ce016910e53e80b2013920202d92462bd8e1202f882e20a86d61c086e21de920e4878d223b68e9e102924902fc9ce2a18f7643790d6454946a2d480562608bb223540b71c2828d013c07a0708afa03a818a0d582921b587661cc882e49182564358de2184946a01340b301e81c2245922e0c683024808afa03a818a0d2876628e92460a6923d016d22e2738a863dd81c224591ba0158de24918af6016831a5ef9201016d14e436882a09f8b51008cc6a48b89d6148805a48c832a00888c22ec91ba015405b02d852201b8c6a070891648b8ade2a880b210f907241b911254f90da03b92020d780be0169b86483863e5ed921a48f8aea5a992463e687066d4924903bd22e27589160c4a03e05f92462629bba21a88dd02cc9162b780b6148806e48b89d631a81c22ee8bae0e5920e02f92020c480b22309322436899680f8da649180ee48f40b324581c22b780be480922e261898a369923e02c900e436a03e49180ef3848fb26f140bf03f9c4502dc52201b922e2758c6a07089164679192444953e4c5946a10f8bb62ee839601588de48392322628ade02cc17e05d83120309c46480408f070891648b9c3e21d9bb22aa808a22d9bae4fa91fa48f9bba240923248685224918c1e012829a5439e55011c02e48d922e005924200391fe2e38006245921637a80464829ff6426909e428909641b94fa56c91c2435804e02380b24899c3e6eb91fa7e5923102ccdea0138c6a245805602c923247e8ade01e83726f481d6016979e480408f37a804e31a891648b808e489805602c80b648c91fa4838ade0d1807a28d9d1214286f60168b2620797b6492923e1e79296484408f245922e70f9bb202288b647e923e11289e202340b731a8dea245805648c80b247e807a03b8a360cc40b301b861d016cf2a3dc8b8228c923d015ca86546404f2a08aa239d9231011c02e48d922e00592424858dea00391fe2e380062459b1a4898c6601380462a08a562a88a6248c908654691ae4f3846681b9eb248086d648380fe043829d013db1a4898c66100808637a891648b81e201580ae486804a016804e389924a294923e2748f7202c920e02491fa4e692322a19085024cf7214b82fa7cd404700b923648b801649080062e3800e47f9b1a4898c6610080864858dea2458046486805a0138e26492809202d923e294942e02f857a15891fa4839eb21bd909e425904243580e2564836902fcd666339c763e68f820e3923249185aa2a190921d540b7024804e389924a6c69226319891648b89d23dc80b248380b614b850247e92124e680ee48c833a0d340b73dc80b2483808637a80b62eb85aa426909e53e95b236b868a34e898e26592120ad853211e40b725e982e53e86fa436920220a81b65c740b31469835024db1a4898c66100808648b877a1e38792012921230982d21378532152920e48f9eb23368f724f49099013db1a4898c6601684020218dea245922e43a924602485ee1de878e1e487961df804a484924a487804e30982d23a79ce213785321528f1647e920e48f8f2a2758cda6a6409337a90aa42e93ce470846681b85aa7ac8e5648086d60e3920e3dc80fe796923d016c4020218dea3878c1630b804a17b90aa42e93ce47085aa7ac8e560e3920e3dc8456158923d012c78e1e483c5011c402021921637a86525c0823e0b681b6480846642790a256c91c20118e1e38f84123954047194862a4f185961de9f2a079401748b802e48d800e47f80062458b8e66592262ab801630f942a324923e48285260119216070951619c8e060b69c4a3ca804a018806e5e991fa07880ae560921a1239231012c52627484961b585da0e3843e529907241d8baa5e84047324920a149922e245999648989d230f839a01191fa01b804a10f97264198ba64f39cfa205a06d011cc92482852630f8aae245807a01182da02482366e180ae39b8302)) (q (ReplayFast.packedGroup 6 0x48a8f623d28c46491924a6198afe1d68ede3008c0a2f085f2486864e2d04043003896e244802a48d8dfe001801622088b25f48aa653a917647d91fa1b0920a193923e7ec921900cc00e244922a25b802a48d800640b936e409910e005809a489888222c97d22a994ea45d91fa1b0920a093923d004c00e244922a25b802a48d800640b936e40994fa443900e005801200c804e48c809a489888222c97d22a994ea45d804247e86c248289ca466923e2508ced026c9e62a288f2236404f003891248a896e00a923600180165678f923ef8faa489924a48f924627a8d3e311992900cc012003896e244802a48d8dfe48a80063f790d6407930e40690a6409900e01392325678a9e489805a4808ae65de80320d991fa028809a28f920d028c00e20b882213784fe1de87a21e49212492921a0538406542409b003896e244802a48d889a4918a9e37f80161b586fe48581ce5ab83be1768bca19b864239e920a7ed9219016c00e25b891200a923648a893e1c0870a1b5920e3469245013c012003896e244802a48d8dfe0018fde435901a42993f6409910e403804e486805a492809a4848406029877a1e8878a07680a2487882e02a920204087021be920e485864275440ab003814e244922a1149da626e813e136824611b91fa48389f67a440a720a9f5e028c4de101800e05381da029876a13182ca26e923e146852e48391fa11b8415026c79e0238829016c00e38d805a484808e20b882a1de87821e6921e07681461148f1a4808e9e1c29245023c00e25b891200a923613c84e6140920a4838d0648f405b003814e1018d8a1fe847613684d63c584de20b882a1e1921e11b8e9e4838706491404f003896e244802a48d801648a80067dc87961e38792492921211d8e1e7c585f24828c0a2fc95764898a8a61940130038912005922a407930e40690a63ca80124869f721de87961e38792203877e4929212051893e4878d8a4808f1e0548e9e48c8f6a49140133ca800e25b891200a923637f81fa011923e004920a1959d262bb92323d49249004c00e25b891200a9236001942a1b19226409906e005801247e86aa1a6921248384e27d44013005800e244800650a86c64898c5648a902641b900e23185224229e964849232483853e35e8011011cf2a003896e244802a48d80063d38f7a3d9924a48c924638d959e2a786b62c792e66c4899e26a89a628798ee02e8602181805d00bc00e244922a137854e64291f9008cf2a003896e244802a48d924a3d28f3248c924607a8ae235d8bc23a9872a6f0401f40690a6409910e2a48c4e6198c0a8054017003896e244802a48d8b8a48e400f48b802e2e3800600391fe0059222008804647e801e0219b1a6d18676489923e17589d6047805a4908aae6e29b2e6bb9d3a480924615692320b8804e79c920d016d22e48d9b1a48989d602186761758402245805a48c8ade5148aa26db83764859b4a48097026e197fa30482e24868a7a0238f2a3cf8f562e0924a49189523c286ce3b79212483872a1eb86ea487408f097924a3c2921235487ae5d19819016c11e0bf8a863db95d5007d23601191fa245922e482805a490809a48c801e27782fe0479f96415905240394fa425817e7fd806e485922607088766ec8aaa48f9bba023409b5148aa26eb9216489806e06a401f245809a48092320c5801d026c0ae242920a48d81b602481aa48586b2660401f48b923227780ae242920a48d891600792026718afa06d920e0e5809231a81aa3f9921603083d1024c06201b82362aa9225007c0ae242891609680924918af60268b2e538801e3e2921a028813e094872a3a7885a3b5866229e8a5e485823601881a9028c90a31a80a25fe921219880b1026c0ae2428c6a0cb80aa02d9211024c25a48b923227780ae2428c6a2b48092484809a02a80b75fe864a198921a02cd2160f7839a7609ff502ac1d21078251026d2323d6922e2778c6a2458b0a2d3914e53e99f2230923e6ec9225024d2323d6922e103832e0288b0a2cb8b4e154914e48f94fa0fb405b245922e2ab867e6e299966cb9d3a480922649192320c589d601b804e374817e48381160478122175921200f853670d8b2e0cb404f6e292022b4831640090064fd930e7e5827224287165459215011d236245922e70f953a67d9aae655961201e92264859232484921a482839a0f78c6e10b907241995b24f384327fd85d619f9241008d22e00b9236005922200391fe0018916137802247e953a67d836e6ab9956584807a68d95aa4859232484921a48292420269ff659a8431008c4de00b8016488800e47f8b8e001891600892426bb920a14a84f6143923e484920e50a9ba5008c4de48d891648b80224858dea011920a02184026d1867611795fe175923e3058c120e383d614199a66719212486920213282e248785aa1e99f2e4274047137891648b9ff614a84f6427923e48495b26f98d6e48c9f960fd4023137891648b945248c8022482852a) (ReplayFast.packedGroup 6 0x4c391c200d8b0a133814900dc00e25b891200a9236005922a001959a4888a1e00c8366480893e1c2924647a92e648f9a4249240330038a1e244800604d819a63681a5009c00e0048062007922601a91fa0018072482959a4888a1e0b6830a0bc9d86480401f003896e244802a48d800622088b22a68889004c00e25b891200a92362e280120b680060078a8200992422a38a9248c922651b8a0e22088b252795c600d803a47e831e0bb922205282d60e182a23644027007800e001801200992322a283224899ae247e401f003896e244802a48d801648a800600482da007924200992320bd83260c8830e00c80de48891fa480921a02781de5f493a219381da492813e489920a12b9da63158b0a26e921e49b921235687aa01f885a168875a48f92463d89b2501fc00e244922a3ca8fc23eb923e491988a3a58c7d009c00e00482da2a7807e0528082488831e0c291fa0099201020c00e01f814a2a780120b68fc664c94c24808a1e0c191f901fca9e00380120bc82de48892023f1993100cc01e490800e25b891200a9236005800600482da0bd83260c8830e037922247e92025f4922600c923e56e96266f78a22641920a492920e4b38c5638b9212138981100cc00e244922a001801e49080120c891fa5f4922627980160c992220bd8c4600b920a0839026406910e42998663009f1500bc016003896e244802a48d80065f49226311922a32a9dfe19e857201f98e6483930a17f83da339921249280223568e2e3679fae17c401f003896e244802a48d8016001801e489802e4868e2a083901a4299f16805920a2fc949a52f9f92179923d00bc00e25b891200a923600792262208006004801600c923251b8a9a48f95c631091fa0bb802d00cc01e489800e244801648a800600482da0bd83260c880de48891fa02784d20208a16492923e06984de1b2401f0038912005922a0018012313801e486803248c82f60c9832248891fa027924a3888f427e44033005800e244922a25b802a48d801e4868c4e00180120b6802e0bc82ee0b7922247e9202566813656b8a1e482923e7b792b6483924a14486c9007c01e7d5402f003814a00180de00580120b681da15983ae488924a3888f467e440130808016003896e244802a48d8006004924200b8c523138c424829226526923d00bc0323ca800e244801648a8012490800640b91c240690a640994fa02a922202c923e026920a8129b26486921205387ce00b84061358d3a3629456492852a17d9a4247e92322a49936489409b003896e244802a48d801648a902640b91c2004924200c8f2a02a922202c923e00194fa02692323ee94be3e89246489924a33789ea62040b300c801600492423f28f9e48c924a02685f648240ab003891248a910e00580aa48f80b202e92262a49aa261940bb003896e244802a48d800622c949a52486c246d920a2a088ee47e40ab003891248a94fa443906e02e801500cc00e244801648a8012490902e470902653e910e41b803248880aa48f8c423dc80bb02f922602e920a149996251540bf3108a9231c8c0261940bb003891248a896e00a923600194be32b92326b091f902ac00e25b891200a9236001801602a8c5231380b7482949a48940ab003891248a896e00a9236001801602c80b64828ca252692262a4986630080aa39892323d18f5e286924a3ac924502dc00e25b891200a923610e808e14892121aa91f902cc00e244922a25b802a48d80060058c0a30180aa48c946e4898a9261940ab2a3986900cc00e25b891200a9236005922a004924240b91c24db901e4c3902653e803248c8a8e026920a31485f649280a648f9bde47e8962813924612c9201029c9f23db8771026c00e25b891200a9236005922a00492422a3800640b91c24db902653e910e010809a489949a48f8c4227c8771010c00e25b891200a92363db8f5a48fa0d24914033003896e244802a48d801648a801249080064098b8a00c920a52f959a48991fa0078c4e2a4921a39681720fe8646137848a574811a00e921257e9b1e3904033003896e244802a48d922a0049242001902e4709026443906e403803248988822a6946e571993248f91fa48089fa032852a06040330058c52003896e244802a48d922a2a498663008c0a7c39f9210e8dde00c923e58195ae48488c647e4033003896e244802a48d8f5614492464e3920d004c00e25b891200a9236005922a001901e4c3901a429902653e906e37f8012488803248c959e2a78fc612d922664c920a4808c5624f86d6010923e029921a1938e82008872648487ce00b8855029c0167dc9fb2432877a47e84de0de885d010cfc6005800e25b891200a923650a927658187b648384e24844033003896e244802a48d801648a80124888006407930e40690a6409910e41b900e00c8f2a01092262798a8a236892e24d826e48080a648f942a49d84b256e920e491920a3cd936a4929bde47e40a73ca800e25b891200a923637f8016)))) (q (q (q (ReplayFast.packedGroup 6 0x244802a48d801247f81c238585da1b5801648a800654582da00e8bca52d828a480893e4c390d240f94fa326923e009920a1c992120109222380883a20f9481010c52620b403b003896e244802a48d801247f81c238585da1b5800654582da32992262ab8026482922a3a18e8e3878f2a20f922200e97a6018807a47e89ee1488042483875e48081c624f40431b5800e25b891200a923600491fe00195160b68ca6489922a7a59006403930e43680e2209920204387321e1921d00ec026482800e25b891200a923600491fe0708e16005800607880ae48685d201d96f1009c00e25b891200a923600491fe00183b2009957a4904027003896e244802a48d801247f81c250286d600199264898e167f780860ec922a0058c4e00981e201480ae1748592166845a113920e491871e1cc8ca21378cf6488920248f8f5e0b989ea3304027003896e244802a48d801247f81c250286d60019926489808648a969a08f82da2a08aa248c89e600992022b3893e411936e2d580423dd9221009c00e25b891200a923600491fe0018086070823e2a892322a0969a0b6940a385922a1d283561d9989655f873248891fa491920e4878f763c48786009403751a931d00cc9e6814402f1e6811a0a98179009d36e43885ad007d4627dc40130048016003896e244802a48d800648a801e00d91fa5f4922601c920a32a8026492869248f89ea311802e4889dfe4e885726398f966c7920e48685fe0f69e824848ce61eb8e1e35184ee17e9fae369402f009924a00d91fa007800e00b82f20c981f648c402f005800e25b891200a9236001801e00d91fa5f4922600480724828caa009924a1a4923e311922a27a8dfe01881fa00b921a1958b42011806a491402f005800e25b891200a9236001801e00d91fa5f4922600480724828caa009924a1a4923e311922a27a806200b92322a282ba40690a600c8f7a01940332fd8bfe17c402f003896e244802a48d801637f8a9e2c78f9207d80321e483667dc920242d90420164027003896e244802a48d801e004800600d91fa5f4922601c920a32a801648a8dfe0188b8a00e923e34f89ea311802e48c8a9e28784b6009874e48892463d38cde367919242b806a30d921901ac00e244922a337896e00a923632a86564d99352137920e1c18cc100bc00e244922a25b802a48d8006007803647e97d2489803a48f89ea004807248280622a2806a488867a4e8930a486921200b87ae0bd94c901ac03a48f8f4a0038912001801e00d91fa5f492262a28016311922a27a8d3e0c9820a019d02640b94fa4db8d9e24e9d1d00ecee2003896e244802a48d801e004800600d91fa5f4922601c920a32a813648a80622e295ba1a78a2215e922248c81a60678a8a27980c208c948a091920100dc01e003896e244802a48d8006004806601a920a55d9225007c012003896e244802a48d9242001803a492803648f801e47e806601a80b5007c01e48c8a8e003896e244802a48d8016001807e488819240b91c24568c52313920a32b922501fc03648f800e2888912001813600792323d0922a00480620b1962615f82f62c5836206792020308ace4d8872d00dc01e48c8f420058e222a3800e244922a00180120188c4227c8d3e00d922202091fa04d809a48280721b2922601f84de28581a5026c08247e800e25b891200a9236005922a0079232310803648889f22a3800600480624e88572486957201f8e620c3946646e920203994fa4838ce63674083003896e244802a48d801648a801e48c8c4200d922227c8a8e00180120c8806601a957248292260ff921900ed24200792322a3800e25b891200a9236005922a0018012018803a47e832201989f601a920a489888222c88ca48f8c423db803655c92224869b1e4848d460ff403b490801e48c8a8e003896e244802a48d801648a8006004806204d803a4828072314922622088b22328a1648f89f23db8036488807e06984de15384be12e9212803934e0278e2a486407f003891248a82da0d8820a3c3920100ec00e25b891200a92360018136490801e004806207e8cae2b0803a48f8ca2288857a35c8dce5a481a60678bd22f581120a0828629f403b005800e25b891200a92360018cae4898c4e00792322a3922a3db803648893a26c7921a4848e2a0fa8e6246aa01500dca8e0c98192409902e53e936e47080a5007c00e244801648a80060048062007922601a8c4e2a4807247e920a04d8a1e566922200d803a08282da0bc81a653085ce13785463ca923e48486ca12e8d4649294a248681da0eb403b0038912005922a001959a4888c4e409902e44394fa470915a492803a48f89ea3dc8c72255872100ec00e25b891200a923615e8b3100dc0360038912005922a0048062007922601a91fa0018072482959a4888a1e04d8a920528b1e2d682f249281a60828f46137857a12f923d00dc00e0048062007922601a91fa0018072482959a4888a92009820a406901e40b93f6) (ReplayFast.packedGroup 6 0x48792026548afe4928ede00c8fb248c406701a800600491fe0788406019406b003896e244802a48d8cfe382801247f8006327922648a801601e91fa1a992322a88a1a2b88fb22e094ce0878bca29f4067003896e244802a48d8006053801247f8c9e489922a005805e26b899e01691fa1a992322a88ae267a405b003896e244802a48d801247f8006327922600888065eb85561ab92325ee80424804047003896e244802a48d801247f800632792260089216005879a20690da43790d641b904242588c6009a03a47e92024838356288907900bc00e25b891200a923600491fe0018c9e489922a0218652328a10675d9b724b584de48491fa48389ee033802d00ec016003896e244802a48d801247f80063279226313802248585de38a879243a9f7249190b642a90a633f90424f390ce0099202011859e0e3803a482808632895a2484805a20688223ca808d016c01247f83020be923267b91f900ec01247f81b60088e522018006109868600e82da0c09b862a89231011c00e25b891200a9236005922a008921600491fe0018c9e4898c4e38a90ea49187927dc90b641080264808afe33f8e0a1b586da3b68ede4878e9e3ec924a00c923100ecafe003896e244802a48d8e0a008921680e88224838f2a6df40270089216003891248a86fa0b9893d008c00e25b891200a9236005922a00491fe0018e16008866219a863e19c9222482921a490a04a42d90a641090ce009920200e82e624f870a491804648f8c9e489804248c8fb2016404714998f100ec026005800e25b891200a923648a801247f802219c924219a920a18f921a81290ba47090b253e8c522e28e4a1989222070800603780ae00e923e1498f721c994564c79ab24848d3a34f8a82018924a08d80d611d81460d181be3f59b7a3c9403b0099202003896e244802a48d801247f802219c924219892220018c9e489803a48c80430c6804500ec00e244800600491fe02b8026480801648a802219c924219a920a18f921a81290b6410866248881c22a883460528a1a53082362dc8fb201e8ac6491826647e4027003801247f800600992322a8835e2b9940200e923e2868b7226e84aa00e923e003896e244802a48d8e16009923200491fe2a896ae2f58bca286835e2b98b7226e8dce2c2992e3e6924a3ca80160088672490866a482863e486a04a42e91f242d95b238a866248887920ab985a0be921215591f900ec00e25b891200a923600491fe009923264b8f2a001873a489801648a802219c924219a920a18f921a81290b253e906e31483e6198922227a852636c87266aca006339921201891fa550920d009c016003896e244802a48d801247f802219c924219a920a18f921a81290a643390ba4708c5238a866248881c2001986a2a08a864898c9e022923e7d28611008c00e25b891200a923600491fe0708e16005922a001802648280224908c5200e92220109b86019835e0d5810e55f923247e920e3dd86a64898c9e4fa923e4868ce61714067003896e244802a48d801247f81c200180426e182da005922a0089242009920a00e92223148e16480806648c873a0dc922647e89ee148806e03283b63f990060e3930e34a85d9019d202003896e244802a48d801247f81c200180426e182da008924200e92222cf8046489888202295c68489e21011c00e244922a2b38f7600589e62a18045010c00e244801648a8022490803a488801247f8a822aa8aa248992322798f7601082ce480404709e916a45189363f64043003896e244802a48d800600491fe48a8aa248c803a48880160089242009920a2aa92261a991fa01e8f760708e1655f983a48381e202b850a486830209d403b003896e244802a48d801648a80224908026482801247f81c200194524f09232483803a6e18a562aa922601092021d2829e0429426655923e486833e4f24043003896e244802a48d801247f81c2001803a6e18aaa4898a824f0920e51492320058026482922a008924231480d22b3804248697760f9a04a0e390b242d906e410843609b80620ba85d5010c00e244922a00491fe001995607891fa024850e8138316792903d00ec00e25b891200a923600491fe4f0920e001945248c801648a8022490802648282da0db835a47e920227da04e40f903a40390ae374a04a48993ea4864023003896e244802a48d801247f81c238580062ab95160088bce2f78e8e52d8b6200e92226e295ee2c1403b003896e244802a48d801247f81c20088bde52d80065458e162ab8bce3a38b6248c8ac63ca8e8638783be48382da009920a0058b8a142803a4868e4e5bc8f7e02b81b22c1403b003891248a896e00a9236001801247f8ca648989e654582da078956e38d97a647e924a0189e960729016480936e83f810d008c00e25b891200a923600491fe00e8c9a48f804200892223d98f4e4918dfa4924023010800e25b891200a923600e8c9a48f801247f8aae0708e160089b323804043003896e)) (q (ReplayFast.packedGroup 6 0x92841900cc03248f8016003896e244802a48d800600491fe0069242329922600b802602b8aae00791fa01e9d5a09086824828c565c1921a08d81b629b813648a819a0698112621853a12984a239b92126f08b8265b924648c90b253e945900cc00e25b891200a923600491fe00692422ab801e47e802e0099d5a001807a02b823604d942a2888066621819900bc00e25b891200a9236001801247f801e47e807a00692422e2802e48f98b250a8a22482874213c921100bc01e47e801a490801247f800614985024829196484402700791fa0069242003896e244802a48d802648c802e3d48f7a3da924a48f955e491402f00992320c0800600491fe00791fa01e801a4908aae012803a480921a196990d009c00e25b891200a9236001801247f801e47e807a006924232992262ab8806008801601097ae1c38372482923e49297063158f4e486803200e401f003896e244802a48d800600491fe0069242329922648a89ee00d801e00b920a01b803e3ca804648c992e48081c6009404700f8f2a003896e244802a48d800600491fe0069242329922600b920a01b8016315801e0be80362ab8dfe0118f7a492923e678942a4868fee39e403f008801e0be803600491fe00692422ab8006012803a480921a06d81e21969b8608f835e00f923201187ea49240471e88b166f39f1100bc01e0be8036003896e244802a48d801247f801a4908aae00180861a08caa5038f2a00b81b608f81e200e921900bc01e003896e244802a48d801a490801247f868232a940e3ca82fa00d802d010c00e25b891200a9236006924200491fe1a08caa5038f2a00180866db804e480919e4108025007c036003891248a896e00a9236001801247f801a4908ca648989ee2ab8022485801603780ae00792320d1814a4ca8616036924648f877a3d986fe3118cde60b4037003896e244802a48d801247f801a4908aae0018b8a137852214b920a48f808632a99cd007c32a003896e244802a48d800600491fe02b801a4908aae37f801e48280861a08caa5858e8e06d8f2a00bc04a480401f0ca800e244922a25b802a48d800600491fe0069242329922627b8aae0058c5601b81ca48081b6043854248683e6604a006300846241c401b2018022003896e244802a48d801247f8006394802e02b801a48999262208aaa32788b2022949e1ce992248295c648f89ca48c8c3e47e8f72149832a017804a1a1920206d823d006c00e25b891200a9236001801247f802e02b801a48c8346052801e47e803614b84fe148851648f9212482920e2868d7a328a0e500dc00e001801247f802e02b801a48c8346052801e47e80de036877a2a880224858e52201801600d809608e920a1a183ae0f081e649292124878f4623186da4d14037003801247f8aa229b81b65de92023ca8312012401f003801247f8aa2001807a28799f9006c016313802e003891200491fe48a8f7601089e62a19202011801e47e805648f86ca46c924a24c801a6bd921a00d9191015c00e001801247f807a00b810e03780224858016288907a019805a483857a48486f648283e20e49d8280e401f011800e244801247f802e01092020438a8648a89e63dd8016313800602b80de0ca80561a9969a48286524868e2a00794c61de8b0a0364047003896e244802a48d801247f802e01092020438006037922a00584de011923e01991fa01586a613f851648292124838ca24c64067003801247f800601e9621011c01247f851a149850214b920e482921247e80e60d3402f003896e244802a48d801247f800600b923e0119232019851a149850214b920e482921247e8086649814e48980428819201019c04648c8302003891248a802e48f89f23dc8016310801247f800600e921a0199226022805d019c00e244922a27c83ce005405f003896e244802a48d801247f804a48081b600181e2008921600588822aa88b2527992226a8bc60178a7e1018afe484924635186fe5444057003891200491fe48a8006005808a02192261a99209011c02e48f8f720058c420089216003891200491fe48a80062a8803201191fa14b803a48681e2012920206d835e64b8236018990a436a05a20a92461e88f86492404b0089216003891248a86fa26c404700b923e0058c423dc8032003896e244802a48d801247f8aa2001873a394813601e8a1e0dc819a06984de00e921a078970208d8cc6621403b0df801500cc00e244922a25b802a48d800600491fe1ce922627a8aa200892160b682e60be920247e81b62b9807a287823650081f25e681e201480e6137921a0129832483402f2018022003891200491fe001802e0c082fa48c97ae47e402f00e921a005800e25b891200a923600491fe0018c9e4898c4e0089216201802e00c92463d786fe37985a6428909647090d601580a248c98ae47e403300e921a00b920a003896e244802a48d801247f80063279226008921648a8e0a33f806648484f201186d61b686fa) (ReplayFast.packedGroup 5 0x41b91522318f122d192120bf8b0a0cb402f003896e244802a48d8016006922200491fe009923e68e9242008921600791fa0018c9e489806e31383765f58aa22868fca491960a37984de15a97260e4920d009c01e47e801a488800e25b891200a9236005922a00491fe00180264848032482802e48c873a65197d64899242491806e3d59b2500bc00e2448026484801600c920a0f88c4a00791fa1418d4648a89fa006922200491fe00b92423db91c61c9806201b919e464922641090ae2aaa04e8129202486864a668403300791fa003896e244802a48d802648485060058d4648a89fa006922200491fe001867602199265cd85d64899242313803248c82fe2a18f6e3b095025159202491919e06d835a2bf812e54f80c268c4033005800e25b891200a923648a8006006922200491fe5cd92426499226313801e47e8026484850635189fa00892165f5818e4918c027e940270069222003896e244802a48d801247f8006009920a19d80864c2402700791fa003891248a89fa0069222008921625b802a48d801600491fe001852a312802648c873a65197d64899242491806e3d58de63379ab26a6921a3879665009c01e47e852a003891248a89fa0069222005801247f800600b92423db8026467919241090ae813a04a480921a06d835a078864a0249b862a0822d00bc01e47e801a488800e25b891200a923648a801247f80063299b8a1249226480806e81380ca63e402700791fa14a800e244922a0058c4a516924625b802a48d800605389fa006922200491fe2e28e523db945636c8d3a34f8932339924a46c920e1f78f8a48987c22aa88b20228ef6527401f0069222003896e244802a48d801648a801247f8006509813601e9956688923e486920a312801e490a04a42c90ba53e91c2009872651d921215395466b492322858a864894027003801e490800600491fe0069222509923e3d58f6e49197d648c401f003896e244802a48d800600491fe0069222509923e0059a224828c4a655921a01e922a19f8ca66e299461759226480923227a82ea2b3801e4848d461eb9f7242c90b653e904209b894213e8da5007c00e244922a00491fe001801a4889b8a480994648c8ace01e867e17582ea0db813675789a65a68052655921a005854e51e84d6030877a7e7401b003896e244802a48d801247f80062e2801a4908aae00791fa04d807a00b802602b9d5a08d970609081b61a08032268899e0e084220d48252))) (ReplayFast.packedGroup 3 0x19a56000800a24393a5000c002001c00e244896e00a92360058012001922a47f8022485801a488801e47e802648f9a3a490802e48286760219b7683492d64c28d96842921a491920e484838e0f6a01603384ea33d871244a402f005800e25b891200a923648a801a488801247f802648f9a3a49080063279226313801e47e806e00b92322a1803249184b24808106813831640f9e4a137850e766915e4834033003896e244802a48d801648a801a488801247f802648f9a3a4908006327922600b92322a18022485801e47e89ee3138aca3d6875646e91be)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z560:=zl 10 1 [11,8,14,2,42] (by decide)
  have Z561:=zl 10 1 [11,8,14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z564:=zl 10 1 [8,14,2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z666:=zl 12 1 [13,14,8,4,44] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z686:=zu 13 0 [15,5,45] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z745:=zl 14 0 [15,12,10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z763:=zu 14 1 [12,10,46] (by decide)
  intro h9 h28 h73 h81 h107 h109 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u9 (R u1 (zu 0 0 [1,8] (by decide)) 1) 9)
  have u3 := (R u9 (R u1 (zu 0 0 [2,8] (by decide)) 1) 9)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u42 := (R u41 (R u9 (zu 40 0 [41,8] (by decide)) 9) 41)
  have u43 := (R u41 (R u9 (zu 40 0 [42,8] (by decide)) 9) 41)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u5 := (R u9 (m.shareC 4 0 8 0 (by decide)) 9)
  have u69 := (R u9 (m.shareC 4 1 8 0 (by decide)) 9)
  have u45 := (R u9 (m.shareC 8 0 44 0 (by decide)) 9)
  have u53 := (R u9 (m.shareC 8 0 52 0 (by decide)) 9)
  have u57 := (R u9 (m.shareC 8 0 56 0 (by decide)) 9)
  have u10 := (R u41 (R u9 (R u1 (zu 8 0 [9,0,40] (by decide)) 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 (zu 8 0 [10,0,40] (by decide)) 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 (zu 8 0 [12,0,40] (by decide)) 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 (zu 8 0 [0,24,40] (by decide)) 1) 9) 41)
  have u106 := (R (R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u107 107) u109 109) u121 121)
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s38746 := ⟨⟨⟨⟨⟨⟨bk65.1.1.1.1,(zb 7 0 (by decide)),bk65.1.1.1.1,bk65.1.1.1.1⟩,(zu 18 1 [19,2,50] (by decide)),(zu 30 1 [22,14,62] (by decide)),bk49.2.2.1.2.1⟩,⟨⟨(R Z294 u69 69),(zb 35 0 (by decide)),(R Z294 u69 69),(R Z294 u69 69)⟩,(zu 23 0 [22,31,55] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨(R (R (R Z586 u10 10) u11 11) u28 28),(R (R (R (m.outerC [1,13,42] (by decide)) u2 2) u43 43) u107 107),(R (R (R Z586 u10 10) u11 11) u28 28),(R (R (R Z586 u10 10) u11 11) u28 28)⟩,(zu 26 1 [27,30,18] (by decide)),(zu 39 0 [35,47,7] (by decide)),(zu 57 1 [59,49,25] (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 29 0 [31,21,13] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zu 62 1 [60,58,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.1,(zb 13 4 (by decide)),bk65.2.2.2.2.1,bk65.2.2.2.2.1⟩,(zu 19 1 [17,23,27] (by decide)),(zu 31 1 [27,23,15] (by decide)),(zu 51 0 [50,55,59] (by decide))⟩,⟨⟨Z336,(zb 47 0 (by decide)),Z336,Z336⟩,(zu 23 1 [22,19,31] (by decide)),bk37.2.1.1.1,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨Z616,(R (R (R (m.outerC [1,42,59] (by decide)) u2 2) u43 43) u107 107),Z616,Z616⟩,(zu 27 1 [26,25,59] (by decide)),(zu 39 1 [35,47,7] (by decide)),(R (R (zl 58 1 [59,56,62,50,42] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 29 1 [28,13,61] (by decide)),(zu 47 0 [46,45,43] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 21 3 (by decide)),Z174,Z174⟩,(zu 21 0 [17,5,53] (by decide)),(R u106 (zu 33 1 [35,41,49] (by decide)) 106),(zu 51 1 [50,55,59] (by decide))⟩,⟨⟨Z379,(zb 53 4 (by decide)),Z379,Z379⟩,(zl 23 1 [22,21,19,31,55] (by decide)),bk37.2.1.1.2,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z708,(R (R (R (m.outerC [2,28,42] (by decide)) u3 3) u43 43) u107 107),Z708,Z708⟩,(zu 27 1 [19,11,59] (by decide)),(m.sepC 43 (by decide)),(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨(zl 15 1 [14,13,11,31,47] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z247,(zb 28 1 (by decide)),Z247,Z247⟩,(zl 22 0 [23,18,30,6,54] (by decide)),(R (R (zl 34 1 [35,32,38,42,2] (by decide)) u97 97) u107 107),(zl 51 1 [50,49,55,59,19] (by decide))⟩,⟨⟨(R u106 Z501 106),(zb 59 5 (by decide)),(R u106 Z501 106),(R u106 Z501 106)⟩,(zu 25 1 [27,17,57] (by decide)),bk101.2.2.1.2.1,(zu 55 1 [63,39,23] (by decide))⟩,⟨(zl 14 1 [15,12,10,6,30] (by decide)),(zu 28 1 [24,20,60] (by decide)),(R (zl 43 1 [42,47,35,59,11] (by decide)) u107 107),(zu 61 1 [63,53,45] (by decide))⟩,⟨(zu 17 1 [21,1,49] (by decide)),(zu 30 1 [31,28,22] (by decide)),bk113.1.1.2.2.2,(zu 63 1 [59,55,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1,(zb 7 4 (by decide)),bk65.1.1.2.1,bk65.1.1.2.1⟩,(zu 18 1 [26,2,50] (by decide)),(zu 31 0 [29,23,63] (by decide)),bk113.2.2.2.2.1⟩,⟨⟨(R Z298 u69 69),(zb 35 4 (by decide)),(R Z298 u69 69),(R Z298 u69 69)⟩,(zu 23 0 [21,19,55] (by decide)),bk101.1.1.1.1,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨(R (R Z590 u11 11) u28 28),(R (R (R (m.outerC [1,22,42] (by decide)) u2 2) u43 43) u107 107),(R (R Z590 u11 11) u28 28),(R (R Z590 u11 11) u28 28)⟩,(zu 26 1 [24,30,58] (by decide)),(zu 39 1 [38,35,55] (by decide)),(R u106 (zu 57 1 [61,41,25] (by decide)) 106)⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 29 0 [25,21,61] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2,(zb 14 2 (by decide)),bk65.2.1.1.2,bk65.2.1.1.2⟩,(zl 19 1 [18,17,23,27,51] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(zu 51 0 [50,59,19] (by decide))⟩,⟨⟨Z346,(zb 47 4 (by decide)),Z346,Z346⟩,(zu 23 1 [22,31,55] (by decide)),bk101.1.2.1.2,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (m.outerC [2,11,42] (by decide)) u3 3) u43 43) u107 107),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(zu 27 1 [26,19,11] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(m.sepC 59 (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zu 29 1 [31,21,13] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨Z178,(zb 25 1 (by decide)),Z178,Z178⟩,(zu 21 1 [20,5,53] (by decide)),(R u106 (zu 33 1 [37,41,1] (by decide)) 106),(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z398,(zb 55 2 (by decide)),Z398,Z398⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk37.2.2.1.1,(R (zl 54 1 [55,52,50,62,22] (by decide)) u117 117)⟩,⟨⟨Z719,(R (R (R (m.outerC [2,37,42] (by decide)) u3 3) u43 43) u107 107),Z719,Z719⟩,(R (R (zl 28 0 [29,30,24,20,12] (by decide)) u13 13) u25 25),(zu 43 0 [35,59,11] (by decide)),(m.sepC 60 (by decide))⟩,⟨(zu 17 0 [19,21,25] (by decide)),(zu 30 0 [31,26,14] (by decide)),(m.sepC 49 (by decide)),(zu 63 1 [62,59,47] (by decide))⟩⟩,⟨⟨⟨Z267,(zb 31 1 (by decide)),Z267,Z267⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(zu 35 0 [43,51,3] (by decide)),(zu 53 0 [55,49,61] (by decide))⟩,⟨⟨(R u106 Z505 106),(zb 61 1 (by decide)),(R u106 Z505 106),(R u106 Z505 106)⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(zu 39 0 [38,35,55] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zl 28 1 [29,30,20,12,60] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨(R (zl 17 1 [16,19,21,1,49] (by decide)) u81 81),(zu 30 1 [31,26,14] (by decide)),bk113.1.2.2.2.1,(zl 63 1 [62,61,55,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.2.1,(zb 11 2 (by decide)),bk65.1.2.2.1,bk65.1.2.2.1⟩,(R (zl 18 1 [16,22,26,2,50] (by decide)) u81 81),(R (zl 31 0 [30,29,27,15,63] (by decide)) u28 28),bk113.2.1.2.2.2⟩,⟨⟨Z310,(zb 37 4 (by decide)),Z310,Z310⟩,(zu 23 0 [19,31,7] (by decide)),bk37.1.2.1.1,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z603,(R (R (R (m.outerC [1,31,42] (by decide)) u2 2) u43 43) u107 107),Z603,Z603⟩,(zl 26 1 [27,24,30,18,10] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 58 0 [59,62,50] (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 29 1 [28,31,21] (by decide)),(zu 46 1 [47,38,14] (by decide)),(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 19 0 (by decide)),Z141,Z141⟩,(zl 19 1 [17,23,27,3,51] (by decide)),(zl 31 1 [30,27,23,15,63] (by decide)),(zu 51 0 [49,55,19] (by decide))⟩,⟨⟨(R Z352 u69 69),(zb 49 3 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,(zu 23 1 [21,19,55] (by decide)),bk101.1.2.2.2.2,(R (zl 54 0 [52,50,62,38,22] (by decide)) u53 53)⟩,⟨⟨Z686,(R (R (R (m.outerC [2,14,42] (by decide)) u3 3) u43 43) u107 107),Z686,Z686⟩,(zu 27 1 [25,31,11] (by decide)),(R u106 bk105.1.2.1.2 106),(R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28)⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 29 1 [25,21,61] (by decide)),(zu 47 1 [45,63,15] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩⟩,⟨⟨⟨Z182,(zb 25 5 (by decide)),Z182,Z182⟩,(zu 21 1 [23,29,5] (by decide)),(m.sepC 34 (by decide)),(zu 51 1 [49,55,19] (by decide))⟩,⟨⟨Z403,(zb 55 5 (by decide)),Z403,Z403⟩,(R (R (zl 25 0 [24,27,29,17,57] (by decide)) u25 25) u28 28),bk101.2.2.2.1,(zl 55 0 [54,53,51,63,23] (by decide))⟩,⟨⟨Z724,(R (R (R (m.outerC [2,42,50] (by decide)) u3 3) u43 43) u107 107),Z724,Z724⟩,(zu 28 1 [29,24,12] (by decide)),(R u106 (zu 43 1 [41,47,11] (by decide)) 106),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 17 1 [19,21,25] (by decide)),(zu 30 0 [31,14,62] (by decide)),bk49.1.1.2.2.2,(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨Z286,(zb 31 5 (by decide)),Z286,Z286⟩,(zu 23 0 [22,21,19] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨Z546,(zb 61 5 (by decide)),Z546,Z546⟩,(zu 26 0 [30,18,58] (by decide)),(zu 39 0 [38,55,7] (by decide)),(zu 57 0 [59,61,49] (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 29 0 [28,31,13] (by decide)),(R u106 (zu 45 1 [47,41,61] (by decide)) 106),(m.sepC 62 (by decide))⟩,⟨(zu 18 0 [19,22,50] (by decide)),(zu 30 1 [31,14,62] (by decide)),(zl 49 1 [51,53,57,33,17] (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z87,(zb 13 0 (by decide)),Z87,Z87⟩,(zl 19 0 [18,17,23,3,51] (by decide)),(zu 31 1 [30,27,15] (by decide)),bk113.2.2.1.1⟩,⟨⟨Z332,(zb 38 5 (by decide)),Z332,Z332⟩,(zu 23 1 [22,21,19] (by decide)),bk37.1.1.2.1,(R (zl 53 1 [52,55,61,37,21] (by decide)) u117 117)⟩,⟨⟨Z612,(R (R (R (m.outerC [1,42,47] (by decide)) u2 2) u43 43) u107 107),Z612,Z612⟩,(zl 26 1 [24,30,18,10,58] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 58 1 [59,62,50] (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 29 1 [28,25,13] (by decide)),(R (R (zl 46 1 [47,44,42,38,14] (by decide)) u107 107) u109 109),(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 19 4 (by decide)),Z161,Z161⟩,(R (R (R (zl 20 1 [21,22,16,4,52] (by decide)) u69 69) u81 81) u117 117),(R (R (R (zl 33 0 [32,37,41,49,1] (by decide)) u2 2) u33 33) u42 42),(zu 51 0 [55,59,35] (by decide))⟩,⟨⟨Z375,(zb 50 2 (by decide)),Z375,Z375⟩,(zu 23 1 [19,31,7] (by decide)),bk37.2.2.1.2.2,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R (R (m.outerC [2,22,42] (by decide)) u3 3) u43 43) u107 107),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(zu 27 1 [25,11,59] (by decide)),(R u106 bk105.1.1.1.2 106),(zu 59 1 [63,43,27] (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zl 29 1 [28,31,25,21,61] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zu 63 0 [59,55,31] (by decide))⟩⟩,⟨⟨⟨Z186,(zb 26 3 (by decide)),Z186,Z186⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(zu 34 1 [35,38,2] (by decide)),(zu 51 1 [55,59,35] (by decide))⟩,⟨⟨Z497,(zb 59 2 (by decide)),Z497,Z497⟩,(R (R (zl 25 0 [27,29,17,9,57] (by decide)) u10 10) u28 28),bk101.2.1.2.1,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨(R Z749 u11 11),(R (R (R (m.outerC [2,42,62] (by decide)) u3 3) u43 43) u107 107),(R Z749 u11 11),(R Z749 u11 11)⟩,(zu 28 1 [30,24,12] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨(zu 17 1 [19,25,49] (by decide)),(zu 30 0 [26,22,62] (by decide)),bk49.2.1.1.2.1,(zu 63 1 [61,55,47] (by decide))⟩⟩,⟨⟨⟨Z290,(zb 34 0 (by decide)),Z290,Z290⟩,(zu 23 0 [22,19,31] (by decide)),(zu 35 1 [43,51,3] (by decide)),(zu 53 0 [49,37,21] (by decide))⟩,⟨⟨(R (R Z562 u73 73) u107 107),(zb 62 5 (by decide)),(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R (R (R (zl 26 0 [27,24,18,10,58] (by decide)) u11 11) u25 25) u28 28),(zu 39 0 [37,47,55] (by decide)),(zu 57 1 [59,61,49] (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 29 0 [28,25,61] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨(zu 18 1 [19,22,2] (by decide)),(zu 30 1 [28,22,62] (by decide)),bk49.2.2.1.2.2,(zb 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(zb 7 1 (by decide)),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,(zu 18 1 [22,26,2] (by decide)),(m.sepC 31 (by decide)),bk49.2.2.1.1⟩,⟨⟨(R Z295 u69 69),(zb 35 1 (by decide)),(R Z295 u69 69),(R Z295 u69 69)⟩,(zu 23 0 [22,7,55] (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨(R (R Z587 u10 10) u11 11),(R (R (R (m.outerC [1,14,42] (by decide)) u2 2) u43 43) u107 107),(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,(zu 26 1 [27,30,10] (by decide)),(zu 39 0 [35,55,7] (by decide)),(R u106 (zu 57 1 [59,41,25] (by decide)) 106)⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 29 0 [31,21,61] (by decide)),(R (zl 45 1 [44,47,37,61,13] (by decide)) u109 109),(zu 62 1 [60,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.2,(zb 13 5 (by decide)),bk65.2.1.2.2.2,bk65.2.1.2.2.2⟩,(zu 19 1 [23,27,3] (by decide)),(zu 31 1 [27,23,63] (by decide)),(zu 51 0 [50,55,35] (by decide))⟩,⟨⟨Z343,(zb 47 1 (by decide)),Z343,Z343⟩,(zu 23 1 [22,19,7] (by decide)),(zl 37 0 [39,33,45,53,5] (by decide)),(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨Z617,(R (R (R (m.outerC [1,42,61] (by decide)) u2 2) u43 43) u107 107),Z617,Z617⟩,(zu 27 1 [26,31,19] (by decide)),(zu 39 1 [35,55,7] (by decide)),(R (R (zl 58 1 [59,56,62,42,26] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 29 1 [31,25,21] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 21 5 (by decide)),Z175,Z175⟩,(zl 21 0 [20,23,17,29,53] (by decide)),(R u106 (zu 33 1 [35,41,1] (by decide)) 106),(zu 51 1 [50,55,35] (by decide))⟩,⟨⟨Z387,(zb 54 2 (by decide)),Z387,Z387⟩,(zl 23 1 [22,21,19,7,55] (by decide)),bk37.2.1.2.1,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z712,(R (m.outerC [2,28,61] (by decide)) u3 3),Z712,Z712⟩,(zl 27 1 [26,25,31,19,59] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨(zl 15 1 [14,13,7,31,47] (by decide)),(zu 30 0 [31,28,14] (by decide)),bk49.1.1.1.1,(zu 63 1 [62,61,47] (by decide))⟩⟩,⟨⟨⟨Z261,(zb 28 2 (by decide)),Z261,Z261⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(R (R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97) u107 107),(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z502,(m.conC 0 (by decide)),Z502,Z502⟩,(zl 25 1 [24,27,29,17,9] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨(zl 14 1 [15,12,10,6,46] (by decide)),(zu 28 1 [24,12,60] (by decide)),(m.sepC 45 (by decide)),(zu 61 1 [63,53,29] (by decide))⟩,⟨(zu 17 1 [25,1,49] (by decide)),(zu 30 1 [31,28,14] (by decide)),bk113.1.2.1.1,(zu 63 1 [59,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1,(zb 7 5 (by decide)),bk65.1.1.2.2.1,bk65.1.1.2.2.1⟩,(R (zl 18 1 [19,16,22,26,2] (by decide)) u81 81),(zu 31 0 [29,15,63] (by decide)),bk113.2.2.2.2.2⟩,⟨⟨Z300,(zb 35 5 (by decide)),Z300,Z300⟩,(zu 23 0 [21,31,7] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨(R (R Z591 u10 10) u28 28),(R (R (R (m.outerC [1,25,42] (by decide)) u2 2) u43 43) u107 107),(R (R Z591 u10 10) u28 28),(R (R Z591 u10 10) u28 28)⟩,(zu 26 1 [24,18,10] (by decide)),(zu 39 1 [38,35,7] (by decide)),(R u106 (zu 57 1 [49,41,25] (by decide)) 106)⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 29 0 [25,13,61] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zl 62 1 [63,60,58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1,(zb 14 3 (by decide)),bk65.2.1.2.1,bk65.2.1.2.1⟩,(zl 19 1 [18,17,23,3,51] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(zu 51 0 [50,35,19] (by decide))⟩,⟨⟨(R Z348 u69 69),(m.conC 10 (by decide)),(R Z348 u69 69),(R Z348 u69 69)⟩,(zu 23 1 [22,7,55] (by decide)),bk101.1.2.2.1,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (m.outerC [2,11,49] (by decide)) u3 3),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 27 1 [26,19,59] (by decide)),(R u106 bk105.1.1.2.2.2 106),(R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28)⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zu 29 1 [31,21,61] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zu 63 0 [61,59,55] (by decide))⟩⟩,⟨⟨⟨Z179,(zb 25 2 (by decide)),Z179,Z179⟩,(zu 21 1 [23,17,29] (by decide)),(zu 33 1 [37,49,1] (by decide)),(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z400,(zb 55 3 (by decide)),Z400,Z400⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk37.2.2.1.2.1,(R (zl 54 1 [52,50,62,38,22] (by decide)) u117 117)⟩,⟨⟨Z720,(R (R (R (m.outerC [2,38,42] (by decide)) u3 3) u43 43) u107 107),Z720,Z720⟩,(R (R (zl 28 0 [29,30,24,12,60] (by decide)) u13 13) u25 25),(R (R (zl 43 0 [42,41,47,59,11] (by decide)) u42 42) u43 43),(zu 60 0 [61,62,28] (by decide))⟩,⟨(zu 17 0 [19,21,49] (by decide)),(zu 30 0 [31,26,62] (by decide)),bk49.1.2.1.2.1,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(zb 31 2 (by decide)),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨(R Z506 u73 73),(m.conC 7 (by decide)),(R Z506 u73 73),(R Z506 u73 73)⟩,(zl 25 1 [24,29,17,9,57] (by decide)),(zu 39 0 [38,35,7] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨(zl 14 1 [12,10,6,30,46] (by decide)),(m.sepC 29 (by decide)),(zu 45 0 [37,61,13] (by decide)),(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨(R (zl 17 1 [16,21,25,1,49] (by decide)) u81 81),(zu 30 1 [31,26,62] (by decide)),bk113.1.2.2.1,(zl 63 1 [61,59,55,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.2.2.2,(zb 11 3 (by decide)),bk65.1.2.2.2.2,bk65.1.2.2.2.2⟩,(m.sepC 19 (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),bk113.2.1.2.2.1⟩,⟨⟨Z320,(zb 37 5 (by decide)),Z320,Z320⟩,(zu 23 0 [19,31,55] (by decide)),bk37.1.2.1.2,(R (zl 53 1 [52,55,49,61,37] (by decide)) u117 117)⟩,⟨⟨Z608,(R (R (R (m.outerC [1,35,42] (by decide)) u2 2) u43 43) u107 107),Z608,Z608⟩,(zl 26 1 [27,24,30,18,58] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zu 58 0 [59,62,26] (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 29 1 [28,31,13] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 19 1 (by decide)),Z158,Z158⟩,(m.sepC 20 (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(zu 51 0 [49,59,35] (by decide))⟩,⟨⟨Z353,(zb 49 4 (by decide)),Z353,Z353⟩,(zu 23 1 [21,31,7] (by decide)),bk101.2.1.1.1,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z687,(R (R (R (m.outerC [2,19,42] (by decide)) u3 3) u43 43) u107 107),Z687,Z687⟩,(zu 27 1 [25,31,59] (by decide)),(R u106 bk105.1.2.2.1 106),(R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28)⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 29 1 [25,13,61] (by decide)),(zu 47 1 [43,63,15] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z183,(zb 26 0 (by decide)),Z183,Z183⟩,(zu 21 1 [23,5,53] (by decide)),(zu 34 0 [35,38,50] (by decide)),(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z404,(m.conC 2 (by decide)),Z404,Z404⟩,(R (R (R (zl 25 0 [24,27,29,9,57] (by decide)) u10 10) u25 25) u28 28),bk101.2.2.2.2.1,(zl 55 0 [54,53,51,39,23] (by decide))⟩,⟨⟨(R (R Z745 u11 11) u13 13),(R (R (R (m.outerC [2,42,55] (by decide)) u3 3) u43 43) u107 107),(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,(zu 28 1 [29,20,12] (by decide)),(R u106 (zu 43 1 [41,35,59] (by decide)) 106),(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 17 1 [19,21,1] (by decide)),(zu 30 0 [28,26,14] (by decide)),bk49.1.2.2.2.2,(zu 63 1 [61,59,55] (by decide))⟩⟩,⟨⟨⟨Z287,(m.conC 11 (by decide)),Z287,Z287⟩,(zu 23 0 [22,21,31] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z555,(zb 62 0 (by decide)),Z555,Z555⟩,(R (R (R (zl 26 0 [27,24,30,18,10] (by decide)) u11 11) u25 25) u28 28),(zu 39 0 [37,35,47] (by decide)),(zu 57 0 [59,61,25] (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 29 0 [28,31,61] (by decide)),(R u106 (zu 45 1 [47,41,13] (by decide)) 106),(zu 62 0 [60,58,46] (by decide))⟩,⟨(zu 18 0 [19,26,50] (by decide)),(zu 30 1 [28,26,14] (by decide)),bk49.2.2.2.2.1,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.2.2.2,(zb 13 1 (by decide)),bk65.2.2.2.2.2,bk65.2.2.2.2.2⟩,(R (zl 19 0 [18,17,27,3,51] (by decide)) u28 28),(zu 31 1 [30,23,15] (by decide)),bk113.2.1.1.2⟩,⟨⟨Z333,(zb 43 0 (by decide)),Z333,Z333⟩,(zu 23 1 [22,21,31] (by decide)),bk37.1.1.2.2.1,(R (zl 53 1 [52,49,61,37,21] (by decide)) u117 117)⟩,⟨⟨Z613,(R (R (R (m.outerC [1,42,49] (by decide)) u2 2) u43 43) u107 107),Z613,Z613⟩,(zu 27 1 [26,25,31] (by decide)),(zu 39 1 [37,47,7] (by decide)),(zu 58 1 [59,62,26] (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 29 1 [28,25,61] (by decide)),(R (R (zl 46 1 [47,44,42,62,14] (by decide)) u107 107) u109 109),(zu 63 0 [62,61,47] (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(zb 19 5 (by decide)),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R u106 (zu 33 1 [35,37,41] (by decide)) 106),(zu 51 0 [55,59,19] (by decide))⟩,⟨⟨Z376,(zb 50 3 (by decide)),Z376,Z376⟩,(zu 23 1 [19,31,55] (by decide)),bk37.2.2.2.1,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R (R Z696 u10 10) u13 13),(R (m.outerC [2,22,55] (by decide)) u3 3),(R (R Z696 u10 10) u13 13),(R (R Z696 u10 10) u13 13)⟩,(zu 27 1 [31,19,11] (by decide)),(R u106 bk105.1.1.2.1 106),(zu 59 1 [51,43,27] (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zl 29 1 [31,25,21,13,61] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩⟩,⟨⟨⟨Z187,(zb 26 4 (by decide)),Z187,Z187⟩,(zl 21 1 [20,23,29,5,53] (by decide)),(zu 34 1 [35,50,2] (by decide)),(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨(R u106 Z498 106),(m.conC 8 (by decide)),(R u106 Z498 106),(R u106 Z498 106)⟩,(zu 25 1 [27,29,17] (by decide)),bk101.2.1.2.2.1,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R (R Z750 u11 11) u13 13),(R (m.outerC [2,47,62] (by decide)) u3 3),(R (R Z750 u11 11) u13 13),(R (R Z750 u11 11) u13 13)⟩,(zu 28 1 [30,24,60] (by decide)),(zu 43 1 [47,35,11] (by decide)),(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨(zu 17 1 [19,1,49] (by decide)),(zu 30 0 [26,14,62] (by decide)),bk49.2.1.1.1,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z291,(zb 34 1 (by decide)),Z291,Z291⟩,(zu 23 0 [22,19,7] (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨(R (R Z564 u73 73) u107 107),(R (R (R (R (m.outerC [1,2,42] (by decide)) u2 2) u3 3) u43 43) u107 107),(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R (R (zl 26 0 [27,30,18,10,58] (by decide)) u11 11) u28 28),(zu 39 0 [37,47,7] (by decide)),(R u106 (zu 57 1 [59,61,41] (by decide)) 106)⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zu 29 0 [31,25,21] (by decide)),(R u106 (zu 45 1 [41,37,61] (by decide)) 106),(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨(zu 18 1 [19,22,50] (by decide)),(zu 30 1 [26,22,14] (by decide)),bk49.2.1.2.2.2,(zb 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.2.2,(zb 7 2 (by decide)),bk65.1.1.2.2.2,bk65.1.1.2.2.2⟩,(zu 18 1 [22,26,50] (by decide)),(zu 31 0 [30,29,23] (by decide)),bk49.2.1.1.2.2⟩,⟨⟨(R Z296 u69 69),(zb 35 2 (by decide)),(R Z296 u69 69),(R Z296 u69 69)⟩,(zu 23 0 [21,19,31] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u28 28),(R (R (R (m.outerC [1,19,42] (by decide)) u2 2) u43 43) u107 107),(R (R (R Z588 u10 10) u11 11) u28 28),(R (R (R Z588 u10 10) u11 11) u28 28)⟩,(zu 26 1 [27,10,58] (by decide)),(zu 39 0 [47,55,7] (by decide)),(R u106 (zu 57 1 [61,49,41] (by decide)) 106)⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 29 0 [31,13,61] (by decide)),(m.sepC 46 (by decide)),(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1,(zb 14 0 (by decide)),bk65.2.2.1.1,bk65.2.2.1.1⟩,(zu 19 1 [23,27,51] (by decide)),(zu 31 1 [27,15,63] (by decide)),(zu 51 0 [50,55,19] (by decide))⟩,⟨⟨Z344,(zb 47 2 (by decide)),Z344,Z344⟩,(zu 23 1 [22,19,55] (by decide)),bk101.1.1.2.2.2,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z647,(R (R (R (m.outerC [1,42,62] (by decide)) u2 2) u43 43) u107 107),Z647,Z647⟩,(zu 27 1 [26,31,11] (by decide)),(zu 39 1 [47,55,7] (by decide)),(R (R (zl 58 1 [59,56,50,42,26] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zu 29 1 [31,25,13] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩⟩,⟨⟨⟨Z176,(zb 22 0 (by decide)),Z176,Z176⟩,(zl 21 0 [20,23,29,5,53] (by decide)),(zu 33 1 [35,49,1] (by decide)),(zu 51 1 [50,55,19] (by decide))⟩,⟨⟨Z396,(zb 55 0 (by decide)),Z396,Z396⟩,(zl 23 1 [22,21,31,7,55] (by decide)),bk37.2.1.2.2.1,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z713,(R (R (R (m.outerC [2,31,42] (by decide)) u3 3) u43 43) u107 107),Z713,Z713⟩,(zl 27 1 [26,31,19,11,59] (by decide)),(zu 43 0 [47,35,11] (by decide)),(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨(zl 15 1 [14,11,7,31,47] (by decide)),(zu 30 0 [31,28,62] (by decide)),bk113.1.1.1.1,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z262,(m.conC 5 (by decide)),Z262,Z262⟩,(zl 22 1 [23,20,18,30,54] (by decide)),(R (R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97) u107 107),(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨(R u106 Z503 106),(zb 60 1 (by decide)),(R u106 Z503 106),(R u106 Z503 106)⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(m.sepC 39 (by decide)),(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨(zl 14 1 [15,12,10,30,46] (by decide)),(zu 28 1 [20,12,60] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zu 61 1 [63,45,29] (by decide))⟩,⟨(R (zl 17 1 [16,19,21,25,1] (by decide)) u81 81),(zu 30 1 [31,28,62] (by decide)),bk113.1.1.2.2.1,(zu 63 1 [55,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.2.2.1,(zb 11 0 (by decide)),bk65.1.2.2.2.1,bk65.1.2.2.2.1⟩,(R (zl 18 1 [19,16,22,26,50] (by decide)) u81 81),(R (zl 31 0 [30,29,27,23,15] (by decide)) u28 28),bk113.2.2.2.1⟩,⟨⟨Z308,(zb 37 1 (by decide)),Z308,Z308⟩,(zu 23 0 [21,31,55] (by decide)),(m.sepC 37 (by decide)),(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z597,(R (R (R (m.outerC [1,26,42] (by decide)) u2 2) u43 43) u107 107),Z597,Z597⟩,(zu 26 1 [24,10,58] (by decide)),(zu 39 1 [38,47,55] (by decide)),(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121)⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 29 0 [21,13,61] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.1,(zb 14 4 (by decide)),bk65.2.1.2.2.1,bk65.2.1.2.2.1⟩,(zl 19 1 [18,17,27,3,51] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(zu 51 0 [49,55,59] (by decide))⟩,⟨⟨(R Z349 u69 69),(zb 47 5 (by decide)),(R Z349 u69 69),(R Z349 u69 69)⟩,(zu 23 1 [21,19,31] (by decide)),bk101.1.1.2.1,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z671,(R (m.outerC [2,11,50] (by decide)) u3 3),Z671,Z671⟩,(zu 27 1 [26,11,59] (by decide)),(R u106 bk105.1.1.2.2.1 106),(R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28)⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 29 1 [31,13,61] (by decide)),(zu 47 1 [46,43,15] (by decide)),(zu 63 0 [61,59,47] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 25 3 (by decide)),Z180,Z180⟩,(zu 21 1 [23,17,5] (by decide)),(R u106 (zu 33 1 [41,49,1] (by decide)) 106),(zu 51 1 [49,55,59] (by decide))⟩,⟨⟨Z401,(m.conC 9 (by decide)),Z401,Z401⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zl 38 0 [39,34,46,54,6] (by decide)),(m.sepC 55 (by decide))⟩,⟨⟨Z722,(R (R (R (m.outerC [2,42,47] (by decide)) u3 3) u43 43) u107 107),Z722,Z722⟩,(R (R (zl 28 0 [29,24,20,12,60] (by decide)) u13 13) u25 25),(R u106 (zu 43 1 [41,47,35] (by decide)) 106),(R (R (R (zl 60 0 [61,62,56,52,44] (by decide)) u45 45) u53 53) u57 57)⟩,⟨(zu 17 0 [19,25,49] (by decide)),(zu 30 0 [31,22,14] (by decide)),bk49.1.2.1.2.2,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨Z284,(zb 31 3 (by decide)),Z284,Z284⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(zu 53 0 [55,49,21] (by decide))⟩,⟨⟨Z543,(zb 61 3 (by decide)),Z543,Z543⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 39 0 [38,47,55] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 29 0 [28,31,25] (by decide)),(R (R (zl 45 0 [44,47,41,61,13] (by decide)) u42 42) u45 45),(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨(m.sepC 18 (by decide)),(zu 30 1 [31,22,14] (by decide)),bk113.1.2.1.2,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.1.1.1,(zb 11 4 (by decide)),bk65.2.1.1.1,bk65.2.1.1.1⟩,(R (zl 19 0 [18,17,23,27,3] (by decide)) u28 28),(R (zl 31 0 [30,27,23,15,63] (by decide)) u28 28),bk113.2.1.2.1⟩,⟨⟨(R (R Z323 u3 3) u5 5),(zb 38 0 (by decide)),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(zu 23 0 [19,7,55] (by decide)),bk37.1.2.2.1,(R (zl 53 1 [52,55,49,61,21] (by decide)) u117 117)⟩,⟨⟨Z610,(R (R (R (m.outerC [1,37,42] (by decide)) u2 2) u43 43) u107 107),Z610,Z610⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zu 58 0 [59,50,26] (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 29 1 [28,31,61] (by decide)),(zu 46 1 [38,62,14] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 19 2 (by decide)),Z159,Z159⟩,(zu 20 0 [21,22,28] (by decide)),(m.sepC 33 (by decide)),(zu 51 0 [49,59,19] (by decide))⟩,⟨⟨Z370,(zb 49 5 (by decide)),Z370,Z370⟩,(zu 23 1 [21,31,55] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R (R (R (m.outerC [2,21,42] (by decide)) u3 3) u43 43) u107 107),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,(zu 27 1 [25,19,11] (by decide)),(R u106 bk105.1.2.2.2.1 106),(zu 59 1 [57,63,27] (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 29 1 [21,13,61] (by decide)),(zu 47 1 [39,63,15] (by decide)),(zu 63 0 [61,47,31] (by decide))⟩⟩,⟨⟨⟨Z184,(zb 26 1 (by decide)),Z184,Z184⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43),(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z405,(zb 59 0 (by decide)),Z405,Z405⟩,(R (R (R (zl 25 0 [24,27,17,9,57] (by decide)) u10 10) u25 25) u28 28),bk101.2.2.2.2.2,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨(R (R Z746 u11 11) u13 13),(R (R (R (m.outerC [2,42,59] (by decide)) u3 3) u43 43) u107 107),(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,(zu 28 1 [29,20,60] (by decide)),(R u106 (zu 43 1 [41,35,11] (by decide)) 106),(m.sepC 61 (by decide))⟩,⟨(zu 17 1 [19,21,49] (by decide)),(zu 30 0 [28,22,62] (by decide)),bk49.1.2.2.2.1,(zu 63 1 [61,59,47] (by decide))⟩⟩,⟨⟨⟨Z288,(zb 33 4 (by decide)),Z288,Z288⟩,(zu 23 0 [22,21,7] (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨(R (R Z560 u73 73) u107 107),(m.conC 6 (by decide)),(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,(R (R (zl 26 0 [27,24,30,18,58] (by decide)) u25 25) u28 28),(zu 39 0 [37,35,55] (by decide)),(zu 57 0 [59,49,25] (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 29 0 [28,25,21] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zu 62 0 [60,58,30] (by decide))⟩,⟨(zu 18 0 [22,26,50] (by decide)),(zu 30 1 [28,26,62] (by decide)),bk49.2.2.2.2.2,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.1.2.2,(zb 13 2 (by decide)),bk65.2.2.1.2.2,bk65.2.2.1.2.2⟩,(R (zl 19 0 [18,23,27,3,51] (by decide)) u28 28),(zu 31 1 [29,23,15] (by decide)),(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z334,(zb 45 1 (by decide)),Z334,Z334⟩,(zu 23 1 [22,21,7] (by decide)),bk37.1.2.2.2.1,(m.sepC 54 (by decide))⟩,⟨⟨Z614,(R (R (R (m.outerC [1,42,50] (by decide)) u2 2) u43 43) u107 107),Z614,Z614⟩,(zu 27 1 [26,25,19] (by decide)),(zu 39 1 [37,55,7] (by decide)),(zu 58 1 [59,50,26] (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 29 1 [28,21,13] (by decide)),(R (R (zl 46 1 [44,42,38,62,14] (by decide)) u107 107) u109 109),(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 21 1 (by decide)),Z172,Z172⟩,(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zu 33 1 [35,37,49] (by decide)),(zu 51 0 [55,35,19] (by decide))⟩,⟨⟨Z377,(zb 50 4 (by decide)),Z377,Z377⟩,(zu 23 1 [19,7,55] (by decide)),bk37.2.2.2.2.1,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R Z697 u10 10),(R (R (R (m.outerC [2,25,42] (by decide)) u3 3) u43 43) u107 107),(R Z697 u10 10),(R Z697 u10 10)⟩,(zu 27 1 [31,19,59] (by decide)),(R u106 bk105.2.1.1.1 106),(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(m.sepC 30 (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩⟩,⟨⟨⟨Z192,(zb 26 5 (by decide)),Z192,Z192⟩,(zl 21 1 [20,17,29,5,53] (by decide)),(zu 34 1 [38,50,2] (by decide)),(zu 51 1 [55,35,19] (by decide))⟩,⟨⟨Z499,(zb 59 3 (by decide)),Z499,Z499⟩,(zu 25 1 [27,29,57] (by decide)),bk101.2.1.2.2.2,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z761,(R (R (m.outerC [13,25,42] (by decide)) u43 43) u107 107),Z761,Z761⟩,(zu 28 1 [30,12,60] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨(zu 17 1 [21,25,1] (by decide)),(zu 30 0 [22,14,62] (by decide)),bk49.1.1.2.2.1,(zu 63 1 [61,47,31] (by decide))⟩⟩,⟨⟨⟨Z292,(zb 34 2 (by decide)),Z292,Z292⟩,(zu 23 0 [22,19,55] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(R (zl 53 0 [52,49,61,37,21] (by decide)) u53 53)⟩,⟨⟨Z565,(R (R (R (m.outerC [1,7,42] (by decide)) u2 2) u43 43) u107 107),Z565,Z565⟩,(R (R (zl 26 0 [24,30,18,10,58] (by decide)) u11 11) u25 25),(zu 39 0 [37,55,7] (by decide)),(zu 57 1 [59,61,25] (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 29 0 [31,25,13] (by decide)),(R u106 (zu 45 1 [41,37,13] (by decide)) 106),(zu 62 1 [63,58,46] (by decide))⟩,⟨(zu 18 1 [19,26,2] (by decide)),(zu 30 1 [26,22,62] (by decide)),bk49.2.1.2.2.1,(zb 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.2.1.1,(zb 7 3 (by decide)),bk65.1.2.1.1,bk65.1.2.1.1⟩,(zu 18 1 [22,2,50] (by decide)),(zu 31 0 [30,29,63] (by decide)),(zl 50 0 [51,54,58,34,18] (by decide))⟩,⟨⟨(R Z297 u69 69),(zb 35 3 (by decide)),(R Z297 u69 69),(R Z297 u69 69)⟩,(zu 23 0 [21,19,7] (by decide)),bk37.1.1.1.1,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨(R (R (R Z589 u10 10) u11 11) u28 28),(R (R (R (m.outerC [1,21,42] (by decide)) u2 2) u43 43) u107 107),(R (R (R Z589 u10 10) u11 11) u28 28),(R (R (R Z589 u10 10) u11 11) u28 28)⟩,(zu 26 1 [24,30,10] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zu 57 1 [61,49,25] (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zu 62 1 [54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1,(zb 14 1 (by decide)),bk65.2.2.1.2.1,bk65.2.2.1.2.1⟩,(zl 19 1 [18,17,23,27,3] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zu 51 0 [50,59,35] (by decide))⟩,⟨⟨Z345,(zb 47 3 (by decide)),Z345,Z345⟩,(zu 23 1 [22,31,7] (by decide)),bk101.1.2.1.1,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R (m.outerC [2,7,42] (by decide)) u3 3) u43 43) u107 107),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,(zu 27 1 [26,31,59] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(R (R (zl 58 1 [56,62,50,42,26] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zu 29 1 [31,25,61] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z177,(zb 25 0 (by decide)),Z177,Z177⟩,(zl 21 0 [23,17,29,5,53] (by decide)),(R u106 (zu 33 1 [37,41,49] (by decide)) 106),(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z397,(zb 55 1 (by decide)),Z397,Z397⟩,(zu 24 1 [25,26,28] (by decide)),bk37.2.1.2.2.2,(R (zl 54 1 [55,52,50,62,38] (by decide)) u117 117)⟩,⟨⟨Z718,(R (R (R (m.outerC [2,35,42] (by decide)) u3 3) u43 43) u107 107),Z718,Z718⟩,(zl 27 1 [25,31,19,11,59] (by decide)),(zu 43 0 [47,59,11] (by decide)),(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨(m.sepC 17 (by decide)),(zu 30 0 [31,26,22] (by decide)),(R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u117 117) u121 121),(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨Z263,(zb 31 0 (by decide)),Z263,Z263⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(m.sepC 35 (by decide)),(m.sepC 53 (by decide))⟩,⟨⟨(R u106 Z504 106),(m.conC 1 (by decide)),(R u106 Z504 106),(R u106 Z504 106)⟩,(zl 25 1 [24,27,29,9,57] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨(zl 14 1 [15,12,6,30,46] (by decide)),(zl 28 1 [29,30,24,12,60] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨(R (zl 17 1 [16,19,21,25,49] (by decide)) u81 81),(zu 30 1 [31,26,22] (by decide)),bk113.1.1.2.1,(zl 63 1 [62,61,59,55,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.2,(zb 11 1 (by decide)),bk65.1.2.1.2,bk65.1.2.1.2⟩,(R (zl 18 1 [19,16,26,2,50] (by decide)) u81 81),(R (zl 31 0 [30,29,27,23,63] (by decide)) u28 28),bk113.2.2.1.2.2⟩,⟨⟨Z309,(zb 37 3 (by decide)),Z309,Z309⟩,(zu 23 0 [21,7,55] (by decide)),bk37.1.1.2.2.2,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z602,(R (R (R (m.outerC [1,28,42] (by decide)) u2 2) u43 43) u107 107),Z602,Z602⟩,(zu 26 1 [30,10,58] (by decide)),(zu 39 1 [38,47,7] (by decide)),(m.sepC 58 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 29 1 [28,31,25] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 14 5 (by decide)),Z139,Z139⟩,(zl 19 1 [18,23,27,3,51] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(zu 51 0 [49,55,35] (by decide))⟩,⟨⟨(R Z350 u69 69),(zb 49 1 (by decide)),(R Z350 u69 69),(R Z350 u69 69)⟩,(zu 23 1 [21,19,7] (by decide)),bk101.1.2.2.2.1,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨Z685,(R (R (R (m.outerC [2,13,42] (by decide)) u3 3) u43 43) u107 107),Z685,Z685⟩,(zu 27 1 [25,31,19] (by decide)),(R u106 bk105.1.2.1.1 106),(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 29 1 [25,21,13] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z181,(zb 25 4 (by decide)),Z181,Z181⟩,(zu 21 1 [23,17,53] (by decide)),(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(zu 51 1 [49,55,35] (by decide))⟩,⟨⟨Z402,(zb 55 4 (by decide)),Z402,Z402⟩,(R (R (R (zl 25 0 [24,27,29,17,9] (by decide)) u10 10) u25 25) u28 28),bk101.2.2.1.2.2,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨Z723,(R (R (R (m.outerC [2,42,49] (by decide)) u3 3) u43 43) u107 107),Z723,Z723⟩,(R (R (zl 28 0 [30,24,20,12,60] (by decide)) u13 13) u25 25),(R u106 (zu 43 1 [41,47,59] (by decide)) 106),(zu 60 1 [61,62,28] (by decide))⟩,⟨(zu 17 0 [21,25,49] (by decide)),(zu 30 0 [31,22,62] (by decide)),bk49.1.2.1.1,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z285,(zb 31 4 (by decide)),Z285,Z285⟩,(m.sepC 23 (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z544,(zb 61 4 (by decide)),Z544,Z544⟩,(m.sepC 26 (by decide)),(zu 39 0 [38,47,7] (by decide)),(m.sepC 57 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 29 0 [28,31,21] (by decide)),(R u106 (zu 45 1 [47,41,37] (by decide)) 106),(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(zu 18 0 [19,22,26] (by decide)),(zu 30 1 [31,22,62] (by decide)),bk113.1.1.1.2,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2,(zb 11 5 (by decide)),bk65.1.1.1.2,bk65.1.1.1.2⟩,(R (zl 19 0 [18,17,23,27,51] (by decide)) u28 28),(R (zl 31 0 [29,27,23,15,63] (by decide)) u28 28),bk113.2.2.1.2.1⟩,⟨⟨Z331,(zb 38 3 (by decide)),Z331,Z331⟩,(zu 23 0 [31,7,55] (by decide)),bk37.1.1.1.2,(R (zl 53 1 [52,55,49,37,21] (by decide)) u117 117)⟩,⟨⟨Z611,(R (R (R (m.outerC [1,38,42] (by decide)) u2 2) u43 43) u107 107),Z611,Z611⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zu 58 0 [62,50,26] (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 29 1 [28,25,21] (by decide)),(R (R (zl 46 1 [47,44,42,38,62] (by decide)) u107 107) u109 109),(zu 63 0 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 19 3 (by decide)),Z160,Z160⟩,(zu 20 1 [21,22,28] (by decide)),(zu 33 0 [35,37,49] (by decide)),(zu 51 0 [49,35,19] (by decide))⟩,⟨⟨Z374,(zb 50 0 (by decide)),Z374,Z374⟩,(zu 23 1 [21,7,55] (by decide)),(m.sepC 38 (by decide)),(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R (m.outerC [2,22,26] (by decide)) u3 3),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,(zu 27 1 [25,19,59] (by decide)),(R u106 bk105.1.2.2.2.2 106),(zu 59 1 [63,51,27] (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zl 29 1 [28,31,25,21,13] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zu 63 0 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Z185,(zb 26 2 (by decide)),Z185,Z185⟩,(zl 21 1 [20,23,17,29,53] (by decide)),(zu 34 1 [35,38,50] (by decide)),(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Z496,(zb 59 1 (by decide)),Z496,Z496⟩,(R (R (zl 25 0 [24,29,17,9,57] (by decide)) u10 10) u25 25),bk101.2.1.1.2,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R (R (m.outerC [2,42,61] (by decide)) u3 3) u43 43) u107 107),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,(zu 28 1 [29,12,60] (by decide)),(R u106 (zu 43 1 [41,59,11] (by decide)) 106),(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨(zu 17 1 [19,25,1] (by decide)),(zu 30 0 [26,22,14] (by decide)),bk49.1.2.2.1,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z289,(zb 33 5 (by decide)),Z289,Z289⟩,(zu 23 0 [22,21,55] (by decide)),(zu 35 1 [39,43,3] (by decide)),(zu 53 0 [49,61,21] (by decide))⟩,⟨⟨(R (R Z561 u73 73) u107 107),(zb 62 4 (by decide)),(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,(R (R (R (zl 26 0 [27,24,30,10,58] (by decide)) u11 11) u25 25) u28 28),(zu 39 0 [37,35,7] (by decide)),(zu 57 0 [61,49,25] (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 29 0 [28,25,13] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zu 62 0 [54,46,30] (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(zu 30 1 [28,22,14] (by decide)),bk49.2.2.2.1,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.2.1,(zb 13 3 (by decide)),bk65.2.2.2.1,bk65.2.2.2.1⟩,(R (zl 19 0 [17,23,27,3,51] (by decide)) u28 28),(zu 31 1 [29,15,63] (by decide)),(m.sepC 51 (by decide))⟩,⟨⟨Z335,(m.conC 4 (by decide)),Z335,Z335⟩,(zu 23 1 [22,21,55] (by decide)),bk37.1.2.2.2.2,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨Z615,(R (R (R (m.outerC [1,42,55] (by decide)) u2 2) u43 43) u107 107),Z615,Z615⟩,(zu 27 1 [26,25,11] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zu 58 1 [62,50,26] (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 29 1 [28,21,61] (by decide)),(m.sepC 47 (by decide)),(zu 63 0 [62,59,55] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 21 2 (by decide)),Z173,Z173⟩,(m.sepC 21 (by decide)),(zu 33 1 [35,37,1] (by decide)),(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z378,(zb 50 5 (by decide)),Z378,Z378⟩,(zu 23 1 [31,7,55] (by decide)),bk37.2.2.2.2.2,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z698,(R (R (R (m.outerC [2,26,42] (by decide)) u3 3) u43 43) u107 107),Z698,Z698⟩,(zu 27 1 [31,11,59] (by decide)),(R u106 (zl 41 1 [43,45,33,57,9] (by decide)) 106),(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨(zl 15 1 [14,13,11,7,31] (by decide)),(zu 30 0 [31,28,26] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z193,(zb 28 0 (by decide)),Z193,Z193⟩,(zl 21 1 [23,17,29,5,53] (by decide)),(R (R (zl 34 1 [35,32,38,42,50] (by decide)) u97 97) u107 107),(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨(R u106 Z500 106),(zb 59 4 (by decide)),(R u106 Z500 106),(R u106 Z500 106)⟩,(zu 25 1 [27,17,9] (by decide)),bk101.2.2.1.1,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨Z763,(R (R (m.outerC [25,42,61] (by decide)) u43 43) u107 107),Z763,Z763⟩,(zu 28 1 [24,20,12] (by decide)),(zu 43 1 [35,59,11] (by decide)),(zu 61 1 [60,63,57] (by decide))⟩,⟨(zu 17 1 [21,25,49] (by decide)),(zu 30 1 [31,28,26] (by decide)),(zl 49 0 [51,53,57,33,17] (by decide)),(zu 63 1 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Z293,(zb 34 5 (by decide)),Z293,Z293⟩,(zu 23 0 [22,31,7] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨Z583,(R (R (R (m.outerC [1,11,42] (by decide)) u2 2) u43 43) u107 107),Z583,Z583⟩,(zu 26 1 [27,24,58] (by decide)),(zu 39 0 [35,47,55] (by decide)),(R u106 (zu 57 1 [59,49,41] (by decide)) 106)⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 29 0 [31,25,61] (by decide)),(R u106 (zu 45 1 [41,61,13] (by decide)) 106),(zu 62 1 [63,54,46] (by decide))⟩,⟨(zu 18 1 [19,26,50] (by decide)),(zu 30 1 [26,14,62] (by decide)),bk49.2.1.2.1,(zb 6 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
