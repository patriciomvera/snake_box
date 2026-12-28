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
private def s34911 : Store4 := (node (node (node (node (node (node (lf 69253) (lf 212253) (lf 69253) (lf 69253)) (lf 12530342776454) (lf 15696548434117) (lf 6453313995429153830)) (node (node (lf 14041896524420) (lf 212325) (lf 14041896524420) (lf 14041896524420)) (lf 8737020433) (lf 24945231) (lf 34019318445)) (node (node (lf 14730437144198) (lf 28507703372) (lf 14730437144198) (lf 14730437144198)) (lf 31747609) (lf 64334485) (lf 17350658476212)) (node (lf 13036175903) (lf 34006723229) (lf 34284617431) (lf 9024755801373886))) (node (node (node (lf 52236935) (lf 220461) (lf 52236935) (lf 52236935)) (lf 48847019) (lf 31058660999) (lf 16267922985)) (node (node (lf 27829018247) (lf 221553) (lf 27829018247) (lf 27829018247)) (lf 32392961681) (lf 62758543) (lf 17074789935)) (node (node (lf 48839835) (lf 33342163064) (lf 48839835) (lf 48839835)) (lf 25416263323) (lf 16265818649) (lf 34290380471)) (node (lf 30241275545) (lf 8470158879) (lf 13044068897) (lf 17346912865))) (node (node (node (lf 27015844487) (lf 211265) (lf 27015844487) (lf 27015844487)) (lf 8468059663) (lf 8177645701663940) (lf 31333388969)) (node (node (lf 7329364009621640) (lf 210303) (lf 7329364009621640) (lf 7329364009621640)) (lf 48852147) (lf 13040390673) (lf 17486885526702)) (node (node (lf 7753502233798796) (lf 28768275502) (lf 7753502233798796) (lf 7753502233798796)) (lf 8740173357) (lf 30255977113) (lf 34291971771)) (node (lf 84517) (lf 34275686071) (lf 9022690990071968) (lf 34560918209))) (node (node (node (lf 72205) (lf 218445) (lf 72205) (lf 72205)) (lf 8386960926002318) (lf 20220429) (lf 16806894157)) (node (node (lf 14589506955908) (lf 28498266152) (lf 14589506955908) (lf 14589506955908)) (lf 33199842967) (lf 30253879953) (lf 9023792384942256)) (node (node (lf 6696047194221710) (lf 30120414304) (lf 6696047194221710) (lf 6696047194221710)) (lf 25953662645) (lf 34016180893) (lf 9024618900871356)) (node (lf 15692245060228) (lf 17618139969696) (lf 61196997) (lf 220075)))) (node (node (node (node (lf 43324037) (lf 220445) (lf 43324037) (lf 43324037)) (lf 86569) (lf 15696548432516) (lf 61197991)) (node (node (lf 6316368399) (lf 210279) (lf 6316368399) (lf 6316368399)) (lf 15183667753) (lf 29138503) (lf 17349582624940)) (node (node (lf 29167530645) (lf 56207492) (lf 29167530645) (lf 29167530645)) (lf 13914649) (lf 64860887) (lf 17077431863)) (node (lf 8732817937) (lf 8740697647) (lf 34284617375) (lf 17347443313))) (node (node (node (lf 43855495) (lf 214325) (lf 43855495) (lf 43855495)) (lf 5408122769615898636) (lf 15833181032070) (lf 15194180137)) (node (node (lf 14179607584911) (lf 214393) (lf 14179607584911) (lf 14179607584911)) (lf 25950509713) (lf 15187877449) (lf 32409243311)) (node (node (lf 12498256413) (lf 28760411152) (lf 12498256413) (lf 12498256413)) (lf 33738290843) (lf 33479307991) (lf 17487959272630)) (node (lf 21650289297) (lf 25954186935) (lf 6345578553394896928) (lf 17345864257))) (node (node (node (lf 20573393541) (lf 222127) (lf 20573393541) (lf 20573393541)) (lf 5444221935647476750) (lf 8177645701663880) (lf 33481411273)) (node (node (lf 7330465535301768) (lf 219519) (lf 7330465535301768) (lf 7330465535301768)) (lf 32932981397) (lf 32401366729) (lf 6633282059200667696)) (node (node (lf 19662100250126) (lf 28770372662) (lf 19662100250126) (lf 19662100250126)) (lf 16793237037) (lf 8741146621743256) (lf 129661)) (node (lf 13569907237) (lf 34275679903) (lf 117988) (lf 34560402145))) (node (node (node (lf 10346576397) (lf 218447) (lf 10346576397) (lf 10346576397)) (lf 8737021485) (lf 5984586550283110412) (lf 16805841453)) (node (node (lf 24603603607) (lf 28499839022) (lf 24603603607) (lf 24603603607)) (lf 16930540709014) (lf 8459670569193616) (lf 16807938613)) (node (node (lf 7824008820894862) (lf 33341639800) (lf 7824008820894862) (lf 7824008820894862)) (lf 25416264365) (lf 34015124125) (lf 9024618093459644)) (node (lf 13838864935) (lf 13576213061) (lf 64342725) (lf 211217)))) (node (node (node (node (lf 51714693) (lf 217375) (lf 51714693) (lf 51714693)) (lf 8174891678910600) (lf 28911178439) (lf 64868007)) (node (node (lf 21378702983) (lf 203119) (lf 21378702983) (lf 21378702983)) (lf 25950510765) (lf 29138447) (lf 15195754063)) (node (node (lf 7610840062175368) (lf 32267896944) (lf 7610840062175368) (lf 7610840062175368)) (lf 31752745) (lf 58568343) (lf 34290921191)) (node (lf 13027783185) (lf 17062723127) (lf 34284084895) (lf 17347441249))) (node (node (node (lf 70153) (lf 210231) (lf 70153) (lf 70153)) (lf 31856089741) (lf 11964549641) (lf 16270021193)) (node (node (lf 4901607445747996680) (lf 199555) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 32397157033) (lf 15187877393) (lf 34288291535)) (node (node (lf 19528695167500) (lf 28763556892) (lf 19528695167500) (lf 19528695167500)) (lf 33738815131) (lf 33477209753) (lf 9024343486091480)) (node (lf 30241274513) (lf 25954184879) (lf 34553052833) (lf 34560932593))) (node (node (node (lf 27017941637) (lf 211273) (lf 27017941637) (lf 27017941637)) (lf 23802498703) (lf 105676) (lf 32407655081)) (node (node (lf 24333593221) (lf 28491974672) (lf 24333593221) (lf 24333593221)) (lf 16792832795796) (lf 32401366673) (lf 34557255345)) (node (node (lf 19666403081742) (lf 28772994112) (lf 19666403081742) (lf 19666403081742)) (lf 16794286645) (lf 16802691613) (lf 6849983638762731580)) (node (lf 24337795717) (lf 5769115597764845600) (lf 28625477) (lf 34559353537))) (node (node (node (lf 27555865229) (lf 200029) (lf 27555865229) (lf 27555865229)) (lf 6589010449) (lf 54893197) (lf 32408718029)) (node (node (lf 28904862359) (lf 28501936182) (lf 28904862359) (lf 28904862359)) (lf 14445097) (lf 56994501) (lf 33484557013)) (node (node (lf 4437326353) (lf 30657809508) (lf 4437326353) (lf 4437326353)) (lf 25953659565) (lf 17347430946972) (lf 34560929503)) (node (lf 31050257063) (lf 27567426181) (lf 118375) (lf 218385)))) (node (node (node (node (lf 6907426824589445) (lf 214313) (lf 6907426824589445) (lf 6907426824589445)) (lf 87595) (lf 28909604487) (lf 16270021223)) (node (node (lf 27824824975) (lf 215409) (lf 27824824975) (lf 27824824975)) (lf 23802499729) (lf 62759631) (lf 15195741743)) (node (node (lf 14864921995400) (lf 30120937568) (lf 14864921995400) (lf 14864921995400)) (lf 21586252953130) (lf 8670640305179798) (lf 33485082295)) (node (lf 25946308253) (lf 8471211551) (lf 17484870425758) (lf 17347428929))) (node (node (node (lf 9808654857) (lf 220471) (lf 9808654857) (lf 9808654857)) (lf 8316454742348940) (lf 5912387393181747208) (lf 32407670473)) (node (node (lf 4902734447180520456) (lf 215421) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 8457467243090064) (lf 15192072781) (lf 17487022116046)) (node (node (lf 29711743629) (lf 28766702632) (lf 29711743629) (lf 29711743629)) (lf 8809175004832938) (lf 33477208777) (lf 17625670865112)) (node (lf 30249665177) (lf 34276212399) (lf 9022690991124688) (lf 34560930529))) (node (node (node (lf 27022140041) (lf 218441) (lf 27022140041) (lf 27022140041)) (lf 32128196239) (lf 28615245) (lf 121453)) (node (node (lf 28629609093) (lf 28495120412) (lf 28629609093) (lf 28629609093)) (lf 21318891761190) (lf 32405562061) (lf 9023792654438576)) (node (node (lf 25677872783) (lf 28776139852) (lf 25677872783) (lf 25677872783)) (lf 8201198109) (lf 34016180949) (lf 34560400093)) (node (lf 30783396517) (lf 34544646817) (lf 26511909) (lf 9059872259817664))) (node (node (node (lf 27560057477) (lf 217441) (lf 27560057477) (lf 27560057477)) (lf 15179472401) (lf 62233229) (lf 32408705709)) (node (node (lf 28904861319) (lf 28504557632) (lf 28904861319) (lf 28904861319)) (lf 17067545) (lf 64338645) (lf 34021427893)) (node (node (lf 8732818969) (lf 33879035004) (lf 8732818969) (lf 8732818969)) (lf 34007775917) (lf 13044063775) (lf 9024756340350174)) (node (lf 24607805063) (lf 30791801541) (lf 27577895) (lf 214297))))) (node (node (node (node (node (lf 68740) (lf 215325) (lf 68740) (lf 68740)) (lf 15829952975015) (lf 14595962014340) (lf 62771943)) (node (node (lf 14041899671693) (lf 216421) (lf 14041899671693) (lf 14041899671693)) (lf 15183667757) (lf 29139535) (lf 17349582637260)) (node (node (lf 78361) (lf 28776138828) (lf 78361) (lf 78361)) (lf 17066537) (lf 8600134121523348) (lf 17350251358388)) (node (lf 4436800017) (lf 6768412433930396) (lf 30257557151) (lf 8989227831901374))) (node (node (node (lf 39657095) (lf 210223) (lf 39657095) (lf 39657095)) (lf 48848043) (lf 31060758151) (lf 14119899689)) (node (node (lf 27829026447) (lf 202103) (lf 27829026447) (lf 27829026447)) (lf 25950509737) (lf 8389164252630158) (lf 12886153763527726)) (node (node (lf 80413) (lf 33879033980) (lf 80413) (lf 80413)) (lf 33738290867) (lf 16263713305) (lf 33212444343)) (node (lf 25946308241) (lf 17062194735) (lf 6345578553394901072) (lf 17346912833))) (node (node (node (lf 22722974343) (lf 213313) (lf 22722974343) (lf 22722974343)) (lf 14914706959) (lf 7614145052117128) (lf 33483510501)) (node (node (lf 7330463521249416) (lf 211867) (lf 7330463521249416) (lf 7330463521249416)) (lf 21181183846948) (lf 15187874321) (lf 123505)) (node (node (lf 7753502637238412) (lf 28501412916) (lf 7753502637238412) (lf 7753502637238412)) (lf 8740173341) (lf 33479307929) (lf 66713851)) (node (lf 7125357093) (lf 25683648159) (lf 9022690721636512) (lf 34560406257))) (node (node (node (lf 6047408653) (lf 221517) (lf 6047408653) (lf 6047408653)) (lf 8386960790473870) (lf 28621389) (lf 16806894125)) (node (node (lf 14592728181380) (lf 28766701608) (lf 14592728181380) (lf 14592728181380)) (lf 33201942167) (lf 32401363601) (lf 125557)) (node (node (lf 7821947101064334) (lf 30657285220) (lf 7821947101064334) (lf 7821947101064334)) (lf 25953662637) (lf 34015128269) (lf 9024618900863164)) (node (lf 85543) (lf 17618139963552) (lf 61196965) (lf 222127)))) (node (node (node (node (lf 51712645) (lf 210207) (lf 51712645) (lf 51712645)) (lf 5335924437551695880) (lf 101959) (lf 64872167)) (node (node (lf 10611335695) (lf 214375) (lf 10611335695) (lf 10611335695)) (lf 15179469329) (lf 20745743) (lf 17349177612460)) (node (node (lf 29165431433) (lf 30120413280) (lf 29165431433) (lf 29165431433)) (lf 31746601) (lf 56995479) (lf 16271593015)) (node (lf 13027785233) (lf 8740697631) (lf 34284089039) (lf 17347443297))) (node (node (node (lf 52244103) (lf 217397) (lf 52244103) (lf 52244103)) (lf 5408123594653062156) (lf 15834254773894) (lf 16267921993)) (node (node (lf 14179607584390) (lf 215971) (lf 14179607584390) (lf 14179607584390)) (lf 32397157037) (lf 10892382737) (lf 34288819919)) (node (node (lf 19524392860172) (lf 28494072856) (lf 19524392860172) (lf 19524392860172)) (lf 25684698795) (lf 30255984281) (lf 127609)) (node (lf 25946307225) (lf 25954186927) (lf 6345578553393848352) (lf 17345856065))) (node (node (node (lf 22720877189) (lf 200005) (lf 22720877189) (lf 22720877189)) (lf 5444222897855681550) (lf 8177645701662856) (lf 33481411241)) (node (node (lf 21112367749) (lf 221567) (lf 21112367749) (lf 21112367749)) (lf 32930876053) (lf 28105872017) (lf 6633810031209914416)) (node (node (lf 19666395217422) (lf 28502985786) (lf 19666395217422) (lf 19666395217422)) (lf 16793237021) (lf 113245) (lf 6849983639570143324)) (node (lf 24338846373) (lf 8950050334530718) (lf 117349) (lf 34560402113))) (node (node (node (lf 21110266501) (lf 221519) (lf 21110266501) (lf 21110266501)) (lf 6589012497) (lf 54893253) (lf 14656248365)) (node (node (lf 28898570903) (lf 28768274478) (lf 28898570903) (lf 28898570903)) (lf 16929599868054) (lf 110293) (lf 34022484709)) (node (node (lf 7824008685366414) (lf 33878510716) (lf 7824008685366414) (lf 7824008685366414)) (lf 25416264349) (lf 17347430951116) (lf 17074798143)) (node (lf 13838868007) (lf 43512797253) (lf 64342693) (lf 213265)))) (node (node (node (node (lf 43330181) (lf 218399) (lf 43330181) (lf 43330181)) (lf 15965644998792) (lf 31058662087) (lf 60657319)) (node (node (lf 23526186631) (lf 205711) (lf 23526186631) (lf 23526186631)) (lf 23802501777) (lf 6020685853485730830) (lf 15195754031)) (node (node (lf 14864921996436) (lf 33341638776) (lf 14864921996436) (lf 14864921996436)) (lf 31752729) (lf 64859847) (lf 34290921175)) (node (lf 13036175897) (lf 8740691487) (lf 17484870429902) (lf 17347441217))) (node (node (node (lf 5509489161) (lf 214327) (lf 5509489161) (lf 5509489161)) (lf 6626779844921484) (lf 14116229641) (lf 16270021161)) (node (node (lf 4902733345654839304) (lf 201607) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 32392958609) (lf 13040392777) (lf 34288291503)) (node (node (lf 21112892045) (lf 28495645726) (lf 21112892045) (lf 21112892045)) (lf 25145726619) (lf 30255983305) (lf 17625670871272)) (node (lf 30249665181) (lf 25954184863) (lf 34553051857) (lf 34560932577))) (node (node (node (lf 27022135941) (lf 213321) (lf 27022135941) (lf 27022135941)) (lf 32124526247) (lf 105037) (lf 33481396905)) (node (node (lf 28628560517) (lf 28760410128) (lf 28628560517) (lf 28628560517)) (lf 16791892478100) (lf 30253882057) (lf 34557254321)) (node (node (lf 21650814607) (lf 28506655816) (lf 21650814607) (lf 21650814607)) (lf 8740166173) (lf 16801634845) (lf 34023008989)) (node (lf 30783394469) (lf 25954181793) (lf 28625445) (lf 34559345345))) (node (node (node (lf 27560059533) (lf 211297) (lf 27560059533) (lf 27560059533)) (lf 15179472425) (lf 53840525) (lf 32408717997)) (node (node (lf 24603602567) (lf 28770371638) (lf 24603602567) (lf 24603602567)) (lf 14445081) (lf 64336597) (lf 33484556981)) (node (node (lf 8732818973) (lf 30926244966) (lf 8732818973) (lf 8732818973)) (lf 25953659549) (lf 17347025934492) (lf 34560925375)) (node (lf 24606232199) (lf 30791799493) (lf 29151847) (lf 220433)))) (node (node (node (node (lf 37556871) (lf 212269) (lf 37556871) (lf 37556871)) (lf 7931189803) (lf 31057088135) (lf 15194181193)) (node (node (lf 27829019279) (lf 216433) (lf 27829019279) (lf 27829019279)) (lf 32392961705) (lf 54894223) (lf 17074802255)) (node (node (lf 25140476571) (lf 30657808484) (lf 25140476571) (lf 25140476571)) (lf 21594306541627) (lf 111193) (lf 33485074103)) (node (lf 30241275549) (lf 8471207455) (lf 17484733848734) (lf 17346916977))) (node (node (node (lf 18147316867081) (lf 210235) (lf 18147316867081) (lf 18147316867081)) (lf 8316454338906252) (lf 5912387942937561096) (lf 32407670441)) (node (node (lf 4902734447180519432) (lf 217469) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 25146780339) (lf 13040392721) (lf 17487022116014)) (node (node (lf 6625678181607564) (lf 28499315756) (lf 6625678181607564) (lf 6625678181607564)) (lf 8809174868251802) (lf 29181186713) (lf 17625670340824)) (node (lf 30249665169) (lf 34276212383) (lf 7931769028452512) (lf 34560930497))) (node (node (node (lf 27022144137) (lf 221513) (lf 27022144137) (lf 27022144137)) (lf 6697148857535630) (lf 21273101) (lf 16806894181)) (node (node (lf 28635904661) (lf 28763555868) (lf 28635904661) (lf 28635904661)) (lf 25683650199) (lf 30253882001) (lf 8495820645179568)) (node (node (lf 29972840079) (lf 28508228686) (lf 29972840079) (lf 29972840079)) (lf 16793233965) (lf 30257031837) (lf 34560400061)) (node (lf 30781295237) (lf 34544640673) (lf 6417214692226533412) (lf 213919))) (node (node (node (lf 27560065677) (lf 218465) (lf 27560065677) (lf 27560065677)) (lf 8737020457) (lf 8318658068973708) (lf 34019330765)) (node (node (lf 12528191090310) (lf 28772993088) (lf 12528191090310) (lf 12528191090310)) (lf 31752759) (lf 58043029) (lf 34021419701)) (node (node (lf 13027786265) (lf 34147470462) (lf 13027786265) (lf 13027786265)) (lf 34007775901) (lf 17071128095) (lf 9024756340350142)) (node (lf 31052357287) (lf 28642216581) (lf 31252071) (lf 217369))))) (node (node (node (node (node (lf 37032581) (lf 217373) (lf 37032581) (lf 37032581)) (lf 15828877659782) (lf 15695473642116) (lf 64869095)) (node (node (lf 14041899670148) (lf 219493) (lf 14041899670148) (lf 14041899670148)) (lf 15179471377) (lf 21274127) (lf 17349582637228)) (node (node (lf 8663561) (lf 28508227662) (lf 8663561) (lf 8663561)) (lf 17066521) (lf 58569431) (lf 126583)) (node (lf 8732817945) (lf 8879681321916572) (lf 34284617423) (lf 131713))) (node (node (node (lf 43851399) (lf 216367) (lf 43851399) (lf 43851399)) (lf 88621) (lf 15834256347335) (lf 16270021221)) (node (node (lf 11978433175174) (lf 203659) (lf 11978433175174) (lf 11978433175174)) (lf 23801975441) (lf 107089) (lf 34288819943)) (node (node (lf 8195947021) (lf 34147469438) (lf 8195947021) (lf 8195947021)) (lf 25416259227) (lf 23655631335960) (lf 17488097955030)) (node (lf 30241275537) (lf 17062194719) (lf 6344487631432228896) (lf 17346904641))) (node (node (node (lf 27017941639) (lf 217409) (lf 27017941639) (lf 27017941639)) (lf 5442533085787212814) (lf 8177095005538440) (lf 32407669449)) (node (node (lf 7330465535302796) (lf 215423) (lf 7330465535302796) (lf 7330465535302796)) (lf 32930883237) (lf 15192072721) (lf 6633810031209926736)) (node (node (lf 81439) (lf 28769848372) (lf 81439) (lf 81439)) (lf 16794286651) (lf 33477202585) (lf 66188986)) (node (lf 13567808037) (lf 34275684015) (lf 52837) (lf 34560406241))) (node (node (node (lf 10342375949) (lf 210255) (lf 10342375949) (lf 10342375949)) (lf 90673) (lf 24418829) (lf 15195216429)) (node (node (lf 14592729229956) (lf 28499314732) (lf 14592729229956) (lf 14592729229956)) (lf 13081309170838) (lf 32405562001) (lf 16808995429)) (node (node (lf 7824008820896918) (lf 30925720678) (lf 7824008820896918) (lf 7824008820896918)) (lf 25953662621) (lf 29718059677) (lf 9024618898766012)) (node (lf 7394316839) (lf 17618139439264) (lf 64346853) (lf 198921)))) (node (node (node (node (lf 39131781) (lf 213279) (lf 39131781) (lf 39131781)) (lf 12117354301576) (lf 13845172807) (lf 62770855)) (node (node (lf 10615529999) (lf 216423) (lf 10615529999) (lf 10615529999)) (lf 15183667729) (lf 29146703) (lf 122479)) (node (node (lf 29167530633) (lf 30657284196) (lf 29167530633) (lf 29167530633)) (lf 31746585) (lf 58568391) (lf 17076899383)) (node (lf 13036175901) (lf 8740695599) (lf 29987020447) (lf 17347443265))) (node (node (node (lf 52252295) (lf 219445) (lf 52252295) (lf 52252295)) (lf 5408123594653059084) (lf 15834256346758) (lf 16267921961)) (node (node (lf 74257) (lf 217465) (lf 74257) (lf 74257)) (lf 32392960657) (lf 15192072783) (lf 34288819887)) (node (node (lf 19528687827468) (lf 28762508312) (lf 19528687827468) (lf 19528687827468)) (lf 25684698779) (lf 33477209801) (lf 33878617)) (node (lf 30241274521) (lf 25954186911) (lf 6345578553125412896) (lf 17343758913))) (node (node (node (lf 27015844485) (lf 197959) (lf 27015844485) (lf 27015844485)) (lf 5444222897855679502) (lf 40525) (lf 31332864681)) (node (node (lf 24334643861) (lf 55643268) (lf 24334643861) (lf 24334643861)) (lf 12943601780884) (lf 32405562063) (lf 6633810031208865840)) (node (node (lf 19666403082271) (lf 28771421242) (lf 19666403082271) (lf 19666403082271)) (lf 8740170285) (lf 16802691661) (lf 6849983639570135100)) (node (lf 23264053893) (lf 98881) (lf 28627557) (lf 34560393921))) (node (node (node (lf 23257750149) (lf 199001) (lf 23257750149) (lf 23257750149)) (lf 15179472429) (lf 58041037) (lf 16805829165)) (node (node (lf 24602029703) (lf 28501411892) (lf 24602029703) (lf 24602029703)) (lf 16930540702870) (lf 109780) (lf 34022484693)) (node (node (lf 82465) (lf 34146946174) (lf 82465) (lf 82465)) (lf 34006726325) (lf 15422880585884) (lf 6886012574026480702)) (node (lf 24607806119) (lf 28642218693) (lf 60132005) (lf 215313)))) (node (node (node (node (lf 51718789) (lf 220447) (lf 51718789) (lf 51718789)) (lf 15966585310344) (lf 27835862663) (lf 8671741968485542)) (node (node (lf 27821153927) (lf 211313) (lf 27821153927) (lf 27821153927)) (lf 32392961709) (lf 54894279) (lf 17075330639)) (node (node (lf 14863981684872) (lf 33878509692) (lf 14863981684872) (lf 14863981684872)) (lf 31740441) (lf 56462999) (lf 34290921143)) (node (lf 13036175889) (lf 17062723119) (lf 15423149546654) (lf 17347437153))) (node (node (node (lf 9804456457) (lf 217399) (lf 9804456457) (lf 9804456457)) (lf 8316454742348964) (lf 5912387943877872708) (lf 15194165801)) (node (node (lf 4902734445166467080) (lf 212349) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 32397157009) (lf 15187876425) (lf 32138698415)) (node (node (lf 29711745693) (lf 28764081182) (lf 29711745693) (lf 29711745693)) (lf 33737762475) (lf 33479307989) (lf 17625670871256)) (node (lf 25946305169) (lf 34276212407) (lf 34553051809) (lf 34560932545))) (node (node (node (lf 22722978441) (lf 214345) (lf 22722978441) (lf 22722978441)) (lf 25682075279) (lf 21273157) (lf 8742248285573288)) (node (node (lf 28635902613) (lf 28494071832) (lf 28635902613) (lf 28635902613)) (lf 16792832788628) (lf 32401365705) (lf 34557239985)) (node (node (lf 25677872791) (lf 28775091272) (lf 25677872791) (lf 25677872791)) (lf 16794286637) (lf 23931046115868) (lf 34560404205)) (node (lf 30780246661) (lf 34544647857) (lf 30722629) (lf 34557248193))) (node (node (node (lf 23260895877) (lf 213345) (lf 23260895877) (lf 23260895877)) (lf 8737021457) (lf 62241485) (lf 34020383437)) (node (node (lf 28898569863) (lf 28502984762) (lf 28898569863) (lf 28898569863)) (lf 31747637) (lf 56994453) (lf 33484548789)) (node (node (lf 13027786269) (lf 32268422256) (lf 13027786269) (lf 13027786269)) (lf 34007775925) (lf 114271) (lf 34560917183)) (node (lf 31052354215) (lf 28641168005) (lf 31248999) (lf 211225)))) (node (node (node (node (lf 39654023) (lf 216365) (lf 39654023) (lf 39654023)) (lf 25144679083) (lf 31060762311) (lf 15194181161)) (node (node (lf 23529856647) (lf 218023) (lf 23529856647) (lf 23529856647)) (lf 25950510737) (lf 62766799) (lf 17074802223)) (node (node (lf 41498779) (lf 30926243942) (lf 41498779) (lf 41498779)) (lf 21594306016810) (lf 16265818697) (lf 34290388695)) (node (lf 21650813585) (lf 17062196783) (lf 115297) (lf 17346916961))) (node (node (node (lf 20573393543) (lf 212283) (lf 20573393543) (lf 20573393543)) (lf 8316454742345868) (lf 5912387943877872648) (lf 33481412297)) (node (node (lf 23798817423) (lf 219517) (lf 23798817423) (lf 23798817423)) (lf 47802547) (lf 15187876369) (lf 16524812852398)) (node (node (lf 7751578088450188) (lf 28767751212) (lf 7751578088450188) (lf 7751578088450188)) (lf 96829) (lf 33477208729) (lf 128635)) (node (lf 7894515137984664) (lf 25684700847) (lf 9022690991124640) (lf 34560926433))) (node (node (node (lf 7048439728771718) (lf 212301) (lf 7048439728771718) (lf 7048439728771718)) (lf 8385998717799566) (lf 24418885) (lf 15195228749)) (node (node (lf 28635900549) (lf 28495644702) (lf 28635900549) (lf 28635900549)) (lf 24608853655) (lf 32401365649) (lf 9023792654426288)) (node (node (lf 21381328527) (lf 28776664142) (lf 21381328527) (lf 21381328527)) (lf 16793233949) (lf 34016180941) (lf 34560391869)) (node (lf 30783392389) (lf 13288409751712) (lf 62247653) (lf 215971))) (node (node (node (lf 11840725785220) (lf 220075) (lf 11840725785220) (lf 11840725785220)) (lf 6588486161) (lf 106063) (lf 34019330733)) (node (node (lf 14727214345862) (lf 28506654792) (lf 14727214345862) (lf 14727214345862)) (lf 14438937) (lf 64334533) (lf 32943483573)) (node (lf 8732818961) (lf 25414687389) (lf 17070595615) (lf 9024756340341950)) (node (lf 31050256007) (lf 30789700229) (lf 29150791) (lf 220441))))) (node (node (node (node (node (lf 39129733) (lf 218397) (lf 39129733) (lf 39129733)) (lf 15829952974470) (lf 15696547383940) (lf 61198023)) (node (node (lf 73231) (lf 221541) (lf 73231) (lf 73231)) (lf 8737018385) (lf 24944199) (lf 16524543891628)) (node (node (lf 19253273047560) (lf 28776663118) (lf 19253273047560) (lf 19253273047560)) (lf 31752757) (lf 56995527) (lf 17077431911)) (node (lf 13027785241) (lf 97855) (lf 30257553055) (lf 17347443321))) (node (node (node (lf 52240007) (lf 219439) (lf 52240007) (lf 52240007)) (lf 5408123594653062180) (lf 14733669404294) (lf 15194180169)) (node (node (lf 14179603914374) (lf 205175) (lf 14179603914374) (lf 14179603914374)) (lf 32392960681) (lf 13040393801) (lf 32409243343)) (node (node (lf 12490914317) (lf 28491975696) (lf 12490914317) (lf 12490914317)) (lf 33738290859) (lf 30255984329) (lf 17488097946806)) (node (lf 30249665183) (lf 17062190623) (lf 6345578553394901024) (lf 17345864289))) (node (node (node (lf 27022135943) (lf 220481) (lf 27022135943) (lf 27022135943)) (lf 5444222897855681574) (lf 8177644761352328) (lf 32407669417)) (node (node (lf 7330465535302792) (lf 217471) (lf 7330465535302792) (lf 7330465535302792)) (lf 32930883221) (lf 30253883081) (lf 6633810031209926704)) (node (node (lf 12767215119) (lf 28501937206) (lf 12767215119) (lf 12767215119)) (lf 8202775069) (lf 8741146622267544) (lf 66713274)) (node (lf 13569905189) (lf 34275683999) (lf 118501) (lf 34560406209))) (node (node (node (lf 10346570253) (lf 216399) (lf 10346570253) (lf 10346570253)) (lf 6589012521) (lf 28613133) (lf 16805841485)) (node (node (lf 21380804231) (lf 28767750188) (lf 21380804231) (lf 21380804231)) (lf 16930540709030) (lf 8459670569717904) (lf 16271067701)) (node (node (lf 7824008820896910) (lf 32267897968) (lf 7824008820896910) (lf 7824008820896910)) (lf 34007775931) (lf 34015128221) (lf 8918858818762940)) (node (lf 13836767783) (lf 100933) (lf 62245541) (lf 204041)))) (node (node (node (node (lf 43326085) (lf 215327) (lf 43326085) (lf 43326085)) (lf 15966585310372) (lf 43781758023) (lf 64868039)) (node (node (lf 10615537167) (lf 219495) (lf 10615537167) (lf 10615537167)) (lf 23802501801) (lf 24944143) (lf 17075330663)) (node (node (lf 11015690987656) (lf 30925719654) (lf 11015690987656) (lf 11015690987656)) (lf 17060377) (lf 64863959) (lf 25718026980406)) (node (lf 8732815889) (lf 8740695583) (lf 34284088991) (lf 17347441265))) (node (node (node (lf 6977933276680327) (lf 220469) (lf 6977933276680327) (lf 6977933276680327)) (lf 31859237549) (lf 102985) (lf 14119375401)) (node (node (lf 6581131785) (lf 221561) (lf 6581131785) (lf 6581131785)) (lf 25950507665) (lf 13040393745) (lf 32409231023)) (node (node (lf 19528695169053) (lf 28495121436) (lf 19528695169053) (lf 19528695169053)) (lf 33738815155) (lf 29181711001) (lf 6777925770117435480)) (node (lf 25946307217) (lf 34276212411) (lf 34553052881) (lf 34560932601))) (node (node (node (lf 22722974341) (lf 201031) (lf 22722974341) (lf 22722974341)) (lf 32124526251) (lf 106189) (lf 33483510441)) (node (node (lf 28629611157) (lf 56167556) (lf 28629611157) (lf 28629611157)) (lf 16792832795812) (lf 30253883025) (lf 6633810030940430384)) (node (node (lf 10069198378122766) (lf 28504558656) (lf 10069198378122766) (lf 10069198378122766)) (lf 8740170269) (lf 13043538461) (lf 6849983639568037948)) (node (lf 30781297317) (lf 17070641) (lf 27576901) (lf 34559353569))) (node (node (node (lf 27552717445) (lf 201049) (lf 27552717445) (lf 27552717445)) (lf 8737021481) (lf 62235341) (lf 34020383461)) (node (node (lf 28896996999) (lf 28769847348) (lf 28896996999) (lf 28896996999)) (lf 17067573) (lf 58045141) (lf 34022484661)) (node (node (lf 4437326361) (lf 30120938592) (lf 4437326361) (lf 4437326361)) (lf 34006726301) (lf 17347430951068) (lf 6886012573489609790)) (node (lf 23532490375) (lf 30789702341) (lf 8601235784829092) (lf 216337)))) (node (node (node (node (lf 51726981) (lf 211241) (lf 51726981) (lf 51726981)) (lf 15966585309320) (lf 31060759239) (lf 119401)) (node (node (lf 23529857679) (lf 213361) (lf 23529857679) (lf 23529857679)) (lf 25950510761) (lf 58565327) (lf 17075330607)) (node (node (lf 14864921996424) (lf 34146945150) (lf 14864921996424) (lf 14864921996424)) (lf 16524801579) (lf 64859799) (lf 33485082327)) (node (lf 21650815641) (lf 17062723103) (lf 17484870429854) (lf 17347437121))) (node (node (node (lf 9808650761) (lf 219447) (lf 9808650761) (lf 9808650761)) (lf 8315629705185420) (lf 5911824443228325896) (lf 33483510503)) (node (node (lf 4902734447180520460) (lf 213919) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 8457467243092112) (lf 10891858449) (lf 34288279215)) (node (node (lf 29711743637) (lf 28498267176) (lf 29711743637) (lf 29711743637)) (lf 33737762459) (lf 30255983257) (lf 17144231350488)) (node (lf 30241272465) (lf 25954180767) (lf 34553045665) (lf 34560930545))) (node (node (node (lf 27017945737) (lf 216393) (lf 27017945737) (lf 27017945737)) (lf 32124526223) (lf 24420941) (lf 8742248285049000)) (node (node (lf 24334641797) (lf 28762507288) (lf 24334641797) (lf 24334641797)) (lf 93751) (lf 28105347729) (lf 9023792654438608)) (node (node (lf 29972840087) (lf 28507704396) (lf 29972840087) (lf 29972840087)) (lf 16794286621) (lf 30257031885) (lf 34560404189)) (node (lf 24338844293) (lf 25953657505) (lf 30722597) (lf 9059872261923008))) (node (node (node (lf 27555863173) (lf 215393) (lf 27555863173) (lf 27555863173)) (lf 15183667759) (lf 58038925) (lf 34020383405)) (node (node (lf 28904865431) (lf 28771420218) (lf 28904865431) (lf 28904865431)) (lf 17067561) (lf 58043077) (lf 34021427925)) (node (node (lf 4437324305) (lf 33342164088) (lf 4437324305) (lf 4437324305)) (lf 25953655453) (lf 17071128143) (lf 34291441343)) (node (lf 31048683143) (lf 30788651653) (lf 27577927) (lf 213273)))) (node (node (node (node (lf 43848327) (lf 219437) (lf 43848327) (lf 43848327)) (lf 45701291) (lf 28911177351) (lf 16267923017)) (node (node (lf 27824823943) (lf 219505) (lf 27824823943) (lf 27824823943)) (lf 32397157039) (lf 58564239) (lf 14925209135)) (node (node (lf 48838811) (lf 32268421232) (lf 48838811) (lf 48838811)) (lf 21594306541098) (lf 13042487833) (lf 34290388663)) (node (lf 25946308249) (lf 17062196767) (lf 13044071001) (lf 17346916929))) (node (node (node (lf 22720877191) (lf 219451) (lf 22720877191) (lf 22720877191)) (lf 89647) (lf 5912387943877871624) (lf 33481412265)) (node (node (lf 6203464102779016) (lf 221565) (lf 6203464102779016) (lf 6203464102779016)) (lf 48851123) (lf 15192072777) (lf 17487022103726)) (node (node (lf 7753502637241492) (lf 28499840046) (lf 7753502637241492) (lf 7753502637241492)) (lf 8740173365) (lf 33479307977) (lf 17078482491)) (node (lf 7894515137984656) (lf 25684700831) (lf 9022690991120544) (lf 34560926401))) (node (node (node (lf 7048439728771716) (lf 216397) (lf 7048439728771716) (lf 7048439728771716)) (lf 8386960926004366) (lf 28613189) (lf 15195228717)) (node (node (lf 12390483700356) (lf 28764080158) (lf 12390483700356) (lf 12390483700356)) (lf 33199842983) (lf 32405562057) (lf 9023792653377712)) (node (node (lf 29972313751) (lf 56207494) (lf 29972313751) (lf 29972313751)) (lf 16793229853) (lf 30257027741) (lf 9024618900871388)) (node (lf 15691170269828) (lf 17618139969712) (lf 64344805) (lf 218023))) (node (node (node (lf 14039749040772) (lf 221537) (lf 14039749040772) (lf 14039749040772)) (lf 15179471401) (lf 21274183) (lf 31869737645)) (node (node (lf 14730437144727) (lf 28775090248) (lf 14730437144727) (lf 14730437144727)) (lf 31747625) (lf 55937685) (lf 17350658476244)) (node (lf 13027786257) (lf 34006723245) (lf 30257557199) (lf 9024756338244798)) (node (lf 31052353159) (lf 30791797381) (lf 31247943) (lf 211229))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42bd13a42b569307994095a3ccf211e568b1db81461304ca332880a622556873728e5d5a0cb822368b7959fcb8624b8b7959ecf2e34a8d9959dc4f204481712e7c87a2e7886d062c18a002818d59cc096001566f374910159ac0d606045270398525599c85a2205663028965f0228005596c8d23f5916e42e542b45a8ea1149c1261498185440cd9e2ed910244b503350a9031595c872594d0aa366564f4128499592d35244b5647076822d590cf822c28b8150dc95a348911122cc8b2366518350d918158fcfaa2e1510345b910145ad56e45a563b3e98e6958dd16e45a563350d90c958bcd9e58ad4d22d456270a796234f28171462c9a626388a1419d0664559189444cc023669436444502f300902e46191114d7c39a10b46734d78175127c49e19c561f4d09081586c99626b88a1585c99e26d88a1584c21e27a822d583c76e130560b2788889581cab62dd55bf0d195bd580c39610b55ff0d2818d57ecf7639d55f75338d9957cc1da40d55ef1d4857d57ac0e24e955e715a89ba06455e303985524e95457049853a51588e206355df14b83de10a55db235888d575ce2628c55d33798e75573c0e206055cb039854a06155c751795c53fcc56610a4fbb3ee8ff1571c99222455c32658891400c70e1304fb73ed900156fc56a268818d195c65616055bb07c94b556dcdea39b55b34d5816d56bc54e10855ab009842d569c182064854205555a33768a05567c1e208a557b55e8259566cc1210650371d885d9114d03611455974408bb5564cd5e36f558f3e3958b3758e75561ce3230a55832e38e05553c55e0da954e10b557f3e48d1555ed0124e28b5955dc296405cb5632bd01646190e532accae2e38ca955cc666160503740d956f45b912d55ac1962b955670788a31558cfaa2e0555f2658885556d3fa44a50634619061517cc7251755571d4857617355531c387c1553c01e512554b0d79449550c5365504fc33f09025551c18e238817d550c3de108515f3f1915d54fc12a1578376267818d54eca6229e89d954dc88a2258a0e216500f3f0900d54cc566370552f037836e26d819154ac3da10655270658031548c6f60a1551f3208c9a2e4551b037951726d95130dd950f15781913f8cfe243e913d542d0463ff55074079503455906553fc99e0dd813606354fb4ab89d64ac54f73f08fe153cc5aa16994ef1b08581458d142366509b4589099513c0d6512448b513848953ad3fa3fa492b223892a22554e731f8c962e454e3325842d537cc9a22254db04d8185535cb5a36794d343c94cf44e9135532c3ea31f8425531c55e10654c304d8d6a25154bf51b88923208b9152ecc7a3248b9152dc1260fc805d412cfbe4125047461904552cc76a17651973f1919552bc36a08b54ab21083fe01754a70da93fd528c37208b549f1ba949b3da87bd525c36a08750034008259524c76a3c0548f0368031522c6c611154872938a66276548310e84bd51fcdde16a547b3d38d9d51dca5e29d89d951ccfc640451433f19141519d466221546f2218bc2224546b1b885a9519c8922f08811518c8862258c0e216545f3228b91516d3523fb536b20c9369515c12614e817d514ca5629b89d9513d04a44e902143dd0fa43d51534559151512c17e24d8191511c232285821d510c36e08b543f1fe803150ed04650dd18644a5433482889e480542f21f8d9e42ad0aa50ad15644c5427499800246e54230d889b62e1541f2c48b79506cc763238b91505cc6e3218b91504c9aa1f78889503c56210a540b1d985d9501cc8222288922788811500cf822c08b791b7cdfa0e985a909ec28609e86de09053ff298822d4fed18640553f729a8a5227653f32968a7227653ef1d082a14fac27a0a186ca09053e73888c7a39c53e332593df3798e6d4f6c8d620453d70f985d94f4c1722498fd246190c94f3c0c60a581624f2d0164618fd14f1cdea3e98a6a39a53c326d8aae29a8b854efc3660a153bb020809a00153b72ab8a6628153b32d5936605c53af29d80a222553ab0e8809600c53a7064803606253a314493014c8cd024c8539f14081761168fd64e6d16e40d53970fa84294e4c3ea109538f0f884213b1c6ea3e58ec542cd0fa42c538b3f190fd4e1cf6236b538318991a94dfc6224704fdf44e8fdd4ded00245b90e94ddcc76354853636d444f134844e1e8903645b90854dcc6ea3e58ed14dbc08e222536b29788854d9cfde44e90f12d3cb4e2408b594d8c17221c935f42a91563f6535b45590314d5cfd64d4d16e400533b1a993394d3c626495534b4cd8b594d1c6224a7507746190754d0d186460503b3ef90394cfc4223068db54cec312031845a095903a44e90094cdcff245590ed4ccc62249b532f45590a94cac3a216a53273708c0636e532303c83ae1bf84794c7cd0211e531b18a91a94c5d0ae44e8ff54c4c4ba1308756110530f23e88a14c2c9d600180f249d530714193033678906363444f1a0843611352ff13b92fb34c8d99) (ReplayFast.packedGroup 6 0x655c00e65558f714798f5535c972535571b25c971958cc96258c568329596815c4c0025c4582f389982d5dacc765da56e313b96e1501cb8e50154230d894215d5cc765d5544302a9441553c0aa553533b1409339659c546659594b01e9949644c522644585b26c98595f6c1de5f657970d49795611c1e261157cb0cf97c95c3c33e5c356ab26396a95e0cc765e055bf04c95bd53fc53a53f541332294114dac08a4da553f01f953d546c09654653b71f693b54ebc7ea4eb59970008b8e1fb885a22359930779985663d446297998600a8a2a221449310d8491662c76e0b05987297822d4d9d3662d659832858a2a223597f2e4941a65ec3ee10a59773e88e7556ad5aa5115973151839e10b596f65b8d8955bc41a2f1842942ec8d2367956e42e596f44f90b221f596b1bb80f611e56c75b19545659c3961b88479658ca9623d595f176995b57b85d5629c562506940e3ea842e36f8dc230698a5655c002009802a109888e3098859441d1062ed559b566842d560d44606880260008a624ff94e66328a2e10b842639b8e7214b840e3e39581654c8a264f89d9554c67a554594f0fe805d652c1da52d537b4de8259651ca5608b5943044816d64fca5e62e593b03795e564dc9b6037819164ccfaa618592f3308d9d64ac6e606b8285649cfa236f592314b991f0f8842954ac52e54a591b3f881754adca4e4ad59170328175644c6c610e8465643d51e631590b1dd82cd641ccb636759032c181ea5c2543b50e849963fc3f630a58fb4c5887963dc42a10b83de0e6800563cc3fe38c85d963bcf8638158eb22f8d9d639cf6e39458e310998df0148229636c0022e387ee54d57132e388365c458d70e894c9634cc9222357532e488125d458cf04b82d1632c1e208b58c729389a662758bb51798b9630c0f60a158bf0e981c962ec9aa62758b7068822962cd4e638d93e239b8b9262a94ca07c83a200158af0f9805d62acde62e494ca162975d5f1c54e5f158a72f38b91628c3aa2f7589f22588921f88832001589b3028b91625c6f62b48285624cdd62f7507b45b9079623cd0223d54232af9422622ca0a2df588715d85d1620c1d60cf983d5a0c3720898a225a0587f2a18b7161ec1d660c548b11b948a11e587737994f161ccb060d381ee608586f1e185d961ac7723bf586705c88b605858635068dc1617cb060d38b8145fd09245f585b2ae8cea23d56235888295615caba614ccf623d584f2e0979e2de584b3e88dc1409d02643e9191611ce425fb57631519761601cfa25058e71500ca560dc8f822c0980650058430d5819a089583f2c7983b1dd82d160dcd7e30a58334fd8b0628c582f2c093f628c582b5069827158841d608c7660b4581f3ea8b7d606c6e211c58170ec8ce650598133798bdd603c762130580b3228881601c8da2e058034fd8e715ffca5a39c57ef29597ed5fec6e60d987b95fdce823b057f329397ef2c08a315fac08e0298005414d15641457e70ed80315f8d00e45e57df097937a2d457db297883228c57d73058b915f4ccc236257cf2a18b795f2c76607482c95f1d41a5e4842a0e7839a2e483ee00157c313c8d2e36657bf1d8875211157bb38b884628c57b725b87d2596d65a05d57b33e7941637050b733e90b55ebcf5a0ca97ab36788ce05d565f2768a5e22088921f8965d5e9cf6e3568db15e8c6ea16a579f23688a15e6d35605d579702481960885793506854e10b54bf43e90260a452b702389a620c94bd482d20a00092b551ccf723c050ff43f9472097573712a889e05e97355e3cfbe402467319c88795e2cdfa2f748d723888d600c553326e95315e1c95e0ca816d5e0c536354977f36c88de36f577b3458dad5ddc42a5dcc012107576f38c8e715dac56610a8c1a36f57671598dbd5d8c396107575f38c83ea175575b3d296f15d5c3ee5d3575320d888d5d3c0aa3fc573f211973d5d2ca5e02882295d1ca0a251574345b90ba234573f39183fe30a573b38b97295cdc2b2054573338d8e715cbce365caca6239c56ab04f882a5aa572704c81893bdcf7e3bd57230cb91355c7c3de04e84c14d9d36605d429f0c0829e2d5571b439912a2d188c6362571704d81895c4c812222563304684f22499632366570f073970b1db813a0b451833b79182363570724c88a122ac87622a88795c0cd3a3b754d73308a9a53556ff5348b59594d65221e56fb1aa87a15bdc1d208756f32a68cce5af8b595bbc54a5805137066821d3efcfbe44d8d9d5b6c5325b656eb26a89922284683159842d113c68211356e703681855b8cd324bf96df2e68d955b6c12e05f56d704693d159cc07e59c56d32a78b595b3c9a226e88a15b2c08602780055b1c04a00156c30da944942dc6f211e4fc73f190b5441d13a44156bf43c90bf2348fbe42f429f32b829d5aec3a210b56b726689b222856b34c5887d5abc6ea1f256ab2c389455a9c1460b456a332f93055a7c376157818d5a6c6ee1f25697011803a063552f024952d)) (q (ReplayFast.packedGroup 6 0x70bcaba7065c2b2ab87f223d5c2701e81de08b5c231fd8aae23d5c1f1fd89d94e3c5324e35c1b4fd8f8a2e15c173d88dbd23fc7ea209888921dc8fe21d5c130e680ea00c46cb1b2823603b8275703c4c213185221105c0b2ac93f62dc5c0706893a9700d5da6fe88a16ffc82638b93f26feca3224b88916fdd2c627592e1051c1461db82d16fcd9220f897716fbccce372910d6f2caae26d89d66f25beb42c91096f9d3f23dd8e2a3248e716f8ca6e3788fa62818bc239d5bdf29e99756f6c9d632493f25995bb701e9bb56bccaca6bc5bd742b88796f4d3fa4285bcf39d8c0a39a5bcb01e8a6e2e18b763e09bc72cd81ce58453c30dd8fa64f0584b26e856a33898494c9ccea3e593256f0c77235984c16efc76607998f16eed31608359cf26e99cd685c9ba6855bb75519bb30119611309d3f210a8c26308888e27e8e6d65ec55e539800659c99795acd6b20835baf0f996916eac9a66ca590b2c49909507cf82507588b1f998896e9c1d20b05a5330e9a516e8c3726c656676ca96656e7c1d20895b9b37e81aa51ac3b251a5b970e986de6d58bde1ba8d116e4c562506977d6e3d4e63888e716e2c1aa08a5b87317887d6e0c6ee4ef5b7f2ad93bd6b0caa66b05b7b2a790b96d6c7726d65b7739d8e7227e8c1e2205b731dc84c16dbcac66aa5b075399b0565dcde232199756dac37258fcaae58f58c306798c16d9cf0a3625b630219ae96d7cf3a5bc5b5b35684bd6d5c39651a520f48289d64835b5307682296d3ccfe23d5b4b3768ed13fcd41a3fc5b4737d8a056b2d4166b25b432ee88f56ccc7da6cc5b3f1c08ed16cec64208f563f26c963d6cdcb720d38b356ccc9aa5179b296c8c7da29d808a06783566c882222ef80566cbca76022888d6cac89601088816c9c7f23788a7a6c8caca0678a05630c6ee6305b1f29e819e0d59b1b089803a08c5b1738c8e6d6c4ca6e0d69b0f06782316c2c7762c48efe1f086ca1bd8e896c1d3f63e99b033788e756bfccfe151839e65a5afb320883622887da2235a7b33f9a796bdc71e0a65af31b982856bbcdea39d5aeb158997d6b9cfa2158977e3059ae339c9adf2798e656b6c3e61095ad73e995d16b4c08610a5acf4fd9acb3e78e756b1d672506839e061804a10848b322c8d8d57dd5f64025ac33308f3642e5ab72958fa66ad8b816afc19a66b5abb6139ab72879a9d6accf123655aaf0e79a616aac6f23b4593326c99316a9ce3628c5aa34fd8fa638d9a9f39c9a9b2ef8e6964cc56233899316a5cde638d93f63258e6d6a4c5626185a8b0779a896a3c75a08f5a8b01e99996a1c7de26993696a0c08608b55e326d837657849c31f789c166dcfaa26c83765d088ee66d5a7f3678be63655a7b0e78bdd69dd1763a85a7308b822a0d581c969bc56269858d329888321f7808a6345a6b19a8445699c8321f789ae326936d42ac87e42a8d91698c42e00f841d5abc36a3e596ad697c33a04882d11c4c28a054444f1c4844d696c07a0da818d695c1121388171694c3ce105584b3219849693ccca3645a2f3248a2e68b998162fc0aa1598a6262f842e28b8bd639b5a4b0e98df2691ccde2f75a430338cca5965a3f3f794ce44e5147375914568ec39e5e45a373328d9d68cd98208a5a2f2f48e6d68ac6e21195a2738d93e1688c39e42d5a1f1f789ae4da5a1b01e836a5155a0f1bd9a0d62fcc86159842e62f8229685c56a3388b8e506807e54c8db63df95de3605a1320c93ba5045a0f2b48ed1682c3a66045a071bd8ed1680ce662848e7545bcc7a45b59ff0db800627681de29599dd67ec07e14959f73cd8e9567cccf2155932567bc3763e98b8544dc35244d59eb0fb8c7601f940d679d3ba67259cf66d856a23c99cd678c1de0db99df01e822d676cfaa0dd856a66d88f24c959d74fd99b15f8d7e23a859d30488b31673cc6e612563b2958e2e58e59cb4fc8c7a57659c7077807a52959c31bd86e6381560f04e960d66fc13a01759bb0fb805d66dc9ba15a93a566ccfa639c542326d942166bca6208942b70fb81de21180860178e2e29894e65ee842a30a822e12b82b605e815166ac35651155db576989d669d4e65ce59a32988e69667c1de5104b673b08b663b3588b54780b622357af023915526fc9be51788812edcbb64108459270ca4e27093ba20c888521bc87e2fb886d5d0d88a2e149c751789c622255970338cd65d051870ca850e05d516f4fc8881459c12260f51574fc8ca6223514b23490d1451cf8639d513b14697ad449c1d60b1511f2848a26223511b29598c9445c76a2c090fb3908f013f3d1263f350e34529145425d166425509345990e12edd0922ed50cb42490c9431d092431492743e8925234d0fa2344c0344e8c01433d13a43350d745590d5443d16e56550c346190c1300d11a300510b4478c01435d1163004bb74438bb5434d10a2ed49274348925433d0ce24950cb4358925430d0ca24948d343088d1431d0c6234599b0dc99455d4c0025d453cf0b893cd) (ReplayFast.packedGroup 6 0x2fc9e72519892a468894a26396ea1f38bda48592223d3860217a85f6109842e46a91da47c8052132854661091ca46c80ce3329b792d0cb8a48689da001883e2d0922630c92225ba946e2fcd4762fac60246a4b432e2921a547889e48089da001883e5eb8a5a2f68bd279c9466468894a24d898e5ba92164888b4248b8e2639b4b435478bea2fc8a5a7ad9072465906e403906a5338b4247483de6cd4b433ca8bf22f98bea2e2921a1d184f25c08d962bd8cc223388c6750942648a8b4207a9d7209691f246c85f217791aa5c891d97adc5b21098e6e0f78e26474874648b5d6f07c98ad750ccc233288ce231922a4729d7275b91f248b832a2d690f243b8fde5409d4205b91d21ca811216c942674b91e17acc006252895225891fa46888324ee946d7abc9d67aad26e00091c17a9cfaa2668b817a8cc6e38b8c297a3cd5e7a35cfb2c6833e73e5e9f0fe960d7a6c95601b88797a5c06a29188795b9c54a5b95e9304a89964ee894630197117a3c53e3ea9cc16a9ca526a958f753998f57a2d2024abc0024ab5e873148cbe36456df5b78d997a0ce662f29ced79fd67262b5b37547808e109548b0e68546522563f3ea94164fd8e724fd889e3ea8c163888e2e36b89da23a9b3658f5c5b4ee89962969c59570d3ba5705e7b34a8f1e3665e773cb8d2a5b796794ebd6ea4eb429f3cc872e0a759633668d9e2468cb26588b45679c82e6795e7322789965195e6f2bf8a562e05e6b51d80a22235e672e38c0a5df8d1636c589b730989a36f4dbb5b38db9798cafe4fd83622678b81797ce263c05e5b00a800e2215e574fc8c9224a562f34d8aee430466b0c68f5a58b40bf19a865e13140bb02f800202e5e530009bf560cce2e60c5e4f1dc8f01792c19a0cb8225791c77a17254d73d094d5761c6e67615e435219e3f22080162245e3b0fd87867345e371b885561f25e332a780ca4d95e2f074876608987c22798f9637f5e2b1b883ae16a46cb0cc86c9789cd4a7745e231968581787c1d25025cf70d59cf5786cfa6785cab60d98b85548cace5485e132ac9e05656d95a63c5e0f0ff8e3e07694b1782c0ea6e05e070699e0329b8a0577fcb8e5ce9dfb39b9df73e38e0577cc7ea2235def43c8b5976ec96e0338175712cc0676e50431518396566503f40f904243d91427129d9d77ac1a25115de707b986d55cc47655c8281778c3a20279391777caf60a75ddb3e89ae1368ce663688c29775c37270c5d0b25d9d09774cef23c0875e3a25dcf0e6854602795995dcd7724e55bf314b9bf160ac5460e6841d503d40e0049829772c33e5845dc714b84c1770d4e638b99d560ec34e2c4983976fc0c605b5dbb14b83ee4e5876230293d601184c176dc1420175db3073813e0175daf0d09c3176acdf616a5da70cb96f5734c1e27345da32ae81a229b87f66d15d9f28e8b5566fc1ce66f5d9b20e8e4630a5d973f790ae70e81756bfc3e230a53bf2af80ee4ef50b722780f26bf89ce42d8ade23d5d930279c11762dd8a08b5d8f4ff9d8b0038225761c3320a15d833259d723e38a12399599724a999575fc7ee028803175ecaba33d9cb71ba9cb575dc3720778a566a0558b3e2958975ccc965635d6f3898f5e398563334c96314ecc1162bc93b175ac9d22515d672bc8b55650c2fe6505d6338993e1757c322019817140dc3f240d578b0e99789756c5367365d571539aad754cb062958b75753cc8a74f5d4b3cc9d472bb8b550e7cc960e785466985d430e7851e6985d3f1f79ba974ecfa639d4757148875574dd3f224a5993022999174cced23b38f6a3a35d2f07998ad74ac91e05b5d270669d231c085a9747cc962f75d1b3268929745ca2e08a46d31b48581194cefe08f86521f05d1301b8175624cc866245d0f3cd8d9d742ca9a2d65d0743b8fda0c89c5205d5d032ad8a0573fcaa22d45cfb075814573dc6ee0a15cf33378f9673b5707370970636c5cef370893236c5ceb2bb8f222d55ce73398479738c3b603690b5737cd122f75483063835204247571d59481736c3de55b5cd71d89cd339185d95b6c3465b65ccf37a8a05732c6e21105cc70fd980d730cdba2ee8dbd6a3da8e0b45cbf54090ed72ec3b272c547b318947972dcdf23b4592715a992572cc5761b4859d72bcb162515cab20f894551acdfa51a5ca71dd8f0157fc12257f59470db9945728cc2e30a5c9f3588945726c9e222454ab07694a9725d3f24f957270d19725724cb0a2df5c8f4fd9ac9722cc86604543f037943d721c47608d8445702cb0a7025c830c98b5971fc1b200c5c7b0ee8df22f75c7737c85a9604c3ba6045c730da8092064533f0e68cf24cf5c6f0758a625e5559f298959d71ad3ae29d87ea3038885719cc063c05c630fd9035717c56a4c95c5b31e8891715c126150818548dd21a2759235714c8b62328b59713c84607a805d712c91a3665c470f9956d615c7fa6155c433e68ac22df5c3f2548d323645c3b22d88c221f5c3733c9c2170cca6e0698231))) (q (q (ReplayFast.packedGroup 6 0x4e282962428b55735c006276884601780625ee8a360838fea4fe9ec2621870e63c91e16accaf60a658872bc9ec20a5871e1d0874a04591f2474922e468853a6f0468b001884607c8e4628c8b0646e8aea2e398f21c382a240894ce62191f20bc8689621c00621181f23918a322c0922e0ff8b8e4868fa67358e7239a91d25058dde350922248a89521398cb66ac581b2c78a31593cad20a04fb702e805d058ca222878a0a0589a7252b94a208b984246882da0cf91b25938fb647a8752621564f2828a22058822e0cf91ba0b694ae46880062878aea2c594b2783920a0f183e60fc921e04591c24748d3e0a59eba13893cf59390213edd1ba4858aea48b8b321cf889e0a6920240680ca2a78fb5058c0062888a1e2828aea018803e021807a52c85da57c969217591c2468922e1c387525ef91d246e84e204482a215f90226108fde46c82e24f39eda05898664729222030920233c85566065ebb1c387361d0872647a91e247c94b2174857600f9a710f2c9da2c5920a34c84e6408904a2888a1e12683c60f383ca48791e22e394b21a291f157bd1ba2768a2228282da57b8b027ae55ef0b691ba2768a222878a0a2ba9eea227920e57b9f0208b5f0720691f97c0c03e01e91a20be82e247c91b257c9eff61091e27bec5e247655ef48b8d2a0b689da47484e6047874e0a89022412849a0f183ce0f2921e478822e01e91a20be82e247c91b273485d661095ed7bac2da2768a2228288a22bf9ebb48582fe67791a162ec9da2c08b1662e88a1652d1ba2768a222878a1a2828aea48b9506652829a40894ce7b6805e24f81264828b3222891a27ae85162589e7a489967a47c83724ff5edb3f789da018807a02291a247e85162618c6a05c8116482889e2bf92024858f2a5ea594b1cb874a47c95f247857ab3f794ce5ea55070f183fa0fc921e4788e1a1d285b2541829962ed1ba485889e7bc8b32652922235698ba46896ce686807a1509c5647c88f27b68db562ec89e48389da2828aea25781160a590223f79eea05c806201b98ba47e5eeb2768a1e28284ca13e850e47291f233c98063df9eea36c594b7bc889e48389da2868a0a2ba895a65291a214581160a590223f78172018806e47e95da52e9eeb7ba92257bcc3020bf9ef1652da1a6529ef747c9eef17b91e17bac89e0018a222878a1a2828aea4839eea47e945e547808a48891c27bb82960438116047805e46891d20fe9a1e2e45eef227920e2568f4e0018c2e40894ce4be91d27bb85121459ef347c9a1a4685eef30b8f4e256902253380063668d227bb921d526c6fe14887725265eef18885fe47c9e0e47852fb13992f97bace562ba889e483885e2539eea4708caa7b685fe47c91e278394b2487803e0fc881a52b91d2468811e34f84e201b93d17bac89e483894e28e941a02192223d38b5643993fa0a5810e047805e0f791d17b9c11604791a268691d17b8c56a36e5edf1dc87bd7b6d416489941a4df5ed72c18b0246e913b1cb922d1a2cb921a29ed93bad13a48894164898f563c98ee944ecf5a3cb8eeb7b592151a2cc1230b93fa42090222888a1e282861e18885ee18191aa48991e24769cd250594ba175922247e857614491ea1a287a23c28f4639a8dde48a468b5338fde2888a1e282868a1a1922a46c8dde792819a39a822608a8eea3e2835201892162cc91a225f889e44e92017b6cb924fe90822888a1e2868a0a7b6862217b860648991e24768e7239b83fe1758dde3c2857648a87a21a291e97b6c4de14491d248883fa3548c297b4c89e1328b8e33897b24898622470941a6188db63de8d820f7956e1328ce25ec922618891c2021967246a91a213285024728cf25ec9ec567ec0067b4851a14484ee14191a247091d267e91c97b5cb0248b5ed30019eba227920e189922618785f247091e24ad94e638d91fa39c89523dc967a48b5ecf001889e4838fc27b09ecb1c387261c7872e47491e248b81f239083f21765ec718992257b0c29a24782917afcb0607a8a317aecc2e7ad91fa4ad9d3e4708c524865eb73138c3641b5d832e3921d4e9cb02226920223e984e3c28f723de8f823d9922648891f248a93a62e4921a38e88463128cb628c930200e8046132851a55191a14e9c89a4808b8e7ac921e3488c323628d9a33184ca14691ca46880e658593a5611d84648b9d823cb91f1760c9da2e2921a00181de29583723c29e6e59f984648b8f1e3c4922648a958e3759aa22b082262f18bba07286ea2d9c59e1f08b661978581611c9da00181de20f984660b91e275ac5fe4895d433618d1a3488d2648291d2227814275a5b7b0db961679b55d72c595d568bd6b62515073227920d41bd21e2e392192fccdd67604b432e2921a22789da001883e5478b422fc92265eb8a5a2f68bd279c9466468894a24d892e26396ea485922241b907228c805e3828e260f79eb648b91d241a94ce3ca97c141cca5a68b506f0f19b352fccb422e2921a547889e48089da001883e) (ReplayFast.packedGroup 6 0xc5984648553d338d91e2001859602191c238b921e0f48e2648b8a1e382803616c93d21d2833e46e4c0338b921e389922e0018b922d28c864888d1e165808a47e99c6468898602191c21458c4638d91e20f48a1e38280364448c023ca906a48583724f44b4b001859602191c238d91e27be8a620018e2e2e4958e48a859602191c202291fa4878c4638d91e20f48a1e382804267191a2077984237995d246c9d3a3c28fa248592220c589822a885167509112463881a44f920a403889e09680ca480459700199c646881de298822e69c822a0b6833e46e8b4a47098b253991e257791d204487420a4901e54085963828e2e16c83d6487459739b8e7216587b66984b4b2988006077822e0d591b20cf91ba0dc82da69c99c64688b4a3dd8e26101980639a91d24888de60449eba2e482920f297b92d2d21646e80060778a6248b8af62d291d25418eee48288a22cc811625797ba0a5921e2e4902234d98d27c190cd3bbc83e76d4b4b48b921646e84e20448bca4088fde4128b4a480897603299412d2d22e46e874e001889e4838b3235097ba12683ce48744072768a620778f763898e7239a8bbe2e497ba2c798b9054c89e4838372485833e46e8af2728829640a938a25781523c28f767679225054c89e4838372485833e46e8af2728829640a938a40693524088fde257835646c815248a8aa20978b522d2867a3d08a361019221054c89e4838372485833e46e8af2728829640693520d591b23bb9d82054876a1ef5d83276835646c889e4838372485833e46e8af2728829640693523bb885e40a938a40894ce3f7895e05681de48889ce7ad9d6a4728d02760817205b806201b80c247099666889a722038a3629899623d39225760c4f27b791d175ac50a76f4eef19e86f20958ecb03191c9054c89e4838372485833e46e8af22769ca20a5902a4e290223f7895e0568152101c9da07787be1dc91d208691c20219b625069a720e99a6d086c06e695415333a833e22781de28d8a0e0868b4a1ef8a961dc8eca0548eee0179b925df8c121015ca32279ee64835c272bc894e55d5aeb1e38e4217659cf01282d1662dc2627655eb48288a22be9ec20a882da04791d257a91aa01e9a1a7bc91f248582e658595ce46c55eb0b682f60bc82de48591f246c961614e95e9652ce0a3898e3648b91e21d285b265283d2470597b17e91e1652ca1238b8e365398b9247885f217991f26b591d95adc62a470556318091e14f4ca2e3828e2e3898e36487922e47883d216c870e1d282d246e521b0b891b12ffd6b65584593488851648b80624748d2e16492162628f2a2ff94ce463d6de366921a30e9d812ffc06248b9222474859248589da287803e00e90224638bca46e8b1a4828d7e2ff87461ca91e250291f12ffc06216492163ca898a34b89da2878a0a2ba803e00e80423b78bfe0ca83220c591f246a91b20589efd2ffc11a14581724f48fe62ff91424879ca24be4bcb044874e0bf8291164caea2768b062bf91ba48281121d389620a890223f79a560bb95ee46a449f2768a1e2828aea02291fa468922e104803600f803a010806236189861459eb66219ebe2c6921648288a22738f2a34a8d9a44f90b243d94f62f28b8e652880e301997a57c876e0cf998a4789d6a3018a1e2829dfe5ce99ae6108e6e3e3858e164823e3a1849e1ee597b48591f2461832a0309d9e2d492262a588f639c8e6e3aa8fb1652cb8e20380422768a0a2879ebe2c689ce22892162ba80ba46891c200d803e00e806230a994a32a81762d480c22a588f665e91f217b986e478597b00d803e00e960e1db833e662852270384c61928d0a3e387c12f2c9da2c688a248280422828a1e7af92162ba803600f803a018921e2e48d72206887a21c8a3a1f3922665281762d480c22a588f62ee8bca39b594b0b6832a0c591f246c876e6628236703588757b99495cdcd527a8490b30f9e950a7d20a2ce800627688460a7890a5cd9eda01789da38e8006018803e0838fea4fe9ec2621870e17691e15cdc9da38e920a2bc88a2001884628f8a4247e922631e99ca679806200f808e4688c2a470895e0458d660a591d24088fde695490b2ce829e4828af20a2810e0a59022533800600d804a2768e3a228920a2e3921a211997a47885da1da878a47c91d2054861e18991c24898ff2672922247e89523d696e10a7d216482828a00189da48b8b327b6890a0a78a3629097ba489429f4828af204382964078fba00180360a288a22768846083997a4788e46176829e470862a01c922667291f90a7c28a4828af204382964078fba65e91e2083902a4e2800600d922e2e3829e4898f221898b5647c895a6ba92210a7c00600d810e48b920a2bc88a227688466728c7e47e842a5cf894e01a84aa5cd829e4688d7e67391f165ec00600d85f218085fa47c92264708c7e65e99220545edb00183fe0fb91e2735c5fa470490b2bc80062768846017806273592262908f220838fea3fe93fa)) (q (ReplayFast.packedGroup 6 0x3ba92fe240d55a7b0437b240803a01e837a46a4903227920e2769432077873224091a950cc9da0de994646a437b276829e28c889e48395e639c8fa647c95ca7b5829a40894ce27694e66758e7247c8f9e67e92210a7c89e48389da1658a362858a624fd8a5a57991aa48591fa0a7921e206837a01a807246891c250c91d234f811e164c8ae0a5437b227920e487881a165820e3fd8fea42b93fa16495ce0a591c2488810e045837a46855e72768aea2bc8a324fd9215572c61e47054330f7812659c805d2f4c4ca14384ea140851a47091d247292222f491aa432c0865f14bd37b183de276941a2f49aae2e44bd357f97352d0c006019806a47092b647e49c7357814272a48e72768a3628e91fa20c945e5ba890522bd0ca40a459727688ae46a88e651d8a5647e859648548e722b91aa00189da25288e6468943257b91fa488883251789070228891239c00627688ae46a81de01e88e62419946485490722b91aa1659d3a47e995248848e700188ae46a807a276889e662883e79c92020db9d4122bc006276894a2399216271890648088a222b88b620f8afe2d091a204a89462f491fa25a92223539dbe00189da228883e2bf812a2518d4e4878b9218a92265058f9e7988b822dc91b22b982da0d28dd609691ba398900654099492f4d3ba5194b432399216276800624188a220f89c6081894a50c95ee47e922226f94662048bd25fa91c26b289c34c69225241c9c6239921600189da24191a250c95ee47e92224ad945e75391c22e4862a4898e2e3e78e71241c89e48389c6239921600189da2d08b922709eb247e922224199b6470861e47c4b43227920e239921600189da2e38b4247092b65729d8247e4b432768b8e239921618a92266799db647e49c7239921600189da52193f647e922650c91a2271889e483895248899b618991f1271c8e6485948647e943246893f648989da2828a0e001894a48088a225a812a488894635389065ad48e700189da252859674e91fa488883251788e648088a225d91a24ee95c204a97124fc921e489862a2d091c1239c59647e80062769d3a488945e20c894a227920e25791a24ee9a1222489c62e48a164fc88e648995e647c8326180829e47891ba0ff99eb0489c4d579c89e57982da0d1829e46e55cb0018b9267a856657291f176fc9064705db70018b92227920e252895248899da47c861e47085665725d83254922150cc95625b9431750d21625991f974ec95a25c943162ed2260f291f1621d8ba6214d5b3568f0162fc2da0c4822606691b1611c33a0b157b307983e617255ff211800557ac3a616955cb001807e17c862647892260f994e610a545717c91e14e9d13e3664ecb0d1855e551490327681f24788a160148a2a01885fa17c860247091f248994e610a95da15791fa01a91a11ccd19a276930e00e804607791aa07a91ba57281f24788a1628a8a2e1cc820e17e85f218091c247c922653995da67591fa28f92151ccd19a276930e00e804607791aa07a91ba57281f24788a160148ff63fa8fde53393fa7b0870e1c7874a1d0873247c922e47491ea51591a204582962408af2059817248584ca4e984b60d9843a3b291b1515d19a27681f247881ea46e930e00e804607791aa5728fea4fe9ec21d091d21d2922e1c791f21c38ff642b8a160148a2a14e94566f084c20dd8b923569216488895a2bc829624595ce47e89ae1f78885573deb628f8879572c2da0bb82de0bd91a246c921658595cd54cd19a2769ebe28c91ba2ba8b02433922e408874e0a8437b27680062288b92338941a482967268596ce1599532684818e47c95ca0618f0a47e82da47280c2038890646c86a609590124d4938a42195ea485837a46e833a46a8a3e7209d461898aa248b92263d792290ded2160b6828a2bc837a76798be48955eb0b68f0a27680065b395fe7b491ba7b287a1241c0062e4921e2528596485984648288a22548956240890648891a25068ce2159993259c986236d97b247c95fe3c28f7a48991ba48b8d82383872e04995ea728d0263b75847165921625289da001889e20f920225b896a468922259c953e04a856675b818e47c91e20db85f246a58070bb811625582962439e9557bc96225e9431274cd4a5068c29058c9da00e803602191c217f862247891f21d981620cf82d1273c9d222789cd55ec08e75b4b4375b8b4247853d34f4920255dc0ca541ca9e55e53d3227920e7288af255d537b18591c1463c75a0b44ac33e68ac22de506f2bf9ea5300ca9e032937a2d44b4b17f91e10f2c3ca2764597259894e50c459321e8b9e311906d101c3722a182250f2ca6200181de67191a2165804202191c22d2980628c922212784062c791d246e95ee0449eba0f28291127d22202191c2468849e1644b4b001859602291fa02191c201899c646881de2988e3638b8e26478921e2e4922e2d28c8648885162618d1e17891da61091b2300881a482889e48080ca4f4906a3f794ce05d918e) (ReplayFast.packedGroup 6 0xa859030d3990155ec83255e4ac30d98ac15b9c0965b95a5f0739a5d7bac1da4f55d530d09d51624ccde6245ee70279dd5776cc9e7765a0b3259a09710c366710541f0d3941d6d6c53e6d6590b0d399096daca6e6da5c6b0289c697b7c0865915a231519a215abc56a5ab51173e0911566ac19a66a54432a1944157cc3f257c54fb22794f97b6d20a27592b97b5caf66bd4bb70e4869a2ed5ed3275889e07583420889e6e75481963e48ae5654c6e211e801a16a53af51d96ea5179ed200193ae0289e3e27688226545ed351d96ea0228892225882a22887da6545ecf5b3818958fc9b258f58ff38c98fd6bbcfa266289da29e9aed40ccc520e29e8640c841568ac3ae68a5ecb59c8419705cd567055ec759c8ff17afd61670a5ebb37e83ba16a57730fa97717adc09e51159ff2288abe0d689da58599fe2dd8a225e55eb307882255fdc57a1b685813d8cf625fd5cf31589cf1798cf3a7425e2706c80d600c53873379385777cf863768e7576fcf6e6e35db70fa9d9968cc42e00b802668c48ff5ba88fd760c9167a55d4f3899819750cc4e21c51bb3f991423f6932e30d91b974ec32a2d45aaf32b8b516a1d4760585a8320c8b5d696c08651d951e576581b07a9819656c5566565a1302183e610a573721183fa5cd59fb0238b5d67ace36657572f505972d675d4163e8972d673caf62d459b73558f7e730506f295906d61fcf9e61f598b5058fa25ce596b3df9e25656ccf265a594f2e88d91652c56236f5713357852b339852a36d429f2e3829d370ccde3e18dc15c1c56636d47073a08705587cc4e30d92c6573cb8e4b2553352e8a7e2205497134872a1e8961e5c054333559cc14f6d4e610b51074419a754decafe6a951db077943146ec8722fe8d99466cd221448f5a366518b049994d127c83212750170768e320ff99593bacdc63994be315283c12f4c3ee67a487721d887d239d0ae4d4887e22e82590a7c7de599415347681520a7857e46a8006276861a18485e648991c24788e360f981f217547532bd922d0a7c29e47c815246a91da001861247089da18685e648991e207c875238d93d519fcaf20458295165c256232825d127d3f202094ba58688910a7d1da054860a46a416322493da2234153476829e489815218391f1054c162466849e51d91fa2768a564858a360a7922607785961e091a219f91c2021821e0b6833e46e8eea3c28f4e3ce8f22488922a48b9b62158941a33781525c1478301e949519fd1da0a78616489449f0a79226476816246689da077822a02193790f2cf5628e872e283429f476816246689da07783ca29891f208a808612742172a780ca09641c70da9711058d1da07181ca276800607795ce478994a47c821615f867e46e832e0a78a1238d9226058822d0a7c67e46e832e00189da0778bd20a7467f08591ea19f800627681de1c588e648b8e421e04bd300189da0778a62489998a17548e727688e64858a560d69015239c9da00185960c088e63cc8af6283829a28d93fa2f890820d487a22f491a11e0c78217548e73828e463908e36487922e489872e23950172f88e3618392252f8c00627681de0a7c22e00f85d5085c006085829e1e0c3e6127c606470429f00189da0778596183922638d85da1c387821df877a48b91ba47490162868be2487849e2288b3267f829e0be91a1127ca1a077893e24e805e7a8807a1274be328681de2f8953224f805e01e808612791c2505918954ccbe22e4922e34e8a1a46e81de48288a22cc811e6a19f0654c501728c97ba205883e487920a34e82a22be88af04788ad239cf262bd8302283829a239902a48891963478edd283caf60c090160a642172768006077859628d8a562838a62284821648592263d5998a176805e1c387821df810e48b9dde46e598b0f9937d652d94a662857d652c1c657391e20f2922600189da07791da6528a1217583e64de594b07189da00183ca48981ca0d581de65291d9662c1c60f2922657391e227681ca0d5800607791da1d486164709a8228493d5652da824de55cf07195ce47658bb0778086621c3de3bb571301e9623154944957fcf222bb8edd57bc52e55b42a30478afa0a855e70fe99bd573c5de17a98b950cca625ee426709984654f7cce62f753d315a9a59462c9da2e483ca47c85ee18191e24768e364f74eeb0b6836a0d591a24f491b12d7d486462946d2d0cfe275a473307a878e2c799ce6ba468b3db8e710dec116145806e588429f0a794ba1a291f90a7c29e227920e276873228c8b4246a83ca47c9ed67b090223f7837a4688b5e01893fe2d897292d7c5960458bd205c4b43276829e1cc8a3239c8fa63e78b5e47c92227b3913e67e4733227920e27681de1cc91aa2d091a20ded6160de468b227920e27694e6470868a077873201c91a91a2c9da53991c20a7889e4838a323ba91aa57285fa18491f247891da6a88b921a29c6204791d13bac9da53991c2505922230b828a16583ca62191f24749ed6)))) (q (q (q (ReplayFast.packedGroup 6 0x4ca8b51814d41638b9801813c4f20468171812d38a2e7a0472438b556a1c91236640b702d951e6a1545b3fd945a3fe6043289888180fc96213c8d3204681723f896dd80cc0aa80c603b3e29bcd80dcf726e3603314c84296c0ca7a6c0602f2729f9180ac7661f0602729c94ba39d60231da949d807ce2a3db8e657e9d4767e9601b26d89da70780de0249c220698bce00c57430da809264e4abb2ae8f9a26d97414efc6e64ef57430dd97414eed3ba26b92b9805c9d6043811661c9265804cdc63748a062b192f1803d3f26f6a00e4fc94ba77c600f003979e281600b2ef9e3d6d0cb8e21689da7078062019807249492aa03789ae51b98da2779b417f1dc1e2768a422919fc64aa5fe730c8c3e7f992e9801ce164a45c7f03b9c7d800cc5a31092e76fd8b8e4b95fff4a889d64a75ffb03883520a1564f27592d54c7c0ee0a14ad32be837923ad64e49e80e619e854a23a92621a786ae4a292f20e5931d23ac67a0a088ea2b4847a4bc83961a89289593c67a1a986aa498964e4bc5e270259e25593c0e2593545b3f7938a5165c6f00183260c6830227592564979c6e4995ff718592857fcd256549925d7f2c7e220b9fc97fbca5a20b89aa78f5feb097925d7f9d4124aa5fe328e8a424aa93ae49655a32b195a17f7cc3e2559e954cfcb9226e800659c933d7f5c82e7f55fdb275800658792c67b48c522e4882e7aa9fd702999c97f4dfd257392d23129bf57f4cc324b45fcf27592cd7f2c9a654c47f720696511c1cde21fd879a3c28f5a3d18f2e4b792f21c192f57dbcb8e4b98c2e30e8c3649c9ed202993f266547072ab9f6e33d9b4a3af9f4606c87057f1d4624b75fa71f689ae7e95fc33488c3236655a702483525e581d65695fbf33887fa7225d8376081714c5d3167a558c702998c57d7c0927d75fbb0ea967250f5fb77d192894e7c9564e75fb327592797ebdc2a00180ee7ea5b3f37d9b3d7eac9d64985fa702b88857e8c9ba03788f5628ccea1fc8dee32398a20015f9f3769f6d7e6def201a9ed17e5c5363605f930db94522e15f8f2e3885a622ca766225f8b08c822a10983420fa82017e1cf8a39d5f830e585a97dfccce374910d7ded4ce69f5f77157842d6e1c0726e156ff3d096fe641553b02495397dccf8e3768d01641cf426415f6f4fd8aae281553b54e81a67dac36a08c5f670ea9f2d7d8c1a208c5f5f06883ba50f56db03796d94eac1ba1fd80de4ea5f5b025842d7d5c6f24c7552703b95257d4c06e6e1533f153933d064c56602581917d3cf7238a8e71615c9b66155f4b06085320555c8703c83ae1be828609d88ea72157e703c87fa5f9546326994617d1d3f6733c1ba7335f2f069809e00c5c1b02688954afc7e202688854aec88a20b9535467c09270c48a72ac9c1911bc79a46792be27a89e6229846e4ae801e036860a4a285aa7cb85a54aed2be27a89e270592ba467446f2299262187927211b9f4318992ed229d2be27a89e22299c1718792716acc72e6ac48a746780d64ae446f4af8a7a4968a6a4b78a724aa89ea2788a3637694e646788a64ac846e7bc80de4aed3aa7be446f4af8a6a4b78a724aa94e63768a3627a8a7a49688a653e92ba25392b20c989de01a9f3a3fd8fea3fb8ffa3f790764d4938a51692ea3e1846e75292f5516cf5a1468b564cac91e05c446f4678cea3b48ebe19e8e7a3a082567c5929a030927a18e839a153843211b48a70c9919e22989662a7932a2288b5a3d68f324ba92f67059252085945a7ce5c175b385667055f3f3e38e754cad0ea4d48596182867a4ca92897ceca3e01a820d7cdc9762599ef24ee92a97ccc30e28f820e3fd8fee42b935270e82597cbd2a21c285f215d92917cac7d233390bd518ca665185f073118c5e7c15f27185823229e92ed7c8c6e608c89e616a5f1f158842d744c4fa7445f1b4af919e0b6831e0c883064a892de4988ab664a5f1703182557c4caa219f92627c3c32e49a5f0b0018d9e69f8c527c1d2e62e39e517c0d13e53d8172045862218785ee49a92ee496929229e9b9d7bfc9da2a58ac609786ae4bc5efb18292896f5cff63119bd57bcd24e27592517b4d2aa6b1c9d64a959632569961261c54e6b1437b26183797a4c8367a4503f318903d7a1d6ca5f15e832959ed168cc09e68c4a0f3cc8a0d300c97630057ab25e97a978cc31678c5dff38b9dfd765c96e7655d0725d9d054ecc95e4ec533f31d933d6ffcc7a6ff59e329899e1690c50a690593f598993d654c3ae654503313f9031466c95a4665e673219e81763ca627634c2731e8c256f2c3726f25bfb2089bf96ddca726dd5b0b0cd9b0968fc98a68f55ab02795a9777cc9e77748ff31c88fd70dc4fe7a1547b3059e6525fc97e51e59971fb99956f6c7e66f658c30d598c16dbc0f270d4d033409b6d694c4e66945ab70dc9ab5676c9b26765afb0239af9663c0a2663599f295999d7aec1ba7ae5cf33239cf1085c3160854dc33218dc16bac1ee6ba467f0bf867d0a8c74e) (ReplayFast.packedGroup 6 0x1ef864615f53bb7b688a20018bf259394e65fa83aa1fe89d65738a5a029a0864ee9732538915665c952a7f39ef23dd84ca205927649f92da331811a58b912a69f54c77b688a20018bf259394e65fa83aa1fe89d65738a3628f9ac6029a0864ee94e245599724479fce7bc84ca14b881649d8e7249f8cc63dd811a69f92da58b91294aec8a253997ea00183aa1fe9eda27595ce7ef9a0a7f38cb22378d224ae9ac628f8c362068d8a44f90b221e806201a94e21579ef12cac2ae27592d22ca926e275933f18a92554c5c07281f4b2b0ab89d64b492560a98b2a2d0c61a4a14b2b22880062758b2a0c383224979ef206b9fb92cac9d62289eda4b48a4257386024a393167f3895a7f48b426b1881a2ca98fa0834b2b27595ce206895a00183aa290806201a952a7bc927e157a05e0379fba5318bba65981ae0f1927649784da7f0943644f8e0e43d92da2d3876a2a88b292d0c8a200183aa1fe9eda27595ce029951e4ee98da65c96ba54a9ef22359276132927e06b9fc20468b42497531722880067b689d65738c8e82197ea3289ac67bc8c3e20693167ce4b2b527964d0abc2ae27646b73529b9115ec55e4e542af4b7857a49682a61ad92722e4933e5ba862a4bb8f0a37a85fa4a48e327178e664ba8c123018f423ca92f24bd86ea1da87c23c085da0ab8b294cfc8a20019c1e2e4862a4bb933e28d8a3e4aa94ba30796eb1849289307cdea7338e6e2368c1e45b533f7b692e218a92ee2e4861217e928a4a48dea38c9c5e4ba895a314933e5ba8aea2bb8af24bd926a3dd87767198e65717cfa25058e655bfc6164a2537337d93715bac00600783ae7ec84fe32f8d9e44f90f62d58b460b6830e2a5992a7ea533f0018dea06e867678a85aa4bc9fb21b984fe7ea830e2a896fd19dc1ba19d4d9726e9c5d1addeda49692e22e496ea4bb933e53992ea1ad8f0a3ca9ae238892f51addeda00194e66fc928234c895a72283820e683a27ec928a32f84da1798d964a4913238c90526b88f8e4bc8dd21ad8585722c8a253980067079eda5da88967bc8e860c8a03d5bac0065ba83a25f5c61a4a256eb4b88b920018a425ba92ea3128f4e256976a7bc832218092925f5951e4aa9f3a3fd8ffa42b938a655e0467a557d76fc93924a0806280f576b157809656656eb158941a54dd772516c6024a4540f506940d29cc6b611648975398a72029889665588d54cfc8a21588fa23279dda5f5977d19dc6ea76a457b0a992de15e89da2e3885a2e59eda228925a00192e619d92724ba861218a928a4bb9eba06e8dfa78a8bde1ba9fb24aa92f213f8f421fd4bdf37887f22e3a00d19ddeda2e588a200192e61fc8b8e216925a0ea92ea2568d224cf92ee37894e67db86762f792aa3a18cb233d8a3e206887a4bc932e3d09132362533f2568b9600192e63d3861a4a29eba06e8dfa4ea9e2a19e86e67bc9fb27ea83221429f165929fc13a1c0627dd9f9919dc0a654d9df227a88d515ed25a15e927219d89d91c1cbc62ef85a519dc8a233887f2001861218a928a72292ed15ec8a2496857a276429f5ba829d15ed41a33887f25e280064a2861a81e42a77b6870627588a281b92567ff92c20a99fce15e861e49b457b25683260018b92275860a17c86264b49fd65399ed228f92864a383a24e48062025820e5169ef110fd59a0e692750a9c70681b8b9227592567ff861e182862649b92d25068e2e0a98f0a3d28e665938dde4a142a77b688a20018b9227592d27f59ed22538a3e0c99e520a99ef201a9f3a3fd8ffa42ba0490acc91e2d542a722880065068b9227589ba02580de4cf81921599ec6061976a56683ea30683e205582b23db8f860e083a215e8db610f82a63a18cb219d927649f844e4a560871f896ea4ae606f1c189d67b688a27ff92c257380061fe92560c986264b4a06e7f3895a3d68d22187860a49b92860ea94e66048cb233d88f2237964e4ae9ac628f881a30d8d8a44f90b243d887a2d380622a8803206b925d4aec0a64ae608352e93b91fdcc3a348895a01c8a3e1fd606f22889d649586264b480067ef860a4a157eb22880061fe9eda257894e7bc93ba6b14ca3159a05d1c1dffe496870681b80064bb8ca24b792ea5fa9c15368d4ba36857eb3d69eda256832622889da2e49e52539860a17c928a4a48dea4ea83a238c93924948e6e01897ea1468a36083a03e21392aa3fd928263f8c4e5338d1a366607353396dd368c9ae7064ca370588a227694162e49c1e328884e18285f24a2929237a83a238c83ea368841d706ca727064ca35ba8a7232847074969ffe81c8706705607f25388791c1c0067b688a22e3a07e2e589da70783aa4bb92e65398de22f78cfe2379fb26f692aa20692de4ba87067db895a28f8d2214196521829f9a4ea928981fc00681ed41a33889da70783aa2f7a07737892ed81cdffe81bc626496606b1889271819d41a33889da707978a818c60e4a2605f0ea9f596a6da9a600550b5428499816d0f653da057)) (q (ReplayFast.packedGroup 6 0x4bd891a6e38f5e5b792f2368d13e3f09f1123bca7a0e89cce23b9f2d23aca7a00181a65b282320b69c1e7a19dbe7779fb24bd92f22bb86aa23a8b522a59f127338a06407928a37190520e4858523ac2da43a90e64d493fa7c58ed108ec0060698a7a5b2822a08c94e670793aa037833a0d4928a7cb823a080a0120e088ea38c83ea1618c2a10a8ff24158d1a132a0724ba489729e88a200181a65b282325399c1e7b693ae3078da222592ea4a29ef20e0839a8049fb21a68cbe4ce85867ea905a0cb8fc219f92694e9cdea16952bb2289eda4bb92e22e492ba4aa8c5681a80067078f565b2932a7bc832a4e992ea191851a7cb952603c9faa7ec86a67c58cbe40294ce4c053a700196ca31da0620e8939217d92914cad3aa81852bb228800606992ee2e4966271a88d6191a0693b4dfaa19f9f0d191c3a281842af0a988a27b68b8e21682ae7ff8b9627680061fc81a619192aa3b492ee6f79b2629e8de27ea8a062a588ee2b19f664bc92724ae93227bc932a3d092e94cac06e4b98c4625392ea348851681693a54c8c36a02482314aec2da0c582320249ef13b4c9da4ae8f0a3ce8f4e4bc8ac633d8dee3b486ea4a292ea27698a218592714aec00627681a64ae92724c8932a7bc83160bf9faa49a80ee2b29d865bf532b0b6800627681a64ca53232e580064b992ba49c8a3a30f894e20693224ba8d2265a9ef201b9c7f145965165ac9da00192ba49c81a60da932b7d780927c992894c8ca3a25397427bc806e7a690a242b932e4fe90f23f6867e7518d3249a92f6132833e1dd8f7e1f152bb2e580064b98c3e25389da06987f25b283aa7ee9f665f995267bc80c27ec9faa0c58bde4ba8d221428d9a44f90f653d9d2a7674bdf3239f1d0abc2a60ab8b8e2168b962289eda27680061fc8bde6c98a7a37881a64aa9faa28192e6253831a2a588ee2b192f23d29f6649c8c467bf900a40494ce4e2919a2d492ea2bb8c864bd8f6e6c042af0ab8f564bb42af00192ee0aba06934cc94e4ca9d9d191d4760289e6a2218bc623542af7b682a622889da0699c1e5b29f8e0ea9fba71f97e64aaa0667bc9faa7ec894e0ca86a60ab9d9e4ba891e7c5935675a42af43a93527c542a70ab89d64b09eda0ab89d622892560a9864634c92ba4c88005659ca5a3298e71609cc9e60953232759e522e49c8649b9ec63c28e2e5ff9ed228f89d676a99667f38f423ca964e4b68dde4c88e6639a8ff63018a0a0839e5e0bd87764995323317894e28f90ae5339b864c58ba22449c3636492761329321659ce2e3c289d65059c5e39c8dde282964e65a99655ffd4ba5ff5dab01980727bc99e67b45c872e49e523c29fd67229ed27f38f427f6964e38b94e63998dde2538e7228d9bf2275928649f9c8676a830e0c8925e7bc86f677d5dab0838ff642b94ce21f8ba270f85e613297724a35c8727594e638b8e66377928601a9c854aecd3227592d249580063d39fce3c289d62288b927228b2934cc9d649592ba00189d67948b9234c9daa49b9ec7184928576adeda7948b9234c9da977dc55e0d787c976acb9253989d64a19daa0c89c877219ef176ac9d62e494e66fc927e4a197a67b49e5276a9ef201aa03e1799fce4a383ea5035dab2758b925399286721c55e5dc85e64a357a72e48e2e27594ba296981277d8e7134cc8a27b697a67b4894e2759daa49b80723179ec60b682f60c392664978d3240cc5fa4a34d3306b86e638b89d607b8766718940a1f0927e72183c63e892767f38d3240c5ec701c894e28f820e3fd8ffa42b938a811931576ac9d65399c666fc9ef249f832201aa03e7f38fa2722d40e3069b915e9ce2e27588a27b69fd652e8a5a67987e220b981249b95da2209fee7bc8dde018800e002894a5e79fce0c8964e3148516641913e53da05a05c8aa2045925e76192654aec9d64959eda27592d24b180062e292ca4ae92a631597a67bc862a49b8b42719c3a25da57a725383227ce8ff63fe90ae4e29e964eec90e76752bb27592d22d089d64b192d22ca89d62e292ca00180a654783a24e487f7180928d191c2ae27592560a987f64ae92d227588a27b693ba4a18646184926d191c8a20018b8e27594e62fc964e3d08f167f392da338940e15886465e9840d659cf164b653bb2758f0a00195ce7ef8de64ee8efa7f39ac63d08c36206964e33d8bf2683926e49780724c5830e6ee52bb3ce8f4e5939fce22889d64958b4233d80061fe89d671e8c8e2cac62a49b47f70ab82a61fd8b293becde61fe94ba29692b91fddeda27588a24958efa49b8006573861217e92864a39fbe3798e367f398126b187f613284fe49d8cfe654581352e8a5a39b57eb00187fa82054c71b981ae16a53bb37980061fe8a3628f9ac652e92bb6048e6e237a0413bededa22880065398d827bc832227592ba4a197ea5738b8e53185e64a393ba1919ac67f3881a7ce806a30d98f9360c55e817464738d94e63e8940e1589b925cc83da3608a16282876a1748efa) (ReplayFast.packedGroup 6 0x4809e282887a49b90a242b932e43c91321249fce27385166584493411895e656927613e8d5a49f8d3e0f3811a1244d5b1db853e0b487c60438f7e58b92d9053c23a2289eda0a98ca27ff812e7bc89d64b495ce3c28f223d392da7f3993e6b18a3a2068c3e35692660cf98821dd814e14f87c5356c95e2758af219f811640890ae4339e9a3469b9249b4d3308e88a20019eda0a98ca27ff812e7bc895e27592d2573914e6b18a3a2068c3e2d192660cf81d67628a1228290b649b806e7a690ae4cb90f23f68d32751851613892da7f3927e3df877635650b72759ef20019ac628e8b46499833e25787fa57382060ea96ca7fc8bde7f389ce511801a42d9fc244f90f62d68a962a888f633d964d42dc0060ea96ca2f787fa27584ca14295aa49d8bba42d514f08e88a27b682a63289ffe04b9ef225789d64b495ce64f96627f3914e49b85167f0913e3f0867e499833e0759985453deda08e89d622882a664f9fce7f4966251d8ca27ff92d200187fa5738b8e0ea8c9a68c911e6609e6a10984ca14b9d8a2058a1a0f1943635e87b61e98e0e3c092d904bc9d64b48006024836a511819600989d67d792861fe82067fc812e0ba92660759d8a2848a0a4b880920da8b8e15796da55b92ba103412f001836a4539ac628e89d65d09fce3d39f5e4a1812e4b8c61649b412f00180920da94460658b8e275855e55b95460439c2649981d604b9d8a1038a1228292bb1d997ca1ee9b3a174514f26b998d328deda228823a27592d20a98ca27bc832a25789d64b48f5600187fa57382064539ac628e862249b83aa5b29ff24579fce273851a7f0913e43d94f67678b5a2478a962a8816e59380c2614515f3239a3a10b9276132853603186a649f9f1604695b1453c00625789d64b48f56573993e7f3851a7f0913e3f0867e49981d65d2905f0688b3d328c23a27588a20a980067d78b3f1839285235cc8e328423b08e92dd0abcf164bd4253045872e589423b27682ae0a988a27b6823a0948a7a4b88b920019c1e06993225689ef24bc88d64ba905e3d08b3d417ca7a00181a64c89ef22579c1e56892f27628232004809e02892724aa8c5e145990644f8fc219f926a07492923b485e24a24ed337a94f12cfc95e29e82da0d5833e7ea926a3b48af26ab867d235c0063e894167229aee5db9272213d28a1789291094c23a0ab82a622892ee2e480060948f0a3ce8f4e4bc92ea2b18cea72293725bf9271094c8a200181a67b68b924b88b3e49ca00223592aa2538a3a185928a0949ef201b905e453801200286764bc884e7ea83162a88b4e43c8fde42b94ce7d49e9a2e889122458d8a05c915e4ba484f2b2884d457c4ca13e9fb21b8968d453ca3a00182527bc905e01b894e069823258489de2799e2a7ec84fa453801e64a9faa0c593b2368514f00181a6707803254986760309faa4bc83162a89365417c2da0cf926a2d1c11670942530699c1e0da974203780924c896124ba8032277838228e894e0eb992a7ec9faa32f84fe7c2913e44b90f64e6905e2d58b46094824e116505f2bc8da349a81d217f9291235c0060698b9251d93ae5989c6a4c882324ba894a2359ef20b683560cf9faa49a867e04590223f79d6a1859fb20eb92892cfc8a200181a67079eda2cf92aa28e8da27bc905e49a81160bf9c25417d6ca00181a60cf96f608c92922798fce415c5ea4a24fcf0e894f1368deda228800670781a62cf92aa3158a3a2539dce7ec96ca1048b8a081815a0da97424ea80de157976a54395464ba928a0e0979e0438cbe3738da2417858641594ce3f3905b2448d893f3d05642b905a453887a3f38075417c67a1ac9ffa7ea505b415905e433915e34a8e5e17a8e1d368caf249a96f617a92912cfd6ca001947632093ae4c882326fc9e6a4ba9ef20cf92822058c4a49a8af258c48ef06a85a5213c6e64c7423b0ab82a62289ffe4ae8a7a0019c1e06995a24bc8f4a7b688a24ae8a7a0019c1e06995a24bc92e22e4823a49c88ee4aa8c5e253884e2cf9ef20ca806e143905a4ba990644fa05a3689f01416c32a253800670794161a292f62bb905a43c9d3a2a59cce225505b143806e3f7817217b811a4a4928235498fd1a2ce221a24b3f7b688a24ae8a7a0019c1e06995a24bc92e22e4823a49c88ee4aa8c5e25380922cf82324ba833a0d4851232d926a7ea8af219a8ed32a58aa22818dda4bc4c1f2bc894e7098b56248a07243c4b3f2e480060698a7a024822a08c833a0808e325058e6e1818dea4a248ef22892ba4b88b9208e92720019c1e29e94ba3078897181928908eca7a2289eda225884e4aa823a3c28f3223adb8e4bd423b0019c1e23b928a2538a7a06996ca08c823a7bc88ea4ba8c4e1468ed22cf8da274e90f2533990679d92f24bd8f5e6e34da300181a67078a7a2a58a0637692f236899052cfc2da2468af22cf96de49a913e0cb900e7ea869e0974ed3313894e3b490f242b94ce5b793022448ba221a4ed30b69d462d58b4e))) (q (q (ReplayFast.packedGroup 2 0x2f7c60649b4adf02483aa4f684ca14c8d9a49f913e04789251b2c7fa3388c867e891462b7449306580ee625414f0ea96ca2f7412f7b688a208e82a63289ffe04b9ef225789d64b480061fe95ce053914e34c9ac60b683160bf8a3a2068c3e497926606580ee1b281d651192967628062) (ReplayFast.packedGroup 1 0x7b689d65fa9f5e6b192861b29d8a07885de4a346cb27595ce206894e0019f5e4a18a620ce83525098af21b29fce5878f5a5738d220018ade)) (ReplayFast.packedGroup 0 0x6cb08e88a200182a604b8a62))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(45,4114755786279039620),(46,13766483845257),(47,4530000781050203278),(75,8741491157044321),(81,4006492920516525718),(83,8495196381983365),(84,55666820),(88,2143937209830399873156),(98,7330465535302789),(100,4348800025284122757),(113,3735782984318785671),(133,19529370712593),(134,2510200917599746801169),(142,30120975494),(148,307511799926696274680357384),(153,1737170575667102037653),(158,4565394401122396300),(167,2227020073429592808137),(168,19670836731423),(169,30118850694),(171,8951554497641057),(172,3248936218924259491855),(173,4493727621194265223),(222,1043937178211909123601),(231,8776671359750791),(242,2292092596272792095),(257,8776396476591252),(271,2134424197078831401516),(275,1182539466801390307360),(276,6651116266770155532),(283,7649734208029209),(290,5172317108144983054),(292,4564868903552234117),(295,17140059284103),(329,3754219735416639623),(330,4349859895051378349),(350,4187481331617571464),(356,1016267097701926059534),(357,19526681903133),(401,3861038796645921345),(404,1211282074735091405371547),(405,25683388075),(410,273728211794458267405803549),(412,251872877917615645572470792),(413,8916309338572933),(415,19666810191377),(416,8495399317873288),(418,8989158439767768),(429,4620674625762067113),(434,4133192733728227905),(436,13012456269485),(439,8071883737354900),(449,16042421478548),(452,14179603914271),(460,8986814174019207),(468,8951416781848095),(469,8387168560831118),(480,6801118064616071),(509,14592991883801),(531,14730442902569),(539,5912352759505782792),(541,5912387943743653896),(549,14730162373161),(553,8918787543113888),(554,5912387943475219464),(555,2649092671252519738911),(556,6633810031208864304),(564,7731983205702862860),(565,16592174129797),(569,527133252769060041348389017608),(570,2365676969125810080894),(571,8599648378374297),(575,4349612295822053509),(576,25368106385439),(577,4186954599251915399),(578,3027449399805713330705),(585,7732053711886519310),(586,8177645567445128),(607,6633563740333969968),(609,2226965288401257175175),(623,8494924599495876),(624,17070924302377),(625,4349295774048018055),(627,16522794078352),(628,4602343567901938342),(643,2291247552865270815),(668,2769267214430890117132),(686,8917136931390097),(688,8917137873797789),(692,1173406660299556142609),(714,14591112835609),(719,14592723448385),(720,14592723448345),(721,1182342119036219833873),(722,14592991359529),(723,6345578553125412384),(727,15767011953800),(729,162573066731510057018509371984032),(743,5912282390761606152),(749,280981766783286983763450380),(754,10071470822407697),(756,4168902330659704967),(759,14591112806965),(760,4113628233211388548),(762,14588964827703),(764,8918788080501417),(767,8494925408731808),(768,2309262363280292369),(775,310019570544983379779010591),(777,4493727483086066312),(810,17074703667368),(811,181023),(832,4620604460760400557),(864,8178537033179781),(869,8918238590501521),(872,3860474884616639006),(878,9023792654409873),(880,8918789694791856),(929,2143431994471655944713),(945,4566455715877716661),(946,3699753913227222152),(948,4493092787450103956),(954,17625670865013),(955,3880390892788977799),(957,4602484650340352702),(958,4493657252324272773),(984,4602590066017138875),(1005,946302556507247179013255),(1006,215833),(1007,7660630745980903472),(1008,219935),(1009,221001),(1011,4402316351409301637),(1015,217873),(1016,189201),(1020,16584120279688),(1024,8385998716738623),(1027,219933),(1029,4493726106281652871),(1033,196383),(1035,5354435686350752806),(1036,14592991842841),(1037,8668643000659079),(1038,217901),(1039,728378924384875961032925216),(1040,8140877150376584),(1042,217903),(1044,215861),(1045,14730162401847),(1046,3396510735841500372551),(1047,3824445950161908289),(1048,211767),(1049,196407),(1051,4349401327026389145),(1052,53807182),(1053,211771),(1054,213819),(1060,201565),(1061,201541),(1062,199495),(1066,273737693546801011876716552),(1067,217929),(1068,219977),(1070,310019635234829234078769164),(1071,7659925611664934924),(1072,7443823335734807566),(1073,7768012002721826828),(1074,16584657941127),(1075,7659996117848591374),(1076,7714251384909236260),(1077,7588221101526518822),(1080,203639),(1085,220001),(1086,4620674418398297271),(1087,24270339063837),(1088,310033848523619277302947876),(1089,310076377492081216284817444),(1090,7714321891092892710),(1091,7516093001304934436),(1092,310043293292613951051816998),(1093,8988400373564087),(1094,7931283011351176),(1095,8706511734147208),(1097,4006772125601444494),(1101,6379180880634504),(1102,8951416773443103),(1104,221041),(1105,8918789695589080),(1106,280981766784132442712197132),(1108,215929),(1109,8774747891520136),(1111,78354380278087953850112134814382609),(1112,7768717137306230832),(1113,2355839766677815894663),(1114,195441),(1115,8776810819325124),(1119,221053),(1120,310085840762074610718506032),(1121,2510507409901959256072),(1122,4168304607443095687),(1123,4005999924976888974),(1125,221055),(1126,3396240202859972166185),(1127,7931142483550853),(1134,1290388680700659825139720),(1142,8776812702020231),(1154,55680078),(1155,54069326),(1158,7469824846609937),(1165,59836516),(1195,28507703884),(1197,7931285974897287),(1199,3898442541965058693),(1209,28757773412),(1214,3396510735563400961577),(1215,3396510735563400970799),(1216,6633810030940429872),(1217,3396510735841500103213),(1218,14802239163436),(1219,104527),(1220,4294229547231038606),(1221,1549897187571395345273369),(1222,14588964827689),(1224,7613107804381829),(1225,4566138158742602416),(1226,1012554704485789814026817),(1227,215881),(1228,14591112835649),(1229,181017),(1230,3804385000831505),(1231,14588965351977),(1232,211839),(1233,14594334061097),(1234,5066556258952192032),(1235,14588965352001),(1236,213789),(1237,146193),(1238,215849),(1239,8174892216553605),(1240,251835034368034866154707976),(1242,7578960679481991),(1243,4186672642835698311),(1244,4566138503952695989),(1245,8495682528829097),(1246,4493516515103567510),(1247,14591112311361),(1248,14588964827713),(1249,4602589859455027920),(1250,221025),(1251,4187480092786631304),(1252,8178673129965704),(1253,8178673131803272),(1254,213805),(1255,133888879855675062663883528200),(1256,3396510735841500103209),(1257,8775570238818452),(1259,63279769),(1260,605359164944826568024584),(1261,8600477314159252),(1262,1663455776751444446973472),(1263,4060465748105308293),(1264,8776399174599313),(1265,8777843896320693),(1266,147217),(1267,5174006920213449742),(1268,4348801673612041351),(1269,8668436840656007),(1270,17134816413832),(1271,4404008643692944036),(1272,8777844433971881),(1273,9024756202189001),(1274,3969969272263092364),(1275,10069197442530830),(1276,65385161),(1277,65389273),(1278,211743),(1279,8775704852638856),(1280,8987505675567769),(1281,2134353126854565892228),(1282,8668642998304406),(1283,16587342302341),(1284,8495198001007752),(1285,65397481),(1286,63296169),(1287,8987506349539999),(1288,9022690047638161),(1289,55655454),(1290,6651825255158429756),(1291,310019635234688496053542920),(1292,4620674625494425264),(1293,310043293184491963171758118),(1294,6651187597990972430),(1295,4132521344846073989),(1296,8776393255365777),(1297,14796202518664),(1298,7295281163212936),(1299,3735183957176946821),(1300,59093657),(1301,14592991330841),(1302,14730430837273),(1303,63296201),(1304,1064510104590534787010694),(1305,1996074744839839223940),(1306,8071884408445588),(1307,8072092585397384),(1308,4602449465562217662),(1309,56988313),(1310,4620569486311645356),(1311,8918782568646804),(1312,503878130139539366722474116),(1313,59093705),(1314,4258200612503885957),(1315,3536920294126325893),(1316,4620674970303431351),(1317,310085840581364714814855712),(1318,8989426861825709),(1319,8989426864188080),(1320,7931353071168648),(1321,4493163152293831304),(1322,4168621816949575815),(1323,7613107804906120),(1324,8988945826008214),(1325,3573301691048857735),(1326,65393353),(1327,29488985423374),(1328,4169151307780284049),(1329,8598273985165957),(1330,8776807455475848),(1331,217969),(1332,189281),(1333,1154960797490736291872),(1334,3754290173148731528),(1335,4132629447307252360),(1336,8776669076998280),(1337,65393321),(1338,147225),(1339,13288273963699),(1340,8598274123843732),(1341,219921),(1342,54332492),(1343,7930734601642632),(1344,215863),(1345,1182342119105476180492),(1346,5137978123194485774),(1347,3753797108889884808),(1348,4060571299607812232),(1349,4060465746491545736),(1350,7930597161116293),(1351,61182633),(1352,4565150378528942220),(1354,6803183009876104),(1355,7930594875220613),(1356,8776398502464708),(1357,1097723484251633271239193),(1358,8775571842867845),(1359,7930734600069767),(1360,4349644863744053383),(1361,7224912419036296),(1362,3735783191014086792),(1363,4186636904804196997),(1364,17618132041277),(1365,8668643539643046),(1366,189215),(1367,3898407082311885448),(1368,14592991359513),(1369,4439367836252073625),(1370,4547418766570760837),(1371,15760426880136),(1372,571653644763209662958217356),(1373,1182342119105476180497),(1374,7578477220142215),(1375,4638196167786993836),(1376,1177856105077168364916869),(1377,4493975083393052326),(1378,8918788486841048),(1379,8918788486836417),(1380,4620181422991040687),(1381,3847968836088042117649),(1382,15897865832584),(1383,8775707939645576),(1385,298866822652821867266625834117),(1386,4186917211551642245),(1387,4349644726305638536),(1389,8777844836641461),(1390,3880074784402641031),(1391,8493684550869640),(1392,8177645567446161),(1393,8494304916245640),(1394,14591112282649),(1395,30791502950),(1396,9024341603102901),(1397,4602447400886176918),(1398,4186955080825932936),(1399,8176060716093575),(1400,7930597162164871),(1401,4168304608653152391),(1402,8600747890004628),(1403,8070507599842440),(1404,8668643000660615),(1405,5138614954921861168),(1406,8989158842413249),(1407,3525620212121938992702),(1408,8175236217655944),(1409,4061065467287126173),(1410,4186990128161721480),(1411,4294229547229462151),(1412,14658763566216),(1413,59089553),(1414,54891153),(1415,14586543919689),(1416,3735782985258309768),(1418,6651823328056090656),(1419,3811544110498599177230),(1421,213885),(1422,4494186120105263769),(1423,8777501107395265),(1424,4601602975016518304),(1425,7612421550444679),(1426,189213),(1427,33879297148),(1428,310019653681432569763618824),(1429,310019653681150613347393544),(1430,261563174012451382844725256),(1431,4186813862301240473),(1432,52769417),(1433,2143973238765799445188),(1434,3752635197963178117),(1435,158759091108846133304255340580),(1436,44376713),(1437,2510795639039956099592),(1438,3396492721164891488816),(1439,9022690721636000),(1440,4619617304400179860),(1441,3470298135244042193496),(1442,4294723296806390943),(1444,8668642998304391),(1445,7330465536877191),(1446,9020485781504157),(1447,4060571299607813256),(1448,3396510735566219543085),(1449,4006492714358095510),(1450,8389370275249799),(1451,8918233483915921),(1452,960818778677155213832),(1453,14591112311321),(1454,8175236216590469),(1455,6362888918982232076),(1456,3735783190477215880),(1457,3699155641596973188),(1458,44380809),(1459,63283857),(1460,3248936218924258967581),(1461,266408322059974806614319624),(1463,6633810031208079408),(1464,3396510735357242540591),(1465,7330260584832133),(1466,14730162360857),(1467,8175235813941896),(1468,310076238942777884783165452),(1470,2953789297324353149472),(1471,14730162401833),(1472,3525638437625740688431),(1473,4349860170331935377),(1474,4005999100343168135),(1475,7824216992592519),(1476,4349648579841580717),(1477,3754290173152666245),(1478,1946797622067483609968717),(1479,4294123994113982087),(1480,6379318857247880),(1481,3754291341517726341),(1482,9024343482936985),(1483,9024342807375513),(1484,9024341599694519),(1485,8777501104758407),(1486,9024341603626649),(1487,8389854536494727),(1489,4295076656659139726),(1490,7578473188632709),(1491,8495399318401681),(1492,2143937209830803312775),(1493,8495330595512967),(1494,302709310173601821901471756),(1495,8776807457837718),(1496,8176061522465446),(1497,4620181838529385105),(1498,8140875537392261),(1499,9024341603627191),(1500,8178673131803269),(1501,15966585310341),(1502,1211254459227811495385260),(1503,9023792653376176),(1504,9023791706758825),(1505,2510507374718526692364),(1506,4259576587962378921),(1507,5138614954653425712),(1508,16584657946760),(1509,7610633903743621),(1510,5136921627803785224),(1512,8918439642351764),(1513,8776605600416436),(1514,2008188386131820746383880),(1515,8774747891520135),(1516,6697630296260231),(1517,261605785991437573769402376),(1518,4493728103584836743),(1519,25954184875),(1520,3396511228766306983441),(1521,32391910024),(1523,4620462418813862041),(1524,3396511158398374420557),(1525,14730162401817),(1526,8670640167268999),(1527,1182342331036752429085),(1528,5138615780361943100),(1529,8071331959607429),(1530,2300752513259289256582),(1531,4602342466242818710),(1532,4602342466243628182),(1533,34006723763),(1534,7929772127903901),(1535,17625670856393),(1536,17625670865121),(1537,1551576274190617085227537),(1538,4349542133370555588),(1539,4294230028402379918),(1540,17144231341769),(1541,8777500831345325),(1542,4602341847767531143),(1543,4349401809811505824),(1544,4005999650098982030),(1545,8777495992421540),(1546,8176060447673477),(1547,8989156287810710),(1548,4493728309604597398),(1549,1201754367804274659384486),(1550,8987502710697102),(1551,4601249544292609166),(1552,7613111564841622),(1553,4004801387641250446),(1554,8777500833710737),(1555,9022690990070944),(1556,4565715190363293836),(1557,4565715533542267013),(1558,8918237785196684),(1559,4619617374465786527),(1560,9023792378634409),(1561,4902628894064253960),(1562,4620675245181338287),(1563,8667954729795222),(1564,7931284359560846),(1565,4493655737403525268),(1566,4494256075185929881),(1567,4494080154270802073),(1568,8986815515931278),(1569,3880390893191630983),(1570,8071885486641817),(1571,4565397705975749260),(1572,8918789694785700),(1574,9024205374464176),(1575,4186955081229636232),(1577,8494923523641992),(1578,4494218000024808584),(1579,3573301278731210887),(1580,4493199852529078920),(1581,7612283171180677),(1582,7578888463266439),(1583,1021989781171321379766801),(1584,3970676056783141529),(1585,4187271740174717573),(1586,7614623662551688),(1587,4005893547226901649),(1588,4493657252324258439),(1589,4493725418815557765),(1590,4187411996760936581),(1591,7611321097982087),(1592,2143719380077807472775),(1593,4638478331704618166),(1594,3396510735563400448560),(1595,4638478194265139380),(1596,8776808398662791),(1597,17134683247240),(1598,5065711213932219400),(1600,7931284357463687),(1601,3396456692370695823408),(1602,8987502710699150),(1603,7931285974897288),(1604,6803457888831628),(1605,2510201058404745880072),(1606,6650131102600271880),(1607,8178672192017032),(1608,8178674473718408),(1609,4494081048963023505),(1610,3969970715640535173),(1611,3396511158397562821168),(1612,8495200686408361),(1613,4060464577052479621),(1614,4348696121435295877),(1615,16590304547481),(1616,2510507408734537130508),(1617,7931278982193800),(1618,4620181838529397417),(1619,3396240414035461311024),(1620,4403830035325213317),(1621,114438584335580736694325101197275665),(1623,8668643001978006),(1625,9024343478473385),(1627,310019653754053664451102728),(1628,8178537034240648),(1629,8777500836604609),(1630,14592991318553),(1631,8495125380796551),(1632,8177576041328264),(1633,7578474128944264),(1634,8777501104767641),(1636,14801707283079),(1637,4187412547590492293),(1638,7931284351691912),(1639,7931281130463879),(1640,9024343486082713),(1641,9024341465191065),(1642,7577927192752776),(1643,8775704852638868),(1644,8777844839002305),(1645,4602166818323137200),(1646,4168304195125448839),(1647,3573019598806913159),(1648,8635867707308701),(1649,8775709281821319),(1650,4493727621068459144),(1651,3248937275075508322335),(1652,4583553872886570631),(1653,8777498951511705),(1654,4349613120185246343),(1655,7610840062173831),(1656,8776399429378695),(1657,8776811759899281),(1658,4493163156328238230),(1659,4493516859911537297),(1660,4620181354271048365),(1661,3507137474642550511708),(1662,8072710120362631),(1663,4060854085223789201),(1664,17625670340823),(1665,4620604463851340445),(1666,8777157233961641),(1667,4620604463847408285),(1668,8175373655552647),(1669,2226965220234763772551),(1670,7226082665505415),(1671,4132876013181149831),(1672,8917408848106124),(1673,4493657322381208233),(1674,3483159401570310277),(1675,4349859413075266702),(1676,2143721001104636719749),(1677,3396510735563400437805),(1678,16592175190664),(1679,3921972408545689477640),(1680,534477406657416930533896),(1681,4566244402281154724),(1682,4566138230278285993),(1683,3396240414032641941549),(1684,5336244877277808648),(1685,2510200002392547402248),(1686,3880322315051152007),(1687,7824008685101703),(1688,15966585309319),(1689,4132876013185344135),(1690,33735662763),(1691,8495402540419207),(1692,1996074215418535415940),(1693,7642617173179938876),(1694,4403691774964488873),(1695,6633810030940168240),(1696,8072712000180359),(1697,3396510735563400973872),(1698,7931284351689351),(1699,2051071011540999941262),(1700,9023792378643113),(1701,4493657940856498857),(1702,9024343482155736),(1703,17625670863576),(1704,8776675665740471),(1705,4493516997213646486),(1706,4620604463851340461),(1708,10071470827126815),(1709,4493657940863058585),(1710,2365676899375821724832),(1711,4493162328601473686),(1712,302803905365442180629412364),(1713,28909309000),(1714,17143962125016),(1715,17143962128609),(1716,8174891678904967),(1717,4493763770201506485),(1718,8175372714709127),(1719,9024343482938069),(1720,17625670865109),(1721,2300969285894790283945),(1722,17552371436703),(1724,1968277998588065556620),(1725,10069198786805791),(1726,4168940545011700359),(1727,4439931887864602281),(1728,9024341603101337),(1729,8776675665216169),(1730,4620674418795167389),(1731,7614483135804040),(1732,15490511876744),(1733,8777707401621687),(1734,14864921995399),(1735,8775571843920519),(1736,2115996489957101613703),(1737,8776674052487833),(1738,8177645701662855),(1739,4186848564696134279),(1740,8494305722602119),(1741,13835341219975),(1743,4620603911946201757),(1744,1083399444381151179059721),(1745,4565398256805309076),(1746,4620604807448734396),(1747,4133052141748181644),(1748,7612420609609863),(1749,8598273987531412),(1750,8988602226529422),(1751,302803794559158631154073612),(1752,8495127662506631),(1753,6638348815209386064),(1754,8494924197888665),(1755,4349401189724805765),(1756,4602058787002338446),(1757,4620462901056348361),(1758,9022690048160401),(1759,4060747224021543052),(1760,4060993512612898956),(1761,3027088584069941842457),(1762,7614485953326216),(1764,9023792646292137),(1765,302638751684068289266073293460),(1766,8071884408445593),(1767,7612421552026260),(1768,7931353071167623),(1769,3429185473391178382),(1770,4187271808894208135),(1771,8668642999090823),(1772,7505286944067719),(1773,3844291794940797575),(1774,22620527407624),(1775,8776808801320583),(1776,4601812496397716622),(1777,1201541761202838510571655),(1778,2079103037268931453575),(1779,17625670340312),(1780,168735),(1781,2593626127134786867720),(1782,4493693399844625609),(1783,8777500835807897),(1784,2300752866066154467988),(1785,8989156821009079),(1786,5930896438654176294),(1787,3848402203651551299620),(1788,8178674473718405),(1789,59837540),(1790,2273136476147369192584),(1791,4493727621336870024),(1792,2273136476146563099784),(1793,3537202113371510917),(1794,2365785831842283626703),(1795,4294230510780894350),(1796,3536920638932455557),(1797,14728551760409),(1798,2300806486222974296709),(1799,28776434309),(1800,4259329197177378949),(1801,1182342119036219833870),(1802,4259470759971363468),(1803,8918787541801632),(1804,7931142483546245),(1805,6633282058254834217),(1806,5912387943475190280),(1807,3396240343663762497583),(1808,8917137871700637),(1809,8069820539277447),(1810,2153213813825862963335),(1811,4168902124500488327),(1812,6345578552585633805),(1813,4348800435586404487),(1814,4493727621336894609),(1815,17144231355073),(1816,8671255685062294),(1817,8140877149315717),(1818,8142255171121797),(1819,4493159851194876449),(1820,3753797588986697861),(1821,8917408179112084),(1822,4565962308417841797),(1823,158730062684893475718971007496),(1824,3248936219200211419673),(1826,4620181353865237125),(1827,33484301025),(1828,4620673524774837920),(1829,17626476957385),(1830,4186849046135671432),(1831,4601814493565914254),(1832,5174644715088821310),(1833,4620674970303431327),(1834,4295252578519555207),(1835,4602060303134198926),(1836,8597861941205668),(1837,4620603913156002485),(1838,8600748696627885),(1839,181047),(1840,9023792652591280),(1841,4295567722676313742),(1842,13288275012267),(1843,4493340662767381125),(1844,8142390189444249),(1845,14591112277529),(1846,8069339368722567),(1847,1192291188094323951491236),(1848,4565713330634039941),(1849,4349540204922882188),(1850,3248919049570229460512),(1851,9023792384941744),(1852,8918238322590377),(1853,3969970165481023628),(1854,7578890880761497),(1855,3248937204707032580125),(1856,4403444592080403092),(1857,1984576264924146413347336),(1858,3248937204706226487313),(1859,3396456974465089183792),(1860,2510200917462307840524),(1861,8705412209911944),(1862,4132911335003476616),(1863,4494186464234525348),(1864,8918438027278996),(1865,8918438027279001),(1867,3573301279939170439),(1868,4566244057063717050),(1869,8776879404583048),(1870,3248936219338187244049),(1871,4187413166335300231),(1872,3027305214248893319176),(1873,3248937275074971475488),(1874,3248918204525750026784),(1875,4602447400883797639),(1876,7931630916288153),(1877,8495407373308551),(1878,8495193966055559),(1879,2510507408733730251278),(1880,4602448294375680681),(1881,3248936218924259491871),(1882,2510795638902516621838),(1883,3880074783596548231),(1884,8918788080763561),(1885,7931284355887751),(1886,4620603431578862261),(1887,4132380608029595781),(1888,208231711180029001711127898628616),(1889,3969970715506321548),(1890,14864921996421),(1891,8775704852638853),(1892,3536920638933772421),(1893,2007966573892720570409480),(1894,4295605522691616422),(1895,3248937063969544245792),(1896,4565573971429634693),(1897,6449687601424520),(1899,7931142349328517),(1900,3735958425950294151),(1901,4295605522691616425),(1902,2510146874473474695688),(1904,8776813104693929),(1905,4294230509302926478),(1906,7507555494734984),(1907,8140876075577989),(1908,4620675383698242753),(1909,7931146912731269),(1910,8777846043804329),(1911,8918789691386537),(1912,4187480644154372741),(1913,8670154829155487),(1914,7577099739402373),(1915,7642615245808115744),(1916,4186954942849290373),(1918,1215949245455180403671732),(1919,1178013245487775220066457),(1920,4403444866958307988),(1921,4403444866958307973),(1922,4060993512612898949),(1923,8987915033850503),(1924,4566243300210717317),(1925,4619617374197351069),(1926,4493516584630977181),(1927,8668642998304409),(1928,25683388059),(1929,3843974655093580421),(1931,307602643591120078629437780628),(1932,605359164982005951898120),(1933,9023786600192672),(1934,8142389247819417),(1935,8177645701663877),(1936,8178264176954501),(1937,6592077181570198),(1938,7612283978330774),(1939,4620674970303431343),(1940,59837028),(1941,8776673246152840),(1942,7614145052093061),(1943,4620675176461872830),(1944,3248883020773209686033),(1945,4620463864475393712),(1946,8176613566001797),(1947,4619617304806506649),(1948,1996074709448892158084),(1949,3396492720958733058608),(1950,3396493003261564984880),(1951,3573301278732000391),(1952,1140169461508152066642053),(1953,32391910041),(1954,55679052),(1955,4349542751847416495),(1956,2134605610321805910663),(1957,3027449434990085419537),(1958,3027142627196751335953),(1959,4295567721736519303),(1960,4494081048830643366),(1961,4349401809274372768),(1962,55660584),(1963,56447016),(1964,7614623662551700),(1965,7576275105687685),(1966,15765397924485),(1967,4259470759970546316),(1968,19664389816351),(1970,12117354301585),(1971,8491549814234245),(1972,52497480),(1973,5156593063494959135),(1974,54070350),(1975,7612422760247943),(1976,9023792654418577),(1977,7931146916934277),(1978,8668436840657543),(1979,14592991330857),(1980,37817360),(1981,14594346649641),(1982,14730162373145),(1985,7538681915413033),(1986,1739807085752696076001321),(1989,9996490890033681),(1990,3861459291097805329),(1991,8495402540419208),(1992,1007647438041730869700744),(1994,3922188475431495438860),(1995,3843974655092529285),(1996,960981330751753826824),(1997,7538888205967949),(1998,9858299780411921),(1999,8918790098235585),(2000,17071187984921),(2001,4493516859505732229),(2002,503887584042081131699441798),(2003,8989157229965495),(2004,3027088584069941842449),(2005,4564868905703917708),(2006,8174891678376581),(2007,8071333034664581),(2008,7612284111491205),(2009,4132805021666711685),(2010,7613107804381832),(2011,4493657174057476713),(2012,8918785930396333),(2014,7660630745980641328),(2015,3848401605307843766820),(2016,8597930390147732),(2017,8918790098240216),(2018,287761677371438226816596250758),(2020,9022690719511185),(2021,4584153109960942249),(2022,13763257840137),(2023,4566419222073542804),(2025,7508385777398417),(2026,28629339164),(2027,2180849029105338092572),(2028,28633533484),(2029,1177948483654625286228532),(2031,8777500833704581),(2032,3396511017659940249136),(2033,1012490139719691500040729),(2034,4493728309606453893),(2035,32268684400),(2036,17070919574121),(2037,4493727621068444293),(2038,4493622067934585449),(2039,3027449399736993853969),(2040,8494157658374745),(2041,1083399426120599659139687),(2042,5123559001823410208),(2044,1003036022237628764272664),(2045,14592723448361),(2047,50400320),(2048,14723984970281),(2049,7541980588732007),(2050,4421599727408483461),(2053,2079138607149346464271),(2054,4133228475914199685),(2055,8989158844780727),(2056,8989426862353072),(2057,17625670331081),(2058,9020487394738335),(2059,9023790905373329),(2060,8174822959428241),(2061,8989157095747753),(2062,8918790097978072),(2063,1182630806805719032328),(2067,2510795641240992883208),(2068,9024342811591383),(2069,436413154833561254772961452552),(2070,1037863712466391569327464968),(2071,8178534751478405),(2072,14730162401857),(2074,14728551789121),(2077,8635936700435576)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34911,get4 s34911 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34911 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d19ef910fc31e2e580064b989da33889b26db9c2a7ec80c214081763f6932e24282a74bb82833789c8d08ec00627680de7af8bce50f81ba7be412f08e89d604b92c1064c352066944504bc12e08e89d60a988a27b680060649ffe0a08a6234c926610f845b00182fe0ba9ef249781964c8443f275800634c92662bc92c62e292ca6629fce10f809e02480a249b9ef20de92a510fc9d60018d324998af24b18b8a4b2998a7f3843e49b845a06897a64a192a60de9ef252981e21b2c5e24a3445b275800610f926e34c92666629fce298932208a9ef228a837a67292a510fca6227599a653995821ed96ba77f428327580064b192d20a09ef210f9fce7f486ca7f38f4e0a09ef225789d60018b8a4b2845a4998af219f902240a94ce4e29d9e4a987e220b9e6a547926e14592fa185990679e930249f928659392da32f949a49d445b7f38f4e0a09ef22758b8a4b280061168062027a03e49b927e78e875b17f928d116c9d6001833e0759d8a51d92a63d382827bc895e2e292ca081944600a80260689ff24a1861649b9dce56692761328cbe1ac80c60e4903e116443f27592c64b482827bc800610f86cb0b683164978196511801202786ca286443f27592d2001993e4a98a3a4b182827bc895e2e292ca10f926619f81162d190223c28f3a3c88fde722964e4b6926e01b821a185817249f92861328772527443f27592d24b18b8a4b280060cf81d67628a12282843e3c28f224b687763528f0110fc33e27592d2001993e4a98a3a4b1843e004800e027926e18592861b2925e37f8f965e886ea1f0859a78b875a1604dff275964e37f8aa216a8b4e19e90fd1b2c4921b98dfe16a443f27580062e292ca51180260689286185926e31d9f1d0a0c9d60018b8a4b2836a024944600981a25da8a19064c23a275812e4b18b8a4b282a62289eda0648a6210f9ef2257832a0a09fce3d69fda14686ca499867e04590223f794ce05c967a64180624b6964e39c8f5e49b93e601b92a51b2dfce7bc89d64b18b8a4b280061b28062027a03e49b927e78e8bdf17b928d1b2c9d60018a6207592c62e292ca08a801a00a81a24a186ca2738bde38b8a6227599a65398e6e3818eae3aa88f51b2ce2e52e882e70042830ca895e27592c62e292ca0648e2e2988006505973a1a28e6e3c28f864b6964e3818aee06886ca49780ee307926619f872e40a93fa4e2908274e8a96411927633c83ae1be859a11d82821998241411c5025be4c1f0759e4910fc2a608e9eda228812e0648a6227580064b18b8a4b299e671b80924a9894e3079fce7f6843e356926639c926e3bec5ee4a381e262d8e9b181928539cc9d62e292ca38b8a6200194e639b8e724a394ca009959d39ccaf22759af640885de53392866418dde5934d5b075833a7624c1f7b6823a275812e4b18b8a4b288a20a9819267992a625380060379c6e298941626e973a1a295a63c28f864b6925e5938aee1b2caa21ab97dd064c9d600192c62e292ca4b48f561b292a628e8c560649ef20ca8b464998e724178d5a5119fce0cb925e30792764c2933228e894e3d5839a00c959a1f3851e49f92fe44f90b243d93ba21a4e73001809e4cc4d5b27592d23d580064b181927bc832a2e292ca1b292a628e8b46499905e511832e4978c1e49d97c64cc4c1f0ca894e3d585021a980c67c5900a4048fde4e297862479d9d064c9d64b48b8a4b286ca4a98a3a3d5800602481927f3905e511833a499843e0b68c1d10fc9d600184ca144850610f926d328c39a5664193275800602480de4b48b8a4b286ca4a98a3a3d589ba064926632883027094ca3043811e061854249f4193275800602481d60ce821e06481a2286dff649b46cb27592d200187e220b9e6a547933105fc5f64a3412f0a9823a228800604b86ca34c87fa7b689d6573817e7bc8a1a7f38d223289ac620694262f5c2fe2f54d330cf81d67634bd72578af22f54ca32578a6200189d63249662447998279a8e7276388163dd82da0cf92da5098aee2f5c1161644a1b00189d67ef99d605392864a385e249b417f08e88a200186ca0a9812e29887fa7b689d65738206612836a03797ea02493227f39d8e6b180262568d22075881a7fc94262bc82ea164810e047817e14e927d1b2dffe0a9823a04b8a6200189d61b29d8a28b81e24a385ee177926e4f892851b2deda2289ffe08e86ca7bc832a257800604b87fa27595ce2e382a62869ac6214881a2f59fce2738f5a1468d225878d9a44f94f63f0867e499832e4978ca249b806e461a05a03080c62a59b4e49d4ca30758a620ea8c965b284260f194363828a3239c8e6e2c78dd63ec4bd70ca895e00189d67ef92862f78adf00187fa08183aa5b2915e7fc4a1b2289ffe08e86ca7bc832a0a9812e29880061fe8b8e275820664f8c923be96627f3911e6609e6a39c8e6e4a18f5a5d28a1a3718dd62f581965938fb27fc837e1ab8aa27fa8606177901249b928e45f84261e38e9a0f68e7a35e8f05) (ReplayFast.packedGroup 6 0x32d843e7bc851a367913e53d8fc221492565b281a253294460b68342509928e1c79ec1214c51a25489d60c7806a80f8172045927e49983e217c9de64a3443f0938b8e03c800627586724b4812e31f8e2e6008f8a2948e6e38183a210f9256001809653285f24a3467303c812e19c96ca295800627587fb17d928e07898b62cf4673275934d161cc82631424f2e480f204b824e29489d62289eda5738c965628006631964e0ea87fa6b1885220685867f38d2230d8f4619c895249596ca10f93da1099ef213283c64448e0a600987a3dc9ff249992da0c481162be859119cca52275860a17c9286689928d161cc9629489b23e78ce26a68dae6188e267e5424f0019eda22880f227592d20939fce7f4812e2e495ce0ea8d220cd9ac6254862649596ca10f9ef23d4851a366913e40392561fe9ff2124927641797e5124c3121a99f1510fc0f222896ca04b8a5603789b654b836e3569f490cdcc9a631424f7b688a203c89d64b4812e27592ca0018b8a6fd941a0ea88d61fe98c67bc9ac6255862649596ca2b783127fc423b0dd85521f240f308e812e2289eda27680062ab9c1e10f92aa0cd9ffe03c92ee58f8fa64f09f467bc928a4ba824e49c86124968372069840670c97ce0028aea178929207493ea49a8d0a7ea424f00189da7078aae7d1928a4fd9ee631f99b24968e32092c5e64a440f37b688a20cd9ffe08e800610f92aa2e39e52707812e2768aae16186727bc89564ba80f2496837251481a67b99e0670c822649c8dc60188516124913e44b94f658d86164a29da24ef92f27ea8f3632d824a0458da1092c16a05c824e0928ea1124c5864ba9eda228823a19c9ef227683367ff800604b843e03c925a7b9927214594520dc92aa2558b8e7948c562ab9e7a1a892f64bc8f825078492613926a7ea8aea342c2e20de40f37bc80064aa8b8e7948a467e68eae3fd8d0a14580f249c4eaf00189da08383061869faa4a281b24ef4d0b291895631590ae5339e9621f891265340f329189562e380067948c562768aae132850a7ec80f20e6959a7d5800e4bc9b8232d8f367ea83060838ff642b94ce4169e951a8ccb63cd930119cc8a200183367ff89da04b951a49c8e72191c62a496458708e88a200183367ff812e2769b6a3ea925a72286710cddeda228823a001843e4aa8b8e7949c1e04b89da2ab86467d1928a0cd8d0a7bc89564ba8c4e1468eae0019c1e2768aae7d1928a4fd8b8e7948c7e33492f232d8f4637486a23679132414858618285de0e0925a4a496ca5324d0b0019c1e2768aae7d1928a4fd80de26d9c223428eaf1819271342cb8e31f80963348d0a3aac39a380c54a5664cd33769f850cddeda228823a0019c1e04b89da2ab86467d1928a4fd843e4aa8b8e7948c6e26c9b6e7238f9e1a29fb23768b722e1869a0e492f22cd82da0cd8cd20d0834a7ea925a7bc80c601a939d191deda228823a10f92aa04b92ee380864681a4e730db919d191cb8e0019e523159c1e2768e727bc89564ba851a3d48626496945206996ca08c9dae0b6926a19181167cb80c203c816e7ec8fe632f91424c14e73001932a2764e0308e88a24bb812e81a80064bb9c1e2768aae2e38c76189925a51481a65b29e067e2801e0e8985a380443f08e88a2276812e2698e727ff843e3e98c7a6dd443f228823a276812e001843e02992722699c6a496862a4bb4e73228823a276843e00180a649c812e2699c6a216c61e496423b08e8b9110fc12e22887da518423b216812e2289eda08e89da00187f22ab800e3ab92aa10f9ffe39c925a7b99be278192724bb8dfa5bf4e7300192aa10f9ffe39c9ef22558b964b9881a00289da018820602e9b064bb8a4624290ae3fd820e7c697d539cc00627693c280680964bb925a19cc62a49c443f001800e2768aae1fc806219c9ef23aa89562e592e620689da1fc843e4ba8d221468e723d48f464bb9f9e4bc4eaf4ed89a6521a00919cc0068068096705925908ec23a7ff812e276800619c9dd64964673228800604b885a2d792aa08e9ffe3ab9ef22768aae1fc9f9a43f90b63c29eda2e588a200192e604b89da206895640f92ea30d9fc63cd92f233d8dee3409a0e7ec9faa031850a0c1867142ddeda2e588a200192e604b89da206895640f92ea2ab87f242d90ff4bb9b067d196ea49c50b77b68b964b98c36348895620688a27f1890a59490b2132851614292727ec956e03c8cfe52283c60f6a006442503f2e592e62ab87f233889b26db98a670a9fae7ec9272030801a0c18c4613e867228d8a4681d8a053abdeda228800604b8b5e4aa8b964b9881a27693c28068376037993a615951a4bb925a64d92ea4bc92727f99fc61328d222548f366d0965108ec85a04b88a227680062d787f22ab823a3aad25a7818dfa37fcde24a2860e4bb423b7b688a200192aa2e592e6206812e2768aae1fc823a7bc9f9a255843e4ba8d221468e723d48dfd39ccb9600192e630d89da2ab87f25948a4637fd2ee)) (q (ReplayFast.packedGroup 6 0x1be82724bc927a00c934e018809244f9ef253d832a76e549b19e82460c68ae216586fe402927a5338cca356445f00089d64a887fe52692720ea949e496862618285f24bb928a4a48de253993f6117549f00089d6526927251892ea25a8b964b992a206994521928e725b292f27bc8cc23d1851a69f913e40382326c482da49886ae165549b00089d64a8885a00089d64a892ea144946225a87fe514864a39c92f27bc8cc23d19f0a44f900e18886064bb928a3789eba43f867a4988312165548f22e9c81518c8a22758002518925a4a892aa18992ee2cf9c15518c7fe27580024a892aa4d8933281a92ed50fccc23a54bff514899a0dc8faa2ff893a73054332669e8d508cace681541f57a85ba3f353df1b99eb94c2c0924c24da75058de21ff83aa5b2812e4f68da66c053bf27687fe5b29a3a7d99b1204153bb1ff81a64d98a7a0ee93a67ae85c209a9d894edd41608c91460d48ae14eace7227653a3533897d161cf460c485854e7cfe646e914263a4653453893245389363e98b0a38a8202642877619453872c2914e24c9dd1192c7fe37b9e1112fc10e25144635b284610b3d05e04d893224b952a080876e0b387ba12f864a08f4eb31ff8dfa0ee8676737446337887fe0ea9f663ac812e11893d94d9cde229e8a054d8d662795534f25c8f4264b533351d80ed3acc1a61ff8de229e94e604b8a066c08eb2344532b19e9eb94c7c3aa4f6530b0ed948d4c0cab23de8b0a35592c64c08b7d4c1cf7a2c28d564b18b824c0c17a25152fb33e9aa94b8cfaa0dd856a062894273052c73de94313d9d486026945e6654b732ac8f662dc52bf06c8ab678252bb14b9b71467c37641751633c797c1457dea6277981d453d642277910b3e09c9143fc1b274050df0a089d942dc506693445f04b81ba4f89eba169958a1178d1116fd48603b445f11785be10750975b39925417c53a5c5505b3dd9869319cf4e31985165ea5053355938540fd6ce5c94eff3d09d093adc3aa539855e7d6444324b89361038e521dc84426d6429f3d0829e742464f3ee9d05110cefe1ef864e1104daf0359521356cf5a1449a7d2aed4162d0470b5398de21ffa05e0259e2615284261c285be2ae4b430ed93dd2cfd3f203b4adf0c396d12afc7fe324961a7064abb3ad8e65262d416807490b262851a05b485337b9a451f8c8ba2d6458705d8fe269f429f7de90f104bc3aa74740f3517829d03bcc9a0299995037c00603c80de04b80ee29583722759d8a28881e26138fa64b485861d6926d161dd8a07889d65b29f624a184af17a928d03bc0ee001424f258a04d03bc0f227592560938b9212b82da03780f2275812e22880ee49b862a4b48a523e9984e2c192660bb82de7bc942249740ef0b689d65469ef20c1925e03b8abe64a928618687e112bc8a203c8b9279480de04b9eda27584ae7bc858649b806618a92d258f8a523e99fca38b9fce6008e6a7b48c52254851630185fa184928e4a1a0164458dde05c92da5938fe634a8f12458458727585861f8ddc24b4458712b9ef21619ed201a89d62918c560838ff63fa90ae4fe980649986024a38e460fa87d707b940912bc9d60dd89b62ae951a2cf964e49b9ed2317862a4b4963e2948fa667b9fce2e094226178a962548cb62c0925e49992da34a8f12362913e4038fc209795527b0424f03c89d649580de04b824e4b484ab2948fa66a8928e17e85e649b928653995d1093c0f227588a249580de04b824e0b684aa7bc8306275925649780ee2af992a2d044ab03c89d622880de04b951a2ca43372069fdd093c0de04b9eda03c89d62288b2a27595ce546833664c9ef26b19fce01a8962291881a6ee8909055cff608340df03c80de7bc812e7ff824e2b78a5600189d636b80f222887d60019eda04b9ffe0938ade1f89ed2275926e0379ef201b88523689fce25485122e39e523178a5618185ee4a1928e0689eb20d09266045837a05c890e2468fe64d8914265340df7b680f21f588a204b88523689fce38b8b8e0019e52275824e49b9ffe2b787e27b48c5e29580de26d809235699fe54b836e651818270b8a2205584aa12b964e51c8f4632d93a244f8fc2499925e4b682e61cb9ec11f8ca5626987e220b8e07598888510fd26e10f9ffd36bc2da0be9d8a075926510fc9d610f4adf2758ade49b4da33e7a0512cfc9b6293882e4af47d703c812e2149eda27588a2093926e7ff8b9200195ce2cf82063689fce36b9ef23819ac61448b962948e562758b3a1f58f0a3cb8eaf6a68e264b64e072698e051f5cc3a3488962366913e42c889a206806e7a6965629287d642590dd381cc9259898d936bc0f227588a2093926e7ff80067d78e99368c0f227588a22e48006214824e49b9ffe7ef8e992cfc0f2275824e49b9ffe2b7c61e495485303c89d6093926e19cdffe10fc6224b4424f7b688a27ff80f2275812e0938b8e0019e521619ed219c92d22948e2e31f980239b8f0a3e78f8a3819fce59383a27f68952) (ReplayFast.packedGroup 6 0x9c92ea22881ba11292720b39ef2142927a11792de25e87fe7d984624cc80ea4bb92aa49886b328e90fd117c0027bc897a2e589d64b99ee616f9b064af925a4aa9f9a4bb926230d8a4603283060838ff62398fed0b3c002275844a49c83aa13287fe0259e2653892624bb845e4b789722a782ce496830e2908b5a43a935218685964ca92890b3c3aa1ff9e2602584ca27580020da930a584927a13682ce4a0445f025800258594fe544928203684da49e444b13280022e589d64b98c3a14584e613f9ef24a0927a04d83b611780da4c292f2644925a3308e8a1c292de25c8a9a11292aa01c946a7cc913e4988d8a0d78d1a347905e18a92f624b905a4bb444b026961a06141bb00089d64ba8272228844a0ea81ba1ac92de3d38f424bb92f22cf84625399f6e75c92aa4968d823a18a367bc832207446b33c280022e589d64b99ee616f9b064c8925a4aa9f9a4bb9ef230d8a463c792f607482da0bb8306453926a49889326c241d3765815506ec44a00089d64ba827222881ba4b786b27bc81d249683224f7941f4bb8b3e4aa9f9a28f95054f7c002228827227592ea11281ba4b786b27bc81d2496832225c8b964b987fe3958c3229090fe53592624bc81b237b8ace2818a8e3269b965f541d300088a209c89d64ba844a06e92de1ac9ef225c83aa1ff81a67d984625b2933203092ee4aa8a3a43f92620d59c124f7961249e928a332897e44f94f617a9292074952a49a99424a050ff0c595751acc9720ea80022e589d64b987fe025855e78994e249892ee2a78c321ac925a0c38a425358b5a4bc90f211794ce49e8cca69f46b300089d60ea87fe78992622a7809615794e24bb81a67d993320da930a55380c24aa9eca584927a2ef941e332928a25f86b244f900e09841bb11283aa00089d64ba8b964b9827222887fe7b985be6c1925a4aa92ee30d90fe7bc9f9a186928a37e81ba6d593de7ae927a041926219e9f1a7c597aa40250ff00089d67b9925a025855e78996160dd94fe5a79726498914e4a0810e49a92f634982de1d388b2194d55a0a4444b00089d64ba8b964b98272228927230e844a3c28a727bc86524b78f4e3ca8f424bb92f64bc90fe496832201994624aa8a3e7ce9d963fd5463378a02543fcde2275800229e8e6a5188e2a213465325e800227587fe194925a019862a4bb8de24fd90fe49880ca0c181763f593520968a961849fb54e1cb0a26394862dc46533c289d600081a60dc9452192967e4bc8ab63cd8f124bb92f610186524e14a730008b9627592e64ba8c3a09c88a229c925a4c892de3d38f424bb92f22af8dae4aa926201c93ab2a79f314c8c9d600096160dd914e4bd8f1e3c492ee22992f129cc00227592ea09c93aa54e85c74b78f4e4bb444b0008b9627592e64ba927230e827222885c64b7844a4bb8a72496951a7bc832201997aa40282164c8551b25c80022e589d64b98c3a2af92aa51a913e7c2934e33292f2117927951aca3e00089d643d8ade4c8c61246ed262467d3de4a24a7325c80022e589d64b98c3a1ff81a64d8953a29e93664aa9ef201b8a727c2934e23388be4bc91ba2b381760c5926129cc06e069897200089d644f912e40394f64e6821649883564f78ace08c9d8a4a292f2004800a33088c649e86ee09d85e24a481d249a82420bf9a566449281231c0ce0e18a71112c00227592721918e5600089d64ba85c64b7897249c827206988c67bc844a4aa8caa01b8a3a78c9262467927a0ed80ea1bb9cf627c85aa5bf519f5488271112c00206989d609c87fe51d96626658bc62ef9d7e281844a49e80ea2b897a25bf444b11281063acc35608c48c70698e5600089d649c82724c288c632a8eb1231d4764c845c70008b9627592e64ba927230e827222887fe4679ef225e946a4bb8de24fd90fe49880ca171925a01983065ea81764028fe609691422319f09171c00227587fe4fd8de243f92623e98b8e069837219284064d992f239a86522a58cc23949f0a171913e1f0900e19e826151ac00227592ea49c919e7bc897a09c8e5618a925a069864a54692f232a8cc27c2913e403952249e92be49880ca2a982621ae946a4a2552327580021128eb33ac96fd546d48606996620dc8231467c0022e589d64b992ea30e827222887fe4ea96160dd925a467914e4a092f634988b244f8fc218a92ee37893f63e990fe2e092622ba8b0e49a82de1d38299527cd6e793530b1ff81a64c254630ee867536bc1b20d78dad1c2d616467445f1549ce109cc7fe2758002518885e4ba92a211792de3d6827249c83aa527925a0c98a3e189860a17c92ee4a2929237881ba57a9a0a7ae85761c29ef27e6851a541c64e7ce549f00089d651892ea4a8845e09c92720ea92de3d6896a2e592e630d87fe7d9846203092ee28e860e4a29eba526926278987027bc92f20ca851a535549b0c6950509cc00227592de25a8b964b98c361ff85121878622181925a4bb928a0698a7a0ee9eba733949a4988ace))) (q (q (ReplayFast.packedGroup 6 0x4b2852a49b94e656292d63309a7e44f900e16f925e065835a7ad45bf0c480ca2a9825914ac51a30d800201b939e120925e065835a2f78a627ac44631468b8e00092ca30d852a4b0832a28e846218894d6497926e4b581960ea860e4a1870271d452b0008a56188926e5b284a700087f9128c7865a944830c4991511bc40e2888a2a12984a225142af0a9827203b80022e382ae4b092ca4a79ef24b39ac60248f5a11b92d22989c6e120926e0ea94e64f68426132854a14c92761038cca07898b269f97964a1913e497869e4038a9e7fa448329880920008ef910fc00219e86ae1a792d64a18dd610f446f0248b8e00092ca1188442497446328e8f5a30d831a117949a43c90ea23394ce4d48d9e1e78595110c352110445f0c696d110fc3ba06885a90abc27222880ee0008afe295929e7bc836e6de96162dd843e49b845e0ab92d1117c0ee000836e09c8a5602498ca05f443f0db82722288afe29596162dd9b7a02480ee10f8f8a112cae6110c196511443f03b800219c42af3e2956a7ad42a709c88a229796621fb892a547936203b800210f427303b89d906ed7be19540ef00089d603b92b104bcace28140ef22889d60008b8e03b812e09c8f0a06e92725069cf215892f273b8ce60a992de3ce8f164bb92f67768d5666d8e2a110940d0a9c9d673c92f2158899a6c192c64bb8f0e4bd41bb09c80021ff89d606e92ee3789bde2ae925a49e82a64bc8cda0ab9ef201984fa03382824b789760c881763f593524e6821623191b90abc0025b3856a4b899b60ab92dd0a9c00227581ba4bb87fe6f7925a5058cde71e96e906ec2723c2800227581ba80092de3ce8f227f892f24bd8cde0b38d564989ee27bc89760c582164028ffe41d86463f7800227582ce4988cde7b89ef20328dee06993ae4aa806e7449d96059927a13284e204383b61bc92821d597a211a8ec24a6928a10c8e7a1a3863909cc00227582724b782a64bb9bde496844a49c83aa2359cf21588b3e5389ef24bc92aa7cd83222a69f3a28f9349112c00227582a64bb87fe3788aba49e9bde4968fa209c92de1129ef225d832213e80ce01981763f68fba7cea0264aa444b00089d60a992ee6f7925a50582724b796ce15a8abe4258dc24aa89424bc9f0601c9ece2a69f320d792610a9c00227582724b79fe20a9927205388d64969ef225d90fe498861a46742a700089d609c92de7f88b964b982a67bc897643f844a49840eb0ed86ee03a9ce5112c9d6000861646742cf37b8cde3e594210a9c0025b3856a40f99b649a92f638386462bd80020da9c7241780d64a092621d382ea0a690265c0427300089d60a9800226692e27bc89d650c92823ea8b964b981ba49c814e16f9a9249692aa3399f9a30f8a4649e84d6074861a0c191b906ec00226692e27bc89d650c92822e592e60f384e206e92f2191800226692e27bc89d650c92823ea8b964b98bfe51483721559ea6785914e2e1927a2c392624bd8a96033926a1af826234e874e044950906ec002275864a19141b3403859504bc00203b88a21ff89d64a881ba04b92720ea941a21492f23d28f3e4b790de4bb412f00087fe275812e4b78f563d292ee4bc94163379c7a225412f000812e7bc89d60a9850e00089d68008f3e3c992f24bd864a4e1925a4aa80660b3412f27580025b3812e4b78f563d28f324bb92f24bd9416414412f5b389d60008b8e04b885609c92ee4fd81b24c192f23c692f509cc9d63cf8f264bc93024bd41bb00089d64a880ee1ff81ba49c941a09c844a7bc850249e8ce62d0978a37f444b23580ed09cc00227580ee4a881ba49c82727bc844a4b7832a117925a189941d117c9760ca800227587fe50683aa21492f20699f6636996ca03092ee7f890fe742926243c938a7048fde40e908e49e816e4118cda1aa8456120928214d842d112c0027bc89d64a88b964b980ee16f93be43792aa49692ee30f806a0b3c31e29181d109cc00227580ee06e88d649c41bb00080ee22887fe2758b8e09c84ca137850e13d92827bc927a35781365b383b633980da4c281ba36d8dba7b39ce6061925a2158bbe003894611b8a062d88eba09a8ae109cc00203b89d60b39ef209c92de216800227586224bb87fe3788aba49e94160ca81a64eb8a7a4d992aa01b9dba3f593524e682164988ace4bc8cda23185ee4a28e6e4ee929109cc00227582710b3c002275885a00089d603b82ce18892ee1ff81a60248a7a4ed93650b3c00227580ee09cc6220a941bb3578992517852906cd3f637887fe6248ab20098a0504bc9d63d940ef22887fe275800209c92ea06e84ca03b81b249c82ce7bc850a49e845e4b78f4e3d092ee4bc8de233e812d0b3c3aa2758002025932253885c506cc0ee06e800227592ea1458a727bc40ef06e800227592ea09c88a211292720b39ef2142927a11792de118925a06c8a3628f80ee4aa41b30c8897a00087fe27590fe49881b270480ea0189a2208392f23fe938a3bf446300089d6) (ReplayFast.packedGroup 6 0x89940e2359cf2158941a0f69ef24b596ba49f80620299ac62918c3e05a92c20c89e6205fd3367ce416b1588afe3ea899a0b29a924998ce60bb927613581d1053c0ee000800e49582724b486024a3861a4a1862a49b845a4a788a27f4817e6b18a4625a814e4b08f4e05a9ef201a832243f81d249784f214283ba49f92762ef83da60a416b0ea8b8e00092ca36080962ef952a0ee927e4978d262a78ade0c390f243a94ce4d48d8a2338259053c00209c80ee228800e495845a4a7862a49b861a4a1817e6b1896a29186024a38b8e4b2814e7bc806a05a81d213284f2142927e49d83da0a9982905ac06a2bf896a0b682ee0c184a2499925e49f98721d982ca1b984f204385461f092763c280ce4e78169053c8a2000899e1c28376157809618e927e543818a053972649d8d26035810e4b6926633284da364925e1d3913e0b794bd05fc3aa00087ee20880a6326817e2d7842e24a8d8225292c21328a367bc8f4e0c890fe535925e1ac92d5128c2da0bb84a2499445b003800203b925609c8626187860a17c92d249b92864a394e63798e366048e6639b9ac63c28a364fd92c20c9845a08988d63e186827bc92d60839336742445b2598326000961e116820e3fd8ffa42b938a523887d116c00258789660c983aa2e392ca018806a109842e7bc83da132854a49f94d649d8d264b590b61e7913e116925d1a0d416000806201c806a49b9ef20ea8681231c8ca50f485b72f845d1b2c5621b248573e8941637995d22849c5d214ccc274347ff0d987c91fec70251f479f06b9d210b2c76607b834e1ee82ca1b0875b1b9823d1b2ce3679946b337c83bb0ee94c5128c1ee128469b0ee8de653141472c6814519ccd2613988b1129cafe4fd899e3e983762e0444b1dd9e5d10fcf76797440f3798e3660442a72ee8bbe654417f1fb80a6537414f3e0876a44287c21b980eb1ba8ae5006cae62dd400f09c88a203b8002003894a0069ac625a896e25982267bc92c2024836e6de8afe2958b763e48449006ca5e1fb8822381400f09c88a203b80022e3800e00692d2298941603a926e0ea814e5b29e860a9931e2358426451928614d9ef210f840e4b0972e38d959e3c28e6e0658dc64a792764b5925e1a68cda2a697e208540eb000827200380ee00692d25058a6203a929e3e899d6574928e178928503aca62505800203a85ee39b8e364a340eb0008de63a6401b000827200380ee006926e0ea941a5b280ea132842d03ac0024eb9ac62359ef2053929e5b283aa03a92c228e8f5643f925e065817e0ca941a7699a3a10b926649d8536033927e0448726650840b4f2829103ac002053929e5b28a56129401b000827200393ae6b180ee57388a22e3801a7bc86724b08a3a188929e10284ca13e84e249d927e3398d5e03a925e2b690fe3c28f3a3c88db24b592da2ef86f23d89d31102c002188929e28e806e1048c3e17f928e1028f0a3c892da3558b16171440b078800243f925e0d5819676294462848a0a002840a00092664fa82fe2a59d9677b4673000827200380ee22884ae4d1401b09c800e03b8002188801a4a7465715094d9191cfde42b9c3a059401b0da96ce15a80920069c71171c76a43e44af0dc906d10fc43e118c99a3e79e6d116d0f6117443f2668afe0d68ae661f42a72988de60689d1639b400f09c88a203b80020a995ce089800e4b48a6210f8d326b18c3650984627bc845a6a78e2628b92da76382da0dc83564b0925e3ca8af6300445b00095ce3c28fa63e38f764b092d64b6845a3308a9a3478af658a8d89118c00202483b652984624a181e21b29ead089c0024b3400f09c800222882a603b800e49b96ca1189ef21719ac608983720d592c24978f4e1ac422700096ca1189ef251181964979dea4a1822612b92c23d390fd12bc00244684ad089c0025b29dea4a18a3663284ad003c00203b95ce30c82a609c88a200382da0dc836a0cf83564b09ef2499925e2b68f4e14580ca08590fe4028a3628e8fde5338c666b1994205b8d9e4d388b201887ee24a927e0438cb233292d63468bbe49d86f21d59d31003c0021919ef21959ac619c800e1d6806e145841200095ce30c8b8e078822628d8a562848a0a4b0840a3d392664e782fe319817643c9c5119cc00277a9ff5195c00229796627d89ff5192c522130464700083b67fd463b0369621171d6ca29787ee746440b051840a787452b0789d89006c01a511446f02484630da855e511801a512443f1fb93610edc36a0249de90abcd2622c42a70a9827222880ee00082ae4a792ce6b184624b48a620ed8f0a3d68f2e3ab92c10edc0024b39ac611892d2298815a2e3852a27392c210f925e06583b649b83aa5b294e64f6822a567846e10943b70ca851a2e380024b28c3601b939e76e92760ed86064a18de6121c6fa16a443f0ca851a2e380024b28c36032821610f900a4d48fde5339a3e421890a69f88b2018806e1e88486332926e49f98f649d452b298851a2e38002)) (q (ReplayFast.packedGroup 6 0x2b298c103dc0f66df550f1f6883654354070da9bb52f4c07e2f4511f53984253e6d51e4474b433e68b41327c5623279a61014d56e01494fd447d406447951155aca7a777555b2ad835a59f4f933e48ab280b5553684989a3de8e4d53eda1253e8429553c5660218c9e29e974e68494fb4ab80522808229432cb920fb808650690ca53e553321099b954bc5623e89a622f39ced0d8d4e60d848cf15088cd54ac1da65755270ff9585548c3566c3551b5929a7d4f7c84235a9bc27a793dd544c93230a550f52e9b2d542ce32657550729e9bcd369c07e36954ff0da961153ec3c210954df2c89ca5536c4ca68d54c7132910152fc1ce772549b01e836a0769611523ca6a3e983726c689f659f539b29b83724e6548329a8fa60dc9bce27c967d51fcab659f546b3298891518cab23e2967d512c82a622543f20a87e66cb4be3067835208c48a73d1966d0d8c07e2e383ee1098be210a41bf29a8dda2ac88a6281836206f536f726936d50cca9e19a541301f812a52a9411508cd2e42a541f0ef8e05504c41a06a855e0da92aa6c6810a27989de1b985a21ee9e2209f53df2cb894502fc0be3b353bf3e18d153b1c04636a8945197cdea7768fa21588e226f3947a4ef89de27a86ea3b1865e16853bf1ba8f961ef445310d845106ec3961b8854611992e206e87b94eec98e501412f06d812d241ca6a37a81aa3c99bce2db8b6a281880a31e890504bcdf604b53b700d9bb14ebcdea4eaca6a4e7cfa66f3539b3e68ab259f4ee70fb8e2e2118c7e30a81f263c98aa1e58ee668047971768796175534704a8afe4d1479715d87954e1ce3a07c83fe52c537b0da99911f5ce461f5536b0489a8e6115363294a03636883ee31f884638b8c2a0e58426698803a147930a35f534b0e595ad4d1cd4e72a53432878c294cdce3a27453333d09cfd4cacfa65ff53232bf91d94c7c35a6af458b1629c5d4c2ca522bf97b94c1ce3a5fc530338e97ed4b9c1de21189d651d808a4da975224d8c1201745a732f84da70f441b06a839615285a610689e663752e31678a0216646b331786b14b2ca7a6e252c73898b023bc52bf276808e4fc883232981614abcc9e39d98e639b47ff1b987fd1b2c3961b252ab15796c1499d47602b946546ec1aa29d9f69467c1b6740519b3c59d45459d09a207515b3cc94950d7c89e4fc80f1038c0e20d781b66bc510b199823d43ecb8e71181e66eb803660e8e49439cf9a75e50df06a9e0142dc08608750971fc8c8e338978941dcc96414506f38a8e69169c07e15285a60f98419417c82a1f9898e54c505b0ec848540fcc9640f505302181aa29e98e140fc7e60239d35409c1aa29e807a6d44f671e284c11c1cdfa06a8a7a6c08e6a2f1870638a97f651f4c9320a87e63249b2d3d8cc8626890513cfc1aa29e836a6c64f2706a8a7a6c6457311d847a10e85713c6c1aa29b836e6c64eff01f8ff12e0cb822778b7d3bec82a67e4c9b3a18dfa20a87e6326808e6e589ea2234ec33e68ab272d4ebb05087620fc87be12d86c27324eb7266882a1f98a666024eaf06a8a6e6e847931e4971d3a6d6ce04a93d13a1c3a63239a6d397d66206a94766d44e0f13f8cca25f4e071b981b616a4dff15d823d357cbf20e78d11339ce427ba4c632918c622588e5e45690ae5339a867a541cb0d28b062e041c34fd89d600381526a88d5e3e981ca33983660704def0779841375ca9a50f4dc3323800e27581523799acd103c00e275840e054455b15681920424dbb53e80dd369c55e7114d830f7a031357cfa60dc8ce5355d4ba74f4ce74fd9ab9261d4e600381de29896ca1b49a7226187b6574469b07a8699337c83e07c93791b4c1de1b4426f53d88d205d8a960b6967d072d5d22f1987503ac26e03a81c91b4d6ca4ff45a716986d216a4c6b077807a651465f1978e8d05ec17a55b42af13b82ad319c12a79f4bff0f98bdf0e99b352d7d6626a04b43295967d2aec55e003836a2ae4b3f0f795ed2afc8326964abb5b1956d2a0c59e69a8ecd29cd62e4399d4928aca8203c49870e99a61039c9ba0398985288cc8e75548e73799c8d235cafa43048cf268889e04d948219548cb1d883f270347ef2c698211c2cafe2958f922e046cb1539a611acc96e21f45c73558b163df85c51a6c346459468320c808e50444ab3559cad003c002003889e03744a31e285d9116cc3a46643db0758a310eec34663343ab2c181ee6a942cb2c182c90a9ca3a2538c423488f4e71f42733dd9ae1089c0c6744418b31a851236640ef2ee8bbe3af400f00380ee4ab417f14f959105ad3423b6414f07b8a31003c0ee0008272228800e495845a4a7814e05a9ac605f82263e888564a18612179926e1b2928d05fc00206292c228f961e0a9926e3ad8bf27bc92d60c8817e3bf42a7000807218492861a693aa497418b00084a905ac0021fb9e56029926e17e86124a3840e4a1414f03b8002116929e2e392ca003925609c88a24b4862a186860249b92864a3814e) (ReplayFast.packedGroup 6 0x228582b35a853a04d9cc5192c3f6192577b73e91bd509c83a39195651e9c3ea391809e0789cd265783a256987a656649ab66083a2657482f5ca89da20b8c7226a88a14f4d41a027972a00393da0e893d114ad45214a526b3528b1e3df977946fd426275926a00091bd607c536647580b20998074fc9e3d026c09a23f4ff320e8afe3539a2d14ac37214a4027159941a027972a00380024f68ff200983a20fa93d208089da29e82295fcc98e71a574f209974d4f9c0a223f53073dd93e5293d72a293930622857a732f97a5552c0d6552488b025972a26588261fa951e2224d571578d56007959956dce3256d83615fbc84252e93f2224893254950df37e90dd5facfa60dc95062809b195f9c34e60857e3264945e5824eef0fe8eed2a4ca922758a8d589d62655788a112ec7660cf9ba512dc4ba12d878a35c57df483889a5f2d70248157c3022898e52e96095efc8420fb808676c868a2cb515f266915d329d3f23294b7b27c8b7950ad34e2a694295ecc9fa2808031329cca67cf46770e886755e9c392443523b5ca92392a1ca8639b414f391814d55fce2e31f8c294ddc00e4dd83e231d853655f55672bf8a56559579f0fd9d9955fc422626839a55f4c7320e947631c974f2649e3d293c83a293898e5d3579726394ba78f577b38e9ca55a2c3e25a254ff35394fd5a6c5565a6574b3779c5d51cc1e251d974a28c892e7964eb351d80a20658eb14b1c09e0874e273dc92c52c0ce262c094715cac00e2e4560332993f22759dfa65953bf2c5876a10f4c6f2288d4e2688c6e003809615996f65c18f863288d1536dc83a3539ea118ec0920da86390f6cb1a0f6440302488a220e800e0008d4e2688c6e7a88db64ef840207897794efcc6e38b972a15997063e193d25808d1536dc9a2003865615080da36d93be36f577b2988c6e00398b64f4576704c8b1a251575320e8afe26794c15d3cc8278f57430369a29522c0da5224c7731d9afd5cbc83a3589cad110c092110566b024835259a534331d80062108d4e5c583ee4d0571704a97155c7c51a79d457b28292b902cc0b232085795b7cf2a34b96dd5c5cd4e2688945597cc6e353965d50ed43a5b748d734a88d55c0c9d67a256ff2e58b91582d60a22456fb268856a36f56f731d97655bac10276156db32d8dca67d4f7b2798f795b4cdea3e895055b3cdea5058a7a39d4ed337a8ed227a8e755b1cdea5059b155b0cdea6c556a737a9c8d4dcc3ee3bf48f301f89ba4dd88f27154ceb33a8ac64dc568f31c95531f694866ea54f35398e6550fc55e01f8429269c08641040f71b881b603d488720d87da52189a60208885149c07e149541f06a836a52695166ed9b1a15489e60ef94f13decaca5074e4f5219af9322cc8a50f4b732668d4e2108b8e31d83ee30a968e5548e4e1538b0a3de8b725de55c70229476571569f3888f6e6b78689597c9a264954ff2668faa31d99494f4ce2e2758a625ce98ee39b49ab51789aa597404701e89ba53f80464f4568f0219a12109854e0f0566f51d9b31595c0861589c45593c3e63fc40f351d80f133cccf23548fa236c564731d9ae5590cc7620d89aa169563f3768f8e54156271f696252afcabe27655c329e889e2ab89b60db9f922dd8f726f14d835398d81229ccb6229547f0d9947d557d4ba4fc95c14aec82a020955d0f7c3de05092b9589d4ba4fc962558dcf7641b55171579405510c07e5454b6f37887f25399a7a29e8e6e6c09b260218b8e3dc8e5207683e659194424478b6e03e8bce70a510b35c8b2639487860b584c644297b158ac53258a4053157805158cc0862e38de25398a7a6c095fa39b8e5271187b67b7562b0219cd9589c9ae6ca562302397ae016956d014c08601452bb35b92b9587d4766be561b20d8c8226b85a5544d3f26be452726d8525434ccb637490d1528cc7e0fb9ad1296c84231e8a5a45b9512223464b1d886492cdc1da29e83723e994a24ed8b7a41b803e2cd8d721d982c223285ca19984c5585cac661455c320a95c1094cafa09452bf00092bd0a9c06e0a941d301a81d1191c96e19155ef257a059553c9d6553536b0ce93691acc7d21ac53bb20993b94b9cb8e4b94c9b2278c994c5ca3e4c555d306d9f21573ca5e68c55b32669e81300c31630055af2089c5954bca6277f53b30bf93b14dbc97a6905347325952d169c08e4db441b31385a502ac0aa10649cb2729345261c9d626147073d7870528ac89e28a4dd73d08dd52aec0aa2ae47ef07b87ed1c2c99a1c2444b3dd844943fc97643f467330e8671242c32a24246a331286a1556c89e6f254633e09b094c1c0a664352ab29b955946ec82e4c14d5702a92a902bc0ae46e4a7f29a946103ac9f603a476f29f8d550eec76e0ee46572688655446c37244655a70279de91a2cc6e1a255a33239a49451cc864514cd329a8cd103cc89e03c559f0c89f39564cace6cf558b2e39bd9561c00e794558305480024a15577211808a672551324b803a5ee4acb)))) (q (q (q (ReplayFast.packedGroup 6 0xeec7d227591aa01c8a3e6e182f66ee41bf27595ae47e80066718c522c681ea0ee869a5ee8a3646a91d248b8072139942106cc0062e591c6276920611a962620291fe1f48ba648f8cba25a81b246b807218791f606f923228f9b8642b8ef73fd820e17e82f63a5d1e66ef91bd06fc006276962647f8c5e26793ae4fd83764539e1a67b91de06f924a46d8a960e392463c48dd21ae910506cc12a01e94aa47981b217b91f506cc07a58991fe31787d26c78f3e520963e46d91de48c94be491838e46f86ba43482ea06c4ba72108d4e597941654998c911ad1c64908ba611a924227680064718baf52697350efc62247d43330cc91bd05fd6fe2e5817e1f38812278880a27b89d627e91c6469920600183be4908bae47d861e46b808a5fb98c52ebc00620989d62eb92325f093ae20891ad2ebc0062758bae46b8c7a2758e6e38c8bb317e91e52ebcc7a2759b1e022950652f827246d8f0a46f924a155caf630043bf275920600191a64718826316862247d83be48c89762eb91ae571808a1554baf27587ff18a91c50efc9d647191a6481862247d8ba6316800620989d63ab95c60dc91de48f967e0e38dce32e851625e8f0a440417f5bf817e4b9924227683be11ad1f6471862249043bf48191c6469846a0ef864b18591dd155d52248f91b632e85163d3978e08543bf471855648c80060ef8bae48f43bf471855648c897600188423168b9618a91ae06a95c647f87d228e9f5242993526fb821649191b637d8f9656497a233b83bd155ce96001446b481800631691a60e08bb20e2838e47391de1b8864a47584e21ff846a155923e2eb92323a5ceae2e94baf5b491fe17f91e63978ba718a91ad1ffc0062108062019806e46b91fe3ab81aa571947648c85aa48f952225d8df646d92461dac0ca6b0446b48183820e291ce0e391de19286e22e98bae2e592e23bd917a17f91e615d91ee111846611a80fe3818df64918d063a28d4e1da924a39f8f0e3a58a9a48c8faa1ff4ef70e391de001920646990b217f862a47991ae3ab8e5e48c91fe28e86b11dac76a38f8ef5192c00635a8142192973717f91e54b9c17e2759eaa46896fe27592e6489921618a91aa5098b495c8ca460bb81d14b9d6fe27592e647e97021f4897600189d64898a3a7d490a24fe862a46a89d618885fe47c91e239195f278383fe5a491d248b8bca46f56d31f4897628e9f524cb913232e851625f52e700189d64b989c105fd6fe05f96d227581515b4d1c620891ae0019017477860617891f640591e537bd0be402482318491dd05fd6fe20891c646992062768dee47f8c5e5cd96d246b9722145850e138923e47d91d65058fa205f57235ed972248c57b70c88a3e07456d3481800637b91fe25b8c5e01b884237a8b9606a8a7a3c989062819bce0b692322a58f0a5b4923e32e851636797b65ea913e03290f253d91b62d498666c7812e2ba810e7278fb15b4ca7a5b498cd5cdd6fe481800637b884237a8b965cd91ae29e89066f389ce3e898cf5b198cb47d98c717b91e55cdd1a637b91fe25b87d25cd899a48c974b5678a3e3fd90ae7d4573727397234eb861e47d4def001884237a93f231e9b166cb91e617e91ad296d72246f48235bf89d60018a5a47e9eaa4688c5e5c087d25bf80062758e562e2806e25b88223f58fee40690a61ac887228d881e42690da37b92162928cde65e4def01b800638b883a275959e46a81de47683da5758aea46f922e0bf9a560a691d21c3874a0fe9cd247848234d48c5e5bf97022758e2e20891f237b8dde5d28f8e61492226688a36294851646a92160c881d137bcc5e5c087d200189d648a8cce37b98c64854def01b89d608591b25cd92221458f4250b8a3628f8dee46a5737275998a5cd91aa474832228f84e207448235c089d65bf800601b8c5e143882248a98ca48598ce4888d4e505973e7bb58cf3d2832a2a689d668f94d643c8a3e2d491aa2ba91d9632c00627598c74c28cde0779267478913b17e91a9208c50e5c089d65bf806e3178dde2089216294a039208c00627582160ca91b2208922268f8ff6408959e46a91da2988c1e2ba8b1646f913a0a648233778e2e27594163e18e626688a3607491a9075c1d646f47fb208926506bc1ae0e887f911cc46a0078471630c97a03390bd34ccd3246f549338f949162cce3e537572b539972a20993f20299df162ac002037589b5059899629c23646f4ac72b19b45628c09e08c589b3e89861625c32a3d29d094d7c54a4d7587329a8fa661c43430d091bd5c9c9a215a9725624c56a7b3893e457588b2659c69513c0920d4944d61fc33a46f58736f389f226799ed45bc7ea209899645b540f376a039308d72a5038c22776586b5ca941a5dc4b132c491bd399cdea399586338c9ae109cce2209c585f3dd9c95616c33e46f573b027973a54b96ba1ed95a5615d72a7f59bfe22853bf353883a268976545acd624ef4dd7375916a4d358533e3984f3779bcd611d72a67995ae) (ReplayFast.packedGroup 6 0x35390ca5ef92ca3b196cd104d6fe00188420fb88a619783ba46f896615e897e49284122748e2238f8aaa283c5f647944135bf800621083ee0ee91be259857a4928d620c080861f4885e1048b8a48f8cba3138f5a272910604a94aa479807613294a221ac5f62aa4077367942e44f807642c8fca4598869272cf5a2ce815a14689ce367913e43d94f62d59c522ba84be242497f00188420fb83ba46f830202189d662e81de48b91d254c8d624cd8726043812a55f92220a491062aa8cba14693a240848a75bf80060fb884225987d228f88a6275897e1b2910604a807e75b945525fcc4e3158b7a36d8aa9229ca3e5bf800621089661f488a648f8c4e1b2910604a807e18985f22aa91e6539952674b8d6246f857a49248a728f800621089661f48d4e506937244186ca3158aaa549834b17c91e504bc00621089662ce87d22e5812e2de8d4e5069b62197834a441807e5c596fa56f93423df8b2d0d2ca3e5068d4e00183ee21086ca3158aaa36d8c9e54989da0d29161202c5e6477465f3bb91a904bc0060fb88422598b3a1f4885e3618cba313865e2aa8a3a3d388a6275812e44189ce43f86ca46d91ae06780860ee83566c693b627793ea0408546410959a4f791de0e091d637384f2440412f2758b96217880a04b91ae504949a477820717a91e504bc12a2758b3a21782062a3812e241c61a477412f157807e2758f4e28e8c4e32e83ee25987d2410943e56691ce30183824c491d6136897e440913e37290f64918ade04b91b5229cf4e28e8c4e00188421f489da229910604a807e54c9d6e0778bea47848a7054896643f91b21b291aa02199a91b2c3221b2465f31380060fb88421f494e650f910619789da054957e5d8893a47291da14297b646a465f0fb884225989d609c924a3ca836619791ae28f86cb01a96b1197c9d60ee9b1e46f855646d436727583160c891b66c791ad0d2c396197410b04292162759231042c0065f2817e5bf88420fb8366042815a152834a2aa94e61b289d636d957e4c2815235a803a4d8856e10a46cb1f489ca0d28aaa1b293f653989da46b875717c860a47996c247746cb4fd83ee2108b9602194a244784ca0e09322276890650390ca47792462de8c4e229434b27287d231581b20d289da46a94261a3c5f6478434b39583ee21089d646b808676c91be0be834a2de8cba1468f52367913e53d85f647994aa0439b1205b80ca46d434b514808627583ee5068b721b29b1210991ce46d8382335933906cc31e01a868d042d10605f812a5bf807e54c899e1d597ca272836621087d22e28b7a32e8c4e28389463468d62042836e0d2854a2d889da46b81b22dfc6262aa4b632759d6e51591a92c2d1d627591d12aad2262759241152d1f627591f1042c18206380c2132854a364810a44f824642c88d22a58b762df8a364fd8fae21a8e922078aaa424909d283c12a01f95322678aea2bf8b0a2c389da47d924a46f81b23cb872e4908a0e06384ca14c8d9e475913e34b8fc2460829a38482f247994aa46b4a0f0db862646b49cb252896a25b91062de875701f812a210971635385665bd8b62063436754f910625b87d23c391be0d98aea2bf893e24e89da54f910653f83ee2de87562e980863ab939a5209b12491914e3cd92411d5c06a0bb92e23fd8fea3f793fa59d829a475870e77143671f48f0e46f953e44194fe2728ba601a82ee2de8c4e0d989d611a868f29196b10d9d4fe1f4953e44189ca2e98b7a31382ee01a83ee27692e23fd8fee3f790ae4d4967621f8a0e4758a460d9852e35a81424c4875649091b647b93ae03282561a391dd4b8c20e2919242499d4e64eb8fa6618916347785e647949cb54f910653f808675d837251482322769b1227d81aa272939a59f8f0a453cb7a49091b6477924632e80ca2a98dce1ae9f2a69d4f0f54f910653f83ee210813e2c383ba3c38ba5441d1a227591a53c3c06a434834e3c389da27291e61809241272cfa64fd89c9434c1e65f94f0f0d389d664081ea60f8b7a3138a0e4cb846a474922e44c91612e9cba63bbc9d646b4ba72769d7646a4b7b48f89d64884a0f313887e28d8a4611a89d64908fa6272cb7a6f3446b2769dc248943bb0219db106fc08e4ee41b353993f656d81fe3c6836105fd6fe05f80062e581b227597022049eaa11a91fa06f83ba2758006210812a48992224ef89a227284aa46f921648b8a3a25989c23a691f215ec72e28343bb27580064888d4e59794165cf9ef506fc1be15e81be275800647c83ba4858cde31a92650eec51225a8c5232e87d22758f5a367913e42c83ba46a8a3e6e143bb275812a0ee457b275800604a89c247c83bb01e94aa7bb41bf275800606f921612989d631a89c106fcc5232e87d2275800625c81be0ee81de01e836a3bb815248991d266a8f4e13991b225f8a9e44f90ba43d822e0778a36282936a46f82ea714446b275857a7a443bb27589c106fc97232e89d600195ae67191fa1f483ba06f91bd)) (q (ReplayFast.packedGroup 6 0x105847a5bf810a07f80160008c2e3028c065068c821ba881232e897a1f48a4601a972250b91be3c28f1e53792f508dc47a17096fe04281fe276801622780022e581a67b9809e77392de25f897633580ce1698c2e3028c125068c821ba8d0e2048f4e1f48a3a42e90fe2a58a9a49892f20d595221bd92c6279827e74c8ece198823619b85cd169c5c25bf810a773897e0338cd600089da7b992de25d809e069847a0059bf24a085a61ba8c4a3d38d9e44f912e40394f6085994249891be5489da651d89e62048fce1f4838e4a245a7042809e0058002158986a5ae90564a4447b04280025bf847a496809e773897e14284d61ba928212fd41a607447b13296fe0428016000953613285c25bf810a07f80160008c2e301941a32086ea204897a13c87d2291806a21f928242b968a3fd91be0bb820d005c01604280024bb44170428002496433f5bf810a719833d0e3cdce5e9433f04280025f542bf3e098b10aec826547898e790424b80a91bd07ec376624401704281fe22780024ac85a65bf810a07f89da00080160ae8dea27c89e627e824a38c81fa0cf98623c28fa21ba8cba25e88a620488265ca980a24a87ca24c8062314851630a8d9e0f191324d682be105433f50594ba1ba88a620441fb3e9967e0d381fa6188c12542424b042800209292590aec01616996fe27693aa0cf881222982ba1ba433f5bf810a07f89da000972a4fc8c7a1f28e6e38c925a17e92910aec5a625b87d2005810a276800230887ca3178841005c5a605696fe07f89da2278b96520963e29e82ba30b8c0a3038c12301941653994ba1ba8d0627387ca2048cba25e851601b87d20e395063c28f76367913e44b94f600582da0cf98662cb84bd005c10a07f89da069889e0009d8a08c8016004800a2818a962b8959625f86ee09d847a11d85221ea844608d8666173c5ce080438f16996fe0ae94e61f294161ba851630b810a07f89da29e963e52081a63718dea27c838e5488356002884e6e793e90e3ccba04280024bc92de4a292623d086ba50a42bb5bf810a2768a7a06980020ae98625418dea213833e080822a027838d213c10a2768a7a0698002628838f21387c90aed6fe04289da29e81a616980023c28fa21ba8cba25e89ee1f28c521458d9e44b89fe08c80a220487d20ae8dc637a910e0afc38e4a242bb1698fa21ba897a3c28cba5bf810a07f89da0698a7a27b87ca3148516367913e42c89fe08c80a220480621f49d42205815a52089ce0028016762912e58f889e0008a0639b8a962b88c1638c9596080897e1bb82760ae82be25149ff1698fa21ba897a3c28cba5bf810a07f89da0698a7a27b87ca3148516367913e53d912e2278b9658f8d0600082da0cf87b61ec8a8e08a89fe6c582012a3c10a0188012002817611e80ce25f49ff04281fe27689fa371892a20487d201b910e05d838203097b127bc00202798a208a833e1ed9772080497f042800249e48a7313896e1f4810a000884349692de28f86c9204c10a0009ed11f2c10a0009271169d6fe07f89da168987216946eb04280024ba45c307f889e04280024ac45a704281fe22780024ac96fe04281fe27685a254e965e45b80024ba925a7b492de25a8c4e28f87d216992726e1807242b932e3fd913208382da0c382f617e861249891be4a4928a36b87661b992f21ee84ca64145a700089da54e925a5399c661579772092c24a4a245a304280027bc441303384d65658fd605b43c303384d659641ff62a810906fcb0646f410b41c810905fda5e46f410b5f780bf5bf817e5f2810a10491fe547882600189da0fb808e06f85a65f89232252899624c893648f910630a953232e87ca27889fe27b89fa1ba83ba07f80be2aa8a42312865e36794aa44f91e6403821617d91b6548854902fd51e276800606f9232209808e5f8923e0ee83ee1698932265910624d95321ba8c2a1f289fa27b89fe27887ce32e894a5fb8e2249285c249291e6152872248c832a48f8b96109842a39d83823ec88125b791d614791ce0f08d0e4ce91b61c080be168481347994ce42287a2177867a4779f82168856e34380bf02f8581170c08e276951e3298c2649195de1518a9a47591ce5b7959644b43bb3d68f4e3ca854a2aa827249241ff32e95320fb90fe46d84260ee865e07f8e322aa8c4a3ef85c107fd1e607f85e617c91de15283965ba43bb0fb83ba54894aa46f854a479857a4928e2221a47cb32e85a6252808e5eb892a6cb8aaa28d89ea279865e3128f4e17094ce36786eb1328429170c32243c861a742862618091de491854a47986ea17085a1104cb96275883a20491fa001808e0fb8f9904bc5623e89cee1f2969a1bd8d15042c10a5f2817e5bf800621083ee04b854a229865e021841228d8a3a2aa897e077957e250953125fc00602183ee447838252884ca53988420ee91be0c089662ce87d2276897e48f8cba3138f5a367910244f8dc63f08e6e3888e324929ed6479497f52880862108b96) (ReplayFast.packedGroup 6 0xc836e0698a7a027956a0cf98a208a981e4bc8f9e4a08cce028436f08085c25bf810a07f89da0ce88121f4801600092a2105884218296a64a2420317096fe04281fe276833a204941a00580024a8803231592ee080841609f860a17c80124a292925a983ea38c8e665b192de1078f0a28d959e132864d080c10a00085c25bf81fe276833a2048c564bb8b9a1f4941a05780164a880320698a7a027956a0cf98a208a981e4bc8f9e4a080a313f92de4988a9a0cb83c208080a225f433b02988fd0afc10a07f89da0008c4e31288125ca92ed08cc10a02785c200580024a880321208492146847a25f415f17096fe04281fe276801600092a200c8b8a0b6832a0c782fa0c492de49691be498815e5fc8a6e2c392aa2ad88123c28b761f4899a1ba8cba1468c4e367942e44f90b2750881e42690da29282321f2809e76b4233042801600086224a8415f5bf810a276894a25b9c6a20440a30e694c900cc062005810a00080a2204803201c806e4a8925a1688107026810a07f89da00081064bc815e4b7836e29f415f042800204192f231789665bf810a2768dda29e81a600580024a882322f89bce0ce92623e18f5e46f8a9e1ba92f632e85122bd8669041c10a00089da39c92de259801604280024a892de3d28a9a3338e925bf81fe2768a7a069889e08a82322f882da0ce92622b891be08086ae1658e32404938a45f8b523a88e9e2ba8af63718dd239e92f6281928a3588f0600b85b64e940331f280a2204806200596fe04281fe276889e00092a20af925a0698026168896e0e292ee315815e4bc85ce4988312032866225f8106335933a14084921a983820e4900a00c97b24a28fde40e89e223b85aa05b845608a86da5fd810e10c85ba4a6939216d843630184c64a04663032801604280024a8831227681a60e697921ba8cba1468f52367913e403825619e869e4a28df67e045cf005810a00092a2276a0620e88df61e745a73738bb5057c0a2204810a000838a4bb896e0af925a27680164a887d20188cce05792de13f9b1249844ff03285be2a98ded057c0a22048c5625b87d2018810a28e832a6d780ce057897e535847b0e697921ba438b028881225b810a5bf89da00082be49681a600592a21f4806229e94e608a98a208d86ea55a969e60792f24bd92820cf8f9e4b7838a498832e46f820215e8bca5b194ca406928a0e088667df438b2a6896e08580ca7ca90090cfd4e629e96ce5db928a177929108dd6fe04289da29e896e00580024a887d231382363c28f2e23a4237005810a00092a21468cba5bf89da0698a7a628822a367913e40380760809dae0cb92de085926101dd4e638c94ca39b83823719101009c10a5bf81fe276800249681a600592a21f287d201d92ee29e94e608a98a239c833a4b7802608089661ba8e320fa94ca32e8c4e08d8e6e5dd838237194c501dc15a042800249689da00592a21f287d22e28c560cf86ea32e896a3d4838a25f850601d8a3a39c92dd0e2c10a3aa96fd0cfc10a00081fe5bf8d4e506856626897065138dbe4988f0a0cf839a5e4433f32c801604280024a887d207f89da2278b9625f8d160348f924b78a3a259845e2a796bd0afd6fe042801600092a2018827d04cc13246f427f000862618285f24bb928a635929108dcf0a3d68f463cb92de4bc92f62679c09028c0165bf810a07f89da00088261fa80a21f2972a5479e6a1059f424a840a3042801600092a202881fb1878415028c01604280024a896fe07f89da1fa882679a94ba026c6224bb401700582361f2809a18a8415026d6fe04281fe27680a21ba809a4f98811026c10a000809a49489da06985c208d87ca005806e07e92de28e86b242993520858616498928a0d5827e7d895d2277801e64a427f1b9801200285aa27c992907ec10a000809a49485c225b87d202886ea07f89da26683724e68a6e3ea915e4bc92aa2e18b0e33392622a591be03290c60b8827d028c10a000809a49481fe27681a6170801608d87ca3168cba25e851602888121f496d218592de4a283724e68a6e7d892f20028dca3cd91020e2897e1b89b7e1da9261028c10a000809a49485c208d87ca145897a32e96fe07f89da0058c5a5fc8a7602892de3d38d9e44f900e0859522498409b17082361f280165bf810a07f89da18e897e02686ea07e988a20441fb13f838a3358c5a00087d225a8e724b78f4e383910244f8dca4bc8dae4988a9e03488d1026c5c204281fe18e897e33580925bf89da000809a5c989a215a81fa20491be71c954a4b787d2030926225982bb2a782ea431827f404825908dc01607f810a00096fe08d85a2025833e355925908dc10a005800208d841609f86ea158986a516427f09f85c208d841611e96fe04281fe27680160008c4a0af88121fa80a624a82ba28d92de0c894d64bc861a19d92890afc01631285c225e8cba10596fe04281fe00087d2291806a5c8884242a942e46f8d1a3c792f618082be4a4427f1708236))) (q (ReplayFast.packedGroup 4 0xc85a2009881245b888a4bb86221f24027042800200c85a217080164a88026187925a0248105009c03216885c25bf810a00580024a887ca025827e009403317096fe04281fe276800200c896e25e897620486ea4b788261fa8a6626f4033042801600092a202887ca02696fe04281fe27681fa00c881220987ea31e9e6900cd6fe04289da07e8a7a069801600092a217080a21f2850e0578032317833a1ba8cba0cf928a37a9bce3c28d9e44f94f61209dba498897e0eb84850cfc01604280024a880a218187c90cec0a21f281fa005810a00092a25bf89da2258a7a5b185ee4a442bf08582374d5848107ec01604280024a880a207e87c908cd3f25d3420331797b5028c5c25bf810a07f89da00580024a880a21ba82be08092ee5ca94e620487d208c8416210860a17c93f64a296c24a44233170810a07f89da5ca88120278235080c5c202886ea0af801604280024a8851a32e815e00c89da3d4862618397aa367925a4a2900a44f81a602783a253d817608c80c203392625ec848625f40a317096fe04281fe276801600092a2506833a20487d208080a24bb81b217d860e49692927789289028c5c25bf810a07f89da0ce88121f4941a057801600092a2) (ReplayFast.packedGroup 0 0x5c0165bf810a07f89da00092a2))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(3,117381),(5,56150606),(6,1192115619202332894511260),(17,4348978425477014151),(20,4132804815508284039),(29,41447322287917715307520325496835442736),(42,3843447165060194951),(43,7508109821293201),(44,8141428519424657),(47,14252346755662),(55,105606),(56,7508384699202193),(57,4349541372750275207),(58,7789790958529156),(59,9024618897984220),(60,8495199210017433),(61,4060748049332656797),(66,34654798),(75,603185292427349533714104477),(76,27821153822),(81,3880392130950151830),(83,4169151858609843871),(85,29148877697544),(90,7444458927820422206),(94,4131254846634663560),(95,7824007877692958),(98,3396510735975716258345),(100,7577099336753800),(107,8918781625973381),(108,1117904333679846765073),(110,3843869927822147724),(111,30257557022),(112,8776675665747137),(114,4619617374465769105),(116,960818673121354592785),(117,28896996894),(128,933310686597377962513),(129,14730430313013),(137,2510200917462307846673),(140,4494080636511687301),(141,2630104896054236553736),(142,9022687090399889),(146,9020487394738206),(147,4903897663780430344),(148,600479838515162597040648),(155,139380997856037599867446920269273096),(156,8989157231536833),(160,17143556326101),(167,155016233113243408661668184081),(169,572450444368760884711953),(171,3396510735566487454255),(174,997874396686037301772),(175,896110953125538701832),(178,4060817592100937887),(179,8918238324163229),(204,25946307102),(205,5912987108861293073),(208,30241272350),(210,14730430284313),(215,8777500836076233),(216,4493725211040222852),(217,2300463503938043527697),(227,3848329864582534294061),(234,8776399441194655),(237,7577927191700101),(238,2143991182716624495201),(239,14731772490281),(240,261563174012451315874013704),(246,4439156660226309785),(247,8986265764319879),(256,2300969249609684951685),(258,18768747052558),(259,17141942031031),(260,244638212537846507428127246),(262,6633281436824919597),(271,4602448913656283838),(272,14795799863941),(274,4602448913656283807),(276,3405371915821244499980),(278,6633281576681374249),(279,3248936218924258984477),(280,4494080153327845529),(282,4169257133887785080),(283,3880392130143003269),(284,8316454742348933),(288,2510201059575124468232),(292,19525067356689),(296,8988944481733782),(297,8776399443559057),(298,4602165856250465422),(299,8494924466848409),(301,1135493048874142655925390),(302,6803180858454670),(303,16592444150408),(329,4060464510084129415),(330,7931284359557765),(338,50399296),(341,2310318100601125393),(342,583719438682808051958091908),(348,581400646185708624670695564),(350,4475092876689951),(353,155016233112936352440975104008),(354,4494257171740321445),(361,293071024979433275510512140),(367,10000961959639569),(369,8988605187719863),(398,7296451141247621),(401,2007966573892718418992136),(402,14730161877545),(404,25365816819214),(405,8493682131277960),(407,39913496),(412,6633810030262246953),(416,4349542064248410759),(418,17556950077144),(419,14592991359553),(422,8986815515927175),(424,6633705028250279472),(434,960981190220434125329),(436,8775706062434951),(449,4602590407997876889),(450,4566137747365773465),(469,1178013245487706618757657),(470,13288275012251),(475,8776675663123079),(484,4602057618635439751),(485,1201753501385671694695574),(489,4168903983154672261),(501,8142390592097439),(504,3248936218924258986528),(507,3880392132023893646),(510,1017267902980887719256708),(511,14728551264793),(514,14730161843737),(520,14730161836569),(523,16589900821125),(532,3396456974464546019888),(533,8777500836332213),(534,2870777965413213176349),(538,33320632887),(545,4169257204226269831),(561,3507191623459914684941),(562,4294230235500321927),(563,2226567810478902677636),(565,3811544461173952364046),(569,17143556326069),(572,4349611741762888327),(577,14730161877529),(578,4903898903142997004),(609,4493657250705257095),(610,17556950868663),(617,4168129100992819847),(618,156208746706295786103726776062085),(626,20456553850481962228167048509682176245777),(643,14730430313025),(646,14592732367993),(648,16592175190663),(650,4349542752652202649),(659,15490791854725),(662,6379180880629790),(668,307554458185026215598112782),(672,1197013482094566502389412),(673,8777846451454617),(676,17072551989400),(682,65079416),(686,8071334649475729),(687,7473201397707399),(689,4565257312084781716),(690,7508384697105049),(695,3248936218924258966041),(704,8989158035271358),(706,45680686),(708,34284617246),(717,41451556299241456605730486139553133191),(719,8070507599827079),(720,2337574120353272512665),(727,8072712000189063),(731,603128559213960432581938820),(734,62982256),(735,33320632857),(736,9022690989285536),(745,4060041882474711064),(747,1012554487750057880777257),(748,14730430272025),(756,8142387364569735),(757,3876957340581393),(759,8071058160962695),(760,7614482732098184),(767,8071058432545415),(768,4510278053280273),(775,7614623393856153),(792,310057506617324144454283793),(793,3735959595522794119),(794,15490779259527),(795,4494080564158341765),(796,4349612433261015685),(797,4440037853297729193),(802,4349541927077884551),(804,4493657115153740423),(806,2115996560325852091015),(808,8139707844464773),(820,17419508761301),(823,8776399443553927),(825,4601249341223809671),(826,8918236174582453),(828,1178096274377581254500013),(834,1043937178211908860433),(844,8775709281815070),(854,3396240343597460783657),(855,1178087141007856878572167),(864,8772957281526407),(872,17143556850391),(873,8070508673573511),(877,8777501104774822),(878,68684),(880,8777500838964905),(885,1155123350391451064880),(895,12600004655259),(896,8139501147857544),(897,8599649989773469),(905,8989228234556119),(915,4169257204360499847),(919,7508108479115911),(929,8495196385137287),(933,2300788505969169558558),(934,8493684549296775),(939,7931146920080007),(940,13838560080517),(941,4349542752518509191),(942,2364919025110102400647),(944,4565962101727003317),(948,2365677004101208599204),(953,308806610593705910456930603143),(957,269050733854264329496460230144520),(958,8072710926455431),(959,16584120279687),(966,7931145302123143),(969,8775570234094215),(975,4493092787308536455),(984,4602590409612697233),(985,4602058099807571086),(990,552296895549052205816689284),(1020,8495338127990414),(1029,2300788505078233106473),(1033,4493092100113769095),(1039,4493657115153748615),(1041,2953789297324352356369),(1044,2300806484363245073031),(1046,8600747888687764),(1047,4493657940594365063),(1051,9024756205596855),(1053,2300752441167716627079),(1061,8495199075789481),(1069,5957174574000263),(1076,4061063882699775111),(1079,4133228889316092569),(1081,8917413151474357),(1086,600710707574025975905992327),(1087,4510277247973905),(1089,37816336),(1090,21649048244359965719636357849831165205639),(1094,7931284359557768),(1095,17133876103304),(1102,14588964793897),(1105,17419511122648),(1110,307625349185122685779991072),(1114,4602448431678325431),(1126,3248919190307717815840),(1127,4403444592080415389),(1134,8987919337230998),(1135,80926),(1166,60402790),(1177,1178003913958838568814617),(1178,8988607337300639),(1195,2301023645681353059497),(1198,7614076332089991),(1199,8776605197750919),(1202,8775570232257672),(1214,4620604462911816365),(1216,4601814700661486230),(1217,8989157093380801),(1221,3027142943856100135449),(1223,4493516511603143318),(1226,8777843896849089),(1228,3248882739299039068189),(1233,4494080427128345223),(1234,4349645276599110792),(1235,6633704477285456432),(1239,8174685514961029),(1241,4493657596994073236),(1242,2051070976150065455751),(1243,1043901078703085462024),(1244,16592442565255),(1245,153047089091377535011028027641989),(1246,7578478558126727),(1249,8987917989277319),(1255,8777707265831105),(1259,8776813104169653),(1260,1182342119032864121352),(1261,14658763562631),(1268,4494079460888621701),(1281,3844292965319385735),(1287,1078667836092866231602820),(1289,8143080745954969),(1290,310076377582294153152460848),(1292,273728211794457442369429533),(1294,310019653627106658946403342),(1295,8176059910005383),(1296,4060465746491545735),(1298,4132805781880124039),(1304,8988400367779485),(1306,4493199373913117320),(1308,2272829913750073848453),(1311,4619617374197088925),(1314,4258200612503888517),(1315,4493516377663287943),(1316,4620674419608093367),(1318,7507558715957895),(1319,4620674968152015535),(1320,8776806515946119),(1327,7507555494727815),(1334,3397393969477643704877),(1340,17625670871209),(1342,158121405307603040328175967342727),(1343,8495338125886121),(1347,4493727483629482631),(1348,4493727483763708551),(1349,3844292964379861639),(1350,5138614954653163568),(1354,4438345217012740743),(1355,2300807120024183859353),(1362,3735783191014084741),(1363,2300969214283176288903),(1364,8178264849093255),(1366,4060748049325302407),(1367,17138985542279),(1369,4439473319575121561),(1370,8918789690577561),(1373,4493727621068436103),(1375,4493975012526084774),(1376,55666740),(1377,68196),(1378,8776674053299401),(1383,19254491755025),(1384,8918238319700649),(1385,7577100949205637),(1387,8776811760423569),(1388,2226893479432945995909),(1392,1177948375532494332956807),(1393,8493685634839175),(1395,4186918930480444037),(1403,2027077563410848149414408),(1408,2301059216048723945641),(1410,8177439543233672),(1413,4565714709326956684),(1414,4168834441460130439),(1415,4168834510179611271),(1416,4493656289037079175),(1417,17139790848647),(1418,8069269839749767),(1420,2300752478554334507655),(1421,8989158838207159),(1423,8918788348412569),(1424,4349612295553634951),(1425,4494080565375763113),(1427,8492032058527879),(1429,4349540549458735751),(1431,8777501102670481),(1434,7329158925720709),(1435,8494098489356935),(1443,4349613121262162567),(1457,4494080565780508341),(1460,1118067203788723474961),(1462,6849877880160438876),(1469,4620181838395167377),(1471,117861),(1472,56465484),(1479,3396492720958733058577),(1480,1117904228124037231121),(1483,8987917993221774),(1485,14730430313001),(1486,1178013245452382133105285),(1488,3483159401570312837),(1490,933310792153178583569),(1491,4349648718354289285),(1492,8143080745950865),(1497,4295005806742027921),(1502,7578890880758302),(1509,4493516583823838341),(1511,4295605522691616431),(1513,3848239792589986884141),(1517,1876915630288941585),(1530,2300788894588295524999),(1537,8776879538801797),(1546,8141840836288145),(1553,17140059284101),(1555,9024618763235509),(1556,8918788349199029),(1557,4493163704197124229),(1558,25946305054),(1559,17556947440321),(1562,16586001961605),(1567,21649236510),(1573,6345472999469384209),(1574,8777501104243383),(1577,25139951134),(1584,3921972548939581250065),(1585,14730430284329)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172803602e87be190857d013d20e0d791c60e192322e3923a001895a1f191a60138aaa18091e60f987b647f88db20688d91eddb360e98905013d20e1f191a62e3923a348838648c895a0d791c622889da1fc800637894e62028bd623691fe4fc96225eba02639b95fa1ed804e0158b262078e51236cc3628f806a63e959d202c81620697ae47f47c70d791c6001807e1578da647986022aa94e21dbc3a620246eb01f81221ba435f0d785a318a8aa90d7d20e2768b8e48e838648c835e48f895a30e85a247f8d2222887f20018de202093f252e958a46988da0d985162818e763c28f763e38d9a4929246184913e2bb91de43d81b64cc91b5168c8a2483881a01c8a3e21e90ae3fd820e567830e18491a646d80e2477435f483838648c8b8e48e89da228862a2aa984a0d7997646991fe28d898201a881a6f5959d0e1c9da00188a20e18aaa168923e64c83ce47145a300183862aa89da22885a2469955a19787fe27688a200185a2469955a19783862aa86bf369860247945a34838b8e48e80060e18aaa36189da22883ce47189c247f86be16d865e0cd8a4642b8ff6180820e47983060bb85ba1ea91b6392852e35e85a11afc06a19785b729b8eae0dc91de7b782050f3c62a18589f90e1c9da2288b8e48e920e3788fa66c193c21db93f647191a647f99763118956206923e348851639d8bc66a78e0a27f91e641b924a35c83864739f724918f1244483c60f38b0a1d885221f185b60b68ad10e1cb8e48e9b0647188a21db91fe31193c2469806e48f851627f91e64838d2220689563788aae1af91de0e188221978b3647583ce40b9a511afcb8e48e90e63ab8e06491865e46d86be3318f120c1951a7c549ff17e85e227ec65e3ab91dd0b0c2f60a541a704a81a607982c220748cf5c488cd270d51e55448833d39435020c9ae02096264fc94ba62789d91f5d3f21759b3222845d722788fa20a899202f88821f99235163cf7241b458b53993f67d344cf0fb8c7e50f4453157807e551410b312896236240bb09f82d60d38b2502cc00607c92362e4884639187d627b810a226970227588fa7189386175995e17685761c391ea2c2922e35080ba02c91fa1338aaa315858a75d8ba60a891a201f93725789442157959a2de91ca03083821368cbe3c7845236342a3291923604282ee01a82a253a820d162d23604288fa27b8b92391800621181f27189386175995e1f585da1c389d615d91ea02e84ce02c8b0a047922e0ce8a322a489fa021871275b44cf55f8d7e162982502cc0b21c4957902ec9d648b9eaa16384ce02e94764fc89c102ed2362e489d604292162828a360018b0a047889a5c091fa02e89fa29889fe3c58f2a2de8d9648a49ff27592360429c260bd91a927ed23604289d648591fa28d80062a48aaa01e8f2206489f370982ea46c40bb48d89d604291fa7aa884623e91a21c484e201b93b20178f2202e91da2aa44cf48d89d60428b920019eaa2c2811e211889a5c088fa521945213391ca57887123ed458f48d810a2c2811e275922e2e4800621188fa28c833a48d8b920018846275810a7aa889a5c088fa13391ca5788712017858e2aa82a24088fde27c808a4c649f3018810a46891fa02e8956610921a695458f4ca939e3e980ba1639681133d236275810a226970200184ce350843627c8495133c4ce13891ca57891a127cd236042904e3f082a11f5c7d627bcb920ff80051f5c7d62e449e325c88b2534845d1fec9d61fe49bf385911126ac546328497f0659d9123fcc820298e460fa842600b89a923ac00a0089981234ce460789bf9229cc0624c9e3d225cfa64fd967d222d0d246f487f5d991bd0f6c3da46f44bb12e91bd213d26a46f43ab0ea91bd053c14e46f484352f91bd209d10a46f481f60891bd204d36a46f47d71f591bd1fbcbd246f428b0a28ee51e5c28a1e541cb07291bd1fadd4e46f414705191bd1f2dca646f47ab43e91bd1e4c79246f469b1a691bd1e7d86e46f478f1fb91bd0b2c2ca46f444b11291bd1e1cc1e46f477f56c91bd1ddd81a46f476b60c91bd1ccc73246f476757991bd1bddaea46f46ef46391bd1baceca46f46b361e91bd19dde9e46f466f79291bd19add8646f466778791bd198d9be46f465775491bd193dd2e46f45cf60e91bd170dc4e46f45bb6eb91bd16dd60e46f45a351891bd13fd88246f44c75c291bd121d12646f42430a2824111ed83e46f44575c391bd105d6aa46f43935a491bd0aac2aa46f437f0a2837d0d3c34e46f414b0a281490e2c78e46f41ef07b91bd0dbc77e46f43471d991bd079c1e646f42c70b191bd0b5c2d646f433f2c691bd0cec28a2cc432f2c391bd0b4cb1e46f42c32c891bd09fc2c246f427b0a2827907fc32e46f413f04f91bd07ec2d246f41eb07a91bd073c1ce46f41f71e191bd04ec13a46f41a70d191bd048c12246f415f50291bd041c28a07d40a32679605026c7d26e140931dd91bd00cc0964d7402726896f5007c656007938d) (ReplayFast.packedGroup 6 0xd691b22d791fa66791a225583420b683a62e3921e1c79ec2408901a533935212485f64728aaa28893da7589222132922e30d9679010c1520109222239835d013ca56077834206f866e08b8036121804e07e42cb62f8151010c9da2d791fa483895214482ca468806e17b91e2010835f1888aa9010c15229581de379931e16391b248b831209483420ea804208b42cb31a89d9070c2ca07091c10b2c006011854a0b291fa0e19222276883205488a20e99a6654799fa02391a24859ada0d791e10e1c9da228868257242cb05489da4838046152800607091c20e982ca0e192223239ada698806201f84ca14d91a247489560c7811a05c86263f68aaa3ee8dc256792150e1c1c247081520b289da011854a001838648586266a58aa90f4c0461528f523cb8aaa162922d0e4c8a24838d9a4bf85061468b0a4728526468438748381520e98b8e487805a468807e6b68c962df42cb011945615241c3011861e152404f0db823d011cb8e0018046275921e01391aa0e182ca470839247e8c46070439327591aa0e182ca470840e16841c327582ca47081f22e3921e483881a01c83924888d2218a89522aa81c238d921640d8a3e4c591d242b84e63fd96520838f2a0b682f61cc922d0e4c9d6054885616842cb27581522e3921e228920e3698e860e983e646892226cd896234891fa206806a30d805a48581c24398aaa48a8a460cd8f3642b96523fd84ca08382ee0b2438727591aa0548b8e487920e478838617e91c201f8e8602391a248891fa016921607080b90e1c9d647891aa48383860e491a20bb9cd604581522e3921e3a192222cf8d2247483d613c87424f39ec10e4c9d646a81520e491c20e9855e53880b90e4c9d644e438727591e273589d60548b8e48788a248386ea3a191a24888b3e34891d20f5835e48581c24ad8aaa47e8c320cd8e162069be90d7cb8e275921e228920e01691fa1f7883245580bb1808aa9016c962236404f01189d60548b8e487920e00188a201691c22af8aba0218e862cf898675d91fa46892224748aaa485881a2538d2230d84f23d38bd601391e20f589bd016c046275815200181de01691e202e99aa46c835e0e491a20b8838666692150e4c1de52980ad0e1d20e2bc89d605488a217f8aaa634885647e837a488435f077985a4ff80ad02ecb8e275921e47883d2054920e00d808a00f807a47e91a22068c4602e92160d784fe48b8e1a17f8aaa21592221458f2a50d435f20683d22bc82fe19f8bd60de901e3468bf634f922254085b22c2853e40040bb27591e207080af17f8aa9016c046275815200181de2e3921e48388a2013805a00d808a00f807a47e91a2206895604580ae4858a56500984248b91b234d8afa0b8859102bc81a2bc82fe2f5837a3468d3e4888b0a14f980d016c00601189d6054804e077920e22899aa44691b248582ea02b805a468836a6869a1e52994ae55191d247e8aaa28d856a0479c263d39221016c006483804602b89d6054804e446921666a91b20ba8b8e48788a2045867e25790223f7904a02e83c601683f24748d3e138821a126816e47e8736031947657691ea4728bc62ef9cb102ec9d6446921601381de01788162898bd652c8d3648b40af2758152013920e44692162bc99aa46c82ea0778b8e487810e012829640a938a46580ae0da871257c87623828e4238d85ca48b8aaa15d8d3657f873e47a40af2758152013911a48599aa46c82ea077920e664822e4ff91fa28d8a122aa894e52c9cea48b404f077985a013822e2828a12207804a0e4404f61681de00d803e2078a1e19940474838b8e00189da48e838648c804e197835e01191e652681da02e8e5e46991fe21280ae47184ba616834621093b609f803e20785ca1998b263b885761d6824912ed20e19f9bd212e40af076949a0218b3e62b8712210404727681aa37e85ae01191c60e988ee53b86dd011cb8e48e89da6e691ce1ef857e228920e0f4898246980ae0da8f3e0119bb647f8aaa48f84ca2068c46220498327688a2483895e04582fe19f84fa4088fde05b85fe0318aaa6c991b515fc9da06a985a0738f2642d8aaa17f91c50d7d1de0d7857e47947c72bc811e4fb47bf2e3923a2768e0a3868e164928aaa3dd8de229e8e6915fc57e190c5e2471457f276963217a8aa90d7d2322e3923a276920e52681da469895e02e835e19f902240a8fde42b94ce4e2857e471963202196562aa9c4648f8f4e1329fc115fd20e2bc82fe045895e2e3923a27688a212e91fe03c94766c8808a48f822a46d8d221458a0227d933275a8d9a49191ce3c292f912ed20e2bc82fe2e3923a276881a0de923e7a69bde28e8aa90d7c1da61688420d193b600f85ca17684ba07e857e1908b263b8824902ed49a4698bee2f98bd6210808a02191fe31191c5013d20e0e1923222889da1fc8b8e48e80060d791c6013923e3389a164258c8e15891a6477861a2aa8de23e8880a36c8d1a2f585e647983e671181e60d1898a)) (q (ReplayFast.packedGroup 6 0x29091fe2aa8082441805a408867e17e8e95016c516314920e256805a2284057168804248d920e2e480462de8c52256861e15289da00188a201591fe1f693f220d808252e888e441806214583220838ff6016cfde5339d5e64189224919c367dc91cd015c0723bd8c52483895a22890ae5338b9e21d89122e89c3636291ce3d09f724914047010861e15289da2e4862a2aa989a2ec4043011854a01089d6015865e016861e471405b48380561978b8e01089d648e88a2011854a00180f2469831e016923227091fe206895601a80fa0838ff642b833621e8aaa30d8de2723923d03ed20e01089d603c91a6015865e00188a2016923227091fe01a89562e3923a1fc80461528a362918aaa37894e669e91ce14089d61829aca33491de48f92464678cc646d80c6161405b483804227580f2469805619780461528b8e48e88a205e91fe016923e42580f905ec042015865e011854a001951e0238179039c60a03991dd03cc056197804615280420018b7e01f89d653980f105ec9d603cc0f203ec60a47740f327580e70e99ada0d2405701089d6011800603c805648c89d622887f22ab90de477807a15295c20db405700180f22e3804227588a21fc804615280e647f94767e989ae0159666547838647140e700180f201e8b8e01089d648e88a21fc920e011854a217881a253884a03e91c658a91d634f80e605e8aaa3788a7a6c9954e53991b648f9a7a39b831a3d68c3636691ce382913253386a6435908a1e883d61c991e6048864d05ec9d64718b8e217884a01e860e17d91de47981aa07683e662b817a42d40e713b84d248f80e647340fb00180f2010804603e417f275817d03ec9d615280fa2aa817f17b8606479902647740fb188854903cc0422758046152800622891a605f80fa47181f648c82a603c91fe01b86222aa9b2646d850e32183d23c29b010f4ca7a275817e483839245192450e4c32a1ab8aa2097900a4048fde4e2a0550a9c9d646992320ca850e05f8b8e48e88a21fc920e48f8f5a116913e53d8fc219f839247f89ce206806e0a9918657b8aaa0309b2658591b62a892450e4c1ce0e1c08a27586222aa92ca07041f701089d64698046152817e03e81f6471436f1838aa907dc9d622887f22ab90de070c606477417f228920e2588956257923e47f8a2a48c40fb001804601089d6469817e47980fa2aa8086076854a07d923229b81c208a41f70f9808655b81da58482da2e389d622887f2152920e3d581c208a8a362778a7647f884a62b810e709866207d909606141f73d58b3a13291a62e3923a228920e48f89ce15b9fc233f913e23d94f60309785070c9d606a818718391dd03ec3e6021956e076961227591a62e3923a22887f2152920e378880a29e9b262db94e639b8e76447822a69e91b60df923238a8bce27d91ce03e895e492849223d8d362bb8ffe36a90c215b810e209417f2e3804227588a21fc8046152817e47f94765479666237978a17791dd05fc5ae0108046152886a48389562e389d648e88a21fc8de229e9b2653991b64ab9b0269e923e3c291ce3488c361468d9a5928491010d20e011854a2e38006276921e05481c21978042485817e478818647080860e985f62aa8a624f89d624478e0a48b83c634d8f321c88aee3b7906616c41877bb817f2e3921e276920e07d91a205f8d1a3488d3e34d92222c2922e15083f20498f6505fd20e2289a1e47e894e2e3921e2068152077817e132818615d836e47484de13b84d2470922228891c90dbc3f27914187054807a077913646c831a228920e47a823e1a183862bc87167b0902240690ce4d4907a043811e09586322c280c210c83f206189ba12d417f054807a077913646c831a48388a268791fa2538b8e487881a05f91ea08f86860e2922a33d8df20e187160db9ec10e1c07a077987e048822e28284850dbc68640693fa4d4907a420825e18d87a22a58e7a3c28ebd05fc15201e81de44d91b20c68b8e48785760e1838a48a8df21b6859e0ec91ca05f870e0db877a7b08af222b91d105fc15201e81de44d91b20c685d21728e0a2878e420fc817e48b91d22bc91590e2c31a3d28aa209790124d4938a4218b521e88aea2bc870e05f438705486ae1a9922a4728df272e41f72768b8e48788a207d91fa2af98d20b5c35e47041f70ca920e25789da077815220682d648b8d363cc8aee2f5838a0e1870e0db81f647a91d204684ea58b8926420904e46487a2125862e3b6438b483881a0ca895e2768e362898aaa28e8a72188810e470808619343877ba85da47083f2143806e5b591d10b5c1de390804a2f58d3e2c283f2128404b39081de1bd87320b4838a01281fe0b58dfe174404300189da48381c219781de0548b8e48780461528a562d791fa206804247080860e9999e08b91a20b6834225581160e191e26b68c2e506922234883d20e4913e44a8fc2235829248b870e339438748381c219781520018046152804247089da0778a56021822e) (ReplayFast.packedGroup 6 0x58791fe021884203d85b648c40f704582fe28e8f4e70940f348d80c644189da228920e47180f62aa83ce48c810a25782fe045867e4088fde5338172185806e47791fe06a87da59b94762de8ac603c410b61691c627688a204291b606786166c68f7a4774127018806e0888a7647f410b09181ce61689da04293b6046c2c61bb823d042cb26783973503dc8a24838a7a6c7950e58f97ea46d91fe49192320c5895601b80e20898172473810e045811a2108b0a00f85226f08b2611540e36c791b62a883163f48fd64fe935219f825e61686ba3c991dd031c9da228941e52695164778642479405b015854a011865e276800622884ca016940644140ab1858aa9016c4ca010805615280461978b9200188a20168aaa52891c614584e213e923e2c291ce5058cf1016c4ca01691de18591c602183ee10a8c0a54a8205016c4ca27688a24838eae48c805a471851613884fa48f8b0a473966e33a8d522b291fe49191b628e8f3a19d83162d1405b6d889a62de850a47340570109236011865e2e480060158aaa016835e471808602a910603184ca146997e48f40c7001804619780562aa805a0d791c602189da06a80c648c8a6e08a81da28340c701092362e48006483804619780562aa805a0d791c602a9106276961e47f8f5628e832a2d1920e001804248d89da011865e0168b92015835e4718aaa02a910658791fe2558f5628e80e244f832a02181aa0738a5a08a91b627980f64738492031900a4048fde4e282b25e140f7016920e0109236011865e00180560d791c602189da06a8aaa0e59f825e486fe2de80f31a89245038c32a02181aa43d94f63f08b4e2d5867e24781ce296978608a91b603189e62a891ce49186fe7e040ab276961e47f8c5602181aa483975602a8f1a2de91ce48c89523d496a228e913e43d85f647981da08782da759987d020c6ae0e2405b01581862aa4057010804619789da2e4800629e8056477901617791c6479808653981da38c822a2808e6d015c042276920e011865e29e8b9200181aa3c98dea0b69bce3c28056471808653994a2414822a39b9b1613283960738e0a38891e6473924a1c78afa7b0902a4fe91964208ede1e88d2a1aa923e55a9245015c04248d8b92276920e011865e29e8dea6f38f0a0018f260b688a254391fe17b817e47991060ff96c60768e32255806e1438b7a63ca03e2c2878a1e78252492404701089da2e4804648c80562aa93f602091c6539805a01080562aa8b920119232276808249991c5020c9da187861215293ae477405b1d58549015c04201192322768b9200188a2015923e26c805a441968e47f862a4718626180854a47985623ea932667c9b925e0947a35291d616e82a2492405b010805648f88a201192322e4800667680f9015d20e010923601192322768b9200188a2015910626d888647f862618a8602186854a47191e647795e20dd86ea1578452038807e4e591ce5a5812646d8c0a4f591d60b7870e2408419015c04648c89da00188a20158a4647f89c21ff40570109236276804648c8b92001862615280560c191b60bb82da483896231288a218a8602186820a47191e64778e4e16e83461b980f647f8e0a5fe87c247384ca3c28cbe50b8baa3184057483804248d86261528962312804648c89da2e4800618a861a47191de39391fe01a820e3fd8fea3f790ae4fe9e960158916243850a059829647380c20d381b9015c06a76040470109236276920e2e48006228804647180562aa805a2de895a3d38c4a03c91fe586951e02388366be910658289de27989ea238808203ec62615240834838a422568f4e020832203e8fe618691de648904219a91d647391b60469d6903ecf4e483895a22891424e29cea2d5924a246810a32f8cb647392463da8d01020c67e32b808103cca420fb88a2483862615280f2567910601f86ea0bd9c26180811e50f91e67128b0903cca42228920e3fd8ffa42b938a02086ea441832265540830bd9d65016c04201191c62768b9200188a259091fe0208fea3fe93fa4e28fc6016408301080062e483ee5678efe441405b483804248d80562aa804647189da2e488a2001964247f8626152894e5068a42016891624382c21ba91060c89cea2d5924a3c286b5016d20e27688a259091fe189854a158894e3158a422e79e9601891064e588f21ba91e61f191d5015c00601092362e4920e01191c60fb89da22894e654491fe28f894e0158ff63fe90ae4e2805a48f96461528326752924a3888d4a3db89d25df88161598b9e01a9105016c0563fe938a3fd94ce48389da54491fe2538a3e0ee8c4e016854a1338272441924a0c89d45016c3265a89d4a4bf8b56473924a2c28af21478d661e4405748389da54491fe2538a3e0fb959e441807e133854a0c985f20d8937210a842647996ee2de85320e091ce3d68c4e47596a232f844e44f91ee43d85762d5975e2bc81e5011c04248d89da4838b9200188a2187854a0118b7a0158a3e))) (q (q (ReplayFast.packedGroup 6 0x129381016c04e0108046275804a46a8b9200180b602c854a0168b7e4838af215289d60318fea4fe9ec26bd870e47881f263c40c715289d603191fa4af95c9031c54a27581522118a3e567820e18785f2441806247091e256e8289016c04202c854a2e480460138e3a275804a46a800621187761898aaa4fc91fa031959e187805a44140c7483804248d8b9201189d600188460138e3a1dd804a46a80b215286262aa93f247e894e28d80b63fd8ffa42b94ce4e280c62de8f5a5b88b562c2890e0fe813a2e7806217040c72758d4a505973e51540b300180424838b9201189d601291aa01380b638e884602c91e203191a203887762138b7a02e82d227593f211291fa359959e01a91d23fd8fde09340e3483867e4078fba56791fa180985e2aa40c701189d601080b2478804a46a80ba0018046275804202c91e22e4804a46a84ce73540b70c883260bd91061a68549016c7ee470404f0108046275804e485922e483804a46a805a2aa8626020c60215280b2478405b2bb89d62e48006016854a0c98f3218791c24af91fa2538a3e2d5857a43b87ee3ee959e468405b2e48e2e275815200180b247885fa47084ce4af91a247e89560c88a3e5678ffa4e2919a751922a3c28dde53c404f0108046275804a46a8b92013854a02c91e2180805717e846a470404f0108046275804a46a80062e4884601381ea1da8b7d013c04201189d648b920e48d804a46a8b920bc872e7b09022533804e468805648886263688aa9015c9625c7404f01189d601291aa001804e01f95c9013c04201189d601291aa1e681520018b9221186262aa8e2e51581f227b94b61e5404b01080462758b920018056152804a441804e2aa805a48b8c6a275807a483921602091fa28e894e15e87ee04891c217083fe7bb408301e81de21189d651d81623048c0a01799d25f6405b483804e2aa89d607788462289302485805a3d589d6077884601e918a474815228e862247087ee064811e27c404f27581de211807a46291d205488a24838a6267895760ad91da48591fa470819208b894e13791b261f80820ce922a3d7984d012d20e0108056152800601181de2758b9221188a2012921629593020138aaa55d82b64768da21da91fa4708aea0b2837a2de404f01189d6015854a001804e021937d013d20e0109236015854a01189d648b8b92012921600181de02d80c6488804e15289d6054884617d91e21888e4627b85da1e591c231d84b201740c7258851a312967902dd13e3f0804e0be81162be8295013c9d6054804e1a3404b015854a001804627588a202d8aaa012805b47e8abe4df404b483804248d805615280b62aa8f5601189d601691b20ca800607781522e488463158a3a18891c202183ee017810e709876647480c648b804a1a340c713a8f560ca895e0549cea35090f243a94ce4d48d9a1249222472941a4d240b7483804248d8046275805a46c8056152832a2578b3a05681520018b9221188a229895760ad91da47e880e470806e1438c5e02d87ea48b8f320e4922a3779bce3e18b7a273967a44f900e53d95ee12491862a591ca030988d02dcaea483833a34280b5016d20e0108056152832a2ce800601181de27581522e488a20168aaa29895760ad91da47e91c22ba866e0de833a02dc68a488405b01189d6054819a015854a00181de01681fe42d937d016d20e015854a3d5832a257800601181de275867e2bc902a4e29d9e2d591fa28d808a08a40570018046077920e010923627581522e480562aa805a03891a202d984251480f20bf921502dc04248d8b9201189d600180562aa80b247891b202d808603140b7483804248d80460018b920158aaa01689d603891a20b880f2077884608b8372485810a47080b66d891fa03d8b79042c006011804248d8b9227580b2478805602b40f304589d62e4800628d8a5e2828a1251491fa4858956709867e03d8f0a3c89022488922e3f79b6235291c23c0821a1dc8b09038d20e0158aaa275815207788a20da9a1a01e9a8a064937a474822e48591fa0478a3627c8f4e3ce92225ab9229016c046275815200181de616805a441807a064822e2828811016d20e010923601189d6054800661699922e480562aa884601680e203c8caa04291b266a878600d803e2828a1213f845660d410b61681de27582460c5921629581be08b803604640f327581520219d7666a92160c591b1038c9d600180b203891e1016d2362e489d600180b2478805a48880e36d880c717f91c1016c9d6054985a66491fa255884617f91c202183ee26999aa170876647291b204391d275a8fe21064057275815207788a24838a62671957661482b6476998a61091a247e922a4708aea2de91b2255806e317851634281be48583162a899063d095ee44f404748380422e4800627680461978056152805a031910603c80865879b6247f8b7a2108956045810a2aa8a7a6c7963e52897ea46d924615192320b880e275a91cd042d20e) (ReplayFast.packedGroup 6 0x1815201582da0bb813e1e391e2020922221580b9020c04223e889e02f923601582da00182ee04f89da1e391e207a833e07e870e012847a48b8e1a05191d20f585b241a904a34e86ee111858247a81520c191b21b982c613c85fa12391c210d83a6472859a1518265015c08201589d6001820e02d91fa0238aaa18080ae478408f01088fa22780be48d89d6015820e02d91fa28d800620f81525c08de6557840e60491a24788a2e17e85f201691c215287ce2fc8efa023839e51a885648a921662191ca25292222a68cc20f091d102dc0422278006275885e2918a3e2019226485805a33791e1020c056012804223e889e02f92362e3920648480060838a36020923e02d91fe291896a28f8c36490923237880f239d8e6e3c280ee3e98f7244f854a39494f6187860a47191de0f983a66b6841e01f84ca469848276e91b647381b641640f301088fa22780be48d9212378804a4818c962f08bc62ee91c617e861218791e6477854a4f18ec24678e2a49191b649280e23308d1e362913e403859619e8696167857647b40b702d94ba54787fe2aa40b7015804223e889e02f9236484804a481820e020923e28d80061f992ba469897a24a9b2a00d803a023892e26391c648c862a17e861e30e851649091e6152958e6f9924649280e22a697aa40290f20858b5246d8af60d1833207e408328d8042484800602091fe51785d5020c04223e889e02f92364848a4628f92420a09231015c0b62aa80fa01580b62aa80f648c87fe020804223e889e02f9236012805648180b62aa80063fe938a3fd90ae04280f247f8c9a241410b01088fa22780be48d8f4e3ce923e73c924503dc04223e889e02f9236012805648180b62aa80063fd8b8e03d91c63be953e47f91a61808c3e29191e607486460f984ca1ea956e044803a2c290360f78e4903dc08201580b62aa83ce00140f32598a3e1f8886d03bc042227920623e80be48d8006012905e3dc8f9e3e291fe492923e491896a3478c365f440c72a7825a22d8b5102dc08201088fa22780be48d8de2012805648180063fd80b648f80c615285f2187860a47991c6477903e32583a647f9ada6988c3601f84ca46997aa0748f0a28d8e75031c08201580b648f804222792060018ff6533804a03180ee47980f2471861230e86724778b0a0428eba03d8fa625c9231042c0422279206132853a5ea91a503dc3f21d88042050889e4818eba1308f8e34697d249140f3010889e48188fa02f9236001804a40f839e36991fe47391a630d850a5ea40ef010889e48188fa02f9236001804a17e85e647191de40f8c960e783a647f91ce698896a30d94d9031c08201580b648f804223e889e02f92363c280e203191e617e85e647191de32583a63b440e33c2804223e889e02f92364928f2a3c492324918cd22ac80ee2ee8e8e1b39b49031c04a020805602d923e01088fa22780be48d8de280991fe30d920625a8fee4d48ff642b8e2a41b9ae228d8c962f1886e70e91c622e825a18491b638191dd02dc08201088fa22780be48d8de2012805648180063fe938a3fb93523fd90ae5059c8e1f5923247f896628f886e22e88c22d6825a46d80c615293460b391c649185fa3c580b5031c5f23cc80b7479898a4924083276805701088fa22780be48d89d60018056478808210380ae2aa40b301088fa22780be2ff923502bc04223e889e02f9236054862a2ff91c1020c9d601088fa22780be48d8056478800605497023fd94ce42b804a47e80822aa8a4630f88aa2fe862a18991c21528da63a191a2488896e07484f221b84ca2c288be6d98eb9020c9d601088fa22780be48d8056478800605497023fe938a3fd94ce42b804a38d8de633792162598a3e21b88ba22f8b5a3c29a0253c8c2e32191c222a92223568bfa3648f423ca854a132922a808922d015c04222789d601588061808aaa016c04223e889e02f923600189d605485fa17c91c21529a0a2158d5d015c04223e889e02f923627581523fa8056043805a0208a1628b85fa18091c24f88aa9020c04223e889e02f9236001883e27581524fe86022aa94ba4fc8de6575922e1d2829a17c8af6680854a3e99215016c08202e405701080062758fea0158b0a050805a07a80822aa85fe470808e621408301088fa22780be48d800607a833e20f89d60548fee4d48fea418849e4fc91a25758a3248b8e0a02085b217e83c62f791c1020c042227800607a833e5c089d61c3872207e854a0d38332485821646c405b010800627593fa0a482961c7870e1d28aea152922e0f78d6e470843e02b4057010800620f89d641893fa012804e3828e163868aaa48b93f21dd87420a4404f01283d6010800620f89d616c87421d1860207a922e2aa93f2575404b01088fa22780be48d8b8e48e89d648740472a29305010c04e01180422e489d6016921601291aa00188460208e5660b81f2478805617c8549015c9d601540830118042275804a46a8aaa0208aaa01189d6)) (q (ReplayFast.packedGroup 6 0x181de20f920208590fe300900628e8aea54091fa5f699920228e0a61694662bd893648b805e39083c647885fe16c91c21d098ba2c2404f01088fa22780be48d803a46a89da00181de20f801a4888152480804a671898629891a24709842575897a1458c3a46c922e347804e4858f2a57d8215013c04e01088fa22780be48d815200e91aa27680060778a626108de60dc8cde6b58fa62259ab62f18bba2b980ea2d9404f010889e00e91aa2768006077883e29895d648b815261091b267191a2006922248099ae101985a4858af63ca8c01006c04200e91aa006804e47c8e9a001404f010801a268889e00e91aa48089da00187fa20f812a47e84aa48b804e489807e02b8c6a48540af25983c901fc0422278006006812a00e91aa01e89a2054987e063855a060404f01088fa22780be48d89da001883e00689a204a84aa48b803a46a87fa201807a077815201299e22988de65059a02605921608b8e6e45188ce3c291ca0b6987e382922a47486aa2bd9495006c9da010889e468920200e91aa006807e485835a46c80ca0dc91f20d0899a0b6804e47e896e2bf800627191d213a808f1c98112102816d01fc01a0b6804222788fa02f923648091a201391fa25b880600e91aa054807e47c8006276883e077808e28d8a3a4898de6505981668095d639b91464728f0a48b8e3648a80ce14091e22a68cda1c890464228fde42f886276e408f01088fa22780be48d800601f91f200682da0138806468803a46a8152480808e47083a632395a228880865509ada48a91ca47491e23d298961c680a34e2908e411408f01088fa22780be48d89da01f91f200682da01391fa468803a46a92020128c4601b850e1889d9648990f22989896451922901fc04223e889e02f9236468920200e91aa006835646c80ca03f82da01391fa25b815200182163a1900a4708fde01b822605d91ca13286e20ec9ce5006c04223e889e02f923601391fa468803a46a815200189da077801a152885612b8e862aa9216470807e46c984266a8a1200f808e40885fe478903619985c64748bca48b408f3f78b4a020c042227803a46a89da077920225b903619991d20bf821901fc04223e889e02f923601391fa0018152276801a15288562aa803a46a84ae4858a3a3a191c248091a225b831608590fe4028f0a3f79e3608991c9006c042227803a46a800627681de48091a201391fa25b8152015819a46c80ca00692160168216489900a1b48a6208b8fde4708062461405b28e8f5643f401b2278a562bf899a1c28019015c03a46a89da07790b666b82d5013c03a46a8006010882a571403b013854a2df8056013854a2759456015804223e889e02f9236001883e275803a07c840e47e806a01c91a231991c1013c05601088fa22780be48d800620f89d6054970200e806201691a2019806a47091fa3a18b3e3be951e02c922265c91d248591e24728cca18092263798bf25eb981248a87ce3828a9a630906a013405b01589d60168aaa5ad805601089d60168aaa001812a20f803a0189d6e558405b01088fa22780be48d805600189d6054803a0188856557880647e80724708bf232596ee3449a09015c04222788fa02f923600189da015805a469962647f803a01c91c6020854a369807e479408301088fa22780be48d8006276805601691a658991fe00e80724718c9601880e5016c05601088fa22780be48d89da001803a019806a471903e47f4057490804223e889e02f9236001803a01591a6019806a47191fe18091e60f987b5015d2421ff924201088fa22780be48d800618986be152403b01088fa22780be48d8b8e01582da01689d6001808228d808e2aa8a42291923247f8eb626387e620a946e4ae803600e91a60c782ee152832e10585ce1318d75023c082016804200189d601580a248c8a3e0c891fe55791a5020c04223e889e02f9236016804a275800601582da020924202892320bd83260c8830e023813e15291a646d91e606983465898da6079924a09f91fe471881e6298c462ba893a47b88ca4758d3a1ce80ae1f086e620840af010889e27592063c28fa23e3923e491971a39f8169028c04201689d601582da29a80ae0cb80b6152831e0c291a602891b502dc04202b832e0168a6a27580560b68fa651f8b8246d899e0c191a502bc05a29a804227580560bc82de15291b63e9947d023c05a275808249080560c891a60c9854a01f85fa471407f275804223e889e02f92360018c96157807e1db842d020c04223e889e02f923601689d6001805618091e602092320c9832215291a636987fd020c05a275804218091e6001805602082f20bb854a469953e1ff4083010832e001813e22280f9016c05a1528b7e015804200189da016854a0c992163379455016c042227805602091a202391e200189da02b9226557880601640af01580824689562023c042001812a276883e0b681f279f878e47082f64858cde168408301088fa22780be48d89da) (ReplayFast.packedGroup 6 0x2aa803647182da0da835646991b625d82164028fde08985fe47f8e5e479403f01088fa22780be48d803a006865e06a8dfa00189d629e8f2600f8bc62f68e764d98b6a01391f66c7958e2b8404f00689d601088fa22780be48d803a19781aa00f8bda4d980063c98dfa29e8bc639d8b6a48c8a963c28e6e0ec91ce00d91c613d98c6010889e00689d648188fa02f9236001803a1978c9247f89663c982da076902638a92ca469924a0189dba0af8fe646d938a67381fd00fc04223e889e02f923600e801a19789d600f8c8648f804e01591f63d18f2e49187064924057013801a275804223e889e02f923600f8c8648f803a1978a7a06a8dfa038963661d404f01088fa22780be48d803a006865e06a8dfa16a867a01289d648180063c982da00f8bc24d9826a46d859640294ce42b8c8648f803647186722c2804e47d98761eb87b23ae404f010889e00689d648188fa02f9236001803a1978c9247f896a0128c46144818a367817e2fe88be469806e21c403f01088fa22780be48d803a006865e06a8dfa16a867a0018f260b689d632491fe29e8036471920639d8f0a1ec91f600f92ca018807a469896e143804e47386fa46d8236165404f19e804223e889e02f923600e801a19780063c982da2758c9247f920676e8fd63f7935242284921e891b607f86d61c591ed00fc01a2758036471803a197800607698c500dc04223e889e02f923600e801a197800627583a600d9076490403701088fa22780be48d803a006865e06a86de275800637e95ea00d81da47985821b085f647d403701088fa22780be48d803a006865e06a86de19e89d6001944a47f8086481961208a82da28d8a6e48c896600d91b62a78596404938a2d6810a3d591f500dc01a275804223e889e02f923600e865e001808606a822a29b923228d96120b686de37e92061b983521c08a5a41686d647d91a649191ce47b8f567428716028401b00e804a01088fa22780be48d920205491aa006922200d91f200f92163d6804e468800627681de015922a37c805e0e9808662191d2020922630c82ae44f900e0859d2646c408301088fa22780be48d803a46a8006017808627681de62181520e9805648a8df2013803e00d801a298822a4f6819a15b8ada03f8cfa1bf8a8211d405f010889e012803a46a800627681de20f803e485803647c804e468832a0069222146920225c8f5a05491c230e805e4898a62575922e3478d9a44f900e3f0821646c9ab219b407f1cb8299017d1c200d862247c405701088fa22780be48d8152480804a01391a200f921600d91f200692221468f5a25c8cc269f913e403821646c803a46a800627681de53d94ce4228a9a0ca90f62d4805647286fa0ec819a0a78a3616a822a37980860b540570ca851a25c8f5a033904624281760a38062296404f0018042227801a488803647c803e4858f5a00e91aa0549202012812a01e89da20f81de013819a46c805601794b679f822e47491c228d8d2613b8c3a278405f015803a46a807a27681de478822e00d91f200e91aa29885f64894057010889e00f921600d91f200e91aa054804e06691b20c6807a27681de04a883e01783c60129202006922225c8f5a61f821279c91fa01591e21c7807e48b8b165758a324898e0a28e885a16c407f1c78f5a3478af63869ca26bd40570128042227801a48889da20f803a46a807a013821279c91fa30d987e00f921600d91f2054819a46c831a077812a3d6920252d9e7e47491c234984ee19c89e244f8a3a40390f648980c65758751013c042227803a46a89da077883e012807a480801a488803e485897200d91f23d6804e46c822a28d8a62117922643c8c3253382ae17d8b0a52d91e1013c03a46a89da01e8192054403f001803a46a815200f819a0d6803601591f100fc00600e91aa276803e31a91a100fc04222788fa02f9236480801a488803a46a89da2d791fa25a81de51491b200d91f2056851a0c480ca03f804e00f98ba474808e0d0822d00fc04222788fa02f923648080ca00d91f20c4801a488851a056896a05491c201b803d013c04222788fa02f923648080ca00d91f20c4801a488851a056803a46a8152018808600fc4823f5935212485be09591ca48a867a1a183b233e857247a403701088fa22780be48d801a488803a46a8152480804a2768006077804e4898c3200f8b5e0dc8c6a2958afe75d91fa08b91a261091c225a806e00d91b2145811a03282e205d8fd63f99352450825a2148a962d0922900fc042227801a488804a013922630c803a46a89da00181de20f815248092163d3807e610819a66a8a0a2848a5e1e0803600f808647e91a227389464708d1a14588b217f913e47894f6020407f010889e013922600692223d3920225c803a46a89da00181de46c8a9e01f8a3628290fe46888120ba8b5a43a935209680c203481c6472407f00e91aa2768006077807e468836a677407f010889e013922600692223d3803a46a89da)))) (q (q (q (ReplayFast.packedGroup 6 0x275920a56196fe0108d622c58e3a32e8c4a20e804a28d8a3201587ca3c0949e3bc9492041870e1d7927e39e92960219276396804d021c006000803a275928e773808317f926d017c002001803a27584f2136924e18e9275015c00e001800200e970222689d64828b1656196fe20e8e3a28d8d623128d863c28f823da92c234192d628e8a4237292a649594720f6928e015927e1dc8f0639e8e8a37584ca0179276142924e26594c1017c43a1b1847200140570018002226803a275920a1d0805649d863a49384f204482fe194934d015c006000889a00e89d648295865bf8d622c58e3a32e84da375942a39e86923c1875e4a5404b00e89d6010804a003803a5c089d60108d863e08f6a3c28d060018002226803a275920a56196fe0108d622c58e3a32e8c4a2e292d64b08dca2a6805611f87723c18e7a3a28dd65b684ca45d917a45c94ce43d91523628b5a5a18d460b691221ee90e21b08e1e17a9285015c0060009586372889a00e89d648296fe3588b1638e8c4a49f805e49384f25358dd60bf8055017c0060009586372889a00e89d648296fe3588b1638e8c4a01e805e49583b611b8a1901ec002001803a275927e13984da7aa948a49d405f5358dd60bd805739e80923c1404b001800200e970222689d648295865bf8d622c58e3a32e87ca3c0949e3bc9dd21c3875e39e84464a5927e01292c2017927610d863e41f8fc2015924e2679b7a5cb9c42495810e49782de0a4405f001800200e89d65618cba226920a2c596fe3588e3a1f29dd23c0870e3bc8e7a527875e111929649f804a4b08c4a20e86f208e924e0528056251902226390ae7b487d27d49eaa77384f25c89255015c00200e89d604482920bb82e2495925e5148ac1012c0060009586312803a2758f4e0139276012924e13c82fe04480531948d9d013c4da10d8d9e18f907a44b404b1bc8006000803a27580da15484665d0839a286404300092d900fcf822c487c900ec006561803700080162268db9006c0061579549003c00e00140030008007010889e23e80be48d803a00689d6001865e00d91de00f91f6012923e6f78aaa01391c65958205013c04223e889e02f923600689d600f91f600e865e012923e6f78aaa00d8649012c01a275803e47d8036477804200e865e001804a01491c5012c01a275804e469804223e889e02f92360158b0a13c804a349920625e803e47d803a1978006021944a58c884247f8aaa30f805e48c82fe28e8f4e43f94d622c91b6491913e06783562b3827a53d80c2650405f01088fa22780be48d801a275800600f91f600e865e58c85b62aa405700689d600f91f601088fa22780be48d803a197800601591c60218b3d015c01a275804200f91f600d91de00e865e0018053014923252380a9014c01a275804e4698516010889e481897a00d91de02a801a275804e469803e47d804223e889e02f9236481803a19780063249b1e0d991fe46d806e08580ca5e6404f00689d601088fa22780be48d800600e865e00f91f601491c600d91de52685e2479403f00e801a197800627580564908a7a01791a601e803e073987e08b403f00689d601791a6015924201088fa22780be48d808248c803e3cc8f5a3d2924a48f8f62491403f00689d602092320c0804223e889e02f9236001803a197805e469807a015924232491fe29e8036477920601285de1818be247991c646d804e360803e48f8b0a4028c3653382ad020c01a27580364778082022405f00689d600d91de017808b18191c5017c01a00e865e27580564908a7a00d91de0018086017819e08a81da022405f017808200689d6015924200e865e0568a7a1e6803647780060df9ede022c5de479408301088fa22780be48d801a2758056490803a1978c966c08f0a00180866c480ee46d913e403803d017c08200689d6001803a197803647781ce01792320d0860658480864714083006804223e889e02f923600e865e27580564908a7a0018b8e132850e14691c648f808632594f9017c32a01088fa22780be48d801a001803a19781ce2759206015924232491fe25b8a7a3788036477805e47180863258e6e08a8e760678f0a46d869e0858c020af90fe402935221985de533908647987a26848e2a4928ed61ca88b22c2853648f405f00689d600d81c1015c01a2758036061404f00689d601088fa22780be48d803a197800632291fe48180863239a12756964e28884ca2c291a6473896e033808d00fc01a2758036477804222792061a782e6165403700689d600f8aaa00d91c60ef804223e889e02f923600689d600f8aaa00d91c600e865e06a80066e6804e6c689de01591b61b982862eb8101015c01a275804223e889e02f923600e865e06a80060139b1a29d91fe28d9b9a4738eae48c804a00d91c600f8aaa3109736010889e00689d6481803a197800652681da469812613e82160c59d96402404f00689d601088fa22780be48d803a1979b9a47380063ab9232481803e) (ReplayFast.packedGroup 6 0x140cb0009ed1031c0027bc40bf0008db902ed6e600140b7701800502cdc12001400f0038d0502bc19600140ab0358005029c00205240a30009255027c0024b4409b00380026fd409700092cd024c0024b5408f0038b91022c39a00140870eb8005020c1a2001407b0e8800501cc00249d406f000925d019c00249f405f000924d015c00e200402b00a800500bc02e001404b00092a5011c0024b0403f000929d00cc0020414027000928d008c0060788a5e62d401b0019446661802a660401300194ba601400b0018002003803a5c0889a275958648296fe00f92d2015800a7aa9dc25399bf24b0973a49f9256004924e006925e0089ed21f4959e28f8fea1b293fa31392ce009812e0108bca0cc40230038006000803a275970200f92d2015800a7aa889a56196fe77092c2539973a4958012493801a4978e2e482883a65988fe029915658098563e3802200a81062b58669006c00600089d6539889a48295865bf883a03282162a790064048fba56792a608c80a645592ce1f38cba4314013001800e000803a275970222695865bf803e4b4800a7aa9dc24b094e66fc8e2e482965e61180965da80324b39ed20068382343927631387d2497807a012400b001800200e970200f89d64b4805622695865bf920a017925666292ce34c8cba002924e129984618e84424b09ed249d925e1f480d20ae400b001800200f803a27592d2017925634c8a625c0889a56196fe38b920a20e800a01b92a65e580463ac97fe4b080424978f0a155400b001800200e89d600f92d25c095865bf805e495998a4b385163148d32298805600292c20bf806661480124b588c2646934d019c00200e89d64a1952e1788c124a381e267a4013001800200f803a27592d234c92c20bf970256196fe66292ce32e8a6201581a261492d62b58a9a596936e03080ca49d9cf6497400b0008006003803e00e89d64b4805e4958d32298970222695865bf8e2e482883a3e98afe559837258e97ce4a385e25609dea068985200280122b999c21f08276166865a090405f001800200e970200f89d64b4805622695865bf8e2e482883a017924e01980724b08da24fd8fa65e592ce7b48cba31485161f4808245a83aa5db8e6a01082ee3048dc6184958261495564b592963c48e7e36797aa44f9176231826d020c00200e89d640c4073000803a2759032001800200e89d6017924e22695865bf920a01580824a994ba08c92ce14593f220e88a638b916a01080725ff9d9a5e78f0a0f1927e34b874e0449439020c7d25d24073001800200e89d6017924e22695865bf8e2e482883a0cf81ee0539c624fc927e7b484e2080405f0018002015803a275889a482958612998464b09ed228f807202690ae3fd820e0b682f617e81321e3928d015c006000889a56196fe00e89d64828056493965e12992ce25c92c1015c00600095865bf803a275897a25d92ce36892c1012c97232e80d22a790ba4528f0a3ba403f000800600f803a5c0889a56196fe275920a4b3804a01085c64a38082009c00200e89d62c58d4e3df8e3a7748ef23a092963c0870e527927e213883a506856227494fe0099cee0f192c24938cee0bf811249d82921358436122404b001800200e970200f89d64b3889a56196fe482804a4a385fe7aa94fe4b08f22015924e11b805d015c00200e89d6015805f1809255015c006000803a275889a48295865bf94fe4b08562506882e56a9ed20d58a3a43f925d012c00200e970200f89d64b3889a482805649b804a3c892c212b933d015c0061589869012c00200e89d64cf8002001803a5c0889a56196fe391803e27592ce482882e12b81e21e99ed24b09c6249b87d228e896649f861656083b64939f5243f90a249793fa0d599aa1b98bca002824a64a8f962b5403f000800600e970222689d648295865bf883a00f8056495804a391852a51c87a64b09ed249b86165b495820ed924d012c006000803a2758056495804a3c7928e17a85fe5609eaa0ed809e569924e66a837249785564b04057000803a27587f60018002561803a27596fe0158a464a988fe2ca40570018002012803a5618c4a22696fe275920a18a9eaa23f83ea7b4805649f8d6a1d8982a14b84c2493810e0bb806a1918155015c006000896a56187d23c78cba31296fe00e89d634b804e65b912e018806a26a924e49d9c660e39285013c002001958632e89d63628d8e25c896a13992c24a98a4e7aa404b000803a275804a4958006000889a00e89d6482833e56196fe20e804e05387f5013c006000803a2848a1656196fe275860218a928e7aa83ea057404b0008006226803a275920a3c7958632e8c4a5bf81d65de985a49f8d2e01788b244b804a28d8a5629792c27b489721f4942e0189dea4a18dce18597a67aa9dce49d404b762800500fc00600e970222695865bf89d64828042012897225e896a0008d6200e8e3a27592c249392a63e0911600f9b7a04191b9012c006000803a5c0889a)) (q (ReplayFast.packedGroup 6 0x5609662008802900bc9d600b8009007c9d6002801e56b8037188809d007c9d62279e8a026809632e8c520028512012896a007899e0118f5a367913e40390f600d80ea01b4037002831a117859628e867a1a986ae1a7809e01c80925608dde020808616a401f275889e7a2809a32e8c5200285120078aea2bf893e01180ee50c806d007c83a006887e275889e7a2809a32e8c52002851225194c204380661c9801e00cc04600bd42600ac5ee009401f3d68302014401b22789d67a2800a20e809a346893a24c89423538d623058d6a02580420198c523cb804e44f90b243d85ee0099566078804628c897228d8a5e117804a01b87d27d480ee01740130268016275861e002400f20e8e2e29883d9001c006023803a275800a031800259c883a00495ae265809e0038626028401300180c659c809a02f803a275800a023804a00a801a03a806e007802e0258cba313896a0048d9e44f900e00c80720228e0100cc9d61a980d216582620c682e62a58656011402f00e89d600180c6000889e006800a02380f25068d4e0279db6018401f00a803a275800200180c659c800a023802e025941a007806613497c601c402f0008006031803a2758032002401b00a800200180c600e89d6002801a00b809600cc50613b8072019813602e402f00e89d6002800603180a2000889e00b808d006c03a275800a00180c60288002227808e006809600bc10200b401b00e89d6002802a028804a02680be313896a00d804600b803a0008afe275800a00180c659c80a200f808e20e8e2e5398a520068a323c2973200c81c900fc0020b6830a0bc806e04c80aa060401b02680be32e8d9e533908a539808e00e8e2e275800200180c65d4806623e800a006894235880ba01080721ca87a21aa98023e2809100dc09a02f896a3138cba00e89d60028a3e0c98f5a5358d9e024913e43d86262b7809e182806e041958100ac03a275800223e800a24c802a028801a00bc626027402b00e89d600180c600089a20259672002808e00a84ca1418072022959900ac09a02f803a275800603180022678046227805603a806e2a7800a0c6804a26880963138f5a32e894a1f48d9e42e913e030900e02d825e1a79581003cc822978891002c00a00f400702680062758035001c11e4c3800a026801600180de016808e000883a7a2809600f804a00396ca5099452009802a0b682fa0c481d601b80ae088402b25e8012023802a0278e2e5398a861ac8dc601d402b00285f600f4013002803e0238f0a3d499a6027400f002809a00580de0128c4e1f4803e146897a0008afe023883a028831e01a81d206c8a360278e2e5398a320038f0a3cb8f465cc8e62010809200c8d622c08e260aa8ea659f400f002803e0c7851a25e809a32e8002005808e367801a44f8d6a53d806617c967607b8025001c00a016809a005808e000883a7a28096011803e1468006027800e028801a24c80120128c4e5ed401b002809a539803e005808e0009db617c8025003c00a026800602794e6023801638b804600f832a01680963d69e8a25d800220e815a5b28a6239b83da37180760329bfe45588d2035801a045811a00b802a009837e55f83e215b85de56081061be859a0038ad655c407700296ca00f851a0268cba02387d231380763679102009913e0e0871e3f0911e0a483e203e4007002804600f832a01680963d6851a0269e8a32e8976005808e000883a0568c4a367913e40390f6085806e18980a25b280a6015804a00187d228e80722729c523018c1a35a85a615b958201e8421029d6ca0238c82002803e000809a005808e29788d2018c5f6009405b026941a000808e0058d4e76d815a0168062002803e03f8025018cff22668d4e20e96ca04280e2029405b026941a000808e0058d4e76d883a7a28046009806204380b2012805603980a20168a3628e809e38b83da31d80f9016c00a00f808e033806e01690fe0278f0a66940cf00296ca02687d200f832a25d808e00180721408cd6033975a02481220278c56169958203681fe12f80fb0448065039c00a17c803d02ccd4e20e89925d180f9018c00a00f832a7a28976039812602c80625b280a20838ff63fe8fde4e29c520594127002803e026941a000808e0058d4e76d80263c28f5602799a603f40e7002803e0ca8976000809a0238d4e506801620e8a3603e804a28f8a3a1f480a20278e2e039812231d854e024806601c8a9a10440b3002803e7a2809a506800202380163539db600990fe01b80b203fc5f202840b3002803e0ca8976026941a000808e0058d4e76d802603f80ae012805602c87d201c80ce5bc809204885f602741230238f86669400b002811f2278001001c97e001411b23a8005045c8a6001410b1df8005041c1ae001401f0078005040cc6e00140ff20b800503ed74e00140f731c800503cc40200140ef59a800503ac44200140e74f48005038d37600140df2938005036d5a6001400300080dd035d5ce) (ReplayFast.packedGroup 3 0x6801e2279e8a03d804a002883a2598022188809e38b8db600385ee00981e20fd8a320198aea1c9821a4f28299008c00202680165bf801227580a2006889e002805e03c8035007c9d60028a6200d401b000809a00596fe00489d6028801a2279e8a002883a0258c5232e801e031897a00b80460ca802228d8a5e2724023026801627580022279e8a02596fe00480a200780c625e8cba0028512314802e0118f5a367913e3f0832a20e80220278e2e00385ee00981e228c95d62ba807e0104023026801627580022279e8a5bf8012028801e031802e011809600296d218580ca))) (ReplayFast.packedGroup 2 0xbe22680060009eae0058099000c0020268016275800a00480a2006800e0b6801e011846200d401f003809a00589d6002832a008400f0268016275800200480a25bf800a00c800202680165bf801227580a2)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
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
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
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
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z560:=zl 10 1 [11,8,14,2,42] (by decide)
  have Z561:=zl 10 1 [11,8,14,26,42] (by decide)
  have Z564:=zl 10 1 [8,14,2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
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
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z744:=zu 14 0 [6,30,46] (by decide)
  have Z745:=zl 14 0 [15,12,10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z757:=zu 14 1 [15,10,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z759:=zu 14 1 [15,6,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z763:=zu 14 1 [12,10,46] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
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
  intro h9 h28 h73 h81 h109 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u9 (R u1 (zu 0 0 [1,8] (by decide)) 1) 9)
  have u3 := (R u9 (R u1 (zu 0 0 [2,8] (by decide)) 1) 9)
  have u92 := (R u28 (m.sepC 27 (by decide)) 28)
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
  have u69 := (R u9 (m.shareC 4 1 8 0 (by decide)) 9)
  have u45 := (R u9 (m.shareC 8 0 44 0 (by decide)) 9)
  have u53 := (R u9 (m.shareC 8 0 52 0 (by decide)) 9)
  have u57 := (R u9 (m.shareC 8 0 56 0 (by decide)) 9)
  have u10 := (R u41 (R u9 (R u1 (zu 8 0 [9,0,40] (by decide)) 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 (zu 8 0 [10,0,40] (by decide)) 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 (zu 8 0 [12,0,40] (by decide)) 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 (zu 8 0 [0,24,40] (by decide)) 1) 9) 41)
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34911 := ⟨⟨⟨⟨⟨⟨bk65.1.1.1.1,(zb 13 1 (by decide)),bk65.1.1.1.1,bk65.1.1.1.1⟩,(R (zl 18 1 [19,16,22,26,2] (by decide)) u81 81),(R (zl 33 1 [32,35,37,41,49] (by decide)) u97 97),(zl 50 0 [51,54,58,34,18] (by decide))⟩,⟨⟨(R Z296 u69 69),(zb 49 1 (by decide)),(R Z296 u69 69),(R Z296 u69 69)⟩,(zu 23 0 [21,31,7] (by decide)),bk37.2.2.2.1,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R Z564 u73 73),(R (R (m.outerC [1,37,41] (by decide)) u2 2) u42 42),(R Z564 u73 73),(R Z564 u73 73)⟩,(R u28 (zu 27 0 [26,11,59] (by decide)) 28),bk105.2.1.1.1,(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121)⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 29 1 [25,13,61] (by decide)),(zu 46 1 [47,42,62] (by decide)),(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.1,(zb 21 5 (by decide)),bk65.2.2.2.2.1,bk65.2.2.2.2.1⟩,(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zu 34 1 [38,50,2] (by decide)),(zu 51 0 [50,59,19] (by decide))⟩,⟨⟨Z345,(zb 55 5 (by decide)),Z345,Z345⟩,(zu 23 1 [22,7,55] (by decide)),bk101.2.2.1.2.1,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (m.outerC [1,42,59] (by decide)) u2 2) u43 43),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 28 1 [29,24,12] (by decide)),(zu 43 0 [47,59,11] (by decide)),(zu 58 1 [62,42,26] (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 30 0 [26,22,14] (by decide)),(zu 47 0 [46,43,15] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 31 0 (by decide)),Z174,Z174⟩,(zu 22 0 [20,30,6] (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z401,(zb 62 0 (by decide)),Z401,Z401⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 0 [35,47,7] (by decide)),(R (zl 54 1 [52,50,62,38,22] (by decide)) u117 117)⟩,⟨⟨Z722,(R (R (m.outerC [2,22,42] (by decide)) u3 3) u43 43),Z722,Z722⟩,(zu 29 0 [28,31,21] (by decide)),(zu 43 1 [47,35,11] (by decide)),(zu 60 1 [61,62,28] (by decide))⟩,⟨(m.sepC 17 (by decide)),(zu 30 1 [28,26,62] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨Z247,(zb 37 4 (by decide)),Z247,Z247⟩,(zl 22 1 [23,18,30,6,54] (by decide)),bk37.1.1.2.2.1,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨(R Z507 u73 73),(R (R (m.outerC [1,19,41] (by decide)) u2 2) u42 42),(R Z507 u73 73),(R Z507 u73 73)⟩,(zu 26 1 [24,10,58] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨Z771,(R (R (m.outerC [2,41,47] (by decide)) u3 3) u42 42),Z771,Z771⟩,(zu 29 1 [28,31,25] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨(R (zl 17 1 [16,21,25,1,49] (by decide)) u81 81),(R (zl 31 1 [30,29,27,15,63] (by decide)) u92 92),bk113.1.1.2.2.1,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1,(zb 13 5 (by decide)),bk65.1.1.2.1,bk65.1.1.2.1⟩,(m.sepC 19 (by decide)),(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),bk113.2.2.1.2.2⟩,⟨⟨Z308,(zb 50 0 (by decide)),Z308,Z308⟩,(zu 23 0 [19,31,55] (by decide)),bk37.2.1.2.1,(R (zl 53 1 [52,55,61,37,21] (by decide)) u117 117)⟩,⟨⟨Z604,(R (R (R (m.outerC [1,41,42] (by decide)) u2 2) u42 42) u43 43),Z604,Z604⟩,(R u28 (zu 27 0 [25,19,11] (by decide)) 28),bk105.2.2.2.2.2,(zu 58 0 [59,62,26] (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2,(zb 25 2 (by decide)),bk65.2.1.1.2,bk65.2.1.1.2⟩,(zl 21 0 [20,23,17,5,53] (by decide)),(R (zl 34 1 [35,32,38,50,2] (by decide)) u97 97),(zu 51 0 [49,55,19] (by decide))⟩,⟨⟨(R Z350 u69 69),(zb 59 2 (by decide)),(R Z350 u69 69),(R Z350 u69 69)⟩,(zu 23 1 [21,31,7] (by decide)),(zu 39 0 [38,35,55] (by decide)),(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z687,(R (R (m.outerC [2,7,42] (by decide)) u3 3) u43 43),Z687,Z687⟩,(zu 28 1 [29,12,60] (by decide)),(zu 43 1 [42,47,59] (by decide)),(R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121)⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zu 30 1 [31,28,26] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zu 63 0 [59,55,31] (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 11 (by decide)),Z178,Z178⟩,(zl 22 0 [23,20,18,6,54] (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z405,(zb 62 4 (by decide)),Z405,Z405⟩,(zu 25 1 [29,9,57] (by decide)),(zu 39 1 [38,35,55] (by decide)),(zl 55 0 [54,53,51,39,23] (by decide))⟩,⟨⟨(R (R Z745 u11 11) u13 13),(R (R (m.outerC [2,26,42] (by decide)) u3 3) u43 43),(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,(zu 29 0 [28,21,61] (by decide)),(zl 43 1 [41,47,35,59,11] (by decide)),(m.sepC 61 (by decide))⟩,⟨(zu 17 0 [21,25,49] (by decide)),(zu 30 1 [22,14,62] (by decide)),(R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u117 117) u121 121),(zu 63 1 [61,55,47] (by decide))⟩⟩,⟨⟨⟨Z267,(zb 38 4 (by decide)),Z267,Z267⟩,(zu 23 0 [22,21,31] (by decide)),(zl 37 0 [39,33,45,53,5] (by decide)),(zu 53 0 [49,61,21] (by decide))⟩,⟨⟨Z544,(R (R (m.outerC [1,22,41] (by decide)) u2 2) u42 42),Z544,Z544⟩,(R (zl 26 1 [27,24,30,10,58] (by decide)) u92 92),(zl 39 1 [37,35,47,55,7] (by decide)),(zu 57 0 [61,49,25] (by decide))⟩,⟨⟨Z775,(R (R (m.outerC [2,41,59] (by decide)) u3 3) u42 42),Z775,Z775⟩,(zu 29 1 [28,25,21] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(zu 18 0 [19,26,50] (by decide)),(zu 33 0 [35,37,49] (by decide)),bk113.2.1.1.1,(zb 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.2.1,(zb 14 3 (by decide)),bk65.1.2.2.1,bk65.1.2.2.1⟩,(zl 19 1 [18,17,23,3,51] (by decide)),(zu 34 1 [35,38,42] (by decide)),bk113.2.2.1.1⟩,⟨⟨Z331,(zb 54 2 (by decide)),Z331,Z331⟩,(zu 23 1 [22,21,31] (by decide)),bk37.2.2.1.2.1,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨Z613,(R (R (m.outerC [1,41,55] (by decide)) u2 2) u42 42),Z613,Z613⟩,(R u28 (zu 27 0 [31,19,59] (by decide)) 28),bk105.2.1.2.2.1,(zu 58 1 [59,62,50] (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zu 46 1 [38,62,14] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 26 0 (by decide)),Z141,Z141⟩,(zu 21 1 [23,5,53] (by decide)),(zu 35 0 [33,43,3] (by decide)),(zu 51 0 [55,59,35] (by decide))⟩,⟨⟨Z374,(m.conC 0 (by decide)),Z374,Z374⟩,(zu 23 1 [19,31,55] (by decide)),(zu 39 0 [38,55,7] (by decide)),(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R (R Z696 u10 10) u13 13),(R (R (m.outerC [2,13,42] (by decide)) u3 3) u43 43),(R (R Z696 u10 10) u13 13),(R (R Z696 u10 10) u13 13)⟩,(zu 28 1 [30,12,60] (by decide)),(zu 43 1 [42,59,11] (by decide)),(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 30 1 [31,26,22] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z182,(zb 35 0 (by decide)),Z182,Z182⟩,(zu 22 1 [23,18,6] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zu 51 1 [55,35,19] (by decide))⟩,⟨⟨Z499,(R (R (m.outerC [1,7,41] (by decide)) u2 2) u42 42),Z499,Z499⟩,(R (zl 25 1 [24,27,29,9,57] (by decide)) u92 92),(zu 39 1 [38,55,7] (by decide)),(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R (R Z750 u11 11) u13 13),(R (R (m.outerC [2,31,42] (by decide)) u3 3) u43 43),(R (R Z750 u11 11) u13 13),(R (R Z750 u11 11) u13 13)⟩,(zu 29 0 [31,25,61] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨(zu 17 1 [19,25,1] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),bk49.1.2.2.2.1,(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨Z288,(zb 45 1 (by decide)),Z288,Z288⟩,(zu 23 0 [22,19,7] (by decide)),bk101.1.2.2.1,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z548,(R (R (m.outerC [1,26,41] (by decide)) u2 2) u42 42),Z548,Z548⟩,(R u28 (zu 27 0 [26,25,19] (by decide)) 28),bk105.1.1.2.2.1,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z779,(R (R (m.outerC [2,42,49] (by decide)) u3 3) u43 43),Z779,Z779⟩,(zu 29 1 [31,25,21] (by decide)),(R (zl 45 1 [44,47,37,61,13] (by decide)) u109 109),(zu 62 1 [63,58,46] (by decide))⟩,⟨(zu 18 1 [19,22,50] (by decide)),(zu 33 1 [35,37,1] (by decide)),(m.sepC 50 (by decide)),(zb 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z87,(zb 19 2 (by decide)),Z87,Z87⟩,(m.sepC 20 (by decide)),(zu 34 1 [35,42,2] (by decide)),(zu 51 0 [50,55,59] (by decide))⟩,⟨⟨Z335,(zb 55 2 (by decide)),Z335,Z335⟩,(zu 23 1 [22,19,7] (by decide)),bk101.2.2.2.2.1,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (m.outerC [1,42,47] (by decide)) u2 2) u43 43),(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R (zl 28 0 [29,30,24,20,12] (by decide)) u13 13) u25 25),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 58 1 [59,50,26] (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 30 0 [28,26,14] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109),(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 26 5 (by decide)),Z161,Z161⟩,(zl 21 1 [20,23,29,5,53] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(zu 51 1 [50,55,35] (by decide))⟩,⟨⟨Z378,(zb 61 2 (by decide)),Z378,Z378⟩,(zl 23 1 [22,19,31,7,55] (by decide)),(zu 39 0 [37,47,55] (by decide)),(R (zl 54 1 [55,52,50,62,38] (by decide)) u117 117)⟩,⟨⟨Z717,(R (R (m.outerC [2,19,42] (by decide)) u3 3) u43 43),Z717,Z717⟩,(zl 28 1 [29,30,24,20,60] (by decide)),(zu 43 1 [41,35,59] (by decide)),(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zu 30 1 [31,22,62] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zu 63 1 [62,59,47] (by decide))⟩⟩,⟨⟨⟨Z186,(zb 35 4 (by decide)),Z186,Z186⟩,(zu 22 1 [30,6,54] (by decide)),bk37.1.2.1.2,(m.sepC 53 (by decide))⟩,⟨⟨Z503,(R (R (m.outerC [1,13,41] (by decide)) u2 2) u42 42),Z503,Z503⟩,(R (R (zl 26 0 [24,30,18,10,58] (by decide)) u11 11) u25 25),(zu 39 1 [37,47,55] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z758,(R (R (m.outerC [2,37,42] (by decide)) u3 3) u43 43),Z758,Z758⟩,(zu 29 0 [25,21,13] (by decide)),(zu 45 1 [47,41,61] (by decide)),(zu 61 1 [63,53,45] (by decide))⟩,⟨(zu 17 1 [21,25,49] (by decide)),(zu 31 1 [29,15,63] (by decide)),bk49.1.1.2.2.1,(zl 63 1 [62,61,55,47,31] (by decide))⟩⟩,⟨⟨⟨Z292,(zb 47 3 (by decide)),Z292,Z292⟩,(zu 23 0 [22,7,55] (by decide)),bk101.2.1.1.1,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨Z558,(R (R (m.outerC [1,31,41] (by decide)) u2 2) u42 42),Z558,Z558⟩,(R u28 (zu 27 0 [26,31,11] (by decide)) 28),bk105.1.2.2.2.1,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z783,(R (R (m.outerC [2,42,61] (by decide)) u3 3) u43 43),Z783,Z783⟩,(zu 29 1 [31,21,61] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨(zu 18 1 [22,26,2] (by decide)),(zu 33 1 [37,41,49] (by decide)),bk49.2.2.1.2.2,(zb 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(zb 13 2 (by decide)),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,(R (zl 18 1 [19,16,22,26,50] (by decide)) u81 81),(R (zl 33 1 [32,35,37,41,1] (by decide)) u97 97),bk113.2.2.2.2.1⟩,⟨⟨(R Z297 u69 69),(zb 49 3 (by decide)),(R Z297 u69 69),(R Z297 u69 69)⟩,(zu 23 0 [21,31,55] (by decide)),bk37.2.2.2.2.1,(R (zl 53 1 [52,55,49,61,37] (by decide)) u117 117)⟩,⟨⟨Z565,(R (R (m.outerC [1,37,42] (by decide)) u2 2) u43 43),Z565,Z565⟩,(R u28 (zu 27 0 [25,31,19] (by decide)) 28),(zl 41 1 [43,45,33,57,9] (by decide)),(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121)⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zl 29 1 [28,31,25,21,13] (by decide)),(zu 46 1 [47,42,14] (by decide)),(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.2,(zb 22 0 (by decide)),bk65.2.1.2.2.2,bk65.2.1.2.2.2⟩,(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zu 34 1 [42,50,2] (by decide)),(zu 51 0 [50,35,19] (by decide))⟩,⟨⟨Z346,(zb 58 2 (by decide)),Z346,Z346⟩,(zu 23 1 [21,19,31] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(R (zl 54 0 [52,50,62,38,22] (by decide)) u53 53)⟩,⟨⟨Z671,(R (R (m.outerC [1,42,61] (by decide)) u2 2) u43 43),Z671,Z671⟩,(zu 28 1 [29,24,60] (by decide)),(zu 43 0 [35,59,11] (by decide)),(zu 58 1 [50,42,26] (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zu 30 0 [26,22,62] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 31 1 (by decide)),Z175,Z175⟩,(zu 22 0 [30,6,54] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(zu 51 1 [49,55,59] (by decide))⟩,⟨⟨Z402,(m.conC 6 (by decide)),Z402,Z402⟩,(R (R (zl 25 0 [24,29,17,9,57] (by decide)) u10 10) u25 25),(zu 39 0 [35,55,7] (by decide)),(m.sepC 55 (by decide))⟩,⟨⟨Z723,(R (R (m.outerC [2,25,41] (by decide)) u3 3) u42 42),Z723,Z723⟩,(zu 29 0 [28,31,13] (by decide)),(zu 43 1 [47,59,11] (by decide)),(R (R (R (zl 60 1 [61,62,56,52,44] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 17 0 [19,21,25] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩⟩,⟨⟨⟨Z261,(zb 37 5 (by decide)),Z261,Z261⟩,(zl 22 1 [20,18,30,6,54] (by decide)),bk37.1.2.2.2.1,(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨(R Z509 u73 73),(R (R (m.outerC [1,19,42] (by decide)) u2 2) u43 43),(R Z509 u73 73),(R Z509 u73 73)⟩,(zu 26 1 [30,10,58] (by decide)),(zu 39 1 [35,55,7] (by decide)),(m.sepC 57 (by decide))⟩,⟨⟨Z772,(R (R (m.outerC [2,41,49] (by decide)) u3 3) u42 42),Z772,Z772⟩,(zu 29 1 [28,31,21] (by decide)),(zu 45 1 [41,37,61] (by decide)),(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨(m.sepC 18 (by decide)),(R (zl 31 1 [30,27,23,15,63] (by decide)) u92 92),bk113.1.1.2.1,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1,(zb 14 0 (by decide)),bk65.1.1.2.2.1,bk65.1.1.2.2.1⟩,(zl 19 0 [18,17,23,3,51] (by decide)),(m.sepC 34 (by decide)),bk113.2.1.2.2.2⟩,⟨⟨Z309,(zb 50 2 (by decide)),Z309,Z309⟩,(zu 23 0 [19,7,55] (by decide)),bk37.2.1.2.2.1,(R (zl 53 1 [52,49,61,37,21] (by decide)) u117 117)⟩,⟨⟨Z606,(R (R (m.outerC [1,41,47] (by decide)) u2 2) u42 42),Z606,Z606⟩,(R u28 (zu 27 0 [25,19,59] (by decide)) 28),bk105.2.2.1.2.2,(zu 58 0 [59,50,26] (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 30 0 [31,28,14] (by decide)),(zu 46 1 [42,38,62] (by decide)),(zu 63 0 [62,61,47] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1,(zb 25 3 (by decide)),bk65.2.1.2.1,bk65.2.1.2.1⟩,(zl 21 0 [20,23,29,5,53] (by decide)),(R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97),(zu 51 0 [49,59,35] (by decide))⟩,⟨⟨(R Z352 u69 69),(m.conC 8 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,(zu 23 1 [21,31,55] (by decide)),(zu 39 0 [38,35,7] (by decide)),(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R (R (m.outerC [2,11,41] (by decide)) u3 3) u42 42),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,(zu 28 1 [30,24,20] (by decide)),(zu 43 1 [42,47,11] (by decide)),(m.sepC 59 (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 30 1 [31,28,22] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩⟩,⟨⟨⟨Z179,(zb 33 1 (by decide)),Z179,Z179⟩,(zl 22 0 [23,20,30,6,54] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z496,(zb 62 5 (by decide)),Z496,Z496⟩,(zu 25 1 [17,9,57] (by decide)),(zu 39 1 [38,35,7] (by decide)),(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨(R (R Z746 u11 11) u13 13),(R (R (m.outerC [2,28,41] (by decide)) u3 3) u42 42),(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,(zu 29 0 [28,13,61] (by decide)),(m.sepC 45 (by decide)),(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(zl 30 1 [31,28,22,14,62] (by decide)),(m.sepC 49 (by decide)),(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z284,(zb 38 5 (by decide)),Z284,Z284⟩,(zu 23 0 [22,21,7] (by decide)),bk101.1.1.2.2.2,(zu 53 0 [49,37,21] (by decide))⟩,⟨⟨Z545,(R (R (m.outerC [1,22,42] (by decide)) u2 2) u43 43),Z545,Z545⟩,(R (zl 26 1 [27,24,18,10,58] (by decide)) u92 92),bk105.1.1.1.1,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨Z776,(R (R (m.outerC [2,41,61] (by decide)) u3 3) u42 42),Z776,Z776⟩,(zu 29 1 [28,25,13] (by decide)),(R (zl 45 1 [44,47,41,37,61] (by decide)) u109 109),(zu 62 0 [54,46,30] (by decide))⟩,⟨(zu 18 0 [22,26,50] (by decide)),(R (R (R (zl 33 0 [32,37,41,49,1] (by decide)) u2 2) u33 33) u42 42),bk113.1.2.2.2.2,(zb 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.2.2.2,(zb 14 4 (by decide)),bk65.1.2.2.2.2,bk65.1.2.2.2.2⟩,(R (zl 19 1 [18,17,27,3,51] (by decide)) u92 92),(zu 34 1 [35,38,50] (by decide)),bk113.2.1.1.2⟩,⟨⟨Z332,(m.conC 3 (by decide)),Z332,Z332⟩,(zu 23 1 [22,21,7] (by decide)),(zl 38 0 [39,34,46,54,6] (by decide)),(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (m.outerC [1,41,59] (by decide)) u2 2) u42 42),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u28 (zu 27 0 [31,11,59] (by decide)) 28),bk105.2.1.2.1,(zu 58 1 [59,62,42] (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 30 0 [31,22,14] (by decide)),(R (zl 46 1 [47,44,42,38,62] (by decide)) u109 109),(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 26 2 (by decide)),Z158,Z158⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(zu 35 0 [43,51,3] (by decide)),(zu 51 0 [55,59,19] (by decide))⟩,⟨⟨Z375,(m.conC 1 (by decide)),Z375,Z375⟩,(zu 23 1 [19,7,55] (by decide)),(zu 39 0 [37,35,47] (by decide)),(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z702,(R (R (m.outerC [2,14,41] (by decide)) u3 3) u42 42),Z702,Z702⟩,(zu 28 1 [24,20,12] (by decide)),(zu 43 1 [41,47,35] (by decide)),(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 30 1 [31,26,14] (by decide)),(zu 47 1 [45,39,63] (by decide)),(zu 63 1 [62,61,47] (by decide))⟩⟩,⟨⟨⟨Z183,(zb 35 1 (by decide)),Z183,Z183⟩,(zu 22 1 [23,18,54] (by decide)),(m.sepC 37 (by decide)),(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z500,(R (R (m.outerC [1,7,42] (by decide)) u2 2) u43 43),Z500,Z500⟩,(R (zl 25 1 [24,27,17,9,57] (by decide)) u92 92),(zu 39 1 [37,35,47] (by decide)),(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z752,(R (R (m.outerC [2,35,41] (by decide)) u3 3) u42 42),Z752,Z752⟩,(zu 29 0 [31,21,13] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zu 61 1 [60,57,45] (by decide))⟩,⟨(zu 17 1 [19,25,49] (by decide)),(zu 31 1 [30,23,15] (by decide)),bk49.1.2.2.1,(zu 63 1 [59,47,31] (by decide))⟩⟩,⟨⟨⟨Z289,(zb 47 0 (by decide)),Z289,Z289⟩,(zu 23 0 [22,19,55] (by decide)),bk101.1.1.2.2.1,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨Z555,(R (R (m.outerC [1,26,42] (by decide)) u2 2) u43 43),Z555,Z555⟩,(R u28 (zu 27 0 [26,25,11] (by decide)) 28),bk105.1.2.1.1,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z780,(R (R (m.outerC [2,42,50] (by decide)) u3 3) u43 43),Z780,Z780⟩,(zu 29 1 [31,25,13] (by decide)),(R (zl 45 1 [44,41,37,61,13] (by decide)) u109 109),(zu 62 1 [63,54,30] (by decide))⟩,⟨(zu 18 1 [19,26,2] (by decide)),(zu 33 1 [35,41,49] (by decide)),bk49.2.2.2.2.1,(zb 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.2.2.2,(zb 21 1 (by decide)),bk65.2.2.2.2.2,bk65.2.2.2.2.2⟩,(zu 20 0 [21,22,28] (by decide)),(zu 34 1 [35,50,2] (by decide)),(zu 51 0 [50,55,35] (by decide))⟩,⟨⟨Z336,(zb 55 3 (by decide)),Z336,Z336⟩,(zu 23 1 [22,19,55] (by decide)),bk101.2.2.2.2.2,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z647,(R (R (m.outerC [1,42,49] (by decide)) u2 2) u43 43),Z647,Z647⟩,(R (R (zl 28 0 [29,30,24,12,60] (by decide)) u13 13) u25 25),(m.sepC 43 (by decide)),(zu 58 1 [59,42,26] (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 30 0 [28,22,14] (by decide)),(R (zl 46 1 [44,42,38,62,14] (by decide)) u109 109),(zu 63 0 [61,59,55] (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(zb 28 0 (by decide)),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(zl 21 1 [20,17,29,5,53] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(zu 51 1 [50,55,19] (by decide))⟩,⟨⟨Z379,(zb 61 3 (by decide)),Z379,Z379⟩,(zu 24 1 [25,26,28] (by decide)),(zu 39 0 [37,47,7] (by decide)),(R (zl 54 1 [55,52,50,62,22] (by decide)) u117 117)⟩,⟨⟨Z718,(R (R (m.outerC [2,21,41] (by decide)) u3 3) u42 42),Z718,Z718⟩,(zl 28 1 [30,24,20,12,60] (by decide)),(zu 43 1 [41,35,11] (by decide)),(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zu 30 1 [31,14,62] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z187,(zb 35 5 (by decide)),Z187,Z187⟩,(zl 22 1 [23,20,18,30,6] (by decide)),bk37.1.2.2.1,(zu 53 0 [55,49,61] (by decide))⟩,⟨⟨Z504,(R (R (m.outerC [1,13,42] (by decide)) u2 2) u43 43),Z504,Z504⟩,(zu 26 1 [24,30,10] (by decide)),(zu 39 1 [37,47,7] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z759,(R (R (m.outerC [2,38,41] (by decide)) u3 3) u42 42),Z759,Z759⟩,(zu 29 0 [25,21,61] (by decide)),(zu 45 1 [47,41,13] (by decide)),(zu 61 1 [63,53,29] (by decide))⟩,⟨(zu 17 1 [21,1,49] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zl 49 0 [51,53,57,33,17] (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z293,(zb 47 4 (by decide)),Z293,Z293⟩,(zu 23 0 [21,19,31] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨(R Z559 u73 73),(R (R (m.outerC [1,31,42] (by decide)) u2 2) u43 43),(R Z559 u73 73),(R Z559 u73 73)⟩,(R u28 (zu 27 0 [26,31,59] (by decide)) 28),bk105.1.2.2.2.2,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z784,(R (R (m.outerC [2,42,62] (by decide)) u3 3) u43 43),Z784,Z784⟩,(zu 29 1 [31,13,61] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨(zu 18 1 [22,26,50] (by decide)),(zu 33 1 [37,41,1] (by decide)),bk49.2.1.2.2.2,(zb 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.2.2,(zb 13 3 (by decide)),bk65.1.1.2.2.2,bk65.1.1.2.2.2⟩,(R (zl 18 1 [19,16,22,2,50] (by decide)) u81 81),(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),bk113.2.2.2.2.2⟩,⟨⟨(R Z298 u69 69),(zb 49 4 (by decide)),(R Z298 u69 69),(R Z298 u69 69)⟩,(zu 23 0 [21,7,55] (by decide)),bk37.2.2.2.2.2,(R (zl 53 1 [52,55,49,61,21] (by decide)) u117 117)⟩,⟨⟨(R u28 Z582 28),(R (R (m.outerC [1,38,41] (by decide)) u2 2) u42 42),(R u28 Z582 28),(R u28 Z582 28)⟩,(R u28 (zu 27 0 [25,31,11] (by decide)) 28),bk105.2.2.2.2.1,(m.sepC 58 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zl 29 1 [28,31,21,13,61] (by decide)),(zu 46 1 [47,38,62] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1,(zb 22 3 (by decide)),bk65.2.2.1.1,bk65.2.2.1.1⟩,(m.sepC 21 (by decide)),(R (zl 34 1 [35,32,38,42,50] (by decide)) u97 97),(zu 51 0 [49,55,59] (by decide))⟩,⟨⟨(R Z347 u69 69),(m.conC 2 (by decide)),(R Z347 u69 69),(R Z347 u69 69)⟩,(zu 23 1 [21,19,7] (by decide)),(m.sepC 39 (by decide)),(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z685,(R (R (m.outerC [1,42,62] (by decide)) u2 2) u43 43),Z685,Z685⟩,(zu 28 1 [29,20,12] (by decide)),(R (R (zl 43 0 [42,41,47,59,11] (by decide)) u42 42) u43 43),(R (zl 58 1 [59,56,62,50,42] (by decide)) u121 121)⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zu 30 0 [26,14,62] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zu 63 0 [61,47,31] (by decide))⟩⟩,⟨⟨⟨Z176,(zb 31 3 (by decide)),Z176,Z176⟩,(zl 22 0 [23,20,18,30,6] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(zu 51 1 [49,55,35] (by decide))⟩,⟨⟨Z403,(zb 62 2 (by decide)),Z403,Z403⟩,(zu 25 1 [24,17,57] (by decide)),(zu 39 0 [47,55,7] (by decide)),(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨Z724,(R (R (m.outerC [2,25,42] (by decide)) u3 3) u43 43),Z724,Z724⟩,(zu 29 0 [28,31,61] (by decide)),(zu 43 1 [35,59,11] (by decide)),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 17 0 [19,21,49] (by decide)),(zu 30 1 [26,22,62] (by decide)),bk49.1.1.1.1,(zu 63 1 [61,59,47] (by decide))⟩⟩,⟨⟨⟨Z262,(zb 38 0 (by decide)),Z262,Z262⟩,(m.sepC 23 (by decide)),bk37.1.2.2.2.2,(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨(R Z510 u73 73),(R (R (m.outerC [1,21,41] (by decide)) u2 2) u42 42),(R Z510 u73 73),(R Z510 u73 73)⟩,(R (zl 26 1 [27,24,30,18,10] (by decide)) u92 92),(zu 39 1 [47,55,7] (by decide)),(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨Z773,(R (R (m.outerC [2,41,50] (by decide)) u3 3) u42 42),Z773,Z773⟩,(zu 29 1 [28,31,13] (by decide)),(zu 45 1 [41,37,13] (by decide)),(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨(zu 18 0 [19,22,26] (by decide)),(R (zl 31 1 [29,27,23,15,63] (by decide)) u92 92),bk113.1.2.2.2.1,(zb 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.2.2.1,(zb 14 1 (by decide)),bk65.1.2.2.2.1,bk65.1.2.2.2.1⟩,(R (zl 19 1 [18,17,23,27,3] (by decide)) u92 92),(zu 34 0 [35,38,50] (by decide)),bk113.2.1.2.1⟩,⟨⟨Z310,(zb 50 3 (by decide)),Z310,Z310⟩,(zu 23 0 [31,7,55] (by decide)),bk37.2.1.2.2.2,(m.sepC 54 (by decide))⟩,⟨⟨Z609,(R (R (m.outerC [1,41,49] (by decide)) u2 2) u42 42),Z609,Z609⟩,(R u28 (zu 27 0 [25,11,59] (by decide)) 28),bk105.2.1.2.2.2,(zu 58 0 [62,50,26] (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 46 1 [42,38,14] (by decide)),(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.1,(zb 25 4 (by decide)),bk65.2.1.2.2.1,bk65.2.1.2.2.1⟩,(zl 21 0 [23,17,29,5,53] (by decide)),(R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97),(zu 51 0 [49,59,19] (by decide))⟩,⟨⟨Z353,(zb 59 3 (by decide)),Z353,Z353⟩,(zu 23 1 [21,7,55] (by decide)),(zu 39 0 [38,47,55] (by decide)),(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R (R (m.outerC [2,11,42] (by decide)) u3 3) u43 43),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,(zu 28 1 [30,24,12] (by decide)),(zu 43 1 [42,35,59] (by decide)),(R u28 (zu 59 0 [63,43,27] (by decide)) 28)⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 30 1 [31,28,14] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 34 0 (by decide)),Z180,Z180⟩,(zl 22 0 [23,18,30,6,54] (by decide)),bk37.1.1.1.1,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Z497,(R (R (R (m.outerC [1,2,41] (by decide)) u2 2) u3 3) u42 42),Z497,Z497⟩,(R (zl 25 1 [24,27,29,17,9] (by decide)) u92 92),(zu 39 1 [38,47,55] (by decide)),(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R (m.outerC [2,28,42] (by decide)) u3 3) u43 43),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,(zu 29 0 [31,25,21] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨(zu 17 1 [19,21,1] (by decide)),(m.sepC 31 (by decide)),bk49.1.2.1.2.1,(zu 63 1 [61,47,31] (by decide))⟩⟩,⟨⟨⟨Z285,(zb 43 0 (by decide)),Z285,Z285⟩,(zu 23 0 [22,21,55] (by decide)),bk101.1.2.1.1,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z546,(R (R (m.outerC [1,25,41] (by decide)) u2 2) u42 42),Z546,Z546⟩,(R (zl 26 1 [27,30,18,10,58] (by decide)) u92 92),(R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u109 109) u121 121),(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z777,(R (R (m.outerC [2,41,62] (by decide)) u3 3) u42 42),Z777,Z777⟩,(zu 29 1 [28,25,61] (by decide)),(R (zl 45 1 [44,47,41,37,13] (by decide)) u109 109),(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(zu 33 1 [35,37,41] (by decide)),bk113.1.1.1.2,(zb 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.1.1.1,(zb 14 5 (by decide)),bk65.2.1.1.1,bk65.2.1.1.1⟩,(R (zl 19 1 [18,23,27,3,51] (by decide)) u92 92),(zu 34 1 [35,38,2] (by decide)),(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z333,(zb 55 0 (by decide)),Z333,Z333⟩,(zu 23 1 [22,21,55] (by decide)),bk101.2.2.1.2.2,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (m.outerC [1,41,61] (by decide)) u2 2) u42 42),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u28 (zu 27 0 [19,11,59] (by decide)) 28),bk105.2.1.1.2,(zu 58 1 [59,62,26] (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 30 0 [31,22,62] (by decide)),(R (zl 46 1 [47,44,42,38,14] (by decide)) u109 109),(zu 63 0 [62,55,47] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 26 3 (by decide)),Z159,Z159⟩,(zl 21 1 [20,23,17,29,53] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(zu 51 0 [55,35,19] (by decide))⟩,⟨⟨Z376,(zb 61 1 (by decide)),Z376,Z376⟩,(zu 23 1 [31,7,55] (by decide)),(zu 39 0 [37,35,55] (by decide)),(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z713,(R (R (m.outerC [2,14,42] (by decide)) u3 3) u43 43),Z713,Z713⟩,(zu 28 1 [24,20,60] (by decide)),(zu 43 1 [41,47,59] (by decide)),(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 30 1 [31,26,62] (by decide)),(zu 47 1 [45,63,15] (by decide)),(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z184,(zb 35 2 (by decide)),Z184,Z184⟩,(zu 22 1 [23,30,6] (by decide)),bk37.1.1.2.2.2,(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z501,(R (R (m.outerC [1,11,41] (by decide)) u2 2) u42 42),Z501,Z501⟩,(R (zl 25 1 [27,29,17,9,57] (by decide)) u92 92),(zu 39 1 [37,35,55] (by decide)),(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨Z756,(R (R (m.outerC [2,35,42] (by decide)) u3 3) u43 43),Z756,Z756⟩,(zu 29 0 [31,21,61] (by decide)),(R (R (zl 45 0 [44,47,41,61,13] (by decide)) u42 42) u45 45),(zu 61 1 [63,57,53] (by decide))⟩,⟨(zu 17 1 [19,1,49] (by decide)),(zu 31 1 [30,23,63] (by decide)),bk49.2.1.1.2.1,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨Z290,(zb 47 1 (by decide)),Z290,Z290⟩,(zu 23 0 [22,31,7] (by decide)),bk101.1.2.2.2.1,(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨Z556,(R (R (m.outerC [1,28,41] (by decide)) u2 2) u42 42),Z556,Z556⟩,(R u28 (zu 27 0 [26,25,59] (by decide)) 28),bk105.1.2.1.2,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z781,(R (R (m.outerC [2,42,55] (by decide)) u3 3) u43 43),Z781,Z781⟩,(zu 29 1 [31,25,61] (by decide)),(m.sepC 46 (by decide)),(zu 62 1 [63,46,30] (by decide))⟩,⟨(zu 18 1 [19,26,50] (by decide)),(zu 33 1 [35,41,1] (by decide)),bk49.2.2.2.2.2,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.1.2.2,(zb 21 3 (by decide)),bk65.2.2.1.2.2,bk65.2.2.1.2.2⟩,(zu 20 1 [21,22,28] (by decide)),(zu 34 1 [38,42,50] (by decide)),(zu 51 0 [50,55,19] (by decide))⟩,⟨⟨Z343,(m.conC 9 (by decide)),Z343,Z343⟩,(zu 23 1 [22,31,7] (by decide)),bk101.2.1.2.2.2,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (m.outerC [1,42,50] (by decide)) u2 2) u43 43),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,(R (R (zl 28 0 [29,24,20,12,60] (by decide)) u13 13) u25 25),(zu 43 0 [47,35,59] (by decide)),(zu 58 1 [62,50,42] (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 30 0 [28,22,62] (by decide)),(m.sepC 47 (by decide)),(zu 63 0 [61,59,47] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 28 1 (by decide)),Z172,Z172⟩,(zl 21 1 [23,17,29,5,53] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z387,(zb 61 4 (by decide)),Z387,Z387⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 0 [37,55,7] (by decide)),(R (zl 54 1 [55,52,50,38,22] (by decide)) u117 117)⟩,⟨⟨Z719,(R (R (m.outerC [2,21,42] (by decide)) u3 3) u43 43),Z719,Z719⟩,(m.sepC 29 (by decide)),(zu 43 1 [41,59,11] (by decide)),(m.sepC 60 (by decide))⟩,⟨(zl 15 1 [14,13,11,31,47] (by decide)),(zu 30 1 [28,26,22] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨Z192,(zb 37 1 (by decide)),Z192,Z192⟩,(zl 22 1 [23,20,18,6,54] (by decide)),bk37.1.1.1.2,(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨Z505,(R (R (m.outerC [1,14,41] (by decide)) u2 2) u42 42),Z505,Z505⟩,(zu 26 1 [24,18,10] (by decide)),(zu 39 1 [37,55,7] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z761,(R (R (m.outerC [2,38,42] (by decide)) u3 3) u43 43),Z761,Z761⟩,(zu 29 0 [25,13,61] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zu 61 1 [63,45,29] (by decide))⟩,⟨(zu 17 1 [25,1,49] (by decide)),(R (zl 31 1 [30,29,27,23,15] (by decide)) u92 92),bk113.1.1.2.2.2,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R Z294 u69 69),(m.conC 10 (by decide)),(R Z294 u69 69),(R Z294 u69 69)⟩,(zu 23 0 [21,19,7] (by decide)),(m.sepC 38 (by decide)),(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨(R Z560 u73 73),(R (R (m.outerC [1,35,41] (by decide)) u2 2) u42 42),(R Z560 u73 73),(R Z560 u73 73)⟩,(R u28 (zu 27 0 [26,19,11] (by decide)) 28),bk105.1.1.1.2,(zu 57 1 [49,41,25] (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 29 1 [25,21,13] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨(zu 18 1 [22,2,50] (by decide)),(zu 33 1 [37,49,1] (by decide)),bk49.2.1.2.2.1,(zb 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.2.1.1,(zb 13 4 (by decide)),bk65.1.2.1.1,bk65.1.2.1.1⟩,(R (zl 18 1 [16,22,26,2,50] (by decide)) u81 81),(R (zl 33 1 [32,35,41,49,1] (by decide)) u97 97),bk113.2.2.2.1⟩,⟨⟨Z300,(zb 49 5 (by decide)),Z300,Z300⟩,(zu 23 0 [19,31,7] (by decide)),bk37.2.1.1.2,(R (zl 53 1 [52,55,49,37,21] (by decide)) u117 117)⟩,⟨⟨(R (R Z587 u10 10) u11 11),(R (R (m.outerC [1,38,42] (by decide)) u2 2) u43 43),(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,(R u28 (zu 27 0 [25,31,59] (by decide)) 28),bk105.2.2.2.1,(zu 58 0 [59,62,50] (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(m.sepC 30 (by decide)),(zu 46 1 [47,38,14] (by decide)),(zu 63 0 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1,(zb 22 4 (by decide)),bk65.2.2.1.2.1,bk65.2.2.1.2.1⟩,(zl 21 0 [20,23,17,29,53] (by decide)),(R (zl 34 1 [35,32,38,42,2] (by decide)) u97 97),(zu 51 0 [49,55,35] (by decide))⟩,⟨⟨(R Z349 u69 69),(zb 58 3 (by decide)),(R Z349 u69 69),(R Z349 u69 69)⟩,(zu 23 1 [21,19,55] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z686,(R (R (m.outerC [2,7,41] (by decide)) u3 3) u42 42),Z686,Z686⟩,(zu 28 1 [29,20,60] (by decide)),(zu 43 1 [42,47,35] (by decide)),(R (zl 58 1 [59,56,62,42,26] (by decide)) u121 121)⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zu 30 0 [22,14,62] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zu 63 0 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Z177,(zb 31 5 (by decide)),Z177,Z177⟩,(zl 22 0 [23,20,18,30,54] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(zu 51 1 [49,55,19] (by decide))⟩,⟨⟨Z404,(zb 62 3 (by decide)),Z404,Z404⟩,(zu 25 1 [24,9,57] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide))⟩,⟨⟨Z744,(R (R (m.outerC [2,26,41] (by decide)) u3 3) u42 42),Z744,Z744⟩,(zu 29 0 [28,25,13] (by decide)),(zl 43 1 [42,47,35,59,11] (by decide)),(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 17 0 [19,25,49] (by decide)),(zu 30 1 [26,14,62] (by decide)),bk113.1.1.1.1,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z263,(zb 38 3 (by decide)),Z263,Z263⟩,(zu 23 0 [22,21,19] (by decide)),bk37.2.1.1.1,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Z543,(R (R (m.outerC [1,21,42] (by decide)) u2 2) u43 43),Z543,Z543⟩,(R (zl 26 1 [27,24,30,18,58] (by decide)) u92 92),(zl 39 1 [38,35,47,55,7] (by decide)),(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨Z774,(R (R (m.outerC [2,41,55] (by decide)) u3 3) u42 42),Z774,Z774⟩,(zu 29 1 [28,31,61] (by decide)),(zu 45 1 [41,61,13] (by decide)),(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨(zu 18 0 [19,22,50] (by decide)),(m.sepC 33 (by decide)),bk113.1.2.1.2,(zb 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.2,(zb 14 2 (by decide)),bk65.1.2.1.2,bk65.1.2.1.2⟩,(R (zl 19 1 [18,17,23,27,51] (by decide)) u92 92),(R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43),bk113.2.2.1.2.1⟩,⟨⟨Z320,(zb 50 4 (by decide)),Z320,Z320⟩,(zu 23 1 [22,21,19] (by decide)),bk37.2.2.1.1,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (m.outerC [1,41,50] (by decide)) u2 2) u42 42),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 (zu 27 0 [31,19,11] (by decide)) 28),bk105.2.2.1.1,(R (R (zl 58 0 [56,62,50,42,26] (by decide)) u43 43) u57 57)⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 46 1 [42,62,14] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 25 5 (by decide)),Z139,Z139⟩,(zu 21 1 [23,29,53] (by decide)),(m.sepC 35 (by decide)),(zu 51 0 [49,35,19] (by decide))⟩,⟨⟨Z365,(zb 59 5 (by decide)),Z365,Z365⟩,(zu 23 1 [19,31,7] (by decide)),(zu 39 0 [38,47,7] (by decide)),(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R (m.outerC [2,13,41] (by decide)) u3 3) u42 42),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(zu 28 1 [30,24,60] (by decide)),(zu 43 1 [42,35,11] (by decide)),(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 30 1 [31,28,62] (by decide)),(zu 47 1 [46,39,63] (by decide)),(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z181,(zb 34 1 (by decide)),Z181,Z181⟩,(zu 22 1 [23,20,54] (by decide)),bk101.1.1.1.1,(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨Z498,(R (R (R (m.outerC [1,2,42] (by decide)) u2 2) u3 3) u43 43),Z498,Z498⟩,(R (zl 25 1 [24,27,29,17,57] (by decide)) u92 92),(zu 39 1 [38,47,7] (by decide)),(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨(R Z749 u11 11),(R (R (m.outerC [2,31,41] (by decide)) u3 3) u42 42),(R Z749 u11 11),(R Z749 u11 11)⟩,(zu 29 0 [31,25,13] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨(zu 17 1 [19,21,49] (by decide)),(R u28 (zu 31 0 [29,27,23] (by decide)) 28),bk49.1.2.1.1,(zu 63 1 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Z286,(zb 43 1 (by decide)),Z286,Z286⟩,(zu 23 0 [22,19,31] (by decide)),bk101.1.2.1.2,(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨Z547,(R (R (m.outerC [1,25,42] (by decide)) u2 2) u43 43),Z547,Z547⟩,(R u28 (zu 27 0 [26,25,31] (by decide)) 28),bk105.1.1.2.2.2,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z778,(R (R (m.outerC [2,42,47] (by decide)) u3 3) u43 43),Z778,Z778⟩,(zu 29 1 [28,13,61] (by decide)),(R (zl 45 1 [44,47,41,61,13] (by decide)) u109 109),(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨(zu 18 1 [19,22,2] (by decide)),(zu 33 1 [35,37,49] (by decide)),(zl 49 1 [51,53,57,33,17] (by decide)),(zb 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2,(zb 19 0 (by decide)),bk65.1.1.1.2,bk65.1.1.1.2⟩,(R (zl 19 1 [17,23,27,3,51] (by decide)) u92 92),(zu 34 1 [35,42,50] (by decide)),(m.sepC 51 (by decide))⟩,⟨⟨Z334,(zb 55 1 (by decide)),Z334,Z334⟩,(zu 23 1 [22,19,31] (by decide)),bk101.2.2.2.1,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (m.outerC [1,41,62] (by decide)) u2 2) u42 42),(R Z616 u92 92),(R Z616 u92 92)⟩,(zu 28 0 [29,20,60] (by decide)),bk105.2.2.1.2.1,(zu 58 1 [59,50,42] (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 30 0 [31,14,62] (by decide)),(R (zl 46 1 [47,44,42,62,14] (by decide)) u109 109),(zu 63 0 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 26 4 (by decide)),Z160,Z160⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(zu 51 1 [50,55,59] (by decide))⟩,⟨⟨Z377,(m.conC 7 (by decide)),Z377,Z377⟩,(zl 23 1 [22,21,31,7,55] (by decide)),(zu 39 0 [37,35,7] (by decide)),(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z716,(R (R (m.outerC [2,19,41] (by decide)) u3 3) u42 42),Z716,Z716⟩,(zu 28 1 [24,12,60] (by decide)),(zu 43 1 [41,47,11] (by decide)),(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zu 30 1 [31,22,14] (by decide)),(zu 47 1 [39,63,15] (by decide)),(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨Z185,(zb 35 3 (by decide)),Z185,Z185⟩,(zu 22 1 [23,6,54] (by decide)),bk37.1.2.1.1,(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨Z502,(R (R (m.outerC [1,11,42] (by decide)) u2 2) u43 43),Z502,Z502⟩,(m.sepC 26 (by decide)),(zu 39 1 [37,35,7] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨Z757,(R (R (m.outerC [2,37,41] (by decide)) u3 3) u42 42),Z757,Z757⟩,(zu 29 0 [31,13,61] (by decide)),(zu 45 1 [47,41,37] (by decide)),(zu 61 1 [63,57,45] (by decide))⟩,⟨(zu 17 1 [21,25,1] (by decide)),(zu 31 1 [29,23,15] (by decide)),bk49.2.1.1.1,(zl 63 1 [62,61,59,55,31] (by decide))⟩⟩,⟨⟨⟨Z291,(zb 47 2 (by decide)),Z291,Z291⟩,(zu 23 0 [22,31,55] (by decide)),bk101.1.2.2.2.2,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨Z557,(R (R (m.outerC [1,28,42] (by decide)) u2 2) u43 43),Z557,Z557⟩,(R u28 (zu 27 0 [26,31,19] (by decide)) 28),bk105.1.2.2.1,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z782,(R (R (m.outerC [2,42,59] (by decide)) u3 3) u43 43),Z782,Z782⟩,(zu 29 1 [31,21,13] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zu 62 1 [60,54,30] (by decide))⟩,⟨(zu 18 1 [19,2,50] (by decide)),(zu 33 1 [35,49,1] (by decide)),bk49.2.2.2.1,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.2.1,(zb 21 4 (by decide)),bk65.2.2.2.1,bk65.2.2.2.1⟩,(R (R (R (zl 20 1 [21,22,16,4,52] (by decide)) u69 69) u81 81) u117 117),(zu 34 1 [38,42,2] (by decide)),(zu 51 0 [50,59,35] (by decide))⟩,⟨⟨Z344,(zb 55 4 (by decide)),Z344,Z344⟩,(zu 23 1 [22,31,55] (by decide)),bk101.2.2.1.1,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (m.outerC [1,42,55] (by decide)) u2 2) u43 43),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(R (R (zl 28 0 [30,24,20,12,60] (by decide)) u13 13) u25 25),(zu 43 0 [47,35,11] (by decide)),(zu 58 1 [62,50,26] (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 30 0 [28,14,62] (by decide)),(zu 47 0 [46,45,43] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 28 4 (by decide)),Z173,Z173⟩,(m.sepC 22 (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z400,(zb 61 5 (by decide)),Z400,Z400⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 0 [35,47,55] (by decide)),(R (zl 54 1 [55,52,62,38,22] (by decide)) u117 117)⟩,⟨⟨Z720,(R (R (m.outerC [2,22,41] (by decide)) u3 3) u42 42),Z720,Z720⟩,(zu 29 0 [28,31,25] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zu 60 0 [61,62,28] (by decide))⟩,⟨(zl 15 1 [14,13,7,31,47] (by decide)),(zu 30 1 [28,26,14] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z193,(zb 37 3 (by decide)),Z193,Z193⟩,(zl 22 1 [23,20,30,6,54] (by decide)),bk37.1.1.2.1,(zu 53 0 [55,49,21] (by decide))⟩,⟨⟨(R Z506 u73 73),(R (R (m.outerC [1,14,42] (by decide)) u2 2) u43 43),(R Z506 u73 73),(R Z506 u73 73)⟩,(zu 26 1 [24,18,58] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨Z763,(R (R (R (m.outerC [2,41,42] (by decide)) u3 3) u42 42) u43 43),Z763,Z763⟩,(zu 29 0 [21,13,61] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨(R (zl 17 1 [16,19,21,1,49] (by decide)) u81 81),(R (zl 31 1 [30,29,27,23,63] (by decide)) u92 92),bk113.1.2.1.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R Z295 u69 69),(zb 47 5 (by decide)),(R Z295 u69 69),(R Z295 u69 69)⟩,(zu 23 0 [21,19,55] (by decide)),bk37.2.2.1.2.2,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨(R Z561 u73 73),(R (R (m.outerC [1,35,42] (by decide)) u2 2) u43 43),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u28 (zu 27 0 [26,19,59] (by decide)) 28),bk105.1.1.2.1,(R (zl 57 1 [56,59,61,49,41] (by decide)) u121 121)⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 29 1 [25,21,61] (by decide)),(zu 46 1 [47,42,38] (by decide)),(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨(zu 18 1 [26,2,50] (by decide)),(zu 33 1 [41,49,1] (by decide)),bk49.2.2.1.2.1,(zb 13 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
