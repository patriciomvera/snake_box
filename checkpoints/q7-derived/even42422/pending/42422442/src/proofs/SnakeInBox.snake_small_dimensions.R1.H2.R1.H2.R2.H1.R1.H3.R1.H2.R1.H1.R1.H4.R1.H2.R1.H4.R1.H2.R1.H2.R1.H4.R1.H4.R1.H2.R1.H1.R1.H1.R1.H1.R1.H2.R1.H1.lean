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
private def s38746 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 140200551768223) (lf 7986798663)) (node (node (lf 774704907479523460) (lf 3375433) (lf 774704907479523460) (lf 774704907479523460)) (lf 62126769446959) (lf 8560262138234951729288) (lf 132507057823949)) (node (node (lf 153933775577096) (lf 10470064156) (lf 153933775577096) (lf 153933775577096)) (lf 105015777091751) (lf 53331750363153) (lf 136905641205941)) (node (lf 53330676293663) (lf 35738221912093) (lf 139103053652125) (lf 140204578889967))) (node (node (node (lf 13355786375) (lf 3490077) (lf 13355786375) (lf 13355786375)) (lf 101716705222821) (lf 106115288670369) (lf 66528037642343)) (node (node (lf 113811198713999) (lf 3375457) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 7315496973) (lf 62129856897103)) (node (node (lf 7969822190145161576584) (lf 16644079736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 123709085524113) (lf 139654621749478)) (node (lf 106113677910169) (lf 139100906021021) (lf 53332690051161) (lf 70927023808609))) (node (node (node (lf 110510650499207) (lf 3457325) (lf 110510650499207) (lf 110510650499207)) (lf 59926403915789) (lf 15369576645) (lf 136905372803303)) (node (node (lf 82209907429036952849055752) (lf 3309933) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497320616) (lf 6375989319) (lf 140203773452463)) (node (node (lf 88521223348365) (lf 12483346490) (lf 88521223348365) (lf 88521223348365)) (lf 136901614182553) (lf 1777753) (lf 9445854497302812229816)) (node (lf 8265006124671624773784) (lf 35738356244527) (lf 9445746396616225063072) (lf 141304359002353))) (node (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (lf 91277957943850287122137102) (lf 113263121064070) (lf 9150666052579048063144)) (node (node (lf 12147957909) (lf 3539321) (lf 12147957909) (lf 12147957909)) (lf 134702591025317) (lf 16040714383) (lf 141303419117745)) (node (lf 7010483411371519295630) (lf 138001260109995) (lf 1117015867454455960) (lf 141304224653533)) (node (lf 125905692565637) (lf 106115691405487) (lf 15906709733) (lf 141303956250817)))) (node (node (node (node (lf 11074084997) (lf 3490065) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 70922862567473) (lf 16040927463)) (node (node (lf 918828892453707908) (lf 3490121) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672361) (lf 1695949) (lf 132507057627309)) (node (node (lf 1261056276323049480) (lf 11678023726) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 135802505322675) (lf 132505178595529) (lf 16980549813)) (node (lf 35736342732817) (lf 68723570810925) (lf 53332689936415) (lf 9445881521099734106334))) (node (node (node (lf 11208417415) (lf 3440927) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 7121298999747529801888) (lf 66527500754985)) (node (node (lf 113811198828687) (lf 3490145) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 15906513101) (lf 62129856700463)) (node (node (lf 12483526811) (lf 10201645080) (lf 12483526811) (lf 12483526811)) (lf 101717107875993) (lf 8855446076609772716176) (lf 2039929)) (node (lf 123708011454623) (lf 106115557073053) (lf 106390194929471083827036192) (lf 70927023611969))) (node (node (node (lf 84122371432581) (lf 3391797) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125901) (lf 13758931077) (lf 136904835915945)) (node (node (lf 114910844559497) (lf 3441009) (lf 114910844559497) (lf 114910844559497)) (lf 12215287987) (lf 6375989263) (lf 1144046262788341934)) (node (node (lf 8117288054694580748428) (lf 13691306060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414164371881812010) (lf 66526426767385) (lf 2056315)) (node (lf 29140078370853) (lf 35738356211743) (lf 1876069) (lf 141304358969569))) (node (node (node (lf 42334217805837) (lf 3408193) (lf 42334217805837) (lf 42334217805837)) (lf 8781505959783715651726) (lf 57730333745161) (lf 68727060930661)) (node (node (lf 12147925125) (lf 3391869) (lf 12147925125) (lf 12147925125)) (lf 9002839869819446395028) (lf 62127843434569) (lf 9445818464107209818288)) (node (lf 8191210140627843072142) (lf 9224227824150619963546) (lf 68725987057693) (lf 9445872513900345131196)) (node (lf 1026915284316102788) (lf 106115691372703) (lf 16443613413) (lf 9482770506746634698944)))) (node (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 11806492703664705601568) (lf 16577847527)) (node (node (lf 43433863553039) (lf 3490125) (lf 43433863553039) (lf 43433863553039)) (lf 35737416572945) (lf 6241787981) (lf 139104127393965)) (node (node (lf 101715631349909) (lf 12885983296) (lf 101715631349909) (lf 101715631349909)) (lf 7010591510958326464662) (lf 132505178595473) (lf 69827109511271)) (node (lf 53328528744465) (lf 106115557187757) (lf 123710025097375) (lf 9445881518900173848766))) (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 62129454227497)) (node (node (lf 927837191354310790) (lf 3457381) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030833321) (lf 14832738445) (lf 13503584176538181550126)) (node (node (lf 51129505521677) (lf 10604298270) (lf 51129505521677) (lf 51129505521677)) (lf 106115288703129) (lf 1777813) (lf 13872528070710259417176)) (node (lf 106113677893777) (lf 139100905971885) (lf 141302345474209) (lf 70926889525345))) (node (node (node (lf 110511187370117) (lf 3522869) (lf 110511187370117) (lf 110511187370117)) (lf 103915728511117) (lf 1630279) (lf 132506789388457)) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387172460931489828) (lf 14966989007) (lf 111225898279995991999184944)) (node (node (lf 1302559) (lf 15436136550) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 15101272217) (lf 16913490106)) (node (lf 99517413531813) (lf 69823350956063) (lf 7047258149) (lf 141304358772929))) (node (node (node (lf 112709673787525) (lf 3522881) (lf 112709673787525) (lf 112709673787525)) (lf 26941189365801) (lf 99135754527523827993837576) (lf 68727060930605)) (node (node (lf 100615582834823) (lf 3539325) (lf 100615582834823) (lf 100615582834823)) (lf 65425170161703) (lf 62127843434513) (lf 68727597867109)) (node (lf 18144022470673) (lf 35738222026781) (lf 16980386013) (lf 2089087)) (node (lf 56628003282983) (lf 140200686117023) (lf 9003074085041038983332) (lf 3482023)))) (node (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347790445215167578120) (lf 106115691389089) (lf 16577781927)) (node (node (lf 96216999387271) (lf 3539279) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526761) (lf 7315497029) (lf 1135039063399170220)) (node (node (lf 6789122479188201341064) (lf 15033466976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653868811560468630) (lf 132506252353741) (lf 140204444672231)) (node (lf 88521357631633) (lf 103916399665309) (lf 123160269275294) (lf 70927023841393))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 40134926082057) (lf 40134926082057)) (lf 11678351531) (lf 178127595208773) (lf 66528037642313)) (node (node (lf 82209907356971112272592904) (lf 3424615) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751733905) (lf 5436465223) (lf 140203907735759)) (node (node (lf 1279072875734892573) (lf 11678040110) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 136901614280857) (lf 2007237) (lf 141303956054201)) (node (lf 123705863905425) (lf 9298023808194401697964) (lf 8302034753247350751392) (lf 70926621089857))) (node (node (node (lf 110512261177481) (lf 3473719) (lf 110512261177481) (lf 110512261177481)) (lf 8707655931444491223180) (lf 113812943986823) (lf 136905372803273)) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (lf 1387172460931489828) (lf 16040714439) (lf 111225898279994892218925104)) (node (node (lf 10551960982613844549646) (lf 17046749310) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 105015911276699) (lf 136904298930377) (lf 114852675792889672658419772)) (node (lf 125906229469349) (lf 69823216672815) (lf 7852564549) (lf 141304224686305))) (node (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 128107668906121) (lf 59930162339885)) (node (node (lf 100065759912070) (lf 3539327) (lf 100065759912070) (lf 100065759912070)) (lf 170432221601830) (lf 62128917192781) (lf 139104933028069)) (node (lf 35736342749209) (lf 68723570860085) (lf 139103322218653) (lf 115457138711704186097745982)) (node (lf 96218610196615) (lf 140200551866543) (lf 7047274535) (lf 3178761))))) (node (node (node (node (node (lf 1097860) (lf 3408145) (lf 1097860) (lf 1097860)) (lf 100617059360903) (lf 1581121) (lf 7986798631)) (node (node (lf 918820095555379332) (lf 3408201) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695688721) (lf 8560262142083443769480) (lf 132507057823917)) (node (node (lf 1261056276323049480) (lf 10604281886) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 105015777091735) (lf 62127843385361) (lf 16712114357)) (node (lf 18143888220177) (lf 68723839311917) (lf 1135030266232406172) (lf 140204578824415))) (node (node (node (lf 10134610055) (lf 3522845) (lf 10134610055) (lf 10134610055)) (lf 101716705222793) (lf 141300197695665) (lf 62129454243913)) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (lf 97318524493969) (lf 100344827939109294114897932) (lf 62129856897071)) (node (node (lf 7969822190145161560200) (lf 16912515196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 132505178546321) (lf 139654621749430)) (node (lf 123705863954585) (lf 106115557138605) (lf 106390194929471084095537232) (lf 70927023808577))) (node (node (node (lf 92919001325703) (lf 3522861) (lf 92919001325703) (lf 92919001325703)) (lf 90673421238059478307651620) (lf 13490495621) (lf 132506789404873)) (node (node (lf 97317584773263) (lf 3244399) (lf 97317584773263) (lf 97317584773263)) (lf 8855234388183685070992) (lf 7449731143) (lf 131407143362735)) (node (node (lf 121506840682637) (lf 1135009369672351802) (lf 121506840682637) (lf 121506840682637)) (lf 9150449853405433594024) (lf 66526963769417) (lf 9187586568371679461560)) (node (lf 8265006124671624773776) (lf 35738356244511) (lf 843877) (lf 141304359002337))) (node (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (lf 7010555477762724118670) (lf 126457260597382) (lf 9150666052579047833768)) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (lf 6936804533563976614036) (lf 8781650092566125265038) (lf 9445818464107210014928)) (node (lf 8191075032088930599054) (lf 138001260109979) (lf 1810525) (lf 141304224653501)) (node (lf 125906229436549) (lf 106115691405471) (lf 16443580645) (lf 141303956119745)))) (node (node (node (node (lf 13221568645) (lf 3522833) (lf 13221568645) (lf 13221568645)) (lf 819750800968704134) (lf 70922862567457) (lf 16577798375)) (node (node (lf 1171471) (lf 3539273) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 1687756) (lf 139104127590605)) (node (node (lf 1261056276323049480) (lf 12080676916) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 100617327796375) (lf 114912858284177) (lf 16443547829)) (node (lf 53328528777233) (lf 68723570810909) (lf 69825498701855) (lf 9445881521099734106302))) (node (node (node (lf 13355901063) (lf 3473695) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 9445602264933595545776) (lf 57731273269289)) (node (node (lf 927828394321764486) (lf 3514795) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030849681) (lf 14027432077) (lf 69826438291535)) (node (node (lf 12483543195) (lf 1026904286917591064) (lf 12483543195) (lf 12483543195)) (lf 136901614297257) (lf 1810649) (lf 13872528070710259515496)) (node (lf 88521223381137) (lf 139101174472877) (lf 106390194929469984315408416) (lf 70926889590897))) (node (node (node (lf 92918464454789) (lf 3424565) (lf 92918464454789) (lf 92918464454789)) (lf 103915728511141) (lf 125907840311429) (lf 128108608430249)) (node (node (lf 6493974569610265067656) (lf 3457393) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12483723443) (lf 7449731087) (lf 1144045712428351662)) (node (node (lf 8117414157133615939732) (lf 13825523790) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414197357364871227) (lf 1549304248956297240) (lf 69827377979451)) (node (lf 55528357437477) (lf 69823350956087) (lf 7315726437) (lf 141304358969537))) (node (node (node (lf 1206988891270283277) (lf 3440961) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 8781505959783715618958) (lf 99135754527527676485877828) (lf 62129722662989)) (node (node (lf 810733705035423876) (lf 3416479) (lf 810733705035423876) (lf 810733705035423876)) (lf 9002857884217955877012) (lf 44535523123217) (lf 9445818464106941382832)) (node (lf 8191210140077751713934) (lf 1548349) (lf 68725718491165) (lf 9445872513900345000124)) (node (lf 1026919682631049348) (lf 140200686117047) (lf 15906676933) (lf 9482761497348356702400)))) (node (node (node (node (lf 11074183301) (lf 3473689) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 96718788228421268288176160) (lf 16040911047)) (node (node (lf 43433863667727) (lf 3539277) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446953) (lf 7315529805) (lf 1135039063399366860)) (node (node (lf 101715631349897) (lf 13422854216) (lf 101715631349897) (lf 101715631349897)) (lf 9076653869361651925158) (lf 123709085556937) (lf 69827109511223)) (node (lf 53330676293657) (lf 106115557187741) (lf 140202833862815) (lf 9408965512754617893054))) (node (node (node (lf 22541666230281) (lf 3408169) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 9445602263833815416992) (lf 66527500738633)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 15906480269) (lf 140203907735783)) (node (node (lf 51131384602653) (lf 11275386920) (lf 51131384602653) (lf 51131384602653)) (lf 136902151184565) (lf 1810629) (lf 13872528070710125199448)) (node (lf 123705863938193) (lf 139100905971869) (lf 141302345441441) (lf 70926889525313))) (node (node (node (lf 110512261111941) (lf 3359031) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577741) (lf 56630151028807) (lf 136904835899593)) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 169332575797301) (lf 16040730831) (lf 111225344864161882050265136)) (node (node (lf 1288063580436160526) (lf 16107225200) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 103916399583387) (lf 16711885001) (lf 17047707834)) (node (lf 95119098552453) (lf 34638576148511) (lf 7852630117) (lf 141304224751857))) (node (node (node (lf 95118293082253) (lf 3547567) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 99135754527527676485877768) (lf 62129722466349)) (node (node (lf 100615985488007) (lf 3359103) (lf 100615985488007) (lf 100615985488007)) (lf 170428463505446) (lf 53331750395977) (lf 68727597867061)) (node (lf 35736342749213) (lf 68723839311931) (lf 15101304989) (lf 69827243728991)) (node (lf 56628540153895) (lf 105015911309471) (lf 7449944167) (lf 3514795)))) (node (node (node (node (lf 9597689991) (lf 3391773) (lf 9597689991) (lf 9597689991)) (lf 10920940888539839889416) (lf 106115691323553) (lf 15503777959)) (node (node (lf 113809185431687) (lf 3178841) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783085) (lf 5167947789) (lf 1135037413527748780)) (node (node (lf 7969714099905612644488) (lf 15301902436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 123709085556881) (lf 140204444672183)) (node (lf 106113677910173) (lf 139100906021045) (lf 139653010940062) (lf 70927023841377))) (node (node (node (lf 1188972293469110281) (lf 3522857) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 12483657899) (lf 13758963909) (lf 66528037642281)) (node (node (lf 82209907429028706310520840) (lf 3457383) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607913) (lf 6376005711) (lf 140203907735727)) (node (node (lf 1279072875734867980) (lf 1080959577074040878) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 106115288604825) (lf 1613973) (lf 136904835801273)) (node (lf 123708011454617) (lf 9298023808193998979228) (lf 9445746397716005191840) (lf 70926620958785))) (node (node (node (lf 110512261243017) (lf 3506487) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 127007083520135) (lf 136905372803241)) (node (node (lf 10537345173) (lf 3449251) (lf 10537345173) (lf 10537345173)) (lf 103916265447589) (lf 13893165199) (lf 141303419347177)) (node (node (lf 1288081174635470862) (lf 1144037459648036960) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 138001528610995) (lf 123709622395033) (lf 114852675792889672121417788)) (node (lf 125905424130181) (lf 69823216672799) (lf 7852564517) (lf 141304224686273))) (node (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (lf 26941189333009) (lf 8560262142083443769540) (lf 68726792233005)) (node (node (lf 100066162565254) (lf 1097860) (lf 100066162565254) (lf 100066162565254)) (lf 1396180759832092710) (lf 53331750395921) (lf 16980582645)) (node (lf 53328528793625) (lf 35738221977645) (lf 16980353229) (lf 115457138711701987074490430)) (node (lf 127005338443943) (lf 105015642808479) (lf 7986864231) (lf 3326217))))) (node (node (node (node (node (lf 9463472261) (lf 3440913) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 35738356260913) (lf 6912794663)) (node (node (lf 918828891648401540) (lf 3424585) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 8560262142083443753096) (lf 139104396091597)) (node (node (lf 153937533730841) (lf 11275370536) (lf 153937533730841) (lf 153937533730841)) (lf 135802102669463) (lf 62128917192721) (lf 16980549861)) (node (lf 35736342732825) (lf 68723839311901) (lf 1826911) (lf 140204310388927))) (node (node (node (lf 11208351879) (lf 3359007) (lf 11208351879) (lf 11208351879)) (lf 128105521225897) (lf 141300197695649) (lf 62129454243881)) (node (node (lf 113810124955783) (lf 3440993) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 14027432133) (lf 69826572574799)) (node (node (lf 102815008792731) (lf 17046732926) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 132506252353681) (lf 136356019617974)) (node (lf 106113677910161) (lf 106115557138589) (lf 106390194929471084095537184) (lf 70927023743073))) (node (node (node (lf 110511187370119) (lf 3359023) (lf 110511187370119) (lf 110511187370119)) (lf 90673421238059478307651596) (lf 125907571875973) (lf 132506789404841)) (node (node (lf 97317584773257) (lf 3375473) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827497320592) (lf 5302181903) (lf 140203773255855)) (node (node (lf 121508719763613) (lf 12885999680) (lf 121508719763613) (lf 121508719763613)) (lf 9150449853405433495704) (lf 53332287234073) (lf 9445854497302006923448)) (node (lf 8265006124671624741008) (lf 69823350956091) (lf 1892581) (lf 141304359002305))) (node (node (node (lf 42333143965709) (lf 3350935) (lf 42333143965709) (lf 42333143965709)) (lf 8781505959783715651750) (lf 126457663250566) (lf 9150666052578913616040)) (node (node (lf 10537312389) (lf 3195259) (lf 10537312389) (lf 10537312389)) (lf 9002857885867424759972) (lf 1712209) (lf 9445818464107210014896)) (node (lf 8191210140627843104918) (lf 138001260044443) (lf 68725987057741) (lf 141304224522429)) (node (lf 810742502202318980) (lf 140200686117051) (lf 15638241477) (lf 141303419248833)))) (node (node (node (node (lf 10000375941) (lf 3375385) (lf 10000375941) (lf 10000375941)) (lf 1035927981531660455) (lf 11806208975238779502624) (lf 15638257863)) (node (node (lf 25840603766799) (lf 3391821) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446957) (lf 1679437) (lf 139104127590573)) (node (node (lf 101715631349911) (lf 12214894646) (lf 101715631349911) (lf 101715631349911)) (lf 135801968418967) (lf 132506252353743) (lf 1135043461982748852)) (node (lf 53330676293661) (lf 68723570745373) (lf 69825364353055) (lf 9445881521099733975230))) (node (node (node (lf 13356032135) (lf 3490079) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 66528037642341)) (node (node (lf 927837190414786694) (lf 3539297) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766697) (lf 15906480325) (lf 69826438291503)) (node (node (lf 1286173) (lf 1035911486172348440) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 1777861) (lf 13872528070710259515480)) (node (lf 106113677893785) (lf 139101174472861) (lf 123710025179297) (lf 70926889590881))) (node (node (node (lf 110510650499205) (lf 3473717) (lf 110510650499205) (lf 110510650499205)) (lf 97318390243469) (lf 15369543813) (lf 136905372803301)) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12483739827) (lf 100949364644900102929432590) (lf 1974385)) (node (node (lf 8117414155484147122316) (lf 15033483360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1414197357230645290) (lf 15101272265) (lf 207816154382459)) (node (lf 55528894308389) (lf 35738356146207) (lf 7852597349) (lf 141304358904033))) (node (node (node (lf 86321394720901) (lf 3473729) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959233624260750) (lf 99135164195684672269221896) (lf 62129722662957)) (node (node (lf 87421443301511) (lf 3473789) (lf 87421443301511) (lf 87421443301511)) (lf 9002857885867424645268) (lf 62128917192783) (lf 9445818463007429755056)) (node (lf 1318945) (lf 35738222026805) (lf 1567320846489067548) (lf 9335178535360133824700)) (node (lf 1368103) (lf 106115691307167) (lf 15906676901) (lf 3416479)))) (node (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 11806492703664705503264) (lf 16040911015)) (node (node (lf 1216014783430656015) (lf 3359055) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 62125695639569) (lf 5436448781) (lf 1135039063399366828)) (node (node (lf 119309428072601) (lf 13691289676) (lf 119309428072601) (lf 119309428072601)) (lf 9076626847213796245654) (lf 132505178579145) (lf 66528440279095)) (node (lf 53330676293649) (lf 139101174472891) (lf 140202699514015) (lf 2105473))) (node (node (node (lf 40133852274697) (lf 3424553) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 1613893) (lf 66527500738601)) (node (node (lf 26940249612297) (lf 3539301) (lf 26940249612297) (lf 26940249612297)) (lf 132504104607917) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 1279055281669775372) (lf 11543822380) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 101716973658265) (lf 2007261) (lf 141303956283577)) (node (lf 123708011454621) (lf 139100905906333) (lf 141302345375905) (lf 70926889394241))) (node (node (node (lf 92919001391241) (lf 3408183) (lf 92919001391241) (lf 92919001391241)) (lf 6936768500368374268044) (lf 179227241070663) (lf 136904835899561)) (node (node (lf 7674638256168252833928) (lf 3375481) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169332575739940) (lf 14027448463) (lf 111225898279995991998988336)) (node (node (lf 1288081172622204942) (lf 16644096120) (lf 1288081172622204942) (lf 1288081172622204942)) (lf 138001394393259) (lf 14564270233) (lf 2072701)) (node (lf 125905692598437) (lf 69823216705583) (lf 7315693637) (lf 141304224751841))) (node (node (node (lf 112710479126669) (lf 3293509) (lf 112710479126669) (lf 112710479126669)) (lf 26941189365777) (lf 99135754527527676485861384) (lf 68726792429645)) (node (node (lf 86871620378758) (lf 3383707) (lf 86871620378758) (lf 86871620378758)) (lf 1396180759832092710) (lf 62127843418185) (lf 66528306044981)) (node (lf 53328528793629) (lf 33539064504365) (lf 139103322218701) (lf 69827243728959)) (node (lf 56628540203047) (lf 140200551866551) (lf 7986815079) (lf 3547567)))) (node (node (node (node (lf 10134560903) (lf 3440925) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929608) (lf 106115557105825) (lf 9076870068535266164902)) (node (node (lf 96217938927759) (lf 3195229) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 7315628109) (lf 1957999)) (node (node (lf 7969822190145161576596) (lf 15436120166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 132505178579089) (lf 136905775440055)) (node (lf 123705863954589) (lf 103916399599773) (lf 139652943691934) (lf 70927023841345))) (node (node (node (lf 84122371432583) (lf 3391789) (lf 84122371432583) (lf 84122371432583)) (lf 12483674283) (lf 125907840344261) (lf 62129453998121)) (node (node (lf 82209907429036952849072140) (lf 3506535) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 7449747535) (lf 132507191861423)) (node (node (lf 10478164998020239958028) (lf 12080693300) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 136902151184553) (lf 2007189) (lf 9445854497302812360920)) (node (lf 123708011454609) (lf 1564735) (lf 9445746397716005126304) (lf 70926084087873))) (node (node (node (lf 7379454317793767399558) (lf 3522871) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8707709974640019669132) (lf 127007486173319) (lf 132506789159081)) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (lf 134702859493557) (lf 16040845519) (lf 141303419347121)) (node (node (lf 87421577519247) (lf 98966515908636) (lf 87421577519247) (lf 87421577519247)) (lf 138001528610971) (lf 136904298930329) (lf 114852675792886373586534460)) (node (lf 99517413499013) (lf 69823216607263) (lf 6778560549) (lf 141304224555201))) (node (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (lf 62125695688745) (lf 7969930299079227113608) (lf 13429788191944442740780)) (node (node (lf 1253401) (lf 9664757776) (lf 1253401) (lf 1253401)) (lf 1396180759832092710) (lf 62127843418129) (lf 139104933028021)) (node (lf 35736342749201) (lf 35738221977629) (lf 14832738461) (lf 141304358953183)) (node (lf 100616656707719) (lf 140200551833775) (lf 7449927751) (lf 3244301))))) (node (node (node (node (node (lf 10000343173) (lf 3457297) (lf 10000343173) (lf 10000343173)) (lf 127005338427527) (lf 70922862583869) (lf 108203214782563847118569510)) (node (node (lf 918828892453732493) (lf 3457353) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941055115281) (lf 647245) (lf 139104396091565)) (node (node (lf 153937533673480) (lf 11543805996) (lf 153937533673480) (lf 153937533673480)) (lf 105015642841239) (lf 123709085573321) (lf 139104664461493)) (node (lf 53328528777241) (lf 33538661785629) (lf 69825498701903) (lf 140203773386943))) (node (node (node (lf 13355835527) (lf 3408159) (lf 13355835527) (lf 13355835527)) (lf 6789194545579406164104) (lf 141300197630113) (lf 66527500755017)) (node (node (lf 113811198697607) (lf 3473761) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 14832771277) (lf 69826572574767)) (node (node (lf 10604478619) (lf 9664774160) (lf 10604478619) (lf 10604478619)) (lf 136902151184567) (lf 8855446076609906933904) (lf 139654554501302)) (node (lf 123705863954577) (lf 139101174472885) (lf 106390194929471084095471648) (lf 70927023743041))) (node (node (node (lf 110512261111943) (lf 3375413) (lf 110512261111943) (lf 110512261111943)) (lf 90673421238059478307602444) (lf 15369609413) (lf 136904835915977)) (node (node (lf 114909770817673) (lf 3408241) (lf 114909770817673) (lf 114909770817673)) (lf 102816619602099) (lf 7449862223) (lf 1144046262788341966)) (node (node (lf 6936696433977169445004) (lf 13422870600) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150449853405299277976) (lf 66526963769369) (lf 9445854496202495295672)) (node (lf 1351717) (lf 35738356211759) (lf 1884388) (lf 141304358969585))) (node (node (node (lf 42334217707533) (lf 3375425) (lf 42334217707533) (lf 42334217707533)) (lf 8781442908838841073806) (lf 1646665) (lf 1941613)) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (lf 9002857885867424759956) (lf 53331750412361) (lf 8892402629997261095088)) (node (lf 8191210140627843104910) (lf 9224227824150620029082) (lf 53332555702301) (lf 9445872513900345131228)) (node (lf 1026919682631073957) (lf 106115691372719) (lf 15638241445) (lf 9482770506747171700928)))) (node (node (node (node (lf 11074117765) (lf 3408153) (lf 11074117765) (lf 11074117765)) (lf 1035927981128999046) (lf 11806492703664705601584) (lf 15638257831)) (node (node (lf 43432789811215) (lf 3457357) (lf 43432789811215) (lf 43432789811215)) (lf 62125695672337) (lf 5436448837) (lf 130307497500845)) (node (node (lf 88520954912905) (lf 12483330106) (lf 88520954912905) (lf 88520954912905)) (lf 135802505322647) (lf 123709085573265) (lf 2023543)) (node (lf 35736342700049) (lf 106115557187765) (lf 140202833862863) (lf 9445881521099197104318))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 62129454227529)) (node (node (lf 927837191354318991) (lf 3391845) (lf 927837191354318991) (lf 927837191354318991)) (lf 97318390276241) (lf 15906611405) (lf 61029808201775)) (node (node (lf 33537319477261) (lf 10470080540) (lf 33537319477261) (lf 33537319477261)) (lf 106115288703145) (lf 2007257) (lf 13872496543863466164312)) (node (lf 123705863938201) (lf 103915996946589) (lf 141302345490593) (lf 70926889590849))) (node (node (node (lf 92919001325701) (lf 3506485) (lf 92919001325701) (lf 92919001325701)) (lf 130304007577765) (lf 1026932878649892996) (lf 132506789388489)) (node (node (lf 7674638247921714299016) (lf 3506545) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328817643556) (lf 14027448519) (lf 111225898279995991999184976)) (node (node (lf 8117414157133615890572) (lf 15301918820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1414197357364863018) (lf 16711950553) (lf 140204713140411)) (node (lf 55528894341157) (lf 69823350956079) (lf 7047258181) (lf 141304358904001))) (node (node (node (lf 95117487743109) (lf 3506497) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 99135754491495030974873608) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 53331750412305) (lf 2007157)) (node (lf 18144022470681) (lf 35738222026797) (lf 15101305037) (lf 9445872510601273245884)) (node (lf 30239724216359) (lf 140200686117039) (lf 15369543845) (lf 3449251)))) (node (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 11806492703664571285536) (lf 16577781959)) (node (node (lf 87420906365063) (lf 3457359) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 6241755205) (lf 1080994217999302828)) (node (node (lf 119309428007049) (lf 13825507406) (lf 119309428007049) (lf 119309428007049)) (lf 9076653869361651826838) (lf 114912724066449) (lf 69826975162423)) (node (lf 88521357631641) (lf 103916399665325) (lf 139653010940110) (lf 70927023841401))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 40134926016521) (lf 40134926016521)) (lf 102816082665643) (lf 55530505183301) (lf 57731139051561)) (node (node (lf 82208726765350394861289480) (lf 3359079) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132503030833297) (lf 1695823) (lf 132507192058031)) (node (node (lf 1279072873855819788) (lf 819750798686076974) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 136901614280873) (lf 1810581) (lf 141303956185273)) (node (lf 106113677861009) (lf 7084401006900703232156) (lf 9445746397716005191888) (lf 70926621089889))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486564) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 86321931657349) (lf 3408249) (lf 86321931657349) (lf 86321931657349)) (lf 1387172460931489828) (lf 14966972615) (lf 111225898279995991730552880)) (node (node (lf 1288081174635479071) (lf 16912531580) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 138001394393243) (lf 16711884953) (lf 114852675792889672658419804)) (node (lf 99517145063557) (lf 34638307647519) (lf 7315693605) (lf 141304224751809))) (node (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 119311039013001) (lf 68726792429613)) (node (node (lf 100066162573463) (lf 3506559) (lf 100066162573463) (lf 100066162573463)) (lf 170432221659191) (lf 44535388905489) (lf 68727329300533)) (node (lf 18144022437905) (lf 33539064504349) (lf 123709890863261) (lf 69826438225983)) (node (lf 100617059377319) (lf 105015911243935) (lf 7047274567) (lf 3383707)))) (node (node (node (node (lf 11208302727) (lf 3473693) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331913224) (lf 141300197728417) (lf 1908841)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849709) (lf 6241755149) (lf 69826572574823)) (node (node (lf 7969822186296669536392) (lf 16107208816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 132506252353737) (lf 140204310323383)) (node (lf 88521357598865) (lf 139100906021037) (lf 1843297) (lf 70927023808625))) (node (node (node (lf 92918464454791) (lf 3440941) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 112713432342661) (lf 66527500509225)) (node (node (lf 82209907429036952849072136) (lf 3539303) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 5436465167) (lf 140203773452495)) (node (node (lf 88521223397525) (lf 12214911030) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184537) (lf 1098999269854576788) (lf 9445854497302812360888)) (node (lf 7084274890716363292816) (lf 35738356244535) (lf 9445746397715736690848) (lf 141304359002361))) (node (node (node (lf 7379454317793767399556) (lf 3359035) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8707709976289488437388) (lf 126457663258823) (lf 136904835670185)) (node (node (lf 10268876933) (lf 3506553) (lf 10268876933) (lf 10268876933)) (lf 101716973625493) (lf 14966972559) (lf 141303419314353)) (node (node (lf 122606218076311) (lf 138550545711156) (lf 122606218076311) (lf 122606218076311)) (lf 102816351084699) (lf 136903761928345) (lf 141304224768245)) (node (lf 125906229502117) (lf 106115691405495) (lf 107598678076773038304034852) (lf 141303956250849))) (node (node (node (lf 112711552966797) (lf 3342663) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 48930482233353) (lf 10201628696) (lf 48930482233353) (lf 48930482233353)) (lf 135802102669491) (lf 62128917192777) (lf 16712114405)) (node (lf 53328528793617) (lf 68723839311925) (lf 16980353181) (lf 141304358887647)) (node (lf 127005875314855) (lf 140200551833759) (lf 7449927719) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p38746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164c2df4b678db229fc2d34b6593be02fa5b1ca3105f52d86289850709152d7e30386d7145622da5aec21d16b7181c41888f5116d2d6600780ce96af263c0604b558a262d4e2bb85c096a3142c28b848a969f143c28d848a907f20d441f8246969b0464298812096970fb41354b498d061b9a5a3c59509c52d162b985b89687165436284e2968306945894b3f866e07441184b3d834e034a59dc7cb0e8d2ce638c861c966f237453e86d6966b27ec4234b3381e22bf21efc3df05952cc603a89cc965f0afc28e80d4965b01dc59644ad8a2e12cc25680cf004e11fa596c2b313992cae04c82a7147a12ac0694b29854207e41174b2791c21cca517c341145d2c963ca86ec96471c043a34b218c061cc258fc077055e033a58cca4916312c7615e822e963704143f7c7ef10212c662848482962f142c2414a298aae28a240dc7db0dd91fb63f6881a962b26dc2d44b13857e2c4628880d2961f1c0c3a14b0d8d1212d2585c341023d2c2606680d5055602c2583c9ab082d28762bb8a1c960b1bec29f4b0393d2105a577caef026d2c064df873295ff183c1134afd87ce0c5a57dc8af0bbd2be635e86ea95ef1f5c37c874695eb1c7430e4af383a608aa56ec2b9067606dc56e823095e31f6434d4aef90462bb64db85aa95d70554412c5a90ccb209447a88a08cc719942e2866295d323ac4634ae783ba0062572c7e50b7d2b8e285847c95c327ec46248d591aa214e47a88529493190c5244adf877a10b256ec00f146520fe46d883e95b706c45194ad1854a2b4256cc7f310592b5e3e686ca95ab034c25580ca95a70a8c568c1f9045523863fa88e0959f15e43b74acd81360ae4565c1bd0a1e034a564c9bf0e552b1e232847e958b2a4c08249b58d0a26d2410c7f310412b0e15e86ec958301c40dc851b01a92afe0fb8226957b035c00c4abb875a053a55cc715020a2ade3988ab5902a22ac46f4ab3890a2ac632586570b8d2abe0388aad8a362aae0de8aa985720352553c37d0269211642288189543143c0dc8aa0954b20a442bc8db10ad2a8e28781bd154302840694a9f8fe6202254ec2ed05d22a6e1c782cc91c7234436b487991c621e254cc06d14652a5e3998a95946a2322549c9fb10192a4624084cf09092a3e32486550b8d2a363dd8732951719541184a898dae2a1e53e886c950b1b141354a838142033a540c5ab0db229fe4538a7d919a232a53dc32b03fe19241164a7981421b0c2714a77882e26ac09a4a758c8e194c2e34a738132080c017484591ea2112538c3eb062d23e63fa88f894df1174104802e94db1eec1e6841494d706ec192812094d306dc08c4a6394c616a240dc81b026d236627f87b711b21cc42fd86010dae221423548d991b223743f787f11192221c36b85fd08d5299e037801894cb162c2d44a638e62298651a88a494bf1d7439988e914bb23ac46b4a5b872208f252cc23704d11bf637e82ec94af1edc36c4a558662048a529c6d911a31fd44684a5191ea2352527c47d0bca120a526c3a305d9292e23e84850c1a1192524c64f0b8d291e1e487bd082929160828a43826e29064c3880e947f27dc0a94a3d81320a9c0654a3b8e2a1cc251cc5ab146f21bc454c8ab115128d646d88d89467032c26a80d4946310544fac9f510a526ae4d5881a93fb06e44fe4a2f83720482514c0e1145128b62258018945723d44624a298672048a513c5b9144b1f242ce4a238436041c4b5c96b106d288623a86d9110b221450fc8db119128760d9851b0b81286e0ce8a198b2616ea50bc6450ca2171a50ac6410c9a171a509c515087a11fa508c2bb045d283e1f48316941b192c505c47f141314b4241426587c20a6c11b8264940f01e41d78254940b1c2c0ec82ec9407053c0a483a10255280626b84cf0b7127fe076804313fb154408d49fb91ea20924fcc41513ef20944fac8f510cd27ce0bb815493e30f5c0ad49ef8292053c1c9812a93db06341be841113d70b644f4c86913cf23ac42449e58caa1c043a149e383fa0c5a4f0c0bf099a200447a889493bf209447a880093bb146c2b7854f0b81276e05b84bf018127660da814e93af0104026800293ab15bc2a6853e93a71554028848493a3075c0258018939f147421d845b0c86010423f49cd81aa006c06849cb906e272646688dc938f0a4c25e49738d2225ca4e2c28b0182270e1238803107b23ac41e49c183fe08ba4dfc9a111b126f60ff822c93770e9c3ed876a937320e4444c8ab111126de3fa88ac936b1acc4d9c7c10dc5201e46688069363206c47588a2935f191435b89ad854a1b9a4d5c8eb10d126a63b787670dc60e6c3598752934f0e9c3ed876e934b087c20a89a3906a268646d886a933f011c23f499d900e2334453499b8b4a12ec2d54999857e25da4cbc18d082d2656435841693271f642e04991817e11bc4c7c885131b236c402498b91b620d24c4c803130f23ac40d497f870225fa4c2c97d0b55217e47a885e930723d447948418fe221024c0c22b0c2a1b9a4bfc18900c6091c09a8841119a207a4bec81111b622924bdc8a512f3236c4424977874e1f6c342876f094e25d637686090dd125ce03e81dd0762097a4b8c69104bd25be083896d910e25ae466881292d3099c4b3c26b07c208ea4b2c28d097b1b6425e86d092c70a0435486d692c30abc0e9806f04bd) (ReplayFast.packedGroup 6 0x97a5fdcbfb15a90f7e18b83df0629337e15d8a1714221f9411886eb0dda185466f40158002004c00a822d0902186c23248b19162177a57fcaff04612b7e1b58ade94e703c453949b1936204da68cc08d01792cbe0388b2e9a2f0f9c2144d158a3601c406a4d138fca3332688c66f0db1343e1d28d0d81c6053a685c7e10dd534263f285250b7912b628e8a490959341e40a88ce9a0b2adc0844bed865e2fb2681c97d020934061508cff83f608ba55fc2a1157d26364c6810899fb01940604391872208dc12a4cfb87e2059a4dcc21f137211d267cc6690db133de424873297170abc5c54cf58fb216da679c96d08e533c6117823103f2074c0014cef8372048a676c7c70e4d33ae1168ce98052047a4dec31d1379339e00085c5088a2b1a672c6b30b8d338e03f814e979326ac09c48ad915a2f240854a9395260402670c1fd005d32461588c9099bf17b42e34cdd9026042a66dc1db0be1336630585c699af0eb42c0814e99ab1be42f8486191d62182669c691096933460d78b5294b7096452d825e8e031c0454e4ccf87de1e3a05bc0bf092a02da666ca170dd92c9e593881691e321cc4784ccb8aea1a1425a4b6596ca0552664c575198f1a2c25a4cc58b7e31fc2dd48f78fc21bb2416c82d115623da661c33f0fc228543a24cc1835a036408e4b55836a2d5265fc3f102d132f650b82bb045132ee1f4816899731f942de4cb78e0217c2465c8cb0dad32d6327847a9967153c3a24cb18bfe0872657c3a5036a10a2656c3a5029532ae03a85770366053a654c74f0ed1329e31a8b74994b0ffc0b44ca3808e014c0014ca18a3a2e5264fc139193b0b3c64dc81d1097236c4254c9983c2006264bc6110b8d325633786ce99270bec4fa840e9923285c63d822f03aa074c2e382010005323e530873298bf0cb462f4c8d87961042645c4f7086e2e5e5cb80c099131f7c50a86ec915f1a344574c878f7a0654642c6d909420302641c7c70d761b92640c3a705d931fe253848a98fb26240604c7b942e0ac41184c798f72202263bc7c90f2131d63f8886c98e71a443b44c718fe2207a5abcb5708e531be38585f098db12ac2528018958714745614c6b89de065405e4c69854a1adc633c6e509521baa632c69b0dc5318e1178c61801208a262fc71d0e89317615e86ea983f1ed460f4c5b8402316602a8b1c98af0adc34d4a0783ba281a62ac8eb111a128a5eac00117a9314e052845917c5314615e80d2989f027c5d94c4d8f9e1e2a625c19718392efe35e8bbe989307e4051826a933b26740604c3185f6181c618885897df06045f785a8988f235417b4c45914223142d1849d0d9d310e0508bb298831a7c3674b6b81220a0c2668b6b0dad30fe0768c3d87da028c0b44a5183ea22de303873114a222da479c77b11e61b4261dc8d50e6130e61d18432986f08744dc8472986b1eec3984c3388e2123c2394c31919a22ea617c2bf0dd930b6356877a93931edc36b48cb919627243984a818cde15945404a7f94fe16aa5c6cb8d08e530ae1c18412985303bc08c4c278d961b9a612c28518470e0c20b4c2183960a141234c1f8aca19d45f985aa967f0abc59f4c1d81b204623f8c7f111961b6260dc66d18330dec60bc6d9150e103a605c2a31815305628a85090915304e03780ce982320d410f4c0f8d52258c606c5cb0da9302e04e80ca981320dc10e42d986fa0b625d6c03f1759301e2b385aa980b144428e848a946f28dc20b4c038e6217343964c018c6a2ffe37a873297fb010c027800297f700940014bf9830e15a42d24a5d836e28ca457c3ab04bd222e2ef873314ba22ba3fac7f511152fde2ef884d11632334458498d818220464c6881097eb2f9c08544ad895a1bb25f9c8a7111f128c3f8888e97e31bdc16b4bef8cca05625f6c1d704612fae1e3840c97d3143428c848a97cf25b423a4be5874e10ca5f1c59109c52f8655a872e97bf02a40b44bdd80e6035216cc2d917a204125edc66d12c92f660de82b901a52f5e153809d17652f56244843f158d2f4e16c8bd193ce203a5e7c17306fa105a5e6c023003a034a560c04915812f2e5d88472910f23344434bc98fea205a5e3c0f3141d2f160c7810897871a2412f4bc187da2efe054826a8cbb19740298484902b22ac40a4b538a322d4a5dec5c109a216ea5ddc7a70d4a1b5a5dcc1cd043d2ede141808d017d2ed623985cf08d92ece068800501a52ec64e48886975f20dc10f4bad8096000a5d5c6f716e52ea64b5821e974f01b40664b9f973e087a5cac077172920fe41f821e974b119423d4ba3820210544d0c9a110212e8626f80cc973f25ac0804b9d80a201140014b9b8e56212652e884897330ca407d4b978946200c475888c972b026414e80ce96e71b642ef8b73118d2e4e5c4821e9723008c08d4a1f83920dec16c4835943e20d25c7c16d02352e3644286d6971701cc0654b89909223ac4194b37852e188435084f1166e1caa5c3c9cb043920de4668836970b261c4634b83865a2e0607881208fef1fdc45b860696ff1f442c785be96fb13b43508b5e9457124c36b48f3945623ca5bdc7e50b812de60f983c916c52dde33486f716eb087c2ef883316e723ac4574809879210523f9c809043e1fcc41c4b7181da065c08d48e995d223a25b7c33f0e812db647588e896d728ac44a4b698f92)) (q (ReplayFast.packedGroup 6 0x33ee2c98cfa94331f4450c4d238882348a707c0ef02c1086631282189c1b06ec6e14ba580422e92705c0ef0239382638580e1149b077c5264e078576285c6334e058e121dba701ca8f0e321d12700c0e1023d37fe31b84749bfb1f8450a871d0e7d37ee1d489d89bf315cc4ec4df78fca1ba26c8c56b1b2137d63988dd3952a28aa35dc3ef0d75320e30986b319062bea6d8c7470e8a14e430b847a990714cc6e94b23843a174410a478587de09aa3c0c04508f904fe68e813e86cf15ec6c5425b951e36c209fc6ff088e1a0432687e10be21cf43a38b23067a0c9c0f2872705920ad464188f718ce129c25587810f0a14fc07583a9085e096c09f83670479347637f864d067e34726f9c1bb1bab15bc6ea4df190be211a671c0db19c5368e19d80431b451aee35d826897f325f45fc4def850e087a6f6c2ed05d60c6c1664deb81e2047a6f4c1b90a3600f403a80db17232e440664de793ee055a3fec87d0ff9379603a857d0969378e348876e99cb28546448c670d0233926f0c6fb0edd2c7650b8b1c9bbf06bc2e0814f0f2a0dac20b4ddd8e1214fa6cbca151b2d376e2f084b49b9f10ec6e74dd987661dba6ebc3950ea5304660886d69bab14645bd4dd38b8237462db81a90b391fce3f980c09b9f145452480209b9b10ec2aa804501b606b46e3811b0bc600ac6e5c555008a1202010c485004211ea6e4c4470dfe155c6e3c57d01b614fa671c3a919c5371619f855701b606b46e1c11d003a048a6e0c71d0e8536fe1da876e95132a2420b4dbd8fde04026ddcad70dcd36e62a885190ade06bc06d8b530b7227fc3e6859c9b6f15440d78db581b6048a6d9c3830cee210a1c9c3f10b261e3c2168393075a1d426d8c54f0fc60cf46d7c6ff0e8d36b6325845b091610ec2404d798d1e35e26d5c3c902ad36a61d2814e9b4f1c0c3a34da5845a08bc15681ea9b470aec68f4da18fc20aec19e8c670c22367e3a28d9d8a5e1cfa6cdc1fd063a08b2545c33d15152e061948b809b33010c1174d978fbe1d1a6cacbad142e075406780250455364e31281f10d46087441a8a2b94561b426c8c66f0f5622324c7c98f0181363e4358c8c9b1b07546b84d8b87561dba6c2c5191b0936263a28d878bc61d026c2c2bb0d02344a6c1c6d70bf61cc26c0c681056233324d1c9a3081d2c86590821c966306cc5984d7f901e261c09a4d7d857633326b2c5211ac92c8e1998b22965b146c0de8b2c9af71b642f986d49af307542f84bdd83562f726bbc6630be1294e529821e9aeb0d0411648ed91da1d7209ec385027935ce1a08c9094a7294c41d4d718462007c1144be58fb62f924b5c96b043935be0cc812902d535b60cf809702d135ae37686e70f821b2a693c1ab1a4d02be0a880ae9ad300f40db80d2843307c410c4d6783ca17c247bc64d11ed22b645685a89acb015c0664d638cfe17c25cbc0670ce62e5a6b0c80714fa227a6afc3410e8522d637c88b49abb075463d4d5b87460952110c221199935660ea88ae9aaf00f40db8b2a9aab0eb46aa4c27857e1a042e28a17007e2b0c37387cf0d96309c2128b28964b09bc5924d558b021dba6a9c627114e22944438a3508d6354630087309a9f0eb43b7498f931e11b245fc647117d353654a872a9a971a2415a89749a9306f46a3c7e30b8130760d58c1c93971ccc4e5821e9a8b01dc4e64d438aee34a2696c7e5037a0afc69684b312e935062a78d2a9a5f06c46974d3f8fb226a262dc33518b534f628a8a49136934ee44384749a73025c0cc80cc9a6f235c0e588b89a6b087c2eb86d89697028c5a54d33814600ba698c201005d34be03a8d2d8a3a0afc4e64d2b867a1f8c3a24d2980fe2c32693c0750a3a0af44e64bb188ea2ec45464d258e221cc2691cab100b61202643c52113ae11f245dc0471175315600d801f04cd2bee28f8a4908f515e62bc83b5029923d615e8a170fb21bb2475c7b90db1210e2ef8843048d239e3dc873288db11d42fb846c91cb292424248db9492148c23f48d380ce19e462a48cd832a0a4406048bf8aa611ea45ec553090122ee2a9865f090122d63e98746913f0a5c643486583e608723ffc8650ffd1fee43287fa90eb227c43a487d91a621f2455c8e711c92276473889c90e721cc45a45df90e6177a44ac8731129224e4398892894722ac2514607919a181a266c8cd0999226646d8898917323ac57d489191ea2242303c8bb0c0d22d645f8606916722f430348999172181a2efc8b50bbd225e45985de899b225c266489591321332448c8950999128e44884a29127224c2514a518e2a294200ac007002933c614c8cf0950313e45404c4589f231125b5c4f116d52cde3dc8b3691b3188c46c4c0f8502303a536c18114d9291e0c08a46932f1eec4cb4c5b8c8a316a517c055145d2cce1928b3295bb015456e497f851625fa4ffc1a313fd29ce01e8a729a1306f46844abf86462afa1c8c29b0721332e28c8cca99830cc46604c3f834230fa629c50718a531a63228c6897af06945eb4b41813e2d02551c2a71545284e3278a1295a700fc5694acd807e2b32557c04b155d279619b89e493ab10ec4ea49d38886274a690c0010b8a11142328480933b26742d54d1f8b8e285c100822e9a3b1f843a34c278d02171428e8b2b184d2ba611385e7045d223625186d915d2223268dc3a900fe) (q (ReplayFast.packedGroup 6 0x303660686d69ef31ee43984a5b83a60ab452d4dd18fca28542a78dd10e8a153c24487e50ade37542db8421035233942ce4dd18a9e12243f286110e321b8c2578dd11ba92c5e4eb8b169eef1a943cf86d697771e9c3528c0d1775274e60a89d29adf025c6b7816897df1ea41e88bee9eeb155402884809ee717143058c670d361b9266cceb719b21baa374cc050dd13dc62a9865315213dbe0d9807301a12d9e0c687bd16cd3db61b0835b04d9017e2fa872c80bb017c000805c9ed700044a74f698c4611cc443897911ba23246c140d981b2065c08e4a818f622a0278dc3a51e353d9e2a68f6588f6002c2414f2b832a3caa7b1c56700ca26727b0c3a303ba0bb27afc6b307c90d661ac82cc941f03bc5074ecf835a3b3a7aec7e31eb715cc0da85c0957715fc55d4f598e321cf27abc6fb1eab15c47a84a7184121c7c078832514e13d4e03c8dfa9ea3037c7a7c5510a7d3d36221848092cf006c4b34f4b89ee3d2603380c09e8f0ab40e88afe9e8b1f847a04f4386763b760dd8e6095e70ab4579478989f63b721f2c7890f220f943a84f41867a367a79fc1d3055a0cec0278afe98c30c8c63089c09a030a846804229855a074c1144a119422002465e4f3d83422d3279dc2a104d532fe0d48593197d3ce603180bc9e6f060c0824f3581da02940174f3383463982798c70905d93cbe0cb8c289e5b1a1c158825e9e571eec20a4f298aea03742a884491bb93c9e2a185a89a6703b46994f25900e221c73380c09e472a1c20b4e99910e3a624ecc49b018115de2bb807b13b13c8603e825e9e3f131405f4f1d8242001c08e4f1b8336053a78cc07904bd34865488d209e2f111402880189d5b15d434583a71d593c5632a833d15ed2dae3548b6a9e2716242d44d1982fe346259dc33d16753c462aa8e009e1f064401980be903719fc40d4afd84062bf24d6c6bd135931be0ec8c6e9d770a9475d4f0d86f60b3a6c6c2b11b193c2e2db8f0989ba1b8a783c5730b2216e2782c2b11d953c0e3d48f009cfb39f416a4f018b0e16a277fc65503aa0cf41568d709dfb10f470843e185360f8277dc33d1ae13be62a98a909def1dbc3b687c50ea53bd60798ce09de7132405e47078e0e3762778c3b305d93bbe32a85f09ddb03947234397872e0b32775c9e705a90d5e3c7812906ae10b2774c1891ca93b9e19a82ec9dcb04940b34ee3806e030266ac64d19a93b862b8853e9dbf1eac36c4edd8aca16aa76dc33d0e8d3b66452880503223b5e73780c09dab15cc29f4ed38ad2169a768cb89059d3b3e1d4814e9d9b19fc3ed8ecb8dda134c3724ec98b0e1e842d44ec78d06097a762c7ab0de61cca761c1e100de22ba760c837042d3afe34c85f09d7b034c0d5808887c30f8452c4ebb83f22ba2605c19f18153ae6381853e98ab0e8c11d496792ce315275bc6e90bc21baa75ac6b90dd53ace3df874f0ed53ac615980731465295e31c8a569d5f034c06682b301113ab6383876e9a170afc6854eab81a6033415b80889d3f13e474f4ea9858e0e5c1724a4d8e162932753c3f10f213a961d5842e967b025c59e4ca58b263292751c6bf09c53a8603a8d3894df03c45374e9f907220ec45488d10b56127436c4e9d980a26d274dc58f09c52d6671d84db16b13a6643684169d2f1ed40c98c24989f06946274e958b1e16f2749c54f1b2d32de3268cb6945b01c45164e918b1e38fa747c1930b553a36072801891c7238c41d4e8b83c61c1c2f84e89820a3a1e5e882ce9cbb397420b4e858a8e2c5658a81049d0708ac118832b042132de0f18cb69d0306dc73fc04901a939f65e8810a9303074c34489809cf7079c00c4e798d8602847384c29865230a2306c9d30aaa110c306847c9cef22a44274a658b162994332815694cb1e94532497d820a25f4737420b8fae082a73ac2bf1c3939ce04c82ab019d278e19489e29ce30a8c1354e6f892a127c2d54e6d8aa6121251cc7bb147229b2735c32303fa2ba258acb15102d33262258cc89cd313a435486d29ccf125424d84749ccb23443694e638d1238e2730c55101be048a4bac68712e9397e04580ce9cbb21ac42582ce9cb71ee420a4e59857e1f944ba4e578ade111c25a4e55870a105a729c097034e0332728c0990546033a71cc4490ade12d2058c489019e38e40584e4f80da053a726c54f0faa1702686c3b31a19392e3e086ea9c93110c22b847e88e312e42384e4783a601e400c4e458ade144c2a685c09c87135c26e861c84171bec39f8327067a082a720c26b04da0a6c11d4e3f8ae2153c2db4e3d8572075c57f49c18646270271dc61b0c1a08aa17ac3cb0e260bd271cc1a71a29340668081fb18c1364e13e8d929c6f19d437888b89c6b2d2c61e85930d8d388e2b7851b1c4538ce2a987cb0e36194c19387449c630c8c07c4d35906e29f469a4e2f8aa21bfc3f1833f0a7e17943a34d1d8aae3472716c6530aa62e9270cc03d1c3136a62be8da89c571a8c0f88b5c9c53221c2394e2793f62202712c7470c161d02711c03d0aa217042dc87d10b3a03b404b8b4d08462b52710c1bd0fc6277247bc51d057e1a0447b4e1f807a155422d8517087611f270ec6850fb625d270dc3ef0d8209aa613c51d184d386656a8e1780462d3270ac553067a08bc30d8619090214e43a14b7b8a3e2dea709c32303fa2f1a708c5130041) (ReplayFast.packedGroup 6 0x6741c94d618a0a358246cc54311b1413632d90a49c93190c7244f8987a241327bdc2891ef53dce3088f729a4318847c44967803e259a52bc4ff14ad11162228d209c7b0cbc71e4e2d888238b2671c1ad19c5398e03e8e6286cf1a441b3421984fa08626f4c5511bd134b628c8d2c9b5b011c6d650ab81d242b2834c6512155409e0c59026a06319348344fcb82fe40c27a3c0751f9519f62ea867c9827012c6094d6d81da35b2598c51b1661278e07889e2941f0c945074f45865e3d1a758c1b11d61335633f8cd49e87013c7a14e598cb63d12605c055181528660d48a188d770aa435d4cfb835233ea6f9c5511be51836028860c9acb149472c4b8180862e026acc2ad1ab128be0dc8d648abb15745174b3384062cca85fc489129142f62c58daa94bf18cc33b8a5ea13307e484c4c3788a607cc61b49d3949242f44e98002a17b155460a80450906121422c843b091542ee6028bb29ba314646e84da78fc2155c6d350b9830a04026adc1dd1ab542de5d682269c971ae4725405f80be1cca782ca171e0942d62e585d3151942ce5d68b1ca163194483350af969e395a856c70b03c60bb2630c1ff18c11cb62a3872c85930b241cd82cc99531f046544c8186623202855c2bb1d9942a63d68788a14f03940368018936719fc4d950a39492428a852c3410fa61bec3a350a38916392400150a18f8e380a17dc71307b20bec84fc8d518051cb63d087130e59427632286e70c26185423f80170455392660a8e48a13707ec84cc2990455425e2628f7ea12b151458a5093814a04940b5509181da070a847c5430dea2ec2846c62f08dd413e40588d1100a25e4311904ea11706542d350898cca169a5c9cb9305a92b3e34687d5159d346e15a8d1aa10f010c6b94d3b902618cc69d508585760cec5745083808607f4194822e994f1bd46535081808e2d8283fc58b0b4d41f635c87cf1d6d3d7e3e78f5e9a371a2468d507b896612bc0a450798baa1b4a83bc5d905a941d615d86ea9abb1af48394215842a17e410f49ad8b8a1a0c6ae81d5056226b41948211045541ce3419071853e1b9a608c625182141be409880713b541b631b906b85221fca81dc5c5207541a633f87d30dd9419e15e86e6a0cb1d3c1db50638b2616f2830c6350e5d417e53a855908f5417635c8eb6a0b72a3c1a0823096930adc5a4505984de087a82bc2bd0d6a41563ef86eaa0a722c447650519aa616aa827c46f0bfa1b5a826c7a903021052825c6a105261ef436b4baf909a09bc5d74f878c7e1cba2fac813102e20dc47087310bea3e1a1fac71b062e0c541fa82caa0930abc0f5447188e211d2823c84905a941163409043857a3332456c1930a8a1ef4456504194c216a281fc68115853e363108f8c9edf0acc7b7503d910e261c23a8497026d40ee21e8ba4a073203c4f39037859e176c169503586460c42819c1c7059d40c62c4808f02a940be6de80be893f04d424f8138a05b0dfc3d98416a05718042394a69807a29a2814c7bb0a860f4441250278ace019409b502583e6402a811c9e71ff52d8e1e3827f16c540862c78726904b162c0c0882502ad407e1ba901d83920b3a80dc2b3146540661508ae8a02f21ac42b8fb89be308d40e783491be20b3a80ac2071a65404e1928310a0231a0c2f8500f857e35a2806c27b2005402e38a82f8a01300e47d5500782f640162a38104a00700dc10e4b618a9a2d8452750018f8e1d125b2c08f052a00dc5b24ba395c23e5244ac89502a92e6e0fc8099175a00ba460c29100662e8a3bdc71305ee216c42e8ad911f2056c265877a90eb0dfc3798b9b05a519f624c84390cfa21d446049e9882e27a41694895912a20ba7ffc04509053ff640988371f513fee37a8f9e9ff3072c10f4ff7867a1f2c2184ff58f6e1cca7e5c1b119ad28fe1e6827f011a28fc7e54f999f3210527f9c19f02c53fc607981fd06213fbe0ec82e89fdb233c36b4feb870204d27f4c1a505722b527f3c88710263eaa7f2c54502093f3e09b8fcf1f710166558805908fd3f8e2a38fc88a531acc50b861c8a4f14a424485269fc31c546044fdf83221edc27c8033052a3f764be898c9fb71c3c7c54fd98c4a0a544324fd791a221727eac06515df159c57743e387c605a27e9c66f0de61eac6a6cd4d0db13f462b380651362169a7e7c85710393f3619f81bb0aba047279cc28f1e712bae2c484e715d53f2e1b6840c9f932adc0834ae597d22b927e3c03102013f1640981009f8702341ee817f02a536f66de8804970f2e1c3984fc1817e3efe262846f0bba087a7dec3bd1f771c4c17b4fb985e6180c17b4fb792de11ca7dac813020d3ece3138f7e9f6313bc13d80911e1d2b1656281549f5f162c0ab4fad820625b46ff4fab8a92041a7d4c1f10c5608727d3c581029932164038a7d19093e961498a469f470afc3744fa1840e1adc30e4f9f839a0b527cec17915272a4c0ab49f993f2055a728c03f1ca13e6e40483c91f3321bc7cbcad91f2b055c26481529f2700c410f498f8b5639bc24b898e98133e2c0f98c0910b13e46464885705ed3e3e2448916983319cc60c4f8d8a8e1edc55c4f8b83e60be27c4c79f1a493e1e301821a9f0b1f9428685be9efb1af47be4f83840e2d2a7c0c4eb006e11ca7bfc0350a9211ca609c2af18253df615487e51d6d3dee318866d0da5)))) (q (q (ReplayFast.packedGroup 6 0x6cc498812b129a392c4ac8e8912ae22b4759874f12aa1dac3b687c10cce254c149863b218a12f427c90bf12953a260d9894d033204ac1b5806d1d2e0dfc49a893d03ba0bac00c835f018a281a725c3d11f5d22b63ca87a90ed61d3c4ac42598a82096449980390206205c4db880f130e204c44388fb218603f42cf84670a5614bc2988561115a0dac1c0837d070a0dc449a893d12ae25040ee82ed0e721dac6f0874f0d221a1c4ac894912a61e947378a44915b127c09c8949217e15a44a5895709ce11cc26084530b5222b44a887a912a6190474e895884b303f42cf84670a6214b42b08541091a24bc12c89570ad20e143da8139103a208c42589b7219616ac2798948891b2eb447d806d214e391c4e881c7126a24f41bd8e8884b3155c494854f129a064c2a989470a6214b42a08a8f11f612344a48259124e01c45d689d1003224f40e3837d1d1109662a7894d0aa6251c54786fb0a82155c494848d217e252c2738949032614ac01a90db102620344078817100e217c4c389b71c96254c3e982591e062562725c7bd052e16a4520c4c9017d096647d86850ede1d9c1b587490e9e04d4868894100c224d41a681d3056208cc12c448d8326123427985671a06122c2d587bd0f52254c4ac8e4b124e409c52090da9c97301415e8e4a9db71f5c76d50db8a8a00d408150d789f613cc49389d7128d38160c385450206204c4078887130e399c09b4beb84e62faa689c4370cea223a255c005002201844a484890ade12ac03e84b300e2252c49a892721ae292c4a38d131006261c09a836b07020e344a289570fba3812689c4eb00c2436c4da826f051e0a2c49989531a26251286dc4eb000a01844ed8037006a02f44998929011e0cd479989309497153452550d9a18600dc3f950d782da060c0c48929128a0cc473050c38c5618dc86150d58392407c167894106d60e2409289570afe052a851c331074a048c29782ec9dc70cec15d8230936b0a1c771498d91f6003c008806103222634497807b00f2252449a84fb136a251c01a85450206204c406880710a60304137828704ea0a2c4998939128a08ac1188abf03da07ec19e893f12a2402c4aa49b59292122c0c890a31522171c2a085530a5e17c44aa867f12ae340c854498d832201844da8947148a00d42808545217e122c4a58101131a12ac259881304de1bb440387950172132458a49b5832223ec0088061182a12142a0852f0a5604144078817130e26dc09a8137204e0dac2b490bf0916252c4ab8ac7096613bc4da876f12b21e547804a458a8a061c2b38a448cc31534283848508fa14fc5248ab114ea115c3858660938723ec07489c302da063c0c881770306434c4a2894d126224bc030807b001e0e942b98949029604946f686ef0e16253c21b8842938700d440f881311f603a408190d10a8215242a2892f12aa253438185730a7e11244a48f4b00ce270a869c8fb02da063c0c88183128a253449785731a1d32f647d80e90b86254465e8841048e018403390bf0916112400c803100a6251c31990d2997b09d4147828b1272254c4a281fb065e32f2869c8871082201c47d824700ce018c85f848b129624bc2be84eb1efe131405f816d031e343c4a250d180c604d2867c569219b3f2c49781971261432e001844900e22eb44e88019127a071c0ed82d721931bdc4a750c786d60e140a7892ea18b000c36c8d7b0c62430e4a885c51ed543060018049096e122c224807101be00640e3816d033e06dc0dc81ab126225144a6892f0b1205544158829104e29f44258987215a12d42f6894f218224d434881dd12ae24f41c28bf0a183199c25b848b070204e42b489570d0a254c31787bd12c942b62b1857b027241161c28956993f000c25b848b00e2171c226808b208a24a402480df019a28b40b681b70356071c0f081e30bda25144978935127a12d41c08563193d411626484bf0996022c4a88453000612dc24580710b8e1134822894d0ade38e466486670bd21a044ab89530c46430485685410a9214fc4aa80e9000e388449e80cd019e25140b6826f205a2a1c36950c18116000c25b848b00e200c401c80cd019e24cc0d382a31262024c49c50ad88e6221c4bc88131192040c369816d04de2eca822c951000615148228031000e012c852893302da064c0c3862b17662514497826f057e3d1c4a989570f622e32822c545000601c406680cf02da411401c893305720af44a289530f7a2c52822c54512a2171c0818813102e221c4db84730b5218ac3118795126641144a950a5800600c4025810312663a16409862b1c5138d62e38b511c5937c63dd8e849b4f06a471a4d958562365252fc6f114bd30de3158c3696cb0cc46d349ad8ca226b21bac3751be1140e2818b64a0db07348364a39830228e26b9cbfd1ae533963ef8ce49763150c5d84ca7839a329a3bdc3db0ef520963d48824915b13fc45645f58c5217d27e8c4fb1fa1321627e8c849ec7062c7b14f2589ee3c9276cc4fb1db1260632289808163146c0584e2b8c4a38aa69ac6311a692e5e1478b96895b0104256489f89f2227a16cc18505b14276029909c947f05f451f48c1831e230282bc52520ad412e276904a97df162c5f74fdf8a8e3f7a5acc4cf16b138563238e149c4706ec7114db18aa636c209fc5c5027d36e62448db88727) (ReplayFast.packedGroup 6 0x14642b7892b2222395c8718071001e08e45c48003090e12aa11cc5c50806285c6668c6f0be21b8c15283bb0a5e1b2c11c85b70b261e0c3c3812706d224f44938939126228fc4a04ac38d02111c5618c3b127a24cc4a689570f6a4074425886b184a06540c68927125e14746f24c3b80061a0422385c50e16078c65b91150be2187c499894d12a2255c4aa89470f6a150c8868929063e24fc38a8c3b1f15443674b89a120112b0e0018681088e285c0ed8ac318de17c437789e9927a25344ab89270f6a0a2c0ca89e89257292449543b7876e122c342910d0a3224bc871800299a3154466851119cae000c03d892ea21b122c2bd8685076e4434888892f1bb2079c49e8935129e24cc0e78003050a4074224807b01ca213425a8019106e3054018821f2186251a888c57b0d0a17142238003125e376403d84b50a3a30545c4c93d126a24cc4a88927128e0a140e4901d006e08565c48214a21b253424586850af60edc66d892f1bb2171c634864500062b0c2248f6b00f612d460a893d126a24e44938947039e0654167884f1096205443590db17d624a4194893e9bb31c246ec50e192da2ed2495c5c50a3e153488643b7929624ac888848b076e000a64dc05708f926a621d85550a7d0ede1db857b0d0a11247b585c71352326c61bc51d160701c425a49a9889215ec342870901d21dbc29f82db1352251c49a8933129a139c14281cb031a2c0c49481170032018403890d9124d2c0e2bd8709089203a429f80fd04b2158402e8c6d21c126a6384857b0d0a145452489a8876f15ec342812d08061c143b78767186e0edc3a7893d126a24cc4a68959050a06343d48b03203930de0018705088e17142bd86851d1603a40f19121149214fc18f8541022e28b449a8933124e25444a3893f129a0a1401b84ef186d44863828e8b01d232dc524911f8ac214fa88aca49088217c2888c92b0916000c66d857b0d0a11247b58a170b8e2b0c64d83352221326e49a892700c6326a888ca170e120cdc07489a90a7e30542b04cdb8d0a111c382865119b6000a495c94b222224ac24580030a32121c2558e3892574444201848b1256445488f80032242122a88fc571088e1c1488f80031ea20d1a88ac0032222122c88a892b2243146471c8f6b00c2326e49e8935124e073c0c48c9b059d447e28c84471cae000c0078cd4a23b445c88c511b8df643da88ccd7f0201445e4938035128d445628c84470e0a395c32880032227003c2f8492ba222122c28c8571025a100c88a9113125a0d1c56186450ca224aa496c1b90aa21702495c92b0b8624b2889c40301fa444c1a351158ae21bec6f082d91c7e1d9c1db81a70e9e1672889c51920854446342848aa21f0ce43a3510d88822e92885c5c508ca348a884c0e70299348e2aa8d22a20f048c08f822d034607fc07d51058faa1d1a773c1d11dcd440e0d58b8aa20319d437b88b89eb31bec7ac50ff8f921c9a87ec2b9046137fe01c8dfea1f71ec453f8cf8a1eb012487a50f98fae1bec1b34cf98f6233e287bc54f0ade14fa87ac33f0aae037c879c1b7024543c60ed8e4c94ab037452a50ef81ba078c5164f218d223c82876c0e9089201c44e8419b829e05340cd812a97a72f4c08550eb809608c264dcc9b026943a6225868f03c2326429e85f097e30eac4b8437986f22fc2873c84905a5439628e8e7e957b01ec55e4993806e37fa2bac5751325438e03d8e38a1c31c0c50a84490d0a1f4c2bd8e8b1352171a4c0c2b11301437e15e80d5809603523a2c7c90e360cac3a24cc98a36332264cc07d0896326286ec07d0d1e078412f50c986720bb2819c513149518e63dc86390e61407e3d78ee89d73153c74ec0e91d713a2628c8e629c9b037c02780189c970134242443f887e013423e448d8092398216cc5711c9909662a0848d125e09644ab838505b2018409a8b1b10390b66246892f04b2255c1c2852b0a6214b447d854105b224cc0828813101e1fbc53e898710d6127c09c8949217e15a4725894b129a12d42a6854f0cce251c4aa90c30f5e30944e389351cc6254a16cc8fb175a274400c893d038e076c86482d884b3123449785310a5a23ec2a0825912662eb4082880f130e279c744813500c2274400c903312793a261c0837d126a24f403789d084b31234497852f0a6214b447d80fd0a82100c1098105101e261c744893500de3a744a4849f06d60df41b8893d1282077417582ed00320b1c4eb8345128e153c12c894c9d3b23ec037852b0a5a1a4472584b49d13150408287ef10d6203c4c3848d125e14ac29682850702105c24f81351292018472584b50d0a254c3dc87bd12aa153c4a64e4b891a24bc28d8b51129a09644a348ad8d1642bc25a894d0a3a1ef44a9448d8a5614bc298852d11f61504036848d1266041440788170fde279c470886b115a25342a6854f0366251c4aa8149029e430c72589571a1a0ed41d0893d126a43540954e4b8f5e1ccc61286f3126a0ebc49e48ad891a24cc082881314fa20344fd87ef10d63a2440b89b7101e279c47d806d115a255c74b87b5126a105c137829304f2254c49c8c051a5225242458565014216ac86b80ce915b22b41da83b3074224d449e901f128122b647d806d029a053c0cc89310256392c4568959082e1d3c149876b0f82254a744c8fb00da0dac0a6814f0332)) (q (ReplayFast.packedGroup 6 0x24b23b1c56f21ee1a2c6f087671d72039483242dd851a3c8c4b2424380a6145c736409d9296122c11c895312aa000c14687b908921d8c06f809d124e090c4a7866d0c5a25944648a7d109621b420b816d032a06244a6892f0ade01ec7a8814f0dde0b741dcc2d31279090e278800301be11243dc84030b8a254465e8a7d10da105c0b68195031205f44a6892f126215bc03d81491ea2053c092870b0e0a0ee204ec00301be11243dc828d00e2012400c81c71d32253c2e3866d0c5a259446488c714fa262c4258857107a21b41678243081e24f411983bd066a0c7c499893f042e0f241e58cb703da24c44ac89390d8202741364e998006037c2248071009200640e385c514be0da42f68951127a24cc8578621059e25344268a7d20951d8e4a5848b000611244aa823912a61ee414689290ec6249c0c7841710de205408081050062445c2a38e97a06625323b1c929000611244aa89530f720a340388e97129e19b4316896514fa21b420b840f02da06140c98179125e2534498857d01ca05240a7851b024a37944a08695078a1d8c83189589d2f000c0388929089225543dc828d080617144a8862104820d1c07481e3003200c44eb894709d215242298f688483112414690ed0096076c49e90a7125e061420b886d10de21ac53e88211096259409a8241059d326e21d85171935363e2b78f50999b18b437a8d4c997b1a8431086d6996f07bc1e382f288971a042258cb6993f085480e4bc98f5e1c4443a49a1882e26840824ba9978a204c40388871713425c05f4b019602103a564c28b02fa103252fc04921dd1b2e0ca8e991f01133646b89e720390b6e0c68bc9132d08e64a5848704721e5449a894900061124266894f0d9624cc14281cb05b615bc3ef87d90f9a25544ab89590de218d44c6894713da24a47a8870d063e24fc1e587131592103a4f6c039175240224c6c94b090e252428c8285000611244e98a4b125200c44eb821f124e20dc0c7878790da309216dc285000611243ca894d05b6255c3e987c10d0a15ec4aa89590776251c2a18787127e263449e901d137f2124600498d8e1203a418f911e8f0f0f2c389840f137e300a1ddc00313a614545248929096a01c4002898d124d0b6e0e5800308921e541dd892913a6251c16d89550e6a155c19687c70672371c49f8959127a24bc1e586f713d90b6e31b800301be072c14284490de2150c5468a5f11ba235c51a85630ad220dc4f3886b125e087c80e8c2500f600c449e816d05b62af2365c94f000611243ca87870a3215bc3ef87d90f9a1b2c4aa895712b2251c3788633171224f438682d31ea2214449488e10a921cca5c4c94700060cd418e90ed125224fc88b85490e263f223c3c00308921e544a68b8912ae1f4c2bd89550f0e251c2a18633187624f437a8cf705a530ee384833501d2447a5c4c7951712255419b834106561f1c49e8929127e256437b82d30326212c6c74b89800611243788787128e150c3198a5f0e6615a446f88d7125e20544f380e505a6432c49e8927066a065486d89288f0f000c4e98515125219740c9854704b2041449387ef05162652266c94b090e24d44a48003047217143408787099a14644958e39222201c42558b88899b121c49a8787126617144a889490d02000c22487950806253461d87d30f8215ec382895512b218a42c386ab0e2232f406f89d30a7e251c2a0845309ce1cc446e8887099a3e04493851d193d32f689083469877253424389350f0e24cc4a486810b8a000c2248c3b12ae24f41dd901d1252212c4e9886b1712309428e8de5031a24ba3c3c48712921a040018449142e076c6378cdb0be224f44ab86ef0a7a1bfc1698955109621ac1b4892713d20a2c80f851922210da60ed8368876f24bc2be80e50a7d0da65d68a2c84730edc2458239126a0da428c856f129e255c33b878712660a140e589c312523344496892f12fe249a4e1c1cb000611242b789c3128e18dc01c821f107220cc40a89e7201240744aa8ac39d7224f24e1c003089215bc7228a4b02da00c4003810113aa204c40786ef106e279c169821f127a18d475c89548f0f000c22485c712ae253c2b78c6913861e1c49449c38a32000c22486cb128e270c0e785db0ba224f419b90ed12aa249c88b87af0a92063c3998ab50205270e49c82730a32000c22486cb128e19dc4e1893d0dee0b44426884f108220541238061138a249c88b8a3f831e04024e2c003057a2eb405849c380060cdc0eb90ed12aa249c3198cbd1385239627589c48f0f0cd41a0870d1ea11b2e2a6865c86d308e424583b706d21b2c0f3893d129e24cc4a68957000619dc0e78285203a0eec224884d125220dc42080df13a6091c4a380610c6e3e4c00c46cb876e122c11c8369129e24cc4a689570006072c14287b5089203a41dd892913a60ce44a389550c6e150c52f86f10e66158c2b488dd146a24bc41b886b00f6087c612803102da006416dc2db029d0eee001844903263a5c43788150202041401880330072150449389470a3a23921b4c369127a253c4a689570006171c33b86f7039e1ed463482d7127221344258273108221ac123841700c205b40ca89270a3a437a1b4c335066e0c744a68955127e24a42e381930a8e31a408289390fde21ac5f5423989160edc4a585c5088e1a0400189351586) (q (ReplayFast.packedGroup 6 0x253449780df0aa215bc744814f1b8e254c1da83af0dde13c44ab893d05a61ecc4268a7d218a19a44a785c51b92254465e8954873b0a4400184490e6a253c2e3839d12aa0e7c4a98995221a1ef43d9894d12ae15bc75c8f57127a24a40e68d8e873f0a4400184490d123a2450a894d09de3a6420b840d0f2a1ed43d4895712b215ec37d876f0d660e7c3728941053e0f0449c4e99800621b44378807106e221c40a8e99128e430c01b8fc09d3328544e985150aa612147e38928873b18d41ce89530f72443239ac2910006112411f85c50d1e07844a8873512aa1bfc2f8861f142a29d44a9894709e21a84229803715121ef43d9894d0ade3d4449481011026221c53e846f0cfa1b4a39ac2910c520e744a987b909e21a84544439d8522000c744894d09de41943dd841710da21bc4438815115204142d489290982274c7c0894686f3000c2248cd302da43a44a98293073a255474c894f04860de44a6856f13ba1cd487b8f5101ca24a40c2892e9d33000c03e84490d1e42bc0f086ff129a17c40c9818d0e7624a46e3892e873b334c8748953052605b4001807d08921ee431d8e99129e0de44a6856f0a3638e43338691138e255c46488c714fa1bc44258a3516da21b4169872b0e661d64207893d0a821dd40ee80e90b72256400c8593009224c40bc892886f343a44a9816d000601f422484ed03260634494892f01be01242be814f214e0ed41ce83af038e255c4a0893d19f20de47c9c9e7118d3a668748953000601f434790af1d323e4c4a650e982da000c03e8e89056e25348728f93832624a2669c00300fa11248748953223e25547c9894f048644343de87b3129a334c4ab510d8526000c03e8449082e21b4435883714fa212c25e86670cd2175c4ab821f059e15ec018893d096a07740748c6c9f27000c03e90e912a6447c4aa82930d1e3e4c71a8f232219447e149800308921ee431d841710da21ac53e884b146a12f4333910d129e19a47fd85d312ae24f4399857b0e1203a42a0853ea21b1714857895120962532874c00300fa11243448e89056e14744a68de5096a24bc2b185350af642b44ab8823130e1ed44db88691336105c13c893920ca255450a86e70d6e171c0f085f0a0cb150c2a3894713a624a2125c293082e34d443640cb80ee15f40a4814f02ba092c0654b058af62c12669c56f0a36334a81cc3af029d2eb61d8876e8163122c04e894b20ca254c874894f0b862544001844903a601f472689290162249c14b818f175a255419b8995127a443488b903902014436547800303a6154c02984852136144c8868938975b249c0c7829709e2000c0e985c312a21ee43168417151221b426586a9100e24e405f829903f600c488b864b045502c600181d3089201f472689290b8625441578bad21da38ec49e8059128e18bc8778955151e426c49c80b1050244363548e7b129943be31786f50a92439c47350e9a0ca254c245809d1296171423290e38b8a254435081d50d1e111c001807d1c9a24a4871892709e20a5c86a818f151e42744aa50e383aa111c001807d1c9a24a42e289510d421a3c11f8239175a3e4c87690af128e24f44a684e90c46114c87481930a8a2a3c08289551026205c4438a7d11c211ac3678ec50cf942763dc862115114196245809d129641944c0c94f0b86254434482b11302000c493844903a601f4726909d1252251c88b818f09d604044098817100e221c4db8e89129a15145da84c1098a16a405f879504fe31a449c5065813a122c344865120ca249c86ac1d5088e31bc00185f1127a01f472686ef0a7a24a41698c99031e213c01890cb902a040284ec5152139425e31384eb1efd26062e3851d00062eb44c050658ca2000c5d690e8a0c7174c4734e7b8f7a39ea04ec09d12693b06760884c89731a8438a81f3042e20c441d87f711a212e465e4f598dea073c16a4e7b8326270e2768a888ec71ef40c982dc8483144c82f4239887a016628b8058813b252c2458239013a254c001828d089209044a785c70cda270c49384f1132a1d8c49981cb12fe24bc03d80e51b1e24a419c85571b8e24f40f386fb203a00644ab884d00621ecc69a4d8f831e00cc5cf49958c3e18c431785d11266251c19b834100a6154c242893d1252144c167818f129a212c3de89949387252c24582410b8e253c00184490472254c04e807104861d8c49989c312520ce406f80491cf5270e4a5848b00061124121866d051a363c3ca87bd129a146c4e14d8f8006112416e896502da06140c98179119224bc4a68931109615f407290d515851d8e336828d066e2a3c49e81cf059e213453e84bd0f2a1ef43d987a7129a255c4ac854f1eb1090e30f86310c5e24cc12189468483252c2458003089208e44a9828d013a171437f89510d42090449384f11c6a1d8c5448195031e25346c789288ec71bfc22484030f2a1ef43d987a7129a255c3b189589c6b17144a8861f0c4a188c499894700a6154c2224241929617144a886a109160a340018e35128e13a43118f930dae2324425824112520d0419c8933115b407449e424180063e4c2e2895108a6188c27486a10dfe0a3412088ad007224ca7c9c0710f7a1ecc4a68cc912ad22b60018449171a2a242a28185129a24bc07290f68483000c038844906d2090429b87b3115a255a736c56f0a36) (ReplayFast.packedGroup 6 0x255412f80ab0af61c2429f85410192044c0a6893505c217240e585c7020e204c41b821f04de0a244bb895285c311242bd80e90e1214fc2a083a71266255412f894f022e078c3458e8b0ede269c33184790f2a00645168061124e060c14389db100a262c51a8b20829b1c244b9842306cd044e1d387090af60cbc499833312aa097c074892f00f6335c7a3857702da10942108927095e37641b3836f10261a2c49a88371ff23daa064c4490af603a4384853f0a82097c01880330072249c03880c91e8e006449a892f03c6171c7b58999128e254c4ea82890cda25340c387b7020a341c25e40ab929602744a2832f12660ccc4aa825f01d20c6c224848712ae02ac0a680dd038e044c2a38549129a251c2b784ab13aa144c25a80190e16199c4eb8f6b124e072c0c1893502023a24409895314fa1eac14a84bc8227097c49f8107101a205c42988e1204a045c0e586f1126a1ccc3d687ab0226253206ec25f089203742a38549129a251c2898a4b13ae249c0c18101102620dc10f828703370a5449a81139d12254a06ec95704be041c49f8813101a205c41b89fb11c2087c10d80dd04de07b40f7811712a224e437881130e661c3c38982f10f5a1eac4ac894d12a6386c7af808b0b0a164c0ad8930829b03a42248031006600e449380710032078c1708f6b029a15042a3853f0ade25320a6c6f104be251c4ea894d0f5a061c2b4873314c2266a055c09d128a0cbc499833312aa097c074831b125e0e9403d857d0aee0d1c0a6819b1e3616640b681b10832109421080ab124e00cc1b784af1026205c41b88e1043e08740e385b306be0d9417586ef08ee1cbc399870f0f5a1e5c3c6895a8b6707b45038263126a072c08b81f303e224da257c10b08ef151c4a6436f80f603a41d2857d03360a1c14a827b126a356c0ee82371a3624ea12fc6350c52045e4a785c512a1044e378906081bb07cc314821a818b01d40d5814e813b252c04e848b018a000c06e836b089224f406f837d125e15f41a381ab022a044c0cb81af124e371c55e86ef038e0b54498894d109e2b647e540dd81ba0dac224825f12ae15ec384853f022e04541a3892f070224d403e8ae6868f01ec0a7425f889203741b58385070624bc49a857d00f607740a781130031071610f85cd05a9031e2c68502818b0314245809d1296000c1b5840304be07141a3893d06fa0dfc1bd892f018e24d20e2c25f089202cc1b580e90e0e3dac1b7893500fa077400c803100ba11dc4ab838506e624bc2be9109029e07142a98e9c838b05b449a80b3080624cc494895512820a4408087af0c6a04944098d8f038a29f42eb8e89138e254a23bc57b0d221c2425a84770a7d0dbe7b580e9089202cc1b5840307020dbc497857d00f644240a784af1d7207140928940895f0a2c499892912aa072c31a8d8e84bf11241b584af127a0df41bf837b125e255c49a807f01ca391c34881d30446097a257c9711ed611241b580e9066e075c2d9893500fa006401882231946097c4b984af0d12255c1c2892f029e05b4494895512a6251c08086f10a9218b455a88e68b67075c19b831d01d211241b58381070624bc4ab857d00f644243848d0d0a7e00641758ca3059a30ec1b185b30ed51c1e4b8844906d6100c38580e903c60bac38389350d1e32642f8805d08f229d429f83450afa15ec163892f06e20e144a1470783c603a4385844906d6100c1c0838306de24bc2be807b0a7e05340a7801900ba27542a981c50e0e04944a1497186d631cc49e837d06f624bc49a80e512e131ce0ed844906d61c2c074833712e224d41c08383125e15f403d853f0032255c383c07b0d16343438384b50b6611dc2b04971a1ba088c64c473b8c6a2a3239ccd35102516060c9904b076f341c0804361828e24d403b836b055e0d84497837d070a24f44ab81d112e10d861b5814d095e160412f895703a20dfc49e414786d60e041c1892f1f4e255a062c48b013a252c4938fc7028e0dac2018361018a0d1c49e837d06fe24bc00180c78afa112407289570d221bec6f087390a7d0316001836100ee0dac2248f6b03ba03a400c89d70192255c1c2892f0afa32ac0a6814f02da066406280c70256281c694835f05d61c0c494894712aa254c499894d21860de2064c44901d201dc0ee80190af61a444b980c909690d861b5893506f60e041c1893d125e039c2be8075029e05b4001844912ae1c2429f825d84b224a20a3cfc70916027420184470006448449a868f03c2051c1a386ff0be21cec49e837d076d051e00181e106d601c4347825d21ba0a7411e82b7088e03a43858c990be20bac4eb80c50cc61cdc1af8361028e31cc822892ea243122c04e836b06f60e041c1892f127a000c07280710afa053c22381e3214e031c6f2868b12ad3f1e245809d21d202742458fc7127a0df449780030892074c88fc04b214d3e9e03a8fa6a1d324d41bd893d1f8f43b400140d5855e03524dfc9bf1ff53f0603e82b721c91bb634482b10cb614643ef86ec9d33144c23e4d8189d600dc4038837110e3f024e1c81d132b212c16947358a3236021bcc4ed0f7237c42a384c7020a204c40b8a7d11c242d436740b18f7a270a04ec09d1296122c058837912650e7e5098946873b24fc18f893c86f3000c224807d06f2249c148839d02da063c0ca81891252))))) (q (q (q (ReplayFast.packedGroup 6 0x221c7bf443f9252000c245851d129624cc34085c508ca172422480711bca12d449785370af614ac4ab8117030a10fc4a3854917a628b4229894d09ce42925e9c385038e078c49e86f317a5320e2458945190627a40014bd3891603e40c2854917a527a650b86810892076c66d8c6f0be2249c49e86ef12ae0dfc4f490d51269320e50b809d057a000c639c1db21d521166c38cb284c321141304c6991522a7c61dca410b4d238e471821c980313042d44bd19112234423784c30dad2e7e26090e08a3f147c2a68c8294c301545304b038c5a229c4528a7d146a42d44e34ae79082091a55ac7d51c492a5629c847a94c30a8c1174a4b8df61c6439f4a078aae36ba4ccc525125925461f4842c91f7154c53a87468aef1c6c3e3873e815732f454a805e813b26642bb894b091602ac04e8945067624cc1928331067e24f447d8003129e11244aa80df0c6a073449385c7127e254c27882951ff62134427883714fa2b6410f82171eee00c401b81ef12b2251c49c83ef0c1a40cc63f8c6d129a26a40f38fcb0e1a0eac14d89310f8a068421748fb891602ac04e8945066224f44cc8577067624cc192833f0b8a255449f88fb12a6249c4a8862903e6037c14a90251fc2216401888371932085c4edc1c912692666055894b013a122c4a28331067e0c9419d89330aee1c1e49e8707129e255431a86f5039a37cc49389d3128e00dc49f894d20ca3fec426884f10a220dc56c88e105c2086c10f8fcb0e6624d40f7826f12621e543d6893903420fb475289568e0f17144aa893f124e254431489d31be640944a3894d10b200dc273845320ca38a22bbc5770e0e02ac04e848b128a0cec4998331067e000c4a7893d0892255403880490c6a1bd406f801903ce0acc5608e810a2e251c4a9894d0f6e150c67b8ffa8aef122c055809d0aee25124bbc55519351c1e24580ab0e0e000c4b9c51b089201c40248e3901be17b400c47078156122c4a5809d128a0cfc192833b126617142bb8955127e25444a688fb12a618a43db804901be32645168935038e0a2425c45778006066e0db8049165d02ae0558928815b0e942bb40ab8006252c04e848b128a1124055893d015a1c1c4aa8327127e066c0e6895b128e154c4a18031000e275c493897105aa213c40a810102da06444a687e31c8925c637786f70a7e15ec4ab495b8b8625440e680390c6e256c4a687e30ade153c6e88e2112a6249c14a821f107220cc40a89e702020b54167816d0dde1bdc1b585c112ae12a43b7495b89ce15140838813101e221c4f3907708e9250e2a98a75206612144a685170a2a249c4a98033032218c414a8b9e833711244a5894f022e171437f80f908ca066c4a3872d8aa638b43968936833711243158453127615144a68e2121ee249c072892f03060404409883710ca0b840cd493b820e204c44384731f02139c4938e21129924de2a98a751e991cb60038c7f0a7d1c1e056848b015624f404e894504be1c1c0e6872d1ff621344278837102a087c80481070202251c2a0854706de05b44eb894d1baa249c14a89528e5b1124018803300720dbc49389470a2e292c4a68ffb109e214440a88e1200a30040b687b7165e254a383c94b04be02ac49e8449013a25144a781170b8a119407c84190a82151c2a4836f129a251c003856f0a2614fc23cc5e31ec9106622481071026203c40b888714fa279c470847712ae15ec34587050b66251c20c84788b67112422984731f021394581892688f31c145098b6112a625343508d210f6e13b436b895905121f141b3893488ef1bcc762805f05a6254c3d68389129a3a2449a44198012001c2f884790a7d0b860e48dee81f317142328449006200cc01c8927128e01c428b8a4f19ce14ac6ed40ad891602ac49e809d128a24cc19e832312aa12ac07c86f5015a0b840838419101e1cb44ab42e185c216cc4ab40ad927a255437a89330956112401880ad0e0e24bc23b880f0e5b279c16982d51eb20dac0e38935055a3c82383c07b01ca335c723816d126a04145e88f588b6717242e3862d0c66251c4a982bb182a387207cc48b129624cc04e8945067a25542558323015624f4224894f022e076c2cc80f912ae1a2c66d87050be2187c558894708a6254c2748fb68b33253c2e2846512aa045c49981db0956112401880ad029a03243458cdb0e0a24bc2f88ab1222e2abc49f8953129a1edc0c38a3b156a4012255c54906de328c4a344198de6041c407881713ce23847ac82d505a63b1449a81c706d6254c156807d17850b8637985d10c66251c029836f05aa2f4408340f98de6252c08b82e10226012c6518927128e114c313854909d62f2c39740ad927a25544ab86f301f224cc018836f05c21064056892f07160b4c427881508ef041479b8187124e2abc4a640ad8b92171c1b786f3089201ec2be80e51c8e24d47ac884f10a2205447081050e663b140b687950f5a1e5c4a989ef18d225344ac8b2f015a32fa20cc5c90b8e00c437989330892187c31685d10c6624fc4a38953182a0b54525847f10a2253430988e11c0e1cb41cfc7cf12b10b861b786f30892253c08b85c503b6044c23280c9029a24bc1c582e086df11242a385491d2e251a170d0e70e5d05363108627073e254a089c715127d032603d8e8c815711244a5809d128a0ccc19780e91266) (ReplayFast.packedGroup 6 0x3054407881713ce238439986ef0de2255c2bd8685134e3fec49e4c15820e0414018803302da2cbc4934bcb8e12269a516c003001e077449a82890cda1b6446788a90b52168c0b681870ac6343c4974a1180061c0c07482fb1ec20bb44ab8935074a0a2449781870ad243ea2cccc151b610bee07485988487147473a40159296122c494809d129e171c17d895517962a3c4a980150f2a1e947a0820b8e32256200ac94b0916000c04e8a8f1a0224e435484ed0892082c4938191145a284414189470a82303424280151192071c0eb884b127a25c416a420b80062a3c680893908920ae402590ed08123184121822f127a251c0e381d30c32082c49a89570cda09dc37b8e691f260b5217dc0030b8e253c2a382fb12a61edc3168c8303a6075c49a8c97927a1bd467b8f589907253c2e3800318c2320c4934c0198023dfa641c1910a8e0bec4a987b7145a28444a3893915623402630c2b900962bfa508c19105061d7a17dc2bb142e3184680893f12720e7c30a82fb0f2a381a1cfca1714210bee0f6861505f60e7c7034c0f8712091a242ca8f0aa6014c242801518d92f2e24582bb0fc2196c72c8c9718cd16661d38f3088330c5418883eb0e410de6084894d06f2172449481170b3224cc4a986250916252c00180f90b92045c2e28465013a10644aa872d128e15145e54ac78f62255a396c6ff088e1714396459992a6252c276848b0006076c22385c508ca24a42cc8a8f1c6a2b1c6078545128d16664a584ed0916000c0ed85c9022e111c49489550a8e18846078ab10bc2251c2298fb71296122c00189550f6e045c31086a109da084c494809d0062445c06482b921da01c485b892f0b3207dc0c3893914b6260449a82770dad303e245800303b6252c2e48117088e1714232809d158e251c2298fb717a700c487e9116958f014c5638f4d0a6231b21bcc10912520de45e9893297ab179c2f182e897a7122c2e28465013a252c00180f90b92045c20c89550fc21bfc32683bb0e8e251c2a0862b1797114c49d44198b92000c08b854704be041c20c880f127a261c855836b074e0e944ab892f030e15a409c43798916252c494809d06f116ce60a903a86f3285c34085c90b8a111c66d8c6f0006255c49e85b304720de43d686f3022e151c4938947222e017c277862708a62f2a5cfc0310e71292e26485a8945b00d42a284e721b62e7c58a49818a8e12ba49bc03909ce114c460c47312da40223b1c8a7114a221c51a902b18690de660a805317a908e615e8c7282132514494823906f2042400143bb887630542a9865908f50426245894b08923dac4aa8109129a254c0c984ed0f7a0eec49982930ebe15144a38409124e00cc39cc7390201102653a84088777122c54787bd0326252c2e38f6b089202741dd8927052e1d7c2a08545128e014c49b8015090a185c63f8c6d0e863a740e386ef0df624f416a8957109621ac816475f89da041458a88130b03131c225ca7d18190eee54787bd09da064c22483bb020a15144a384098a2e12aa1ddc04b1ed6204c4078a7d13ce303c2c08cf11271042624585c71ed602744a58a15129a064c22589330212249c148803309de40bc08084c90122204c49c8837164607b41dd87950f6a1ea44ab8a4b12b10eee35b81930066040440b89b7052240bc0458a15089216a42d388c10a8a158c1de894704d630541dd86dd1b6104260c98a150892147425589470c6e00e42a284e70212204c41b88871bfe2ed42ee84c1043e2c54142840919a624d2225c193091611244a5844b128e1514273865d928e3dac4c08105126a204c407888713ce1604493911705162ed4262902e8b0324d47b590ed21d224f40e782ce8957154c725444b982a154c32e43798006252c4948f6b089624cc12f84ab129a254c0c983788957252c2458929089624cc7b584490e52253483287bb03260414407881713ce26dc4708ffb13361cec49e85630dde1bc4074853f12ae158434283ba88973dac4a5844b129a254c0c9862d06f1112e24584ab0b8e3dac04e894b129a26043dd8193126a041440788170fde279c4db88e110d63d64601893d0e1e03a487681d7124e13bc1458df11e02105c795858512b20dac1c183bd0d660bb44ab87910ebe1e4a11cc929128a08e4001894b09161d8c49985c901f2255408b844b129a254c71a858088971bfc2e4811708921a042258a15127a17c40e381e1126a0a141bd8c9e9427139c23947638006252c2458a130892076c4aa8a8f0dfe17c4333868b0d1e255c49a8383129a254c71a87629427000c2d9ca170d0211240ed85f1087f1bfc4aa42399252251421f8239126617244a5825f022e25344a981930a8e412c257cd07020908e64a5848b12521714232823900061724245894b124e12ac08b818f129a254c3dd84ef052e04146838cbc847324a400182390b9211240ed804b21da032449e892f128e045c1be8627129a254c3508e7b21c60a3449a443f928a320c001843f1296122c4998929013a249c12f8291031e12bc4ab87af145a2f4a257c94b0b92122c08b893304be24a407c86810b8a11942bd8705142601744a3836f0b66221c40984ae94271a04509800922292f4e49e8927031e24cc148895706fe105c4378815200a2532516c18f0b92045c34090ab03c61c2c1b59115082e251c436845309d6)) (q (ReplayFast.packedGroup 6 0x24d44ac89570b0e0e0c1b085a70ac6433c74e853f105224f4377884b039e0b5a1b0c16d114622844c389fb21a24332093c00301be155c5fe811f02462a3c22490ed00e2067c0d5893d1c9a049c07d8971038e0d8438e81ff05ae18741178b1d109a1a74137844b12a5102604e85570916000c06f8bfd02462a3c224894b13a6129c204848512a624f449381c703a625c449a837b0cda25fc16b892f109e065c56c8fcb1261133638182e882bb0dfc4ab40cb891602744a58955129e1eec440894709ce150c31989a71266032c4938195006e0a446c088a711ba3c9c54684c9098217644c840cb92aa252c245809d129e22044a385430c66269c499800301be11243dd8071009200640ae816d031a06040918b4d125e24c42958347029203bc065836b024a24fc49a81e712820a1468683bf12ae1bc4580415d8c66150c4a584e70f76051c4a982931606133479385d90ba613042358885138d051e024848b00e2252c28e8147126a3f0415b8e5f2181051e245851d009201c406f809d12960a144d48b4d21ca033458482ab02ba03bc49c8147127e32dc4fa8bea935343040cf808b1262033c7cc83cd055624e24d3c00308921eec5fe89a7124e06544d4895308ee0a5c7268abd00fa24bc49a838121a219b440f89e994fa12f24d4c003134e249c5fe8c91126a325c145844903ae2af44978381160e43424d3c44921da01c449e8e4d0dea071c82387329103122c00180df12aa1eec4a585c7129e02742aa89d3173a1834091895318fe145c636816d0c5a26a449384771266220449e81e71ff64434427837d15b24332440c00303ba1c2449a89570b0319b41c182dc899b1eec581873b0b52160446e44778c5a074c0eb8935127a19b41bd82dc86d30054245809d1296171423284cd128a1724001844701be269c4a3836912aa34746e485570dfe24bc29f8563096215ec8788957126611dc396892711021ec44a94881806e045c31584e712a61a8414a8c691fd91cb60db84b98092048a23bc16d0316048c024892686d3139c1b487950f5a1edc4ab857b0d161c141b3876f1aaa24d41d3892f127a254c2e48003022e189c66d819b1266249c0e4803703160a1c03187f286d3150c2e48003022e189c22980df06d224cc396816d0972249c0c58f8102fe24bc4418887126201ec2be8cd713ce237478d895708ee24f225cc16d0b92000c08b80df088e066c038804912a6326400c8b4d024624d40e3852b051212e449f80ef13de24c40ba892e8e5b1724001811706d224cc2a1862709ce114c39689530d422204493803712870a545c648818b92000c08b83691266114c313872d12a6139c06f8447036e01c40248c9900322d3449a81c7051212e465e893f119e03bc45489310b123c9a396c54309ce066c49380371f022204443897913f6229c4028fcb1e022844498895904de06841f887cf08610da62e48003022e189c27380df088e2ff40ed836921e2326455e892700c224d4497818b0d96254c350828f0dae233c4548a9f1de63c9a365c6511dc5133600a84cd0b8a11942e4848b013a252c00184470e5a37242ab86ff01be251c497853f022e139c0c68563096215ec4ab87b521e224cc31590ad103e208c53e89b72096169c4a985870c9a25643e38a06899b13343dd8954899b000c2e284650b920054245809d1296112406f8955022e250c499825f134e251c273854308a61b2c49e89e912ae15ec509868b124e01c40248c37193224d4142837b145a05b40c68b4d125e03140a483a1025603bc08984cd186928b64a986a10161284e229854309ce0a4401b8f810ec625e440281951423139c5208f2693d3150c379837f151a237446b888713ce11cc0188c99203a24d2365d0ab14be0dac49382910d95269e2aa80511eea11f42f38c6c9287252c00a848b01be11245fe910b03b60da40648c99128e27a4493892f126a139c0ca838112863c9c4a984c921a2262479c49439146261c8684615873e1854703493b857231ca2ccc6810c9e17c21bcc039142504263598e06802b25341bc848b1252042404e80151266253c2e389a70f2a28444aa893b0a8a251c53a88fb0b321bec56389529277252c2458003142225543ca8449013a24ec49e81cd12b6251c20488fb1286249c3778031032239f249dc94b091628444aa8795013a1c0c47d894709ce18dc01c800301d21c0c7b08935145a24ec08389530986204c53e8f7a9423000c2a387ad0f6e255c4a9857b0d0a30545e5880f204624f24d3c48b000611244a585c7129e02744d38955142215042a2894714ea102449380330322129c49e81cd12860404003880f193725c477544a78e063a743a184a70c2e22fa508c94f1422171a641c7e1142a1cfa508c94b0916000c04e89a712aa1124508893d039a256c4a385530812250c4938031000e06444b88e7c9423000c4d389550e0603a47b08935145a254c2768631051228443af800f02f6061c6418930945b000c07487031ec224d40e587e1142a166460a873f128e204c30880390c6e20dc82c8c66934f151c4d389bf1279269e2a3825f134e254c276800301d228b40838813102e34d447082890e6624d43778f60945b000c074854704be269c4a984ed089200c4019892700e2006451681dd098e162449a8f7b126226040c38c83925e15f478d49a78006) (q (ReplayFast.packedGroup 6 0x24d44a990f70a7e1ecc229828d09d225542a08f688193146c34087e5185d00360648945002a0274001800d1dba24a2006c94b0916000c00a846516c2251c064894501f2249c27585c9022e114c2b78447013a445c00689530d42188c0a6879503ee25542a786ff04b6211429f89330e1e039414a8e2b16ba24bc0f681f3030624e449f902f07ce1c6c045808f12b21b1c49887991c8206a44ab8395085907de0a68795129617242458003022e027400a845309d600344a9862306de1eac4ab868b0e0a0d9c6aa8935125e018c147818316ad05364a585c90916000c08b809d002a114c275800d12a6188c3508447029a255437f825b21ee24cc0728295125e1b5c0c183b6829b252c2e481170c461a842758453091602741b78fb3171a22241378295051e24cc49a8ae900fa1a3c52d81ed03ee044c459400d8b92045c2b784470d0214647318cdf1cae444449a893300c200340c1862b050e2d5c2a08549087e14fa07cc94b0916000c00a8b61128e172408b84531c4225cc0de8071165e33245578955125234544a98957126605341b7826f0d4213a43d580f9171903262328015091602740018b61088e15bc06489291cc236dc06f89731ea205b44978c99124e1c1437f893512ae25541458383203e21bc41090d08193252c24589470b92045c2298015013a03244939117031e13ac16e89530d42188c14b84090f2a1e9c3dc89550a9e1bfc3a38845151e1c3c4998b5d03e6256438d893e8813172408b8623076e1b5a16ec18f0b92000c08b86810a32398c72b893500c20a2c060880512f23ecc4aa86ff1d2503262e48003022e111c03890af1992199c34786810bda255c49a80c9070624bc0c289530c461ecc16e43698c6e26e216bc28b1855091e3de8f9a847305fc2778589011e225206bc0d700f6335a0f3c1db17fa1b2a099c6510471005600a894c824f1e6c4ac40cb811e24c200ac369002a122c04e894b0196049c2ab894f0b8e000c22480df0e5a2c1449389570266254c12387b103cd091e2ab800301be1cb449384ef08922c144ab8f1d0246002402780511266251c31b829519f2233c4648ad910963f2c49880ef048624f44b88f9e84871c0c54e41e789de155c0b681ad034224bc49884090b1242247e541338006274c3f08a150c2a330c5b289470e8e24cc308893d218600dc37781cd18ce2ebc16a412781960da400a848b013a252c4aa894f0b8e000c09387950f5a1e843db895712b2254c2bd82430d0a34f430a89271796251c4998037127a18fc7fd81cd109a1c1c41b83eb05c2087c49a826f075610aa093c48b0006037c4a585c7129e02740f3893304be0b5c4a384e70a8626fc49e8133124e00dc12384b10012001417d8957024e24bc0c585691336229c403888714fa264c7c085d50986131436780bf0b42254a093c57d024d16861378287126a0e8c5e144b18a86000c0998927048e00dc27380df024614ac2978f61126a072c14384b1001e343c497818b00c64362258c00301be112400c8abd05f601844978957031615a44ce424782da0684498819b811e2baa099c0df089206dc0cd807100921cb44a980190a56071c2a184e704be07746878935125e19b414490c5119e231c454883d096216a42d181330262091a258c8c9146a233c444854309ce130423585d90e650b5e00180df0b8e253c2aa89d3173a1834396812312a61394636892702da06b40d0892f12623f2c047882b1052201c4258f391ff624d40ee893c83cf122c00180df0892252c04e8f3f126a079c4a385430c660b5c49384b11262023c0bf8aea89632ff400180df034230a4091852f192e0d1e0eb8a9c85af252c04e848b0006112406f81e7128e18cc2a18f3f126a2ff40db90ed00e23184554893d038e31fc37a834719ee0b5a242c4c30d9d0d1e1b58387018a24ba0f3cbfd0006155432589d30e5a048c6808f7512a6249c0d0893908a218b4498858916d5051e07082e8824f0e941a340cb86d2005424589450196155c001844901be2c144ab87b51296122c06585570006112406f8b0512ae253c2e381271266079c4a3863709ce02740a38927032a00dc14884b112a633e44678a9f18d223342b1848500c2431c79144b1832a139c0018449142a112c4ac8587094e2134453908b0ac63a7429f893d0dde3e7a253c29108c318dc6c0444b8e3240020a3c94b0916032c2ab80030892037c5828957129e171c093893303ce251c31b84e7013a01240a3812312a6067c0d582930cd224c4497858916ce10262b185690a7e1bec4ab41478006037c2ab809d0092048c0b6814683cf252c24580cb129e171c09389330006037c2248557013a29d44e98b9d0c1a129c4a9812318fe31b449e81e70f7a18c40b6853f0df6057488641278aae122c04e894b081211844a381270f2a1ea41b0ce0312b1049e0018449089624f4273855701be2ff40918127124e0d844a9862f052e12c42d084852116229c53e8cf91776255c4ac87bf1c05121600180df0892155c2b1853f0df6255c2428cf88b4305b426385890b42303449888cf032e2084497837d027112c631784e70962229c4438a7d181a12f426185d508d512c60b68f010b52266c4ac84c71c061efc6068957090b233c56c90ce8897155c0eb8e9d096239321b0c5570006037c5fe812302da11246b990a1209a) (ReplayFast.packedGroup 6 0x16e02d822c802b06f41598432801b00342e28015091602744a580030ade11247b580cb128e01ec4a2807112aa37442a78e211d72249c49e84eb12a618bc03e80ad126600dc0e6895b083502b60018e21124e37444a9807d0fc6153c2e28f6b0c9234ac7018d0101ea1c3c38e89591272255c49f86a50cd20f647c886d280fb0a5414189331272192468040719296122c03d8945001a000c06589470b8a3dac22480150ade027431980dd00e2249c275895300fa24a40dd80df1e863d4473089330dde00c414a80d7119e23244638889153e262c4258b6d1ff624f479480ad12ae24bc3d586691f7e02ec05f8131025e1d7206bc0dd12a6252c245800d00e2249c03d89450006005404e80cb00fa24a47a18933052a15440dd894709d617147b586330ade3ddc0fb895912ae1f4450c80d7198a24c4497858502e2140a03ec9270006251c2e28f6b0a92445c083881308ca0a5403e893288cb15242758633087f221c53e8f7f06df11d4261907880fb152427585c500063dac319856f04de0a3c49a807d03a62bfc5f8800712ae37ec33487ab125e060c0818813110e29f42428f7e83ef19a43d584bc80e3037400685c50916000c7b5894b0196251c319807b128a005404e81bd00e2146c5578e391266199c07c89290a9200e44a9900909d2204c407888714fa279c2398ffb098624f47bd86d30d9e24d413787951871037600685c50916000c7b580cb128e18cc03d8945002a15bc04e8df30fca146473189290c2a24d449981cb13da09bc1438271124e24e40de8d0917ae10c41f7859c80f7252c245800d0006032c4a385c51ed6112400a856f013a01ec2a78eb9127a03740fb892709d6254c317829706de24cc0e680371b1e106e10f89291066037c64d436f800611242b78eb9127a153c2e28f6b0c9203d44ab86690f661bdc1bf86d9132a23220fbc003089215bc75c893d0a9e17147b580710a3638e433381f7126607341b78637125200e44a98293043e20e4419883b102a279c4688101059e102c25e436f81be06e425c41f78b8a192402580f50d2a074c1578afe81eb1bec88240dd9296122c0068003089200542b7807b1d7224f42a780cb128e17147b5809d0c8214647318e930fbe112c49a86fb0b6e17041bd81cf12ae16740b6819d0cee068c0d3892f1252249c031803511c901ee4a5848b001a000c06589470b8a3dac00a856f013a255431980dd01ea24cc1b7892709d60a4401b895303ee1ee469a8929109a21b406f8ffb127a3ca44ab8669203e1b6449788c900f606bc4c5814f043e0ebc204c1cb12690dbe07a89330b8a000c7b5863300e2146c71c866712a613a414987b90db2233c40a9009125203e60dc848c81eb17140018f6b0c66112407a892709d6254c14b87b903ee24a42a880df17fa048c799816d01f224c20fbc4eb0a9200d40c78ba881f311dc0478e4d00c201f405e8935101619b4468896481eb17140018f6b00e2012c28d90ed1c7224f44a980f521de24a42a880df19dd03d600190ed127a43a41bf869112ad037600685c50916000c7b5894b0196251c4aa8633089200542b7809d0a32398c49a80dd1266072c14289ed12523d4437780f5124e00dc10f8833107620dc4f38b6d11c221b47fd893d1e52255c3d783830cee407c395840f0eb224bc3ba8cd10f9a256207ac56f186e266436e8ac081bb000c4aa84490ade171432280dd124e03d44a384eb0a92063c32e40f59252154406f8bfd1ea2441c00781d719961c3206ec00300e242cc0fd89c4819700342458015013a144c0fb894501961f8c3238db08197252c24581f7128a003400a800301f2001c4ea89d7124e014c49985130c1a24a400280310b8a3dac4aa80dd12a613c414a80f51c8a05b40d480cb205d03d614a87950fba34d4386881321a6040206ec48b001a000c00a85130c1a24a407c8053126607dc4a28005006215342e28f6b089215bc04e87e50c86398c57d8b7b1996147c5aa8c67126a185c30d81a9125e106c0e580f5062e03720fbc48b001a03e44eb89270006014c49980150a26183449480070a9a17147b584490ade0274148818f03ee3ae43238db1160a24f43ca895706fe073472e41f79296122c00680f913ae249c00180150a261834494818f00a624cc14880310b8a3dac4aa81f712a613c43dc873883ef00342e2848b00063dac07c80531266255431a80150a2600142248e63199624d44ab81cb0f5e26320a6c669138d003600685c681f30054245843b206500362328015091602744a5800d0062172400184470ade001c08b814d128e03e44a281f7124e13ac1b789291be63d0c7178f5112a624cc4aa86ef0e0a1a84311829512ae1eac65e88e31192180c1dbca350e550dbe4a380f9128a07dc49384eb0b92045c229803101fa017412d89550a9225bc7d941f78b92000c08b8453000a00c47108973009642bc6648955125224cc347868112ae152449a89530f560a242748f6881f317240018117000a001c2b78447006203e449384eb03ee24a45fe8f5112661bbc38286ff0bd218ac148895712aa395c3d78be912a61a8416ecb370c06238a0fbc4eb0b92045c2298447031e0b744a986a1052e10243dc87b312aa446c4ab414d93aa144c2a6847881f317240018117000a001c2b78447006242bc66489d70d1e1a042f48957128e)))) (q (q (ReplayFast.packedGroup 6 0x15c42a7858f129e3ae45de8e3f125e24f40b6850f06fa249c4d5c0652231225600084f50b92045c226876112aa1bfc2a7894f125e061426c838506fa255c49e85711d711d8631185491f9218047b44699800225144a9829302ce13d42e481170c46119c1b2822512ae249c33787b3006e43144648a7d131621b4000836512ae1ecc2a880df0526172408b844d043a3ba4301892f14be15cc52d89548cc33c8c36c425d80de02840258b4f019d089606f844d0092275c00085c508c6122c2a8836501f227f45a781b90ec21a6444a87e70b1e16e429a822501f60ca433185f1001e39fc4fa80cc82cf122c226800102ce24a44a98945128e19844a684f903261ef412e8927135625547b88e35006228466b08fc493570a5c3de819309f200042e48117089a3f7c4c089331af6076c09886570cce14bc2f8425d800224a40c9844d04ba0134255844512aa179c2a390a7020a24bc3c3c817136e1852330c0010b92045c45989330c4a0a4c330892709fa00cc0c781011026201c41b8a7d0182087425085ff0da5198600088b312660a4c2a6844d009a12ac22289550bce1ee4853892f030a13641be8385127a255c07485710cc1136620b89ab093d059e226800101be254c4a289470aaa29045098b9d12aa24cc222825f0f720a4c2f385e31e2e14fc2b18167129a13644938195142224bc03c857f126a255c3c38a2c942300042e48117204e0b6c40e836b06fa215c49e902521560c7c49f44d9800225144a98293148225545ce8a1313ae2d445088935125e0e0416d41678aaa037c2268b9d088a178c29f85630bce3c5c030800114822554509893305261ee412f85c9022e17141b28b61129e255c26c84d709b624bc1c2813b103e261c53e886914563ba420b869f0d46249c0b6817312b224e44fe816712611216337875688470c7c07d423181be113455e90f5009200041b28b4f01f227f434c832501f622542118c4e84230af40008bfd03b6285c11585c504620ca410886bd089a037c602911f15520284242906695cb154428681bb0fca2b94582c4dd1d6d2c0e2868f7c960315fc6a74ac79fde0c2c1a34ac1874a42aa55ec04913ad1b7650a86ff089a076c5fe83410892416c36e8a06935b14342a8844d01be00045fe89ad21e2021c6db8573035e0ca42dc811b0b2203ea45aca15024622d40d58582955f00042e2844d1482118c2ab86ff169e03e43b0832d13a228543ef87270e79121685d85e90cfe04542424aa9809200042e281db142e0af4194822b15420842533c3cb19251e1e53e878694bf0a5c3d584fd0cde11340008d4d203e1bbc4a7892e912b037c02489fd037203e45a78551089a00045de8a5f0b7e14d426f8591019a03ec00783291aed089604f889501a60334160800f044a17c21abc95b09a6256c26a87e30b1e1c6c07d8cfb07e20d5a1f2c58f12b6134c1f24a5f8aa22e742838b6109ae16fa1b2c44d0e0a3d52107c08b09c5059e077840102ce1c9410781290f260d941364761889a037c02489d713fa06e407c8b4f0aa2000437f8f57065a1a6407d8591013e16fc066873722250d4e5fe876084d3221405084d309a22afc07d83ed02ce10a4134835302510bee22683310e16078c17d8ebe8ec31bfc22681db21e21d84224825320b5296e37f85570a7d29065ce8f70945b13e43d88d1094271554098476181be113437f8557151e11241a0853f140e1d8434c4a11809206ac03680cd146627d605082c093af078453340c38ae21f342c786b9132a030c2de49d18f9a163c35c89950b7e030e06184e2938f15c44e2c68d1b1526a63f281bd057e2ecc2708eb6934f1a8c312827d0fed26563e6905c931b153402688c5949211123fbc7f7118a28aa4b9c5710f8616da4b8c0e50ae63d4a3c2c2a10f0925b60e385f092d706f444249659f0a14ac65c495b96fe14ac3e88e94929f039476a494b8a1a113407285730a7e16dc2f48f08837f1bfc50a854f0fbe1cf46cb844d0cba14342e2894b037e14dc2b98087142a11342e281db0656006439382231d6906fe29f85b7177a03942c881be92970cac15e8eb50e4d239640e87ef2171228622686ff0892239427088a091cb2d3c60986990faa38fa459c54d026122860258b4f089a1bfc2248a8f03b600042e288a109c63a0c15780c305b21a62450cb4f0142138a212cc051a1504ce15d8a1703b600042e2804b0266109411583230d7a0842212c2bb142e076c00085c500963014099822b1d6e0c8c2128885042122560548b42910b0a9c62148818f96333a422c29519091dee39287908eb31ae44d9473f813e2e9a39ccc05189d1aee3d887888477134426a82110e4e0fbc11d86ba8e1b1fbc76c43558d7a3ada11dc78f08560d5411d470780da2aea34ac1c7214d19de3de82931af5197650a863f83c2404230dc553026118560c38c068b67165436284010f2112ae226865316a212aa2bbca150aed16863df871b0e7d147e1458f4a8a0b141414b80bc897301b44e844b1832242a2246c7051ac512162c1853e88f3125c2d54477852225ac5e244658a12292423f444983b63bba20dca490b6504c632b8053088904be2c6877a81bb1b4438887f71189035e2299096819721940f9871716b502b64b68dfe813b0f247ca407d831e00d4080407b86f6397202dc65f00b501c60c4838121a1) (q (ReplayFast.packedGroup 6 0x447c5a781bd15462f64627892f12b624e4045893112b21a8c0b783dd14562b840a941138002254c2e4811702ce122c499862502261e54118892706ae25343db87a512aa25643968929032200cc41a89470a8a436c7928812906b1bfc00085530ca638cc39e893f0fef1c3c604472d8dfe1134000855714820cfc4a38741006e1c3c38d8c09127d0d5e27e80010b92045c2268357125200cc39689550dfe153c4a7892f00ca060c39fcdbd01811cb6019862500021eac3cf895712b20f944a39009102620dc443821d0c0a3eca1f2c58f0a0e15344b943578f2a000406f81bb0aa20d945de89570ae61eac3cc895512b20cfc7e6835707c908c600085c9022e254c3128167091608c4494830f129a1edc3d8895512ae12ac3838947125e00e42b38e04861f00045a781bd12b625643cf879912aa0b644ab42318002254c0b3848b046243d417dc94d0f6e2552089c0010b92045c4a989330c4a059c2458113129a0bec4aa830f12521cb44938191006626aa396c4f90002172408b86250956251c22288cf218a28b433989570e1a24d2222c54500722054083430f89f200042e481170c4a113406f8a4121ea0cfc52d8947124e00dc18790c5145a128424c8957209e15fc060818b125d0c3e00085c9022e233c46488c71042262c41e9027125e06b4560857f127a255c337830f126a0ea401b86252006364c0f98939127e0a6c68b430f80ce072460742fb8002044c4a685c9022e254c499862502ce122c17d89291fbe151c4938445030e24bc3838957145a233c40a9009020e251c0188b51061d11162a384f90002260408290c5102e1274576430f800205b40c3817b125e1cfc49842fb8e5200044a98113129a13e42e48117126618940b380df05f6249c18789470cc600dc2a18f63125e06b4222893500f22aec4ab8a2d119e2324444898b1866181480144458002172408b89530c4a059c33989d7106a4312187c001124e037c4a9894d09f2172408b862502ce11342aa8b9d088a179c2f18f170a7e0c3c49a8079125e160c81383ab103e207453e88571456409434f86a3127e256449c83250f8a0fac14d842a861f08fc3398087218a06b4851857f119224f44ab884b0712407217dc0df0e5200044a98113129a13e42e48117126618940b3848b115a24d433990c51192262c42b8a35061e251c331854305f624f40e487310c06085a187c1b700022d442aa88850e5a24e419281f1201624fa089c0010b92045c4a989330c4a059c245844d12d6249c27e811312aa1bfc2a7894f125e019418789290066060c64280c1103e202c09b88d1093a4312187c001089a153c37f894f125e1f8c2e280df03760d9419f8fcd14b6255c3a083570ac619bc39390c5061e233c216882106d604ea089c00112a624cc4b5892709fa172408b862502ce122c39487f71252037c1b2811312ae251c331866f006e431446788c91042262c4eb893512e224bc032856b02760e2c49e83311499275e000823f05f60b8449e47f78002172408b862500663f8449f87f7126a25c44978183135732147e247f7806613f400085c9022e189433990c5119e232440a898b02020b840c1893d125e0c6c56041138a9a141c00085c9022e189406f8b9d0376048c5b0895b064a11444ac893f02261a7c0f987f692d700042e4811712a618940b3848b089a08c45a781bd125225ac4ad893912b21a8c51588cf102a2b644d589550dfe153c3f1894f0b7e24bc2c28591126205bc1ee8156935700042e4811703e211348048711128e269c2a68451190d25860e48b92915b113406f8abc8e0f03940d8870691432d3c4b5489595ce2162386c2b31d85097638690da844b063457741678002059c4a98945044a097449981db129a1ef427a85c9022e119c22688951252064c2a2810512fa204c40b8a45110e26dc4978e8f223e125c88b846c912b00040b38953128a089412e8933129a172408b844d01be0d4c5fe8955112a0a3414b8935157a249a44ac5430f7a13d431188d90932125c52b88cf119222a451a85ab0e6205b40c08113185224c212ec001129a0a4c3de80010b92045c311825d125200e40c9854502023a7c409821d110e1814619425d85261ef427a80010b92045c311844d01be09744aa8a5b0d2a24bc2bf8957145a233c4648889153e262c4258699124e00dc80188cd0c0a126c23746998002037c2268a5b0afe255c0248abd035624d4514838311591a56000818d09b20dac1be893d067242aa12ec2930f7a13d4311800111b2150c24c8497218a233c46488a9131628d42d58731032a06343018927125e085c0248694844b122c0008953128a1a64499825d044a24a40b388a111290976000826f051a0a0414b89351272097449348a1800208944948699126625144a985c502ce119c231848b089a1e543d987b90f4e255c4aa89590e0a15c42a7858f129e3ae45de88a1125e24f40b68927222e0df44d5489583b60004233844d112a00c488b90a7125e061426c836b070a0e044ab89350d1a2582112c0010d3224cc0b3895309ea172408b8623128a119c1b2822506a6255c49389550cde1ecc14b8d7b14fa21b414b800106ca255c3d98bfd0aa2172408b8ee914be24bc08983291b6d1a66000894512a6059c245844d05261a644948039112a1e543d987b90f4e255c4aa89590e0a) (ReplayFast.packedGroup 6 0x11340898a1703b612344ab89450916084488f8929125e06141c2849f04b2207409887ef128e04142a28549129a06fc4aa425d80021134089894502ce24cc50b81db091a255c1878927072225340ca8393125209740ca800120ca0e766818788872713ec0ca8001089a285c0ed848d12ae037c36e8bfd12aa41943b08789125e26dc7238871184624d21c8c001124e25142e481170226122c45989ad037e251c49489550c4e00d41abc18f0a921cb2187c001089a044c0b38933142e076c24689570916084488f8929125e078e0c2838509b1059e0008113091611342e2816704de09e414882851272249c49a86bd014230140f0868300de22b418786e70dd242ec76380cf1252118c2f1816d000e138c12c853f0b5e1d940a2858282cf0004089848b089a059c49381e3129a065427d835712aa1bfc32e893500ce0e44494803302022044466439180020d5c4aa844d0dfe197449a819501be274c52d8947006e3d2c4018807130e21b4813892f0afe30944ab435789f6065400085c9022e097c8328353128e274c49480331fb90d4e27d8195006e1d8c4c741e3800211341a989550dfe153c134865d129e255c49a892f0706078a1a9c0010b92045c226825f06a624a4019818f0202204c40b87ef106e2384435821d082e180c0f88fc90e5624e42a085490dde251c4a7830f125e0e0449a43538002097c2e48117089a274c1b28551128e255c01b8fe1127e0d4c49a83572006180c43a893d0e160c7c4a790ab125e0dac0f1435780020d944ab855101be1134419883713ce21b4774892f0ae606bc4a780790dde1c2c86383b886a7000412f844d0706078c497894f0dde1c2c4b0893c83c7062426c41678002044c2268353129a078c4aa86ff095619744a3893509e60d5c49485450326059c12c8105125e205c07289b70a7e158c74743578002044c1a9894d03c6255425589472186113437f865d126a172408b80df0092155c52d88b506720cb434a893d127e24bc0e481f31d821a620f1c0010b92045c12f906503c624a40c98259020a204c40b883711c230d4301821d006200e4462894683c70004832825f0b92045c22680df13a622b40248947126a13cc1ab81c703c624f41bd901d13ce20cc46b82170c0630d21abc0010032429c0308225125d0d4e00085c9022e044c245844d06a6255437f854f04d22abc32e894f12ae24a449a892f0706061426c4353800226344a390c3180a0d5c4ca89590e220d4c49480390a923f221a9c001131a251c86188ad009224d4550835303e224e21abc001131a251c86182b7055624d449c81f106a624a401c8ffd20110d4e00085c5131a118c602836501f215444ab89d107062564388887514ce0e72187c6bd0a12292483942fb8a8e18a43888d0484d3153c37f844d19aa15c4009853e84632a7c4ec846e82cf064c30a8381146d044e245844d0002059c4a9811304de09a4118893305f6249c1478935072225343db87b112aa255c37f868d08910bee0ed800100960c3c54582fa846309a4089800112a60a54118892684d3044c000895302ce122c1ab893304d2249c1478935072225341a98929072615042a28131128d0e4e0c884fd000211343b0892f01ca391c03c80311ab2040c4ab8817136e1aea1a9c00102ce254c245811306ae24cc1348927051e24d41c8894d09fa11348788353142601e44aa8947125e150c3b043918002249c27e85c9022e3d0c459825b12e224a44a3911712aa24bc311854900ca060c0818813207a203a134c00106ae24cc0ed826f089a012c88f8a8b125e25541c8894d09f2159c1348929030e151c68185aa84d3076c226911f009609bc000833b036e22b45a6893504ee09a449c4391809600045a78aa3155624e4037827712690d5e13780010b92045c312829504fa0a244938939126a02840f0870d00de22b44ab8391125219bc3a888a1129a13e42b28357128e00e42228e05119e24bc36781b10d3a17ec34f88851fc62564268888112a90d5e0268b51019d044e000895302ce122c08981db06ae0e4c4a687b70f6225544ab861b06a62a3c71a833d1e2a251c494893b17a6150449381910e590e4e3ca80010b92045c7a188b304b60c3c4948947222e255449386230a921e7c4ac872d02da05dc0c1895b126224bc26984d5197e38c41c9472d9e4a33721abc1130002254c0b3848b06ae25343968927106a24a40c8883d04bb255430d8947222e151412e483d8002122c0b3895302260d5c4a6872d124e20d4494819109f2076c2e48117089a1ca431085470ec22a04497895701ca1c142bf853f0ac2195c2f8866713021b6241ac0010916059c4a9811306ae2534396892709f2076c2e48117089a037c878835317fa284c19d806112aa251c31085430ec224bc0d68e47169a24d43398a57119e232454f8a35147624fc0778abf1262346449c476183163f52396c4f903b600042e48117089a012c15c911f151624bc4aa85670c421cb449481870a8e2a042d58957114e1c3453e89350ce635ea396c00103b6113488f892f0ace012c15c8a8b12aa037c8788a13067606dc4568add00c2251c85b8b4d126a178c5638673127a295c1c388cf104204ea1abc11303b600044a985c9022e059c245844d1e8622cc12d8929128e255427a862306ae445c3b0435780023d0c494804b0572))) (q (ReplayFast.packedGroup 6 0x26ce0fe832b15d126b653a8efc935307541578d70872f2a7c25180c10ac605b45de42e985d20e5c176435b86b61d4a4cec8871112237441c8b20931f188438a8f78931b075484c48cb8bfe180c46549838572030c19d81b7130526160fc901893072fec574455b8ab6106a4bec1a507e23fda4b8c51d00ee36524b5c6511b19258628e82b71a89252e04c82ab01a5250e19c8e9286af144424480a11d7a0d5a47ac67f11e924ee15a834c926f0f9c1018e40918b0bb4175831f059922d6279905091671f7c2df48ad8f463492442c2b11ae1220627b8474908b071c176483d80e62732341c6831e0920d62a38629126d030e00080c309120032416c7ef10d6265a3bcc62520951da634585f0842b072410a8a1e8ecb205485c476386fe0b4a39fc7b3030a395239cc54309ce18a435087b712851c363e58f408df3069421846e980c626d231ec63d05261b5a36ec58513c11aee2f085e30ecd1a660dc8e7e8d2b0dac09a465d85522be231fc9830ef1045e314811685f71e8417d461b8e2e13861e582f689571264300846a891b28c417b446383e24032226c6f9076a2b3a224c66f1dbd10ce0da8432888b0ecc37e442581c63bc21eec3a502510ee62d5849d07210eae3d68732873b01b40d990de87271a8c13e8a2a87231cc42fd86ce86cb188434f8dd31a410d56155835482a7277c0a943538a86189c3dd829106a507860d181e086af0aac54140b9900e221c73380b8869b1a0c7654231911208c2187c29b04d509a6037901a84c31f14753425f8e6217ec515425d8bfa18046fa4133831204ca11dc079076a053a112c3af05d908460c480650ad604da0f3c54311b2126424b8a7f1af506fe0df880883c30fec5ef41db831233f20dfc3c9202d059e09e82250936354a09ec18d180d04ee38a8b788267019409e41278c4a211208bcb870bf6238a061c00101862522089c57f0a7d030e24580010b8a044c06181170f2a049c4998a1720d20aec4ab8ecb0d0604cc4a687ad0f3625544ac8e59067a1ae483e871b04760e7a099d06912ae0aec286825b132a25543cb8958824f045c3ca8001089a04cc4aa86ff1a3a197449489350276255c093892700660a1c0338167129a13ec0c8873e82cf000422686ff0cba24d4286854f1eb606fc49741278002301415f89a920fa049c4a6413b800204cc4aa844d0dfe197449a8d1d1252285466a867f04d209647668e8b0012253449782bf127a3dc40c38069070e4472099c1170f2a000409d825f129a1eb43d0906512ae256433f82590d7224bc7d1892709f6062c813881f103a20643f7885f026624a401981068267201c0008259125e19fc7d1892700ca1c1406f89d3128e00dc4da8f25017224d4137827b011607841d5893907c2320412b8769128224f4119874906ee0d3208bc00102ce253408b89551a3a24a40f3893303b604cc83482bb0c362a2c4938957128e435c0c8856521b615144c241e78002045c4aa844d0dfe197449a8d1d1252059c4a681e7124e13ec0c8828700ce00cc39f41e78002045c4aa8d1d125228540b3894d180a0afc25584252062251c2708957218600e485d85651c0a06c449741178002059c4a69065022e24cc0f3813320d224a4493895703220e7208bc00102ce253483285c9022e097c108892709f61d84497825912ae1594130825d125200cc0c8897d1339097600084fb20ca1d84497826104b2255c4e9825d128d0986000826f050e24d40f083a900f23b1a12ec037000213ec3b0892f04be172408b825d126205fc3c48f25114d09760d680e500023f8449f832501de2b0408c8f1d127a001429586f31d9e276c5c942598e0a19fc3ed8b008423000460282bf0e7241f449889590e2208444948ab7200d08462c58001036e3a04442806d127224bc1ee817502ae20b461641678002113428687e51352249c0b389550dfe096c68e854f04d2197449989291eb6255c49a8033125e019c0dfc183071a44620b3c0010a1a26a42e48117027624cc0f382bb116624a44ca8947222e256431385490e223f2209dc0010a1a26a44938b0312721f942e4811703e209ec12f816712ae04ec4948033043a20e440a8101020e060c2a08f5b125d04ee000850d1352249c58189390fca172408b8ae50aa206ec15a8f851eb6256c2e089350b2224bc4ac856300ce24c41c6813b0d5a0f74046826082cf000412f87e50e0a19fc1b2857112521dbc019836b075a08744978839030604c6410849e81870004089848b089a251409880c302ce24cc0ed8a17091a255c3da87af129a25544d681be82cf00040618927089a0a440b3894d0f761ed43d4819509f625544ab89590dfe285466a86b90cba26cc0e389350a12019c86c894682cf000406189270f2a172408b844d02ce255437f8a150a9e09a432e873d1296255c49a870f125e1e741c18189093e256440e871b10ae3e2c49f41678522000412f87af0f46255c4ac836507ca24a44a3803306ad030e0008c05018625343dd87b50f5225544ab8959142a1d62061cc05000217144c68463018625542a7826913a2255c3ce895881871ebc3d1895701862562098c001128a044c245844d02ce24cc0ed8a17091a255c12e8131124e09fc1458939126a1af4341863f20e631bc37786ff0a1a24f44aa894d06fe0b4c0ca9065109e22a43c441318002) (q (ReplayFast.packedGroup 6 0x18bc56e405580aa0b9237ec7bf0df9156e244855a890b1ec4242498380aa260a231c62b08c51d8627d8760872718941c941e18b220782282c1950a0907de31681f69aa7064c6f848758f5e21d26a1c64120ad2d660258b5899f71224711413f818604fa64bc55119f52d8628c8d4294bb015452e49ad80ae2d824cac54f192d15662ac89ac91eb149447a43558a220d522ccc50d13290e76292839c81ab01bc06a444b8c82112a21ec43d0b3103d62a780f48837122420d4d4f8322436a6a2c57f1bb115d628c85749a7b012c71e4d318b8a38b2612c00f184930a62598c289a57030c7b54ce38afa338a694c07f1bf12dde3188b769a4b0a4c5c94ccb8876116c6654a259ca6289268dc1b7067e386268bc03d14dd34565478d74973b15fc3e98b9c96bb1f7c5ae465b8576196c77d4d1186762ba40148cc49a0f19ac31785de9a0b155c8264cfd8b7214dc4fe4cfb8ae606bc5de4cf78fb215c44cc4cf1865a1d02677c32d1c1533668418cd90f9a1c8a676c7df0a9e1cf2675c6b90f8e3ada674c03d0aae036c0d5811b16e200a459c859a99cf0d048418ce7045d316615e80430682196c2ab8c592106339e5c380290a7a2c2a582cb050b7d330e2e382010086285c1a090871985337e22e8d3099b70aec19e87e11ae217b47654cd7868231ce5478c7298af154406d8db70ae606bc08d8bbd01e21f7c1a1435785560d5a5aecb5d18ae1baa457c5e7115d1dee26889370ef50eae37983aa99a703c41ef4af584122bd2668c1ad1b69333e5c28d7a985f11743618e1b1f0630ba665ca751b95332619f85571c49274601f89d0998b06dc5a64cc383d608b265cc5951d4d32d61378b72996703b479e4cab807a06dc07883251699328e2a787e3067e06ec6e1853717792fae2a881bb17d5327e2a787e3067e06ec71285351779326e04d80411595016e1a0805a8223044429f4c998ae62ef264bc5710faa2ef2649c4591a45324622c84411b952a8614e8aa0990f036c0d5812298ff07d41e38c3097571ecc5d54c73807e17141008c728227036c0894c73845a41241174c6d968a022262ac293043d28262a786fb0ae20b6429f81b301d5267e504899e988714ec29e80db0112093412985f08a4315540208521174a120c29d802b13f930e604d8551037200f45378343169a370c01485370b72163c3918e4285cf00fc04d8a6f05cd30de758835983d2277a173c2e5066a038415c81b714ba370c044852f0a560e94173842906b2052a617c59b09c530ae1d883b3011130a61298696984b09340f4483f8cf20a141c0883e982b038401e809b0d6a11742718ac113fa06e42c780f100522f340668723056e187404486df0ae624b241ec2b710792f963e9869a802b0afc0de8d650fca2f9400a869a9377008c37084e2874f0adc34386e686b71c0c19b8e590fc20aec38c8e251ee630542958531074e26ec1ad82e6984719ac4754c15874e1f6c2154a0d8a0e2832603c0e7180d303e2a78703067203845458e250b6a16c429f844f0c8e3ffa545c33915152a562978a94980f1c240894c05864237024fcc3cb13f12ff600d8e1697f71c0c2a7833317e31f8c7124beb8fba15c45de4be3814a2f8a5f4c58920812f7e1d980c497b31ec47694bd78d6e41c25eac52709692b7633682771cd10b96070833503a20abc56e82270a5e33a2171c2e50a7a0b8a440c637110119663f086590e8d2f4e2ab83391c012f162908bc383722f344fe4bbb8a5e2a725d7c33101c20b8a5d4c54d0a0e15cc0da8a0108f92e1e32d8b86973b1a1c6f04b878e8e33b43a14b6b857e2daa219c3a5086522160e88884828f0cd40a34b6d857a2cf25b5c5251bed2d962b98f1a94bb0ae452e4b6181c2155419890f296bb14943714b5781ce3b525aac36b01ce28125a8c87908a92d3e0738573036601cc81c4b4383da0c5a597c4890aa6106a590c0750362039c6d4431982c20c641368b0986be04a2583c4470a9a195c7084b019bca01d407381b320f632ac69c839902552be62e28e6b01e6384c00d8cbf0e412bbe3ee8eac95db03847a74ae780860462572c4470ca21a046374abd8caa2af2560c54f03722b023a0c71b0e812b862b98a1a95bb00fc15782e903fa089a567c45908822b1e283905e9583038419c8dc2957f077c1124abb8caa2aea55ec337008603842ab8cea957711040238ef8956f0c840708557007a37aa37ec70b01c2155c19c8ab70e82179c5ea871b05921bf2329c4590882194c6e5434d856e0d3255bc339140d2abe32685110eb12aa619980e10aae06dc6e14a8b81c2155c6e1478188b211042838780950703842a883350372370a53fc03f1639299e2868f0a94c316fc29585bc94bf11648404a4d88b2110402384648d1b1a342b8876e822f18a408b401587460052520c31b014e0f9c101842b04c60e3c62a4a378a1a1164220854d196928a607085510662383250fc4011891284e602809b201d27d65ce80e10aaa0c7c6f549e5851219cc52b49e1866238224b3c2a912cd277e1d280e705d9276e27d8f6292cf1af44b349d99b36279487f8746897f13b414a84be890b1594242425f8c42204c40b8a7d11c2097a4ebc6211026205c53e88e11b05274e85f800c93a30ae473548cb83f2298208bc8cb022d12fe7878191149512ee27f819317e9056625f84bb02b1) (ReplayFast.packedGroup 6 0x1b7a74ec33f0fc606ec664853d1b850aa61548e1a975707345d54e99835232ea74bc5091492282a721c27b1c853a560f6861c844308842f84e8d806a11d271ac5db1c692fa65f48d710915383e1f481a11c1d38ce2928e329d17245c24389149d13146c0dc85b89d0701142838a75141533a622e82010682010c79a844b0b35190601e809b08ba38c42888d0b0d6a190454580d3019a2f5c15b8ce901112596286896484470ac411180f50d3537d63ef86e31bea1baa3a0c3270e81197e2a9865e9cff02841334e7d8c6207345294b478a221ae404f8b46917b10ec45e4e7b8a321f7c2e04e758a6a16ea739c3410245399e29c853d0031197e32f8eda9cc7073c45c491d9c7e247241fc069107d34de31a8d370e75397e1da8e558562074c3438f189c9b14247b24e4b83a6426a723c1fb17812c5e35a8b169c8707bc5914951864a2542720c33b009e046271fc0c30b8d38f602481b704d12f963738be50dd538e62a38ff49c6b174c5294ba7809206ac5d34e33834e0342718c09b1c5d32363d286a7181927ae4f58c8c9c5f1ad428884e29a17190435a8d0a939718c439989cb11ba175c4f44e2d8b92171a715c9df074a10840a74c5d8a220afc37546458c8a3172714c7091dc1320e0d8883c933315246ff424386661c0c3f08999142a090c6414e23835e40e236fc56f0a3200f436f43598a5e0d626fec7030fc2332269fc703142a155c8874243848618440f482b518cd26663818dfc84871c0c12185310e8d1a162b785190d0a1c2469f46df837226644fe877f0dbe2f3270ec703142a30124a1c7031285385e38183371d2529fe1008a7e935f00fc28e89af096639ca709c7090aae0ce43e98e2497971a142bd8bca86b30cc41ac4e0d8c86382e21d854d1c21378e1d88de28483116c21d82409c1307a41764e07857200fc1174e059bae038454186630eff15bc24481b91cda00f428d811b0b7200a401580ed0b3a1dfc3be861c9c03010c7a24dfb811e2b12694c3a301ce34a26fbc45b08761534289804108f92b9e19a8ae69bb7010428b8ea0953b038419881b719562c2470c8dc3056614bc0f48a9c86b3338c1ac4cd98d6e0aa46334c658a9a36b239ac5190d02122439a4b6d807e2db2291c2bf012e0694020852301a531462808bb097af143401e809b18ae06e4628464f8c9e3242124c511013600f435a8207055639cc1ab8bd70492099a391c50d0d6a11742e28645040218746ed8cd90e460ac42c787cd12e6319258cc0450aaa2c6262bc50d007a026c0dc8c571d55367638c87c71b3a112a685c5111a1537d615a869b05b2108407a46f9857e1be26f8c50d149215346f586e315f609bc3338435194d37be28882bf20f92c5e28687e51bdd236e524804111b614b458b4def8c8a41d26f5ca490a121baa56bc7e50a1a0afc0de8eb7160a13742958d0890871eec273884315191cd639a90b1021a2b5c8214cc5807a14746628023201d2e4601e80db035601d45c84ddb80860ca4841822d056207aa6ecc5551b9d375e022845b08763a626ddc043057639aa6dcc1fd1639322634084470dfe19342f885191912093472b47358086194434084891b72146472b808103aa0ac439a8ad11b7537562aa841a9ba71a2435b87e10dc90eee22d83ba9b4319146d04dc18c8a116c28a899e84431f7c749851904411e0e3b3876f0f06375a6dec74f0251056620a886d10de29f456c81591819365e37d87d719912fa621d8d96908706045f4438784ee0e1c4214db586fa02c26b3c557088e1bfc244856f0a3606e449685b90f9216740768e53169a12cc03b87371acd0c6636387210b3a0fec18c49d58a36111c2a689d51df936c61be8189213936be0c187f2829b18c43d9814c98231a846084da98796103a465ca8f0682232a6cdc669175532660da8c989ae329d42a98d7095c711640208ae29b1f07e40538d8e9b2f29d42a98d969b331f2c6784c6d855e31b26c5c32b0e7a408471f49cd8a3606e403b82af13992f562ab8341008603b45858b4d0a7614dc0d18bd496130ae46c544bb8a8a12ea556c6f511cd16d601f8aac8abb1bfc2238a8f1af2155c1a08743140e372402185c50f921c9c07881fd1706157468a85b5010217b472b4a278d8e165c39383fb02d609b45848ff0821b0a8c0864a1d807e146c03a81b3143a34e45134d11857234425cdc33b0086171437f8a8f0aae281c59d8d5f0e4e39ac2138b80821b010c0fc809917362ba40868ad49b2f145c0104d95808e22ec0168ae89a23010c6884d8f8d8a1e1232bc65708b2142c4cf4d8d8aaa36b26c5c33b036e38626c3c45b0c96145c4cf4d838aa636b26c0c6690dee225a6bbc64904020d046cc430f87ce0c3a1afc32d01e2155c0dd87e314d62ff42dd8cf1003e167436383e902c224dc188835f04d927562f185e113aa37940754d75837a2caa663c57b198d35ce3458d669ae3116458b4d658c8e372a580c51b16012676314899c8e7300dc39c4477806611da396c0350e5902e627b80b884bb188412e4c6989de31a26b1c2911b1d2f1601b906c910310dc44040158b8a0052506c4571419015e02b8bc4842b0a1410a43658f3e0d924d3c1f1134d0de62a283789ab7039c8514d598c523f82683c18b1fa12e5e27e8b9699b710dc68344b18a8e12c256ec65519b5267e023899e85cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246427d82f3006200cc01b88ff12260cc42aa8b1919a2247c480866b052a1edc638902685e72414171891909f618d4179891f0cd60a543db8a5285e72414171891909f6000c22e86350b920bcc47f80e11632244c21b85431326220c4c38e37204e248c48087090fb63514640868703d10bce35a86350a8e041c4098817106e221c4db821f110212c4137891312461f6c6f542e38006117431a8a2911fe00cc12b891f0d6a14343f28be3120605dc0808813106e221c10f826f1bd6244c21b84f71331095e01986350cd60a5427e8a5313da1eac3cf891312460f944924209922a000c22e863511fa071c2ed85d70bba072c0e6890712160e8c32e890904f6095c11e82b5123e13f41718919145223fc0568261122624342a685070636082423e8021003a006c305860909c62f1c18b858512060ef40bb8a9285c713f413d863502261edc48986d91192262c51a8e43121a27d471c88fe84af000c22e8031006600dc47f891314520cc40708b190aaa2464176891f19a213ec3848901124609560328d90847b23f448a81c70396241c0e6890b0cba24241d185d70bb617241718309107223bc721890d06360b1c487823d04aa095c04189df0e12248c34987510d6a0bcc492874b0f2e1d5c2b289190fca10ca184cad911fa245400181c7039a242c0e589070746197448482e304f6176c31a85c904c2243418d82c7047a095412b808313be1c2429789230d261d4435a82f3124a1e5c1ec870f06120c343958caf198228d448c88ff0a8e3b621ecc6b50006082422e8bc70c3a240c36d8fc319322462179c3eb0e3e3132130c27b08ba18d40f78e43106220ec42988d105e60be41eb83d90e1e240c4928595014a1afc13084e31ebe248c2728449123d0b8e5d782e311fe0c6c48681ef1c8620e4418881510a6041c08082f30a82151c0c1817707b224644808903124a15cc50c465d8746000c36180a7040e099414d8f83040a386c13582cd1206243449283bd175e1c4c47f82f7006605dc865885a815b40242a480ac8abf15240bb872c822710dc27d8543132625e4464866b052a295a088ce2d0cba241447e89151216073440888ff0abe000c089845d1232153c7418ca31226244401b829117261bbc37b8923132a15c40888ab48abf187c3188637123e244c22b855f0a1211ea089c81111fe242c001845d0aae22fc4fc8113006e359448949f98006117427d82950522247c4888b191b8a365c4898901124610dc81380650ace19d44dcc88f103d044e0e6821f172620e437786f71042248c8138113120122fe30f86371b96244a408c90b039a00cc3f488111226115c4d28919032204044098837043e18c448f8509117d269622b8ac6902300cc48581cd086e18dc27b89b9043e151441c8833123220548808923132a05b408047e9839a09bc14a8291050e247c48889070d6a28543f086e51bd61bac343891309ca143449184370c6e246488085451106264a32ece2d120a23f448a8edb122618dc4fc87e911fe204414a829104f6247c4888909142a1f8432e481189ee00dc381884510222462422c1910a8a1cb23f4c91500063b6c48984f70c6e00dc22e87030b92038419c85571516303c29f8e2502da24642b18795108a247c33582950db2322c64288cf00ca229c54f89010b4e02dc6e28c070b0a022c75187e8908b1c0c2ab83391c4a1e540b680e11bfa384c70e844b1222160c486892505220f2c0a28845134927e671688fd122a000c76d845d0e06172476e88ff01c20ce42ab8a8b181e14fc712816d1232149c3ca87d30f8e1f8470e8583124a244448681970522240c2c589f89dbb23f476d891309ee10dc76e850d1232353c2a28813110e264a76ec8fd122613dc01b8703123e149c14a88118a9e2d5c5fd89011222076c40890b89db7000c22e85530c8e22fc2408dcb09ca134c28485070062007c47f891f123218740c882950e32040449288130f4a34d2625cc4b12051116283847c81c7038c0eb83370889227e318889e9dab072c3f94e3f951e38fc22b855300a63d32006c00100192dde0e68b769d7f285475f4ed3824a240a6eec57b1bb93b3e2ea846e9d8f069c4814d478a9e351a762c28914a539ce0278e729d4b046c752812295c32b844814ec39e0e240a75fc7e112613af60ca87b50f113ae62bf81ab00da3432054c591015206741fb8ee49d571c643e58d9e95e3153c3f18eaa8347068c48140c38a2238fc35a848901862bc2627c511057e313a0f0c0ef03c13ade15f90bb09be259275ac50b0c192a6602481ab15313ab60cf89029d57389429a850f1a913a9e22184570a1622fa55ac6fb15690e7e71f833d073e186472c45938b26240a498c71d064e367a386c7190e1923a61be82d2890b0684481430f890a23a45164205840a0c3a481c9310002240a67fc2a519fd3a9619680fa9d43013422b84430a9a11f2578ca1720ce03545788644963b01347244013857a013c71f80010682416c58e801303fe03ec2ab8b0a9d3f141c3064e4d88ae3932731c0511c9135065478d409cc318c40e687b314a538163368e6295b701b456d447f809638fc285845708862ac423f4b99809e037c000811b1732398252ec2b914ba0cec0078afe98e70cf47034b0f86561c745878c728907117453a85530906134c57a4aed8e162bb236fce0501c2) (ReplayFast.packedGroup 6 0xc482815f12220b8448c84f30f76150c05689bf11fe038448542e1920a248400180571226057c488891508ba0b8448f8e310b0a163c2c8892512060f441b488ff07b300e47ce436981c22f5a170c50f122610dc49089050d9a13d433180ad11fe038461c415f8a6214dc48a84370136057c48c850f037a2ef43f2891f09ea02b447f803d01b63aba0afc43709e6150c05688ff1426038448f890b0f6e26fa02bc00300ae14ec2988ae280af000c22e850b01360104505860909c6183c017891511b6247c3358905124218d42e4805705c2246427c87b702be1b64137827d185e24220afc585119e232440a88a910963fec48589ad11fe151c8038615020a168c481890102da158c0af8cac85c32454335850b008218d404d8acb0a9a163c0de8aa304de0acc57189251d5e242448384350f3e326435381cb0fba1b444918e37118d015e001845d0a16026c0208a0b0c12138c2c2860f123e248448a890512220a4c3dc82e111fe15545378f3515c6243448185330a720f24171891900ae28bc2c781b9125a30a461289251b861f9c3898343185623cc17588c50eda1a9c7b6890885c70a4c27c8c751f490b862c282e1123213e46a942e198a6163c481892502f20f4472d89f705c108f62e48a1517c9071649187971249044627e86d9190a233c4538a9f1dad02de71685c9022210d4296853b089e14cc29c8457120a23f448a8003016e248432381c512220a4411e891909f60b8c47f8b19008a247c241866b0c621ef448686d9119e29f4410886d204e291c480830996e2240a171c195052200cc0808813101a201c41b8a7d10a62c8c44f81ed123e1ad457a861d121a1c3c38c826185ee0f2c492423d8522191c00184571d06141c47f8a0b0066063c00d8101102620344fd82e10c221ad439e891f0f2a13f469a41c58c8e000c22b81c512323a0c28387e311fe351c39e85b7126200cc0b681a90e3216144868903124a0f6c54941c5800608f447f80330322098419981011216204c40781cd0fd220dc4f381c484c300cc47d86590f2a247c3188295135508f6323833f1b8a01146648cb31d5624043ca8903124a08162c58d06816f245400188fd120a115c31a80b71222081448c84fb047a23fc58c8045123e19ac14a87b70db2233c46488211096409c7fd89011216095e1988cd0847b241431a891511fa00cc0c88101101e205c4f388e11ff6242c17185db039608f471c8907056a247a102c90511fa245405b891108ae172410288ff0066095c48f86b50fca2dec6f88deb0842107448582b51c11095e47e8033122a000c335829504ae329c0e381cb047a242c483829b074624246f682eb04c20b1c48642058c6a000c22b8a29163206ec485891f177a073437a866b052a13f43ca8b72816f18d400184570522081448c8507016e00c40198e97141623fc48f860f0cd613f43dc8f350db2240c4648a7d02fa212c4368c791ff60bc648689f5121502de28382910006115c05b8813109a21b451f8ffb11fe242c58c804513ea247c505890d0f72183c79a8369120502de14886350006115c41b8a7d043e175c05b88ff1632247c27e88ea816f201c22b818f020202dc406808b13f60b8435a891f0f723212170c50718a6138c481858504cf163c0ab83d11249081614886350006115c3dd8267040a20dc6b0821d123e07b435a8b190c8623fc30e870f1fc508161488813103e21344368a3f204e3fec79588ff1202242c022820484cf1eec27d82910c6a000c22b803100663a5c47f891f0cd61b6446788c914fa2084425886d204e3fec7958901121608165b889f512060f2448641119c5a0444490890511fa2454001845d040a24441338031006600dc18488ff122629f458c8dcb0aaa11f4436891f0c1e13542838f3514de24644818fa51219099e48282911242000c22e863504ce247c33584fd0f72294c36c8d350bb6233c464886d11ba0b84399872b153e262c48685410e1e1c4c0ed821d124a24040f682f10d7e187479584150cc624640b685070b1e2d12133c2910006117435a8267102621344368ffb121628fc47f80e105c22c644868913086e13dc18689190aa238a42868be31246240c3d7836982fa2022186c2910c6a0c32170c813147e23fc4268ffb121621b4148863513ea0c7c489843709ee0b8448c830d98a2150c2ed836885c303842a88e291b86248c0d7901f1201099e35a82910006117431a8807106e221c10f821d0bb617740e681ed1216099c48682e112262c64321850911fe187423d818f02021c3c2a08be085c30a4431a84f7015a22045d881db11fe150448c890101c20c7c0d78dc284cf0a4431a8837043e072c483821d03da17742ed88070d6a000c22e8e431212029c14f826b04ce0ef41198237121e08244928401120605f4170870f1f42190c48984f70abe2ec40ed88ff123224043e68c9685c30a4417b885b10aa2174429881510c22384433810106921cac79588ff06e21e5448c8c971201082638987a305ee23543954205922a000c482863511fa0824171890b0dea3fec4268847106e29f4429830905c22e4c10d890704de0a5413d81ed123e242435a80a70552081413589251f7a2432184c00308ba18d40188033006e23fc4898555163211f448f84e50a0e19ac14a86d905e71edc48c42e380061174482863505c6)) (q (ReplayFast.packedGroup 6 0x31745a087cf0b35088e2a280031a9e0a8440785cd0ba218cc4f389210cb6088c16a890a840b000c100845d09e6167c21b84670d9a19ac31782051242150c3db82e711fa149c3b082a1120223fc06d80430676057c0d68dc317fa14ac4f78085055a3d1457f8c2f1216071c48486f505062dca173c7b70a8618bc33585c908ce113c21b803f05720cbc47f82e70676242c57f86f5038e222a197c03f01361edc2a1862f0cd613cc2cf843708ce03f42b0832f12161bd471c88dd11be22c445481cf0c2a241c7588900865f0ae401f87b70a8618bc335820109e610dc1978f451c0e2bfc4838609038e25a4484827714ae2dcc46786f11152248c30a8c0712010a860c882a0840b18bc0018201086e2a3c63988fd04021174279870d124a1e94124820511fe1514150c03517e908160af8dc5120608144804249831606444808dc511fd088e0e8835a816f246405b800284131e8c49240b7922a00547168209016e244421b8369049224841508a8f040211742e488ff031e00d451f881307b6247c35a850d0fbe0ddc37182230dd50f6e335862f052e29f464286d30f4e1a7459c892486ef23fc0c78a8f08ba1ad428687df17c62bd437580f704de337c045902e8543153c100845d0b92010c1a08d771a2a09bc0e38c0f156a330c4858923123e18bc6cd424986d210dc31981a70e52080422e88ff00863cd4481817d0492247c33582970f721b644678a7d153e21b463c890d14de0ca40458db7017a019448042498aa2010c1008a170e460cd44428db7045a241c48081c70cf225fa0d3c18f006a092205bc8fd002a026c716803f19be143c150891506d2082422e84370b86247c335862f06ee29e4271869d0d7e0f6c0b681a7120624444848281079a1b4c53e886d016e396c49044299112205423a846b08aa21fc3fd810500750f6e06680d300c209bc15786d30112233c09688890946158c2dc85bd0a82153c3f3846b0eaa11542b6889d10f50dde04d803f19be143c2c2858f0b2224444928903016e1e9c1e8892106ee034c13782a30db2242446786a715b223cc0ab871302f2243453788fe86ef05b40dc815711fe20a42a48b1a86d3139427a84f711fa247c150c03f0136117471886b5057a19142d780d284132b3447e84f7086e0da448182090b0a137c26e8acd11fa2c5c100891f054223fc021833b14522fac64f8db712460f6c3d58920854300d40bb81011026203440389fb176e055c48483bd1e75082621b83690412240a124c54917e9082658b8437159a23f410488ff123e18bc0bb803504020404409880f100e221c4c38bb708ea09244848549036a0a8436180a712d20f844908901121e2fec032813506ee242a104cacd11fa2c5c021833b037615440918db70a6e03841048beb177a1e541edc91f1242240448589230cd601942b586f50716344c4764369959a23f458b820108ba16440af88ff006a06a4104891f12423f9c1244209867a1f8c2a78208856703cc74c42498c5e11d42a0854912421f8c19e82099cea38920afc0431e6904c60238a0c816f2a3c2a78b0f01ee2a0c66b40159c5a005405b411987a2209200ac00308ba17244828915002a2fa42278913086e046448f866b09ea04c447f803902be244410489190a8a25bc6ff420980062fa448986370a1e2fec2a781bd12b63d746a4890b141224944808563039a248c0f4c7990dee0e2c829415f807218dc04d829309762464287854f02be240c0bc8101102629f469a86d30f4e1a7474d892482bf143c149859117c6069c2dc869d0ae61b4c4808765119d04c65f4891309ea19ac31b843708ba026c01e8a6f121a04c4488829303d224643de815f06d21b620f4c293158206e44ca890b1756248a0afc7bd05c504c601e8be9122618dc21b8dc51552327c19f8d971202242c48c8cb312460734481838b1b0205d4098411997d2244c48a845d1c621ad46858a150b0a2bd4488890d023223fc320824902da067c4848903196e2a946d541198b0a015c48183c907b1015e2c28591168e246449284f30f52064c84a4015922a000c482845d1242015c48984370412046447f80ad2012139427a84f3101a203c48f891910a6279c35a81bd12b62f8c7fd89251206242c00a831b121a0f6c7dd41198412057c02b891312422454001890508ba026c2e4803d036e284c655891f0cc6243417a890b0662370c2978bbb186e07a475782b30746134c21483bd02310bd60e686f51ff6336c428411994520cc448c81190a861edc014861d0e1e427c17b420980ae244c49089150006241422e809b12220bd448c843309ea247c71885850b1e1644492890307a2082448683d91a2e23fa104c91505ea246422e8e310b22240c2c7892507a2143c31a871304120bdc37a885b1216205460a900911fd10ce0018905122a248402b891312220bd448c850f02be10dc2e4844f0c6a026c05688ff007a29bc0dc8bc30aa227f44868dc3019a09bc076834300c2240c7148c150792248c48f86750f5e364460b8901070610865a7890685eb10dc31a845d013613cc3dd80ad11fe00f4537890d05ea247c335829305c6295c1b4c9031192405442b8cb712110bd601e809b14de24342a1845d1c62161417089031e6a2d1c0f6892505ea1c4c42e88e118690b863dd81811e4e19946d5415f922a015c48984371242) (q (ReplayFast.packedGroup 6 0x26dc85489570fb637ac1ed84370c663a3222ec1a100ae00041378e2d08ba0cbc00684fd0c5a0a0c147893908521b0c0fd8e4715e6240c018805302ee0f6c08084370a922f9a22ec26f065e38b402b800d0342000430f8609142e192c1ad83db09fa0a0c21b8549006a11d449c88871c8e204c4818177020506860d08057000225521c3c057000224a2134c32f1c5a015c006847f07b618cc21b804b05722b6c69e800108662c5c450850f037a0d6c55582690cd601841c38428889f1bd47024387927a24bc49c86f5039e0e1a219c5490c66015c000894d127a24bc0c386f5148a04140308069101e205c214898711c2074c24f83ab1c720dac4ab8f2d06b5102622b8ab10a0e3d9a1cfc95112050e5e2a381870b490dde0de8eb68343015c0068489000206844a4431382da2b7a182c54f17e108a618980fa83d3015c00685390dde2a441ed8437006e22e406081c700c2399a0d0ce2d00ae00041bb8a8f067a07a406f8557009e39cc08f81a101f627042138c5e83d30c140f48057000208a401a89288453015c716800d06ee0e7c1ad8a8f067a0c1421b81e90812153c3f18c991a8203d41cb87470c3214d41148bbd085205b40e78b9717f6257c2b5895c8853015c0008934881318bc2194397860a015c716800d06ee0e7c1ad862f0cd60cf454781e909ee10dc000854f0fc635043a386190dde318c114889704de0e5c033893486ef0da40f4842906b60a543358305006e18dc27b843700ae0034000840905420ddc494854f0fc6326449e892f039a01946d7440983d20a547168057001a000406f8c9f1b2e0cfc4a6895716ee1ec449e8a530e063d84204442983d20c1431b84371c5a015c00680010b921ad43f08a150852113c6cb8dfd19921bbc4ab893d0cea07345fb82d4889f18dc219c4f7086e015c00082a1925225342a282a0885312242868df4860b38b402b800d07b6115c71f84430aa6191c7ba8e4d060a0d6a1edc0570002251a182c1e909fa19ac7168057001a00041b48631052a0ddc18286fb0fae24a44a3893d0066110c2a986471cfa269439e894d0e321e944ac437783d238b402b800117f61c0c19980e91ec224a44a68935006606440338ed486d3015c0008932860b015c0008933125224f44ab86310066073437b8b9283d338b402b800d00020b9c7538d0b060a143c0de8af10a9e1f8c5fd8b7f177a265419e8f5d0ac60cbc1ad81e9128d0d6e02b800112a507a621b8057000219ac317893d12b2255c499892f039a07a2197c00d0912015c0008948860b015c0068489000225247168057001a0b9c87a8d0b1d4e00044a98929128e253427a8545086e0c144998dff007225ba182c0011d4e251c87a8929067a012c15c8c6115b6074c497893500d22912173c0570002249a006c00d00af3e3c02b42058b2e0f440e0cd6d1205057e2b78489007a39b4744851b00ee2892098c51d056e1a2403b89611bca033c04b81c081ef2cf448140b78a3a01dc58640579d1600567168015122a015c4898ab108ae000c10080470262267c74b891909ca142c26984d5123e23f430e8cdf0cd60814296853b01ee098405b82e71242151c31688ff0db2057c53788cf14fa240c486882110da05fc81388091202244419d8cd085cf2ac400181311232115c0238e97123e0984100899f09a6142c47e84d519be03dc30e82050a7210d438784e509061c64486892505ce24440ca83cb09190b9e0238ab10cbe0cf470a892316520ab42b28909120e323446988c684c31ef43db87a5122224843868924816f19ac66f876112020b9c18288ff04c21c74490862d0fe202da130c26112190c16100815f19a229bc6e18903122224340b68119124a1c64490862d18ea2022173c70f060a243413088ff06820cd44908ccd121509863878191020a2c54409880d102e29f442988e10daa0bdc60187771242088e38c892481ef09bc14b8283045e2444484833b01ed0816335899f09a6139402388bb1522372c490854111fe18b43db80b714fa1b641378297050608bc488890901ef0c8c5e080f6816f06444098104812b380c4924057816e245400a8e2d040a244402b88ff012a15042a189210006010c1008d15038e35dc1378341151e11740af8903030213cc2cf84370446247c335862f0f7a1b645b988cf0dde2b643a187190e3a249485e890c844735dc021845d0b921ad46618ce917a626ec69f40959c5a000c22e820100ae23fc0af890309e6046449280950a521c3c38c871f124224343198c350792311a04ace2d00061174100815f120613cc08c89250d7e060421b84670426170c48f866b0c5e1ef404a88fd041e09bc1468d77120e2484214805511be2ffc485420f8db22884467803b11121fe45a8846a812b1ef42cf80b3052e149c36c88cf11522a7c2d48e6f0b0a083c282405783261514716800309e610dc2e18057123e19ac31782a111fa026c01f81050f7a13cc4098817110e29f44db846b0db21b3c09e8455051a0a04480887f10fa241c3ff88c317160254358819917de240a02bc5450006080422e84f3086e1ad450b861d0e1e015c47e8d4f05422034319885312422bd438c82611219015e100845d142e1ad430e80fd013600fc53f8e3119be0c1402b80f6840b000c22e84f30b3e10dc2e48205123e1ad450b8da311fe088c47e803f1c62) (ReplayFast.packedGroup 6 0x8f43e3894d182625642a284f30232044e04f890280a3001402b8001128a38b40288955151e044c14682810852392c49c411380ae00040068e2d000a251408884f50c5e19ac36c88cf119229f440a88a9109621b4089814b12b205744a681a1182e10541b5816d030a24bc07285731c9d06861de83cb079e24fc49c81ff1cf105760c98fe4829738b4547800500ae00044a284370e3204943e487bf129a255c0c985451cde307a092cd9f066e24f439e86ef0df6057416941138a82153c0828193129904463ca87bd0f661e9c4a6895712b2143c748405189ea18bc335800500ae00044a284371c5a00342e187b90a920144008853302221b3c36c869d04de0a341408a33085224e40b681fb014239fc1358105182608cc11b83bd1026203440b850f1282221c42f89b711c22534235834f06923c9c31c845506e61dcc43d88ab0e99044600088cf1192205451a810511ce2ab40b681850de224f44978d0d12ad01462a4800500ae00044a287b909ea18bc33581110db223240288a3501d22ab449e4111800a015c0008945001a0a3414084291272074c776806f0142006460980e90a1e10ca028c001119e232440a8a35020a2ab40c2893d097224ba007c031000a38b402b800d0002115c2218e4906b619ac00783691c7e11fc55882e715223dd427e8541070e25144aa8297031e1ee43168346801f00c402b8e2d001a39241ad866b0886115c00280010c6225141498009070e00cc1738ea70a16255423e87b90a8215344a6819309f20d1a004c00500ae00044a282930c6219ac716800d0886115c74f860d0aaa3dd44a684e50a16134c268860b14ea1ef449389550db2233c4648a7d1042212c51a886d204e3fec795892f127a0ef460387eb12ae1e44378830f12b21dd4395400783963b12002c1a1065e04941b4863500ae0004007838702260f6c0888031000a001c026892700120d6c3358051129a052c409884d02023fec0bb8183127a240c5b2892e8297015c000832f034204941b48635001e0e1c08983db02220134493800906b619ac028894d052a13f4018800d14fa34d4224879f12ae0f944ac40518a8e1edc028400980ae0004197811307b604440268927000e00140048031001a38b422b812506d2068400783870d6a14243218f65152a1504295854d020e253440788170322261c4f389b72152409c7fd8957125e24f43ed8e2b1bd5044e197800f070e015c006812506d206840008437015a13d427b84f306b60b9c1bb894c82230cbc09283690342003c1c38e2d00ae00340008457088639241ad8111125e044c23e850b0a0e249c4a68033052a151c3db89da822715042a6894d0f6e13e40c38d030c29044619780571c5a0034724835b0cd6110c22b800f070e068409283690c6a00045d4894d0a8e1edc4df893d00a20b9c285806d036211f42958d0e80a300cc14a81910221003e7168057001a01441ad800f1cc60f6a007c057000208a449380df065e04941b481a1006e044c4a685431102220c4c389e7204e3fec497893d035a0cc40a58a551ab614ac0078d0e82970e94004800505da14d4687411380ae00041148927065e13dc21b805106b6003428681bb17d615443f2896512ae325c2e085910cea24bc2b1890300ca224c0b8814a80a3015c0008229124e003406f832f034204941b486350cd613f414a805107b610dc08982f5129a24f40dd8beb0aa229544ab80050de21eac5b981cb08520e8c6fc8255125d014602b80010452249c197812506d20a5427e866b1c5a00340d086351d3e1554028894d0f6e1b6446788c91042212c8138ffb125e095c49e4229865e04941b481a11c5a015c0068e3d085208a41ad82691d6a0f6a134c289039619e431a8001086e0bd427a893d066203e44a687b713ca2dcc46786f112ae1c1c497856700d2128a114c32f00ae003471e84290cf201247168001163a313c28882bf06ee0f6c4818e8115b6253421b8061125e13cc2b381751126052e4118136824b06840068057000238b409282e7009609a452e8928824b0cbc7168057001a0684000845d024a0e1c0a5835b0d6a0aec58b894d0a8e06440828817136e12c44ab87db1bd60f6c319872c8297052c1978125070e11747168057001a0684000866b09fa18b411483db0886014c54884090a8225340c887b7068f12bc36c4229834218b419784fd070e10dc2a480351fce11d20a5c32f024a0e1c22e8e2d00ae00340d080010c3e182c3048a170c960d6c1ed866b09fa10dc2a480350abe288448187950f3e32e44ac412588ba0cbc7168057001a068424480010b92037c19d8f43009e3cfc4a6842909f619e403383470c3e182c3078a170c960d6c34b83db0f6e10dc2a1888d0ec2158c2b2892f12ae06b466883ad1c8214bc0a58ef70eda0d74092836304510d1e1978e2d00ae3cfc21480670cf200047a1894d09f6013c19d80df08ba0684680893909060d6c31687b70db2233c4638821153e409c68c892f1206334479785550a5e0f6c1a38437089e24f2241c32f1c5a015c79f84290cf2013c00681a100020aec7718e4917da071c1ed893d086e18cc37a8bf71eb1117602b80011c5a1174494833b009e3cfc214828f04ea0d6c49c8a1719fd1176137832f1c5a015c00681a1000211741ad86b5162e253427d8547032204144098817110e)))) (q (q (ReplayFast.packedGroup 6 0x9542dc83350a1a24f41ad82972059074e02b804f03f60cbc716800d000a00044a2800f03b601c410882970852255c1ad81d3055d03ee02b8001000a25141978e2d086e069c494804f01be003c4bc884b08ea15042a1894d045224bc119893d03ae0cd457f811f1e6609bc07d81db137a202c50b88d118460d6a119c6f511d108a602b804f065e0014000894504d208cc6db41fb865e38b402b800d000a00044a2800f0b8605b40ca818f02fa06244a68929120624bc06f81fb1d3e15442c88c970ae60f6c3ca85b9086e14341ad866b052e18bc36c8a21119e2324444884b211a115443c889b0a9608a41b4804f04d23ccc119c957066a1bc43b1893c84530cbc33580570002003c7fd893d000e10a403c903883f738b402b84e509ee18341ed419f801a38b435a84890b9228545ae4123856e25d200cc1b90a1e012406f806f03ba0064296853301f32e842dc40878a8613cc3dd847512f604f2007c031000a38b402b800d0002003c1ed80870c6e00e401b894512520b9c00b8955013e25342a184f30f7626fc49e806b12ae1c2475c892f031a159c09e88a51146215c51a8987186a04e41b580f9070210a207cc0df0002077417688c5063e24fc65b87131272256436180a1053a0fe452c406b8f7613cc2a18637086e170c33a86f10aca1cec69b88dd11be221c44788a908d604f422a87fd00d5027e02b8001002e255406f8005128a18dc21b80f913fa048c4ab86750de21ebc04f80fb063e24f40e68bf71ff5027e33a81b9001a143c02b8551000a00044a2809f0b222e9c06685b9125e01bc2b183850852072c829412383720034287805701f215440008cf70ae20d6c2dc82f50b22108c49e401780ae0034000801712ae048c4a681b91329048e02b8001001a005c4ab855701be00144a2863709e6048c19c832d127a24fc0e681fb1d4a027c0cf892f153201b42bf8ba704de053c11d851106d60e84214835b128204441df8679182d067e0c6819e83f705b40d5892f033f0df464e849e824738b402b86fb0aae037c0028001128a048c6438e25033e24bc3e987bf1206159c1ad89590cd60a4c2c58b66802f001402b8001128a18dc21b867503f603e44a684f3002d07ee19c893d039a1bdc1bf8bf705a1005e0028057000225144a687b50aca19d43aa8e2d001a155c06f8489023e048c643816d033e24bc2c1890301f60e1424f871d104626dc47885a70eba1d6c2c2858b0dde1bdc3a489590a7e24f435f8793002e0c1c266408786d2003c1ed8031000a38b402b800d091200044a281fb1252037c00982e709ee08a44aa8633047a255c134892f031201941878429010e19e44bf828b00e20e040e381cf103e0064733893d100e21042968147066a0bb405e8245023e0e6c164808b04660c2c4a089bd060e08d4304826d12710c3e032800500ae00044a281891c5a003406f81d3055e0d6c33582970f721b644678821026a0dac1be893d0e123b9a157ca1705621a1c63d822b21363b2c19481ed12721e543e0893f16c61c4c4ac426980ae09a4335867906b6397c2144269800a015c000894504d224f437a857f0c6613dc06f8437055e21447ac82d308520dac11d8e55035e0d6c4a682970f72150c54b8a56855f1bd402b88d10bbe073c21483b51caa0d6c14b88ea84d3075c19a8709084908f600783db00ae000411489550c6613dc0fd8929001a00144a28437006219d437887af047a25342a88257125e15cc0d78c971b6e095419a85b9127a14341bf835b05a60a5c7c986d884af0194108856b137109562a885910b5e2e6211ec7af0de2003c1ed863309ee150c0ca8565191e16aa114c00f07b613dc02b8e2d000207ec49480df000a251421b80310aae2a3c1a08b0b1ce605b406a835b1a0a367467f895712b224e40ff87df129a083c4978197120603ec08c8fc31c3a29ec413893d038e11a4880420f8aca13dc81380651a26207a0ffcd0512ae2a3c1a08d9d12b21e742ab8d3f1b3e389462f893d0c321bbc49f837f1a2a071c4f540d5868238b402b855709ee00140008945086e18bc06a87950f4e0d8206ac00500ae00044a282970cd638b406f85571ce62c2c1a086d9119e208406a80fb1e66065c4a69027125d0356547871d14f6357c0e386ef16e5004e02b8e2d001a000449480df000a25141b4843701aa25542ab8a8f06822c2c73980f9033e253400980fb09e60d6c38e81ff14f619ac31781111abe318c0e386ef196903560598057000224a4002894506d210dc2e1863301aa0d6c33584f50f7208a4214828d0db2083c46485431096253407c83351eb224f2114c00500ae00044a2800d1c5a074c157806f15fe2a645198335125e06e449e894d0dea0df42a1813d1cee0b4a06ac00500ae00044a2800d1c5a1ad450b82bd0a22419c54c86eb125e1e5411481d3074e035463d895702da0cd43788385093e270c49e42298cce001402b8001128a10dc00684890b9210a434d806919ee25342a184f3027a159c5f941fb9c5a015c00680050002251400783db006212242e4803505ce01441ad86b5142e0af4288906716b21bac0a589550c6615240d0869b0fb21f044a6895909e6354c08c85851206027c71741a1857a1bac3ca8001074e03544ab816d0de22c9c082414b857a003471686b5142e1444375800500ae00044a284891a86) (ReplayFast.packedGroup 6 0xb9c2878ea107b600040dc81b3070e24bc00c83690096014200cc32f086e004400482e700ae00340028001128a003c05682932172255440981111a69004600482e7065e38b402b800d00021394008835b09ea13e41ed8ea11299004600482e7065e38b402b800d00022c741ed84f3129a00440d980a1125d0046006806f00a6004400c84d709b60cbc02b800905ce38b458e83db0c6e0004279894d091e12542728005128a28045d985bf0ae209bc15b87df12ae10a44aa86f1039636ca050c05700020cbc00482e71c5a003458e83db09e625342488495000a2514007816d037204dc4728386802301bc029805700020cbc00482e71c5a003458e83db09e62534248849509ca003c00580110a66027c1c380f902da06cc0808a43125d01be029805700020cbc00482e71c5a003458e83db09e625342498491092a00144a2852b0aa214c42a7838712aa4024409880f1082261c4f38ffb127a01bc497806d03662d3c0a7842906d63082037c185026d014e02b8001065e00241738e2d001a2c741ed84f3129a1ad424a84e5000a25140078369009619141ce80c300261f64497816d208a446200cc32f00ae00241738e2d001a2c741ed8637000213cc4a684e5000a25140298955003209bc1428279085224e403780a114f21a6471985850b1e0e1c481895907a20f62029c32f00ae00241738e2d001a2c741ed8637000a00044a2800f0fbe067c09186fb0852253c027c1cb107e24ba00cc32f0926123c00482e700ae00340028001128a003c653893d01d238a44ab86f10f5e2dd40e58429169e006449781e3070d00261978e2d00ae0034000800909ee13f427d83db06b6253422b84430a9a2bea004c1fb065e38b402b800d000a00044a2800f009e0da4148805312aa18d406a893d001203a41c381011ac6204c0e385dd0396201c41b80ad0852076c59183db125e07b422b83af00f20d6c35a85090c862a5430e82eb05da0bfc1a240798f7234d2004c05700020cbc007804f06d200144a2829100a6255406a893d0c6a037c00483db086e0c344a6855100f2255c7148571002203ec1ad866b0f721b6400388cf08522a7c71181db125d01e602b8001065e013c1b48005128a003c00483db086e014c4aa830d129a037c14880d5127a18d433a86f104ae2dd449781cb0ae610a403c8e2281f7003402b8001065e013c1b48005128a003c00483db086e014c4aa830d129a14342a880df0522035449e863503f60044299853901f6175c0e584291c4624bc12b89570fb21a1c5d640fb85221fcc10f8065106e24bc4368dde81ab18d40e686f5172500261978e2d00ae0034731800906b5014e7168057001a014c06a83db08ae110c3238f7481ab38b402b80530aae037c0028001128a0cbc0278369052207ec007863701aa0d6c33580fb127a0ce43818e250f2a1b644678a9f03b63d2c497842903ba089207dc32f0cd6001402b8001128a013c1b4829103f6003c0068e7d178a1e543de8065129a325c49740d5865e013c1b4863700a6001402b8001128a0a440fd8e2d001e03544a680e5125e03ec4268859024a24f40e68bc517260b3c03386f706d610a45ce8956824b28542ab83390e0638746ce8743127e256438784e081f718dc71680570aae037c0028001128a0a440fd832f001e201c41b8f4b08522ee449e83390e06077470e82e881cb409c071c98903b50356029832f009e0da40fd800500ae00044a2800d12861f7c49e8c97178a01944974053800a015c0008945065e013c1b4829103f602cc716800d001e0e1c0808813101a203c40389fb0182076c24d84a1125e014c1ad8a1501c60f6c02e86370e5a0a842a081e901a9038e2a98e4c81ab153c28687df0ae633b42e085b70e3a06742c2893f1b56240a029c057000200144a2832f009e0da4148800f03f60404409880703b624bc07280c100ce10a40308a7d1a6a227c3ca87b30f4e25344ab89590a9e15cc37d83b50af2286c759812a809f07ec1978e2d00ae00340028001128a035430f85cd0b96173c2e880fb06b6014c1ed863312aa038c4948557009e0d0468281ff214233fc4ab879512b224e412b81a681c70cbc7168057001a014c1ed81fb000a00044a2800f0202204c4078817100e261c4f389b705aa24f40e9894d0a8a409c75e892f01c6255a029c0531c9103ee02b800d000218bc31683db1c7e255206ac1fb065e38b402b800d000a00044a2800f01aa0f6c22b844308122ac40298f75129a39241c38a1106b503560fd832f1c5a015c0028001128a003c2e1843701f6255454781250fde25e451f847508de24a42a08455009e0d0443c80d511360d6c2a58d0503fe428467f89570f2a256449c820f034f09fc1e7892f082a27dc0d3412580ae000407d8955065e201440e8829024a013c0d380d5125e0d6c81381d31299049646488051c5a015c00080fb12aa2a3c197843703f600144a2800f070e0a84080854f101e279c0e9835b0cd60a5c36c87950f4e082c09241d39c5a2a3c0fd832f001e003435a850d0fbe1bac13782b11e9610a20d3ce2d00ae0394547832f0002155c02783411ce603546db819706b62534481844b19fe25647e1893881f70cbc21b81fb00ae00340028001128a003c0d38929009e03ec402881d10d6074c497826912ae1bc4628894d0aa206bc64b85731b6e)) (q (ReplayFast.packedGroup 6 0x23f44868d2f01922cb46848b6b1202178c483878312460e3488c901d02de242c077831b05a1009648b8003002e24842e2891d09161884350802511fa146c0de8cfb165a23fc48380a1120a0a240758913008227542a68e45149e2cac57787950fa211444848923124a07c433880dc81d7188422984e90072152446040a1922e122c001802511fa06f428d85c5123a1a8400b89210c4200fc1cd82b913a22cac48980f7121a242422980a0804b245c2e2891d0d42000c00b89210c42122c01289050736244c22980eb018e23fc7f380d6818f171448e8551067606ec02180c681d7171448e8031006a23fc2a8833b0376031e17589851702242448680a183ea0f5c0894025922e13c42e2891d0d4218842458295004a00cc01b88ff122628a40dd8e4512161e543ee87d10dae248c49288c90de61c441db4025852a084c48b84f10166171448e86a10c421b34245856f1ab2243406388ff019603b407780a115de0c6c49180250f561c845a188e28143044410985c5123a1884366848b0ade111c48580a10f2a1eac72289230cc61c144e28d728143245c48e86a10d9a304447181c903da07c448389090536067a012c0ed02221f441f5859303ae10c421681510142009416183a902520d4420c40cb811e05dc81740c7923a154451481bb01e229ac1928dc3008a007c06d891307be240422987210fa206842dd808f02e21b7200bc48b0ade111c2e2891d122e1bfc3f1825b1c4215642a790f7120a23f4489813f0c5600dc2758453123e1a8414a83db0bce178400b8d890e1e30244868741124a1b1c065890721f2248c3cc8b5f03da07c448483e7053610c40ce816d018d032e2e2891d04b624142458559122618ac71088fd006e247c14a8c09121a245c350845309d61f8c37f856f0196242c0e480eb11fe0d7c48481f116b60862075c48b122e03f40758c111aaa1e6449140cb8b8a24745778a2913be248c47f8901071a19c43cc8183199e434200bc7e3067e0c9c19988ff121a03ac0658865036a249441c85bb002e2b642c2808f13e50f6e39e87470e1e0c9c16fcc09121907e616f81e4822b03ac0ec833713b1043601f84890b8a0a8c0fc8099021a2ba456a845f022a145c55943b58406014c13543a78faa362c07a415582f60552027c09b009e03b40518256874713fc351828117190e866ae8356873b15443c0439b9562382a1c3c50f0372163c3e48a6086ef1edc5be437381b60c221b4c63b1c6a272a1b1c55306c2373c2454361891212dc22c8509002a11ec220891a86bb1f24678435b951e153c3a2434f8b8e1bfc6768e9306561c9a1a4c2bd0f8e0d2481f848a8693144467543478402192463943458f72258a197c5c90b8e149450b86b30f9a1baa187c29117710c3631684f10d9d08d604f80df0222165a07dc54f0a1e3b1c11a400d801a03ea089c715186103ee75680fb0146044c036430b814a143445942b38566240a054c0a912050c1e707890285ff25f448142f597aa240a175ccb312050b9e5b6890285a31be448142b7944e240a157cddb12050a86677890284d3148c48142579976240a12acbe31205091657c8902847b287c48141e183c2240a11dc5b3120508d65b489028453424c4814225a02a240a108cff31205083e1f18902841735bc48141ff9fd2240a0fdcf831205036606c890283d33c6c48141e3941e240a0eecd331205075e652890283a73bd448141c3997e240a0d4cf351205069e6058902834b34e448141a19432240a0cfcda7120506765a589028333394c4814151987a240a095c1510255065e61f890282d7314c48141699892240a0b2cbbf1205058e5a0890282c305440e1414b87da240a092c3f71205048e0cc8902822306a448140fb87fe240a079c3f3120503be1f4890281db03cc48140e982c6240a06fc16b1205030e0a8859c814b164448140a38b2a240a050c1651205027e0b08902812f05445014087832e240a037c0a5120501b60b4890280d71004481405781da240a029c3fb120501460518902809f0694481404d812e240a025c9ff120501260c2837d134100660ce8902802f286c48140138a1e2d12008c0370619003e1f88902801b03bc481400b8bb22a32004c50d20a900160028e2d00ae0034000832f001e251400482e70022002c4a6801307b6115c221804d1d4e11fc58e850b1d6a11f44aa836906b60e1c2a0829300f2064c66e401380ae0004005894d00220024173832f000a25140078437002618dc00c89290092005c4aa806b211e021c4ab893d1d7224ba00cc1930a8a3eb2009c32f086e015c000800b129a004400482e7000a2514007836900a2012c1ad8013029605742a28d3b12a9002e00482e7065e38b402b800d000212242e4850f1d420f6c005835b0d6a00641b4804b142e419c3228d4300261f644aa869b0c6615240d04019801a38b4197800b06b61ad402b800905ce143c75083db086e00440028001128a003c31b806f070e02b44aa8a150fbe067c37189950d0e06cc027842880170cbc7168057001a0024173850f1d420f6c21b8011000a00044a2800f0cd6014c028829300de0e1c00c80ad125e255403685730a9e044407c8e7d00162b0a037c32f1c5a015c006800905ce143c75083db0092027a028c00905ce0cbc02b8369009601440094053865e38b402b800d0012) (q (ReplayFast.packedGroup 6 0x1cd43dc891e836b07f4021832915d209bc0788b4d02da171448e848b088e244448b87bb02c2047c2a0852b0a5e1554489845f19c2022c575808703ba24040da868115ca19442f882c3121506d63dd859f04de23f42e2891d0916245c48f8527058a32f434788cf096a2a7c0308c6a82c3036c070890112160df420b8e5d10da071c53e822d197a285c48f40dd83fa010c1948ae901e22d3447e85c5123a122c2238911122e1bfc06e85571b92157454787430e8e34545858d791202058448c871b0bda14dc483808109de249403884b50d56161c40c86e111220b1404582b680b7171448e848b088e245c00b8911000606d44898dd50aaa348c5838ab1123e00b448c8ba5052e13b43de8195095231bc48582351242372402d89010587071c11cc37d1cb908d614b89170d42122c38a909d166e0df43778dc7120106d617780030086171448e848b088e245c00b891108ce114c275845f036a24843138715046a24642b785510e6a2bb448f890b0d420a5c59b87b9197a1bbc5af8a7d1b8e07b40fa886d120224245e781dc846b1c5431384eb08a606543dd854314c6131c2c488b703da07d40f1c1dd121106d648b84eb0b8a247424584470dfe155c6e48341151e24045c38a071af2247c3ca89070d42188c14b86d7170a01c20cfcfd7204906762c482e0828f06343da85690272208c4c389b710d2169c209813f8b0a16241de81c08193064c80240af88de1b4c39f867c804b13c40cf4017922e1714001891d002e246401288ff027e0cc40a3890d195603c406489f511fa244c22f80af120a067424280ef05d62ff404f801f04ae0c440f185970efa0b1c1ee839e833b245c7e58e27036902be0788cab0086261467080af05d5051e070870b06620bbc0ce890503b2051c54d8a04833b171448e89e1120e08e40ce83310916245c0f9823511fa26b40db8aa9198a38644898921123e09bc229862b06ed08d62e2891d0916245c277808f02fe3f2c143882b1052201c42b80bd204a018c4908dc9120106760708331090a015c1758a8b14d22b9c018892111fa24143148287181104fe48c85c5123a122c48b813f121a08e40ce88fd1aae260c01e8909041a241435781f1046a216c42e8ad90432013402b82eb005e0cfc22889210c5221ca10cc589012627c20cec219033a241419d804305d5067610c891709de08e42e2891d091607cc11a885910ba20dc4438a7d033a0bac19f89210c520b0c30384531226375448f829513910b0e2e2891d0c52122c48b85fd0d42247c6ea89130a863e020cec045003e244c229862b08c6400c439890904de1a740ce42398b8a247438787170e2a249449087cb0dfe155c5b742358b8a24740f9902505f2248438787170aae0cfc6c487cb124908662e2891d122e3f2c4148857043224140f982f90c0217ec11c42198b8a24745cd833b008624844c2900b03ea242209fc9190b8a247448b8cab01e20c9447e84ef019204fc7e5882b105e201c4438a7d136e08644828b9b008636ec4908e6b123e1edc1378cbc8433245c2c4817f011e13bc2e2891d091606d44898dd50aaa3734022891f023e240435082950a7a14dc5ec8f390dae248c4838795138906d648b858902fe171448e84530a06247c7c08d1d0a86248209fc32501e2121417580ef17fa007c8098317060e01b416583510b2e1df41cf40c9995623f419285f70be608e417580450086244c3158904804b245c00b89190916111c2e2891d0006009448280c9123e1a046138ae50ca20aec47e84ef036a248437f87e1067a2cbc09f8e5901ba1b9448985410e1e1a7401a8d4f0472204c406888710a611cc2fc82f9121a07f44d980ed01de15dc81a801b046a10ac1a882ca836b064448b84ef0916151c8028813102e221c4db80d71d92244c49285150f9e35f2064c917004a241400b89190b8a247400184ed0d42032447e8191036a24843db85470c422ae448681ff1226067e229819e83ff011c2e2891d0c421edc735826f13021b5a0dac917019223f42e2891d0d42005c48c84ed004a2414245844700061bfc19e8a8f01ba08e40cf89130aa6365445d88fb0e862cec21380270056165c12b8726833f188c2a2803519e6353a06ec45108a622ec48940c9922e009448280171232171448e8003091600fc4e8890d014205ec2c480c912420cf45f48985122624242a28093158903260bd8f8c814300fc02681fe804b245c00b89190b8a2474001848b004a247c27686250142244c06489210f6e151c06e88fd0082145c08589d7020a401c0c38113855e2402085c27d051203ae4848b95120d037614a8033022d032648b85c5123a005c48c8025123e13b431280a11226122c22380030dfe2fa42a98a751a6223f42548295006617c41ed81c70f2a3042050c91708a600e42a28fb6804b245c00b89190b8a2474001848b004a248447b8b2f027e23f448985410a0200d42298e851a9d00962458681088e171448e89170a8e20d431489130a2a106c524852b0a5e17c425a81c700c2009447e803309de064408587f3164a17d2012c48b0a2a151c48b8d2f057e09a448084ad1036401c2c4879517f2248a00bc5c5123a245c001848b0ade005c4908025123e36143408df30fca24ac28c89051cae23fc489862900c2114c01c85492012204c406880f110e214c4f38f81204a) (ReplayFast.packedGroup 6 0x1bfc8178d790516241a023c917007623f4277802d11fe171448e848b088e005c48880031562011c024890703aa35e484c86ef0dfe14bc4848921083609fc055891e8093245c277818f0b8a24742458447051601244858ae518de247c2548d311242275c064404986f6268201dc917005a23fc2458447002e2444001803f007624640c98049122601645f48517004e248458f85470f76241c064880d101e205c4fd8987136e266c02d890100ea0abc7288f95079a242202dc447070204d42b48061198e248a024c917005a23fc00b8911007624640c98003007e171448e84670a8a139c22f804912421eec3138d531572162406840498916111c37f8a8f1af2241c02d890100be242c19b8b550091017e2458d79120e245c27385450326171448e837b02ba204c407881714fa279c4db82cf1e06071c4928ad30be20d244848667123e02cc3118e6880b7122c2238d79120e064c1c0804912160574407898713ce04e41678569038e1da44914049922e139c0c985c5123a122c572891f0d421ef4311828d151100ee001803f005a23fc2458447002e24442e2856f0736244c01d89210dfe153c5478a1d022a43da01dc03f0b8a24742458447122e1524313803b12162b94580891f120213a43dc8185020a2ae44eb890d04de07f418e8ae88077171448e803b12461ebc379837f21ce017a01dc51b088e1a2c47a8cc71bca247c03b89010f72241c1468048805b171448e848b088e245c00b89110006016c01d89190aa206e40168905021a15741cd8b8112122484489890d0d5e189c229871518fd00b624584470ade2bb44858e6d0f2a37a4480803d0b8a2474488821301d6359c4908629005a244c058891f19ee1f344918bc9124902c61be848b0a36245c35084e90c7a427446481731096066480e8077120d00b601e848b088e15bc57682131ace242c48880eb1bd224041be8e6d0f2a1544744851b037217146ea852112ee1784013802d005612d456a8b4d00ee0d0c48382c103920c6472e81730b2500ee001805b007a171448e848b088e245c00b89110076244c6ea855512ee145c48f8b9100562e9427689011562063448280eb02c100ee001805b007a171448e848b088e245c00b891108ce114c273845f0162241408689090d5e02cc01d89210dfe155c6e48c59151e240448f8d791abe06343de86230dae241c38788c914fa0e0444c886d082607d41e680d1921a01340e9403b89162414484803b01670a04139891f12e2241a01dc909120a245c27385c5123a114c05980fd0b92122c243803b123e1a04572851d057a1944693890b1ad624041be8147124500ee31385430f7623641d1843900761fec43b40b1922e139c233800300b600f42e2891d0916111c00b8911042618ac07580dd123e1a843de87791192262c51a80b1120e1a3c06889210cc6150c31c80ab0c061bbc4b6821681a31ef401e80eb0dfe3724480818d15120dac1be80811216038486440b1922e171448e891f0d42122c488803d01d618ac223823f01a224846e48901031a0e0405840d18b8a24744888917123e1de453e886d119228d442b898b0f7a122c01e80eb0c56084c233845f09ce1ca42a18639204a198c0558603121a1bbc10b8a73038e242416085f114da12a42598ead009a034206ec48b0006245c00b891100b600f407584e7088e1a0428e80dd1bca24844808543031a0774483838105b6265c2b1886f096a2084030813483bb00f465080b712c224242b18a391d5903ae14282790526241c4848ca1123d03762458dc912021bfc109803d088e245c340851d0c9a17c404080dd1246051c142827901d503762bd87d3016e34fc0f2408186fa0e0448581df120d016e2e2891d122e005c4888003091623f406e805b120a020448c81dd1baa244c3158037046a24846e48215120108d601b862b08a60a443dd8543133a3e0210ac2910b8a247437f85570c9a08543ca8a070e7a0cb438782de842b122c34086ff088e19342f881c7032a037448b8215124615ec3e98de11a7e0dac72e890a842b06541c285690272207c4118807136e30ea0eec8fd1232065414880dd0b8a24742458447122e247c3de8779119e2a7c56c8fcb03ba244c2938453006e1ce44668c69124201846e48cc7120215a449141dd80ae15540228161036b0dcc4804161808a245c3bc88c910ae1894350816112422f4c6da890a82c34274812837d05e1020648b88fd002e244406e805b120a0a442e2891d0916111c001856f0aa22bb44858081123e1a840b080371226156470889210bc6371c6d8890082c3171448e8625122e1a8424584470aa20a4406e8161120237246e389210dde1ee416e41618b8a247431289170d42122c223856f15da242c2a8829101ba06241be8a89213a1e543d987a71242248c49286ff0d161d9c1ae87490e9e243448781f3077e0d2c10e898b10c5020624584470ade2bb4485855111fa037402d89050b8a247400b89110d02156c28c8e5712260184315803702c224846e48c89010105860b0816d031215d4480892316c21bcc10a890682c30a4483580c10392200c483898716c22a9c48040dd8916245c27884eb09de247c489855b1231016e48b8003002e23f402d890d01ba24840fe804306522ba413780f1169a05b42e2891d1222122c0da89190aa20e6c08f845f02c2))))) (q (q (q (ReplayFast.packedGroup 6 0xb449085470076247c27687b70c5a002c4898d871b5a23f42978191008e244414b875e808f151c0c88047102e0412023c7b7122e13b424588d1136e3b242d48925098e0c343368669120e248c3e283668017122c48b800b1222011c2a3848b122e204c40b8887136e012405088fd03223002024c17b1e2500ee00b802d1242009448285c70006122c6e089130092203440b89fb136e1fd401d4049922e005c48d800b1222000c24580479a9e23f480380a08077245c00b891b005a248401289050b8e122c0018dc11226002c48884e7142e151c01d84c50982055405088fd03223b242d489250f2a042201dc91709163704489800b12220aec27386330a8e2ed47bf803111fa27044d780a1121a0864484400b89ce18cc2a38d53019213044098817110e2384005846a805b000c00b891b0b8e245c01289050402122c5478d8312261514273802d1026205c44389b70076247c6d0891103263c0c49287190d661f1c2948c6708a20af45da803511f900ee0168817136e204c53e89171b06244c273854504c218bc01d8911068e1c3447e892503223c0201dc19317b63c0c4b185a9120e2494484858905321b0411e402d9b06244c6a788fd068e05744884025802e246c2e3800309160094488802d123e00ec2a085450a8e244c490843b08b62fa453a848111fa00c40c88fc5052a18c448b84ed008e122a01dc0171236245c016891f0c6213b40128911000600ec49087b7137e242c02c8813102e012444388e1122637fc2ec8e3880b3122c08381050066061c47e8b21120101263db86310916245c4098817100e29f44db88e1097e38e447e85d30a2e010408584bc8077005c48d89170b8e00b448f863109da00944888003091600ec489843b0aa6116c5f48a75090223f401882950322040c4098047900e29f47878cf90996248c7bd90f9120d00ee01c8fb50c62245c276848b110e29f45da8471098617547bd86cf120e1ec487c8922805b005c48d80251222084c2e38003091600b401d89211d7e1f8450a83630486243466c89131216242401c8637039a07bc511403b805a122c48b803b1226190c22d89cf0a2a23f4505803309de064400d801f020e204c40b8807136e3ec476489090552249201dc6350916245c2739009015a203c40b85d90bba279c47082d50e66242c3d68bcb1245009600b891b122e171c001848b0326009448f802d020a204c40b8837110e26dc470803b124218d439d85db0bb2358c47e89cf122600e4238403b8326000c50a8363122600e42738637176a11c478184510bba249410d87190d663a52016c48b0a8a151c48983bb124100960c980171236245c2e3800309160a4c27687bd0ebe15142a389131242116c53a8b9f1179005e00189170b8a005c488891d005a23fc01289050076012448f80471226016448c81930ef2151c4678921102a2fa4080803311f9016602389130526171448e86250a82122c22389170ab2144c70889210bc2178c3dc8e5700c20164483807711fa00cc0c7906f147d0166149854100b200cc07f88fd1bca24041c08a76808f0a4c2e2891d0c4a245c35085410916111c229854500721524274891912421bfc02d86670d1e1a2c36989071246233c4648383102a212c85c901d008e240202dc6ff00720a4c2e2891d0c4a111c02c890700b6240485c88130fde221c53e886b015d016e37f856f088e2d5c226807f1216248c25a87b306fe146c544818f11f901662b7805912022d5c485837b03923b4462a4059830a0e0488c806100c612d428d88fc809300ec2a08025005a23fc24584470d02106c48985450a92246449086ff1d26193464485f103f243da01dc917002e244401688ff004a24142e2891d0916111c001803b11fa012448984530c5600e40838813101e221c4c3837908e6246427284e90ade247c05b8681120e379472b890100c206147f540498006005c488802d11fe0094482803b11fa171448e848b17d2145c020892101d618a4024891f0f7201644678815020a06140bc811280b3171448e848b088e245c3bc84bd1232199c6f28e571202018403b8185120e04141c08d7e8093122c02080eb0a2e23fc2238681125604c46f28919120e24040648381105900ee2e2891d0916245c0198291147e204c40b8837110e29f4470803b122601244908629043e11dc0e386031f921cbc3dc86ef087a247a024c5c5123a122c48b8559165e24643bc891e8077114c3158f80804b245c01688ff0b8a24742458447002e2444001803b11fa063c01289190736244c22984eb006a01240818813110e035c23989210c3e188c37f891f0d020882024c917007623f401688ff0006122c01289190736244c01a84eb0b8a111c00b89110a82152449086ff151e35e4483828b00fa032c024880f0f2a261c3a3873d00e20cac3938ae112010126145818f00fa203c3f7898710d601c420b890106f6011e5ab890a804b00b447f8017122200ec47e818f0916111c02380250a8a151c4898921156234c459786ff0952247c6bc85f118de0a5c48381c700f6242a023c48b088e1e543dd87bd0f6a248448f89230d022b94597857b19aa37844858913038e0dac7438d4e804b245c01d88fd09de00b447f80171222063c2e2891d0916111c0238913004a353c01a891f1026205c3288887136e035c2d489210992) (ReplayFast.packedGroup 6 0xdac17681c7043e294c41c883b0baa2f42011c649120a0a4c48b848b1996244c274861f039a008c47e8037004a087c5c988330ba6279c73e840b206d008e32489050526187c2ab848b007a008c0b680490236370c02b8737030239b448c4023807a073414985570916245c0168b83121a017c149802d007a1ef40118e5d02360df406d8900805b06e40d5891912021ef411c400b9236122c66589130aae245c005890b005a00f466b89050c6e0734075805900b606e40d58ead123224042c4837d206e3974427879515b2317c6d5890c80b7073401e85570916245c5c1890d00b6017e48c8de90a36017c480405b8aae00f45c1890d091603ac011811b0a7a036c480837d1cba1e543d482230e79008e245803d01d6245c011805715aa0f247ca882913f6215c4338cb7148e2424155891e80b300f42ab848b02da012408d877f00ae060448c404982da155c24589170a6e036c480818d06fa246481b8e6d1cf6057c4268795123e241c53e866d097900b6485891b0916332c489855711fa00b40b68195031205f448c890100ae15bc73d80db123e046c025862f052e00c44828049039a371c5c984a50dee0b64491402d923623f4485848b1996244c2ab8917004a241402182011aee0d04661822d04de247c0f58299049a093c48482f50d520f340ac87950f4e0252012c4eb0c6e0a4401b81cd17722e4c41c85d911122a7c78f846e8017155c48b8a8b06721c0c602816d1c4a1d0c48687950e1e1c6449283cb05ee216c4298ad910ce3e5420a8ead04de23f46bb82911209001e00b891b122e171c001848b001624642b780251242153c1208913005a247c3178007120a2a3c02c891100b623f428d803f143a2c3c480890d030a017c4858703066e2cfc7128ab5120e1e542c0892280bf0df481b884f10422b6409a8061013a066202dc4e90c5e00d403e818f052e204c817888714fa132c2628ecf0da5016600b891b122e009449085c70016246424580030482244c016891f000e241454784e90c5e153c1a3833d0fc635045fd8eab060a23f455a89310e1e242c49286ef006a248c48686a50cd21e6436788cf11922054425885702020b4c18982f6800f00e448b84e90c5e153c245856f000e24447108bfb11fa242c14a80cb039a068410f8b93124a20ec2e986a51cc9001e48b84e90a9e122c149800711fa01f40c784611025001e317803900920a4c2b7851b000e27742db8e2502da3b1c2c2810107b2204c1e48837121a2ee4190890a800f0a4c3ca87d51a6a248c40986691cc242e4003890b08422402024c6ef0e06242c0e68d24805b005c2e3848b0006002c48c802512420904489854f0ade374428c8e7b0fbe24442db8585005a23f476380c30d66339432282ab120a24241e683d8805b005c48d85c7122e0094490800b1232153c2458dd1122215bc73d816d00060904489807d1026203c4f3802d094e2412016ce170dda242c48381cf1e19009648b80171236002c48c85c70006122c012891f0a3200b447e8e0d122613ac02489050402285c01a8633122e13ac2a4848b020e204c4078817110e279c4708f7f08e211442ec85dd0e661cbc16a870f121614a434281c48093152431a9009015a205c2ec85dd11c2358c4f6873312220a1c3ca8d4b120d00b648b80171236009448f848b001624642b785c7000637dc696891312221524319802d120a00e48048813110e11c421a85dd016e27b401dc285120d00b648b80171236002c48c848b0b8e000c69689110a320af44d782e7065e24240bc8925012616345624025802e246c00589190b8e000c245802511fa37dc489848b005a00ec48282930512244459689068077122c1378b311202245c27485490a3618b401f80f702de0414409880d101e29f44fd89871f2a00ec2da8e511222011e1a289088077122c1378b311202245c0308077026a241c20282e5122235d4484402d8a9218b42458917005a00c401c8905040200ec4098105008e01d4480818502de028448840478a3616d40cc8179122100ee48b84e90c5a122c4438a7d1eee249401d866d0baa241c2358b2d098624443dc8c0c807713a436984bd1cd21a743dc8909122202643c2402d89d2041c409888714fa0dbc2394025922e005c48d800b1232000c24584f1004a15042a48913073624140198295019600b40b681110202244403c8812805b00cc14a80d51216245c27880cb0916144c316856f1c8a16e43ca85931a6a24944098f77147e040446489110306262c480821f1a52072c4834025802e246c2458917001624642b78025122200ec0b6817703062404023826f051e0a0c05a89071212041c1d4814b1026205c2178a7d11c21e5401640478006005c48d89170016246401d816d09e2122c023891307363914482879500660da2023c4f10c5a00d4083843f102500ee48b801712360094488800b1232171c001891709e218b4245856f020a204c40b8807110e29f4470802d0f3e1eac49289230076011c48985130a9a25cc0d085851bf5011e01a8b88807704144098887122e13c4137829505062414484820118ca386c489808b00a23dfc2608ac4805b18b424589170e661bbc2e986f50de212f44858923051e1f746f18906804b18b43dc818f052e0414409881714fa238483184bc8017005c48d89170b8e000c2458025120a)) (q (ReplayFast.packedGroup 6 0x368c19d822f15fe0bac48f860b0c12071c0f5828319a6338c484890d120209940b8890f05aa0f4c7cb884e804709bc24589171ff60a5413d884f123e242456c8df30d6e24647e581fa802309bc2458917145224640088905052a09ec143891f1212241c6ec8bcb0d6e338c48989231202150c3d681fb0316066a008cda31c02247c14789068017005c48d800711fe171c001800b1242008c008890500860cd401388fd005a09bc14b8d1f123d00b600b891b0b8e000c48b800711fe002c49080230022241401388fd066a010c070848b005a24642a8804b023e05f4078890d00923e6c48f87af142e1a14491402d802e246c2e38003122e001c47f800b1242008c0088905004e23f46c689130f76150c0ca819b122e000c00b891b000e23fc01185c7001600444828921004e23f46c6891309d61eec2a1802d119e065419a804301c2015c625811f120214bc02a890700e2018c40f8823100e26dc5258c6a80ab008c48b80171236001c47f80030b8e002c0088905066a010c070892103a23b9c63d83b1123e011e0fb8922805b065419a804301c222a454f8ad9133616a47e584c900ae312c635811f1202018c2978569120e248c1d88ee6804f36344898633122e316c02a8a83123e241c48c87b9051a2f6c53e802c8023248424580471226004447e803d01d6009c2a886de804f004447e86350916245c48c87bb09ce00b44438a7d00b2009c480805b124615ec384805f082e10541b5838106e20ef4483890f0d221db43a782051249017e27385430f7621bc43588a9146a16a401584c10bb211aa02dc385028d009e01e80e10afa01d406281ab02920dac1d98399082e248c095886b0de20c2451a802680b300f4070848b122e06340c089010afa01d406281a507661474491814d123d00b648b84e70a861eec070848b11ba00ac37889230af600b40c68bdf120100b6453886d082a04fc2d440118c6a245c2758291005a24640ca801108c2176446e802a805b016c14880370c6a038424589170ade154402c821f107220dc4448a9f10da01dc48081af00be00b46e18907063e2f6c486891f0aea2d4c49187cd070636a44924077922e13ac2458189203e02fc49184c51bba10d42374059891615bc02d8291006e245c275863501c217742eb81cb120e017c480818900b211844c8886d0996407c369892300ee247a02cc48b01c215bc02f8901122e130c26286d3123e0164403886d203e248c03bc7090fb2378a02fc07f1c45016e1488037122e13ac31a80e10916233c4648889153e262c51a821f0bb617740e5802b08de241c48c84c50ade016605f80bb031201847118900808f038424589171c3e10ec6ec8555008a116c6eb89f511fa247c6ee84811232243414889230c1e00940a68a871e55008e00b891b122e002c490800711fe171c001848b12161bd401189051ff621344278851109620dc53e8ad911c221ac013804700b2244c70f8dd711fa3f2c48c40598dea009c31a848b0056016448c88fd0ade00f40dc8de901d600b45e78900808f1bd401386350916245c02389130056016402d891911fa241c2b781a3007a146c744828506f600b42c9840f17b6249448f83cf12962422023c48b122e387c6ec804508b623f448f822509e2011a02dc6350dea122c015891900b223f401e80770a36066202cc037061d00b63ca87b90b82146448f402b8a862a32013c5410aa21cec48c4023802e246c48b800b1242242c37a800711fe171c001848b1b1a244c31980270046150429585510a6224644218a8d11ae279c11990371eb224041b5890700fe021c0a740279b1a244c319820100861bd4245891701e200ac02b890d004a00b40138713124a14a448f84e90f720164483804911fa273448c8543108501263dc829702fa3e6a011c0171236245c00589210006171c00388ff1b1a244c31982010086242c37a848b0046243401680270e262494024805b123e14a450b805f057a0ac447e89071eb20dec427884b104221ac0388ac90369017e3598c671c761f343e081c71232248c16a854310920eaa02dc049004e1c4c4928d8d122618cc245891709d21ee402c890700b60a5c14088fd1212273403b8919033a069a02dc7b900b2241c02186f500b6175c16a884d109e29f456c86d7068a1a7426384cb1212056c14c823c80b712f460b8a7d06fa21b4480841501b62e3a02cc28d183501266c689130c6608040218917077a0f1c1e480251212184c0b4826f05320a94483891f1eb219b43dc89e91099009e6c689130c6600b410080430dea122c48b88751246012417b83bd078e0f241e583bf004a2424492890f004e184c0b4874f1ce209bc14c82a50f1623f4483891f0f2a13ac3368d4c80931bd442a885d13ce2384119903705aa3d64395890106d6071c48387b900fe3cb448f402d8402010c37a870f0c16185c01282f710aa21744f388e105aa3d6439581c7120e1ee411582b1123d00961e383c903c5008e100804312161bd41948b81023e05b406d89010466213c4288ad911c2008c387871f04121caa011c329062a278c16583bd1f2a03ca005c917002e246c00388ff0006122c2e38ccb1226155c005861f142a192448f89050526008c48580e115160ce4381816d1c4a1e540128031006e2f4c47e80f100ae2b0448682471231009614984e90496) (q (ReplayFast.packedGroup 6 0x246c005891500122444001880f130e20344298813110e20dc40380190f2a008448984f30a8a11b424b849b026e2404029891f142a24ec12c8add120e248c482879b136a24946f788fc80a71e5400384b70912005448d86ff001624543d887a50c46248c4928c330afe0eb43b786010c0a178417c890d064e1682010c007096e122400a891b0dfe000c005844108b22fa42a98a75117623ec47e8361120a0c9c48f8fd9121900660038489122a12dc00a891b0006205c4db8813110e002c0268913088211645f4855314ea22ec47e8361120a049c48f4009800e122448a84b7002a246c0018817136e204c53e8887100e002c0048019004e24640268913088211645f4855314ea22ec01088fd06c2241427288cd123e128433b404d89e6151423c846c804f001c2448915096e005448d800300162b3c3e487df0faa244c492891f124613d434f8623192900660048007096e122400a891b0dfe245400187ef10d6203c4c3880d10a6204c403802712322b3c2a78913005a24042b98bbd003206cc47e8051009a147c4834051800e105c208826f04fe0ef41e883c91212249448680a704062a12026c007096e122400a891b089a248c2a786ff00160dac1bf890b01ce2d5c0ef82ed0bca0cdc190873d120a3f6c486402d800e12dc24480151236245424f8381070a0dac483868d1245009e0048007096e122400a891b0dfe000c3f7886b101a214c4fd8813110e201c013890d005a249402689090406014c1de83d1078a03b4028890f082e0154480808107020df4483890b06423aa202ac007014e122448a82291da6137404f826d024608dc47e890709f63d22029c4151f5e01461378203000e029c0768053076a098c0b284dd123e0a3414b890711fa08dc105404d879e011c20a402d800e1c6c0168909008e105c20a83bd07820f3448780ed014608a43c689010e9e0e144914047800e12dc2448015123609e41398281120a241c341891e805b001c05382030d8a0ff411d826d04d61e2c1378417082a0f0c48782370e9e241c1c18922804f001c25b8489002a246c005891500063ee41e583c707922494484823b0e1e3e2c17c89050c0a17e455d89130a8a30ca004c0070912002c48a880f130e20344298795001224347dc83bd07960f1c1e48407077e249448480a3093e243c36289010f1e02a43a789190f6a248a004c795000e12dc244801512361bfc07e8023123e0024482832b1d2615dc48c87a91249002600384b70912005448d8003142a0d8c4898813106e002c00488fd06aa0d34484890704e23ea2004c00b000e12240018a1506c6244c3158915102620dc4038463052221147a589091232241c14f86bd0011008e3ca8007096e122400a891b00061e9c3de87b3124a2464491871b159e153c1ad858f12e6362426784d509a6143c63b805d06020c0c0174017800e122448a826f054e321447e40118f2a001c25b8489002a246c49287a50f32246449180f50ae21aec2f08753072a3782007c80d10a6204c44385490c4e30cc302900a8017001c25b8489002a246c2e2891c800f245c00b85c70006001c47f800b1222004401188fd001e010c6c68da30676244c48f82eb09d6023c01689210aae37146cb8d771d3a240449182ad123205c40138f39120d00b648b891b1b1a244c275804306760bac100848b005a24642b78a290aa236dc0dd890b1b4a24045c08dc317fa18240b8890d0a7a011c3ca879f0f561704492892309521e141b3876f1212241c1ca83d706ea243a023c12f124a1e1448486a907ae2e8c606402d811e05fc2a187b715d5003e48d802311fa122c48b8905005a24840268919001e13bc0bf808f1f9620ac414880714fa212c05f8ffb006e242c48980e1087637642aa891f1bba011a026ca290aa2375c4858913006e0352007c48b009a240448c818b001d013602b8485120a246c06d804901aa242c1ac8cc0801f245c48c84ef00ae1214482891b0916003c4808ce30afa036c48381cb009218d406a87f3121601840f44049806200dc08d85551225003e02b8485091604b402489230af601342cb8a71001e1f144868051013e04a41ca874f085a1dac198853d0a5e242c08d803101a90146242863500a22ff4484833100b1013602b84850c6a065c02a805b121101260968917123213bc02b84850c6a15a40248909009a015402dcbfd064a0cc44868059921607bc0e68ec11ff50156074820f0251013648c87ad122e13bc31a848b0b0a169c4538a7d19f2118448f8dd91225012648c87ad122e081c0cb80510b0a165c2d382a9114e247c53e81f6805b122c48b8557067e37146658d971d3a240448989231232062c2758037004e1ba405f89070116023c04882eb1212007c14d8e1b0b2e065a013cdc5120215a40c58801100627ec4c38fcb027212141c58a8b1215008e48d848b122e387c54e8cfb1aae32ac584803d1226242c48c8909121a24140e681ef0c6e085c41c883315b2279c10c8ffb05d60cfc4904011922e005c48d800b1222001c47f8003091609bc00888fd153a33ec0db8d5719562c2401e8d1b15aa242c48c8909121a2414490804d1ff62cd410c401184de005c0058911000e23fc2e38003091600444908d77120a0a5413d8287123e24244838a151ba50046137891b0916245c008890b0dea008c48280430402) (ReplayFast.packedGroup 6 0x2c48a80090062003c489803511fa000c01c8905159a2444287809b0a9202942c785ad02f2249406981050f4609bc15e825f123d006e00380090062003c489803511fa000c01c8905159a24442a48013020a2034407881713f6261c470801b0b0a099c052401b800e12dc24480151236002c48a8003159a244428780190366240424f8385124623d44b9891f1a42249200cc0070a1e1224001809b019a31b40694013800e0024018800f122600d447e80030072241456689110a1e05b40c281791d862402007c007096e122400a891b0006110422c854d0889002600384b70912005448d85c5001205b4001800f0a82004c49085470a9224644898a370a0e110422c8a4f15c6006c00e88fd031e05dc48880a502d6070c0a886c88027003c00380030012004c48c85450322244c6b888fc801f001c25b8489002a246c0058915000600240b6800f1242004c48c817b032606440c3801900de244447e8901121a013c0778be913a20c9c0768925013e244c48282571da618ac2c284dd121e24dc48486ad07aa00fc21682d1075a247c49187b11b2500fe0038489122a1e543f087d7123e248c622874b0c7d004e003800902da153c01f80a5008224440c7818511fa004c4804041800e00fc052854f001205b43f18c9914c22404287818311f900fe2a78007001205e40b7891112021f8c64c4019801e248400384b70912005448d800b000600240b6817b032606440c3806f122223f44808be91226006448f8add162637bc2888c83120a249448389670c561c5c4848271181100660038489122a000c00789210012064447e8be9122613cc0058193122205ec3118017120a041c409880d110e214c61986011f15005e0058007096e122400a891b00062fa44898623122a195477f833d057200fc6398907130a0bfc0f686731212249400886ad0e2e1b3c7eb82f8801f001c25b8489002a246c0058003001e244c00b890d0e2a041c40688531f16402c48285f9149a297c7e482f3123d005e00384b70912005448d800f1226110400180090016006448c8a370a9a247c571862111fa05dc00b4019801e244c003848900162454001800902da05ec0c9819100de244447e804f04d201042858925123e034c1378364801f001c244800b122a000c0048627001e243400c891902f6064c0c8891111fa013c49287110f423f2200cc00b000e122448a84b7002a246c007890d0c4e000c004816d002e05e40bb816f122223f44808acd01362b5c2878905123e3dbc4ad8907124a0a241b2400f801e3eaa00bc007014a000c037800b001205b407682b303ae244449287110f463f22004c1010016001c25b8489002a246c00180091242005c31486270c4224144898a4d123d005e00c8795000e1224005891500122484001881711c22034429881314fa01544888059123e013448290251b26243448480a707ce005c101826b0d3a1b145158925052a0bec69088fd1232152464d8912809b001c25b8489002a246c00589151026205c4708009124200643ca80551222016448f800314fa013448c87dd14be1f444918913124a19bc27a8c4080b30064005800912421f943e78919124a013417d890480ab001c2448915110e002c02a891f00b2017448985491aa230ca02ec007096e122400a891b000611645268a4906c2236c482854108ee23f202ac0070912245453e8887106e01740054019800e122400589150012248440b88e1102629f444388370032244402a891f0c421ee402ec05f122601744828293196228aa02fc6210a9218e43008c3280bb001c2448915096e005448d800314be195c48c8d6111f9015600384b70912005448d800300160154314862700b72414526891280ab001c2448915096e005448d80030016016402d89050ca2293448985491866180402a873112321e8c3d7850d124a1d64491405b800e12dc244801512360874023829112120d5447e4059800e122448a84b7002a246c001800b0c0a180c02a8919146e244c2a48c3280ab151c61a4019800e12dc24480151236002c48a80091242205c47089b7101e261c4098a7d003224642a3804d120a18a417d892500a6247c6f788fd0962409c49182591201014e27c87b70771013600384b70912005448d800b122a002449085470006205c47089b7102629f44438021009a244c526891f0c4213e41dc4021800e12dc244801512361edc3d6891f20d2248a00cc007096e122400a891b0016245400489210006204c2e28019120a297c566891311fa003c3138549121a1cb405c81fd064609bc1228ae9011a00744848afd1b1e1c8200cc007096e122400a891b122a00244908003102e23844098887106e201c00c89130882153451b8ae31932247c47e890109fa019414a80c08033002c3148007096e122400a891b122a152461986010c0a3e1c7e4821d0dde006448f8b0315ae242423188fc8033001c25b8489002a246c3d582891246271c4834009800e12dc24480151236002c48a8003101e261c4068853102629f441b86ff0012244400c8919159e153c3f1825b1226326448289010c56127c1b58021123e014c48683270e8200441c9890907ce005c215405380163ee47ec8865077a23f413781bd085d00863f1800b000e12dc24480151236285449d8b0307b6241c13889088033001c25b8489002a)))) (q (q (ReplayFast.packedGroup 6 0xc47a580e5101624044db907f010d004600384b70912005448d800911fe0074326891f0042004448887b30f4e248c37e89248023008400384b70912005448d801d0c9a247c00488ff0aae038438580111b321c02010c007096e122400a891b001223fc070870b05da0dac005891500062a2c0b6801d0bca296c0a28901093e261c434881f14fa193448f8013120a0e4c484802112221c0420e841f148100861498416803b001c25b8489002a246c00488ff01c21c2c176836b00062a2c0b686531226155c0098905122a1d0c3a3870f0f2a107c488801d17a600c401e88fd09ee0a440108907075e2404071849e80430dac00384b70912005448d800911fe000c545816d0ca6244c48a8f4b1006201c4c3886d00e2104c480808707320f0c487401d8026241400384b70912005448d800911fe0384385800b000603c402b890d05d200ec5bc4013800e12dc24480151236002447f800303b2004c55e89208027001c25b8489002a246c00488ff01c228141b580031926244c3858fef0086076448a800b0c4e004c078802900ae0ba416482cd045a089c4838923071e0e64328826f0cf62444480891f0f5e05cc27a86608027001c25b8489002a246c00488ff01c228141b580031926244c0218915169a047c0b685410aa2246427980131202159c24f8823136e16ac01087bb1221004e00384b70912005448d800911fe000c02180e1023e154448c8541169a05b4502870b122a0e940d583b318962afc1cc891111fa248c483890f0f761e241e18012803728d44c7401989e640a200bc3cd011a054c05e4013936e21c416b400f94623ee2004c0090016001c25b8489002a246c0018915001e006c47e8be9122600e44828655002624941a4891f09ea188c00b89111dfe274415c8c730f96363c483890d05fe07b47a089090ce60f5c38786a304ee0bf47eb86d2802f004c492801b11fa003c003801702f2064c07d8918802f002c00384b70912005448d8003001e006c47e8be91226002401c89050caa004c4928349123e188c48a84f50dfe00c407e8017121a0cac2d08023006a248a00bc00b000e12dc24480151236000c007801b11fa2fa448980090072241432a8013124a0d2448f8623122a13d40188017123215140ae880d10a600643de8032803317ec2ff82f8802f001c25b8489002a246c00586ff0a9e163c3e480fb00320f240d98fb91202216c410802c8027001c25b8489002a246c00780090006006c47e8be9122600e448286550016245437f80310b8a007448f869f09ea188c00b89190a9e143c12d8013074e244449187a70cde1b3c4648857006a186c4864035800e122448a866f096e005448d8655065626cc4d4826f120e0e0c3304017800e122448a84b7002a246c001800f003623f45f48913003a247c27a8009007224140188545006a244419e89d1130a2434484801707ae05ec5324035803a247c3d280070912000c007801b11fa2fa448985450016188c48a84f50d3e064c08280339026205c53e89b70d9e1274747401d8ee2001c25b8489002a246c00780090006006c47e8be9122600e448286550136245401885c515ba0d3c28882bd1222246406980cf0a8a13cc0308119148a048c480401b801e001c25b8489002a246c0018009006600d44828abb1225003e0048007096e122400a891b1242000c00e89250036247c00788fd006600d402d400f801e24642a38007096e122400a891b0016000c01f89110192205c47088ad0c52189c4828657122500fe00d891f000e144424480030136003c48c87a1122a0024018816316260afc0bd858b0362033c48080610ace26c41cb401b801e24643d0800b0e22151c0038489122a000c00480310c4213e434f801b1222010447e809b009a241401c8365122600fc137850b01a5013602088fd000e12dc24480151236002c48a800f1232188400d891109f2151c00180090062274415c890d157200fc398818714662374480807314fa241c33986ce8083001c25b8489002a246c0058915001e2464310801b122213e42a380030012064401980351572241448981ff12190076490800f1232151c00384b70912005448d800b122a000c0048031003a23f40c8803309f600d4482891308821164232891f0c421edc00d8ab9122224346c789090d4607fa00ec921001e24642a38007096e122400a891b0016245400180090062026c00e8905007218a4489844108b21194285891f09f21edc00d8911007e034c13782a704be09744849007134e013c38a890c807f001c244891502da06c408287871201007600384b70912005448d8003013624840078009006203f432b8561003a247c3288511057a1ae43738b4901a6033c2f485eb011205040a1853e803b002c00384b70912005448d80030cae244c313800f1232151c48a87b7003624444e88d8f121a242438a81f50e622354805401b8a8e064c0648813102e29f44db88e100a5003e00384890016245400180090062003c48980350c4e152401c88fd120a026c2878acd1222006c00e810502da05e40698a6105ce09bc1518795123e24241b2825d0d462494528890d01da075a00ec0070912002c48a8003159a24443138813102e221c53e88e1115a249400e891f09ea1ee431c84ab0721007600384b70912005448d82bd0b31006e00d80070912) (q (ReplayFast.packedGroup 6 0x244c31380111216100c00b801912461ebc1bf86f305a6214442588e110d600ac028891918ae23f200cc01d121a005c4828007096e122400a891b001223fc001864f1226004448589150e0a19fc019890904f2008c1b5836d06fa243c4808ca90afe24943b780190fb22462019c0350006002447f80f1040600ca01ac007096e122400a891b0cfe1c1400488ff0006193c4898915001600f447e83531232154428685710fb21704533810f0bca14fa019c007096e122400a891b0006029c00488ff0c9e244c48a800b005e135c267802d11fa0d4c48c85510ae233d2016c007096e122400a891b001223fc001864f122600442018bd705560d5c48c8bdd00422402011c007096e122400a891b001223fc001864f12260044485800b079a1034436886f10d620dc410884b08c6004c80e88fd1202241c0d585111079005e00384b70912005448d800911fe000c3278913122a010c194865121063aec6dc896b04de242447e890709ee019c00b401d8016001c25b8489002a246c00488ff0006193c48986270022242c1778715079221d47dc892310b62154429867f1042279c43380131202008c16781c7003a2414021865115a22424016840d08221e54023402d801223fc0c0817d123233dc47e401d801223fc06d80110e52100c0018213068600740b681811b86154448c4023800e12dc24480151236002c48a80111216002447f80030c9e244c313871510ea248c1e48fb910b6208400989010afe19fc382836b06da1db43b7890f0e9e1f644928019123100762bf8007096e122400a891b0e0a0044485901d0822241c3ca8dbe802700444858007091224541be8173093d004600384b70912005448d800b122a002447f80030e1600441988335063e0ce44888905121a2484812885b10a620844338013120200740b9849f070a248c011891f0c9e244c01089190fb200b2011c29318f10076009800b000e12dc24480151236245400488ff00220ce44908335120a0c7c486902510ba238442c8a7d0c521714392833112220384001806f00ae007448f82930f720e4c515898f1ab2242434e869f0a8200c4492811b00d608ec05181a301be1fac6de8792803b004c4808007096e122400a891b001223fc008833912420cc448880030c9e244c00e891900430634011401d800e1224001800911fe015c009890100162454008833912420cd4482831f121a409442d8821066224440708551034602942868a61023616e43ec803d0ac6248c09988fc8027001c00488ff0006004c48c8551035e15cc500801d123e14342dc84dd04aa007448f8007096e122400a891b0e16004c48c800911fe15445ab85eb0bca14340d785730b7213743738585192e1f3449287950016004419c8921066a241418f890d204a217447c885b15b21c5419889110792055c616817d12120aac47e401d800e12dc24480151236002447f80131232325c3ca8003073a244c005891500220ce44908335120a0c7c486902510b229f441b862903e60cc448884f505261b641c98d59200619cc484803111fa2a8448340138016001c25b8489002a246c00488ff00220ce44908335120a0c7c486902510a6219c42e88e10c521c54198891101c2000c61a85410a86244c3278045123e3e941844011800e12dc24480151236002447f80e10e16002c48a80030026241400889210c52007448880211b8600cc0d781ab010e2afc48c88fd120e1eec1a989130c9e27d448f890d0ce60b8a019c007096e122400a891b001223fc07080030042370c0b6800b122a00444908013120a007448886290e1624040198919073a06e448988fd09ee0a4401b806503b61fcc40181c7130e1a5417640339202001c25b8489002a246c00488ff01c2000c0108dc302da0044490801d1222167c01189130882011457190911e21008e0038489122a159c3dd800b09e6150c0114021800e122400589150022248400e8911001223fc2a085550aa2244c48c84f30f7600840b38900804704f445a88a309361fb2010c007096e122400a891b0006002447f89150aa2246400e8911001600444908013120a1554489835311fa00f43dd80e10e162afc60e890701e2015c142890d030204ea00ec007096e122400a891b0016245400889210026241400488ff01c2000c51489e11232241c00e8dc30a561554489802112020e940a78085142632ac48f890d033e2792010c007096e122400a891b001223fc0708003003a370c2aa89130a8227844838a291232002c0098905122a0044490862900d2159c010890d177607cc81281c710b2216c41b8821043604dc018817505d500860038489122a002447f8003195603c447e8049050e409c0c58f25103d007600384b70912005448d800911fe2784483800314522464005891500222484009890502da06dc0d688fd120213ec813881f103a201c42b86e9204a244c4fa890c8023001c25b8489002a246c00488ff01c21c2c0018557151600442f385ef0e8e296c2d8801d1222371457b8582803b001c25b8489002a246c00488ff01c200442f78a5b00062a2c38585570bce1d1c2d889190ac61e543a1870f03be241c0b68013120a002c2e28285003a24343938b790f7e015c06c8582803b001c2448915096e005448d8003001223fc329891309e62a2c0b680f1156e1c6c5e988fd124a) (ReplayFast.packedGroup 6 0x6dc04d8eaf09a62d340148cab121a002c1538a3d04d601841de8fce801b001c25b8489002a246c00488ff0006171400689210aae003c47e809b007a005c00980571d5a046c5c1812101b60d0400c84d1099e070410881a90252049410640198032247c0058007096e122400a891b0006002447f800d1242194c48980170026015c2ab800f11fa00f47568121068224143158b83121a046c06d85370136245406680d30112310c14e825304a21cdc4848de10b8232dc491891910b229f45164019800e12dc24480151236002447f800d1242155c00788fd002e004c7568003007a015c08d809b142a14440198c430199005e00384b70912005448d8003001223fc00788fd007a003449085c5002e247c62c8a150a2224141d082791211005e00788fd001a248400488ff00060a4c140890511962422009c00f11fa00344908007096e122400a891b0026246400b87a90f7a1ed4492891f155e248a00bc01312320604001800911fe003c47e803d001a24842ab8025003a2404486832d190d004e00384b70912005448d8003001223fc00788fd007a003449086531226155c2018011001600845eb83870372241448f8925170618ac3d3890d00320072007c007096e122400a891b0006002447f800d1242194c489891509ee006c0078017120a00dc00f87950046246464b890101c6004a011c01f0f2a001c25b8489002a246c001800911fe003449086531226005c4828037001618ac007817d0036155c37f80230f7a249448f8cf1142a24343fb873c803f0044007817d0036002447f800d1242155c0018025003a240448680db01e20cb46e1811f035e007c48c802307ea2492011c3d10b16379c7c44017801e05f400d8007096e122400a891b001223fc00689210aae000c02183410caa281c3ca801701b6047c078801d1219005e0078007096e122400a891b001a248400488ff06821954503879502fa006c00b4021800e12dc244801512360034490800911fe0d0432a8a070f2a000c0218db7004e240446788210025003e00d80070912245425b80151236000c00488ff001a2484329891309ee155c008890b001601bc02b800f1232068c0528995061601b4491891f077a1ecc1bf86230cde305a00dc007096e122400a891b001223fc00689210aae000c2e2826f05220a5c482891f00861954673400f832a001c25b8489002a246c001800911fe015c00689210aae1bfc007890500860d0432a8b0b0e8e036c3ca8017804a2402007c195000e122448a84b7002a246c001800911fe00344908653122613dc2ab800b0c5600dc072890101b6021c150890d03e630248018601046220e2006c4030022001c25b8489002a246c00488ff00061ca400b8057001a244c64984410aaa193c22c8045149e0e74648890515c6247c27289190c3e23f43dc8293032a00bc01283431202036c08f400d800e12dc24480151236000c00488ff002e015c00689190346029400788fd00360a5c13f82910516247c4848905120e143435e865120e5006e0038003001223fc00b8057001a24640d180a5001e23f4037806d077a1544008890b0e52100c005801b00960474482834303ae078407989251212243c3d1846306da268a00dc007001223fc2a8853701b62ef4480879503120092007c007001223fc2a88003007a143c67e400d8016189c00b80070912002447f89150f76008427985431202008c00788fd0056247c1b288d9124a12640068d7b121a006c464402b800e000c00488ff007a005c043806f0022242c0058511107a00cc0168907057a24241bd890503e20724760901c801f008c0038489001223fc00b80211202021c2a1891509e61eec00586270006015c037819500560d4c5a689050652243438a800f14c60ef42c2806c8047001c25b8489002a246c00488ff002e00844808087000601bc48a800b04de008c48f803311fa00ac1a9827f0516241448489070ca22632019c007001223fc001803d1621008e00488ff051a0a4c1408297120e241448488fd00e6069a00bc007096e122400a891b001223fc0018017123e008c48c8033051a0a4c1408297120e241448488fd0086324c05389130042440c4804033804624640c080070912245400b891f09f21ee40058621001223fc001801d121a00cc4898045005d00ce0038489122a13e40f3800a805f001c25b8489002a246c00488ff004a240406d800301e20044485800b0882155422c8a4f192213542f1802f0a7e080c2bf890912461a8c1bf8a888057001c244800911fe2454001800b008a010c48983531209008e00b891f0f72002c31080111216001c244800911fe245400185510032008c47e8297003a243407880251202036c0d78c97023600c4642886d205a105449183d10f862492012c0111216001c244891506fa1362011c017123e002c31087b90032001c25b8489002a246c00488ff0aa2000c1ce8729013600f428781b9019a034c137801d121a03c45c0811b0cc6310a00ec1bf001500660038489122a12dc00a891b0006002447f839d122613d42a88011121605b40b9817d120223f406d8573007a143c08d8a0101f22f34078802900e609bc48680251832241a00bc4030022001c244800911fe000c00b818102fa24645eb88fc802f0074486800b000e12dc24480151236002447f80030c9e))) (q (ReplayFast.packedGroup 5 0x150c00c892304b2240404190270316207c792826f050e3b3445789068033001c25b8489002a246c0058915001a244400488ff0026247c68e89210006193c48980171232150c008890b001e23f427b86270aca1eb41d588dd11be20dc45484630f12168c484817f0b0a065a00bc007096e122400a891b00160034488800911fe004c48f8d1d12420044485800f11fa000c3278913006e189c0dd8beb0aa214343f28923160a1bcc13782b5172607244834013801e23f40068911000e12dc24480151236002c48a800911fe000c00989090032241400b8919073a328c5f589131242248c01b87ab1b25005e0038489002624240058019120a07c4312800f11fa0a0c351891509fa0034488800911fe005c49087b711c60e4c0188037119e2324489882110ae15548139025120224341928cd08033003c47e8007096e122400a891b00262424141800b0d46245427e800d1222002447f80030676010c6498b9b05d6244c4908627003224640bf85430f6e1d845408a2b1202248c46780db035a15fc04b8a9f00c2346200cc00b000e12dc244801512362454001800d1222002447f8b9b1242324c4898627001e23f4009890905061a8c27e801112162fac06389230c023f4a009c00d1222001c25b8489002a246c00488ff0006004c482833b00862612009c00f11fa001c244891509fa00344888011121612dc00a891b0016002447f8003052a18940098919073a328c5f589131242248c01b87ab0de619bc6ac8d4d121a1c3c5994013801e23f414a80070912245427e800d1222002c00488ff0006005c49087b70026233c464882110ae409c8128901121a036c0d680f1064a01246e18541022d005e00788fd001a244400384b70912005448d8915001223fc00186531b8a09244898901006e409c0328c7c8027003c47e8295000e122448a800b0c4a28b449184b7002a246c00180a709fa0034488800911fe171439487b714561b6434e869f093219cc49288d9120e0fbc3e2891307c2155422c80450ef6293a007c00d1222001c25b8489002a246c0058915001223fc0018a13013600f46558d11123e24344828625001e2484812885910ba29f44708013072628ec48482a7154635a448c850b0a86244a009c007001e2484001800911fe00344888a13123e1eac3db892317d62462007c007096e122400a891b0006002447f800d1222284c48f800b1a2224143128cab121a00f448a833f0ca6371465182eb1226240448c84f502ea159c00789090d460f5c7dc885910b629f44108137094209f4369400f800e122448a800911fe000c00689111b8a240465189190ace00f419f82eb02ea) (q (ReplayFast.packedGroup 2 0x5448d800b0012000c48a88ff0022242c0068911001e23f4009891f1a3a248400b89050676010c6dd906912d626143659085121a248c4838909038e07b4805806704ea19ec1c48894802f002c00384b70912005448d8915001a244400488ff0026247c68e89210006193c4898627001e23f401b80171232) (ReplayFast.packedGroup 0 0xc6958001000a121c4e940018002000e0038489096e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38746 : (runProg 6 (evenMask 217) (s38746,get4 s38746 0) p38746).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1829 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2089 := (m.upC 40 0 [41, 8] (by decide))
  have Z2093 := (m.upC 40 0 [42, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3895 := (m.shareC 4 0 8 0 (by decide))
  have Z3897 := (m.shareC 4 1 8 0 (by decide))
  have Z3919 := (m.shareC 8 0 44 0 (by decide))
  have Z3923 := (m.shareC 8 0 52 0 (by decide))
  have Z3927 := (m.shareC 8 0 56 0 (by decide))
  have Z3970 := (m.outerC [1, 2, 42] (by decide))
  have Z3992 := (m.outerC [1, 7, 42] (by decide))
  have Z4013 := (m.outerC [1, 11, 42] (by decide))
  have Z4033 := (m.outerC [1, 13, 42] (by decide))
  have Z4052 := (m.outerC [1, 14, 42] (by decide))
  have Z4070 := (m.outerC [1, 19, 42] (by decide))
  have Z4087 := (m.outerC [1, 21, 42] (by decide))
  have Z4103 := (m.outerC [1, 22, 42] (by decide))
  have Z4118 := (m.outerC [1, 25, 42] (by decide))
  have Z4132 := (m.outerC [1, 26, 42] (by decide))
  have Z4145 := (m.outerC [1, 28, 42] (by decide))
  have Z4157 := (m.outerC [1, 31, 42] (by decide))
  have Z4168 := (m.outerC [1, 35, 42] (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4203 := (m.outerC [1, 42, 47] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4206 := (m.outerC [1, 42, 55] (by decide))
  have Z4207 := (m.outerC [1, 42, 59] (by decide))
  have Z4208 := (m.outerC [1, 42, 61] (by decide))
  have Z4209 := (m.outerC [1, 42, 62] (by decide))
  have Z4245 := (m.outerC [2, 7, 42] (by decide))
  have Z4266 := (m.outerC [2, 11, 42] (by decide))
  have Z4268 := (m.outerC [2, 11, 49] (by decide))
  have Z4269 := (m.outerC [2, 11, 50] (by decide))
  have Z4286 := (m.outerC [2, 13, 42] (by decide))
  have Z4305 := (m.outerC [2, 14, 42] (by decide))
  have Z4323 := (m.outerC [2, 19, 42] (by decide))
  have Z4340 := (m.outerC [2, 21, 42] (by decide))
  have Z4349 := (m.outerC [2, 22, 26] (by decide))
  have Z4356 := (m.outerC [2, 22, 42] (by decide))
  have Z4360 := (m.outerC [2, 22, 55] (by decide))
  have Z4371 := (m.outerC [2, 25, 42] (by decide))
  have Z4385 := (m.outerC [2, 26, 42] (by decide))
  have Z4398 := (m.outerC [2, 28, 42] (by decide))
  have Z4404 := (m.outerC [2, 28, 61] (by decide))
  have Z4410 := (m.outerC [2, 31, 42] (by decide))
  have Z4421 := (m.outerC [2, 35, 42] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4459 := (m.outerC [2, 42, 55] (by decide))
  have Z4460 := (m.outerC [2, 42, 59] (by decide))
  have Z4461 := (m.outerC [2, 42, 61] (by decide))
  have Z4462 := (m.outerC [2, 42, 62] (by decide))
  have Z4468 := (m.outerC [2, 47, 62] (by decide))
  have Z5002 := (m.outerC [13, 25, 42] (by decide))
  have Z5777 := (m.outerC [25, 42, 61] (by decide))
  intro h9 h28 h73 h81 h107 h109 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u42 := (R u41 (R u9 Z2089 9) 41)
  have u43 := (R u41 (R u9 Z2093 9) 41)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u9 Z3895 9)
  have u69 := (R u9 Z3897 9)
  have u45 := (R u9 Z3919 9)
  have u53 := (R u9 Z3923 9)
  have u57 := (R u9 Z3927 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u106 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u107 107) u109 109) u121 121)
  have good : Claims4 f s38746 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z1618,(R u49 Z2589 49)⟩,⟨⟨(R Z294 u69 69),Z3652,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1210,Z1887,Z2772⟩,⟨⟨(R (R (R Z586 u10 10) u11 11) u28 28),(R (R (R Z4033 u2 2) u43 43) u107 107),(R (R (R Z586 u10 10) u11 11) u28 28),(R (R (R Z586 u10 10) u11 11) u28 28)⟩,Z1391,Z2048,Z2987⟩,⟨Z787,Z1533,Z2375,Z3248⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1026,Z1668,Z2633⟩,⟨⟨Z336,Z3758,Z336,Z336⟩,Z1232,(R u37 Z1934 37),Z2793⟩,⟨⟨Z616,(R (R (R Z4207 u2 2) u43 43) u107 107),Z616,Z616⟩,Z1443,Z2074,(R (R Z3046 u107 107) u121 121)⟩,⟨Z809,Z1555,Z2436,Z3270⟩⟩,⟨⟨⟨Z174,Z3531,Z174,Z174⟩,Z1114,(R u106 Z1771 106),Z2659⟩,⟨⟨Z379,Z3816,Z379,Z379⟩,Z1249,(R u37 Z1988 37),Z2831⟩,⟨⟨Z708,(R (R (R Z4398 u3 3) u43 43) u107 107),Z708,Z708⟩,Z1459,Z2223,Z3101⟩,⟨Z826,Z1574,Z2487,Z3292⟩⟩,⟨⟨⟨Z247,Z3591,Z247,Z247⟩,Z1173,(R (R Z1832 u97 97) u107 107),Z2676⟩,⟨⟨(R u106 Z501 106),Z3864,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1348,(R u101 Z2019 101),Z2886⟩,⟨Z771,Z1510,(R Z2274 u107 107),Z3198⟩,⟨Z928,Z1600,(R u113 Z2549 113),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3397,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,Z1640,(R u113 Z2602 113)⟩,⟨⟨(R Z298 u69 69),Z3658,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R u101 Z1908 101),Z2776⟩,⟨⟨(R (R Z590 u11 11) u28 28),(R (R (R Z4103 u2 2) u43 43) u107 107),(R (R Z590 u11 11) u28 28),(R (R Z590 u11 11) u28 28)⟩,Z1399,Z2062,(R u106 Z2991 106)⟩,⟨Z791,Z1537,Z2391,Z3258⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,Z1672,Z2637⟩,⟨⟨Z346,Z3762,Z346,Z346⟩,Z1236,(R u101 Z1953 101),Z2797⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z4266 u3 3) u43 43) u107 107),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1447,Z2082,Z3052⟩,⟨Z813,Z1559,Z2460,Z3274⟩⟩,⟨⟨⟨Z178,Z3564,Z178,Z178⟩,Z1131,(R u106 Z1775 106),Z2663⟩,⟨⟨Z398,Z3828,Z398,Z398⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u37 Z1992 37),(R Z2835 u117 117)⟩,⟨⟨Z719,(R (R (R Z4431 u3 3) u43 43) u107 107),Z719,Z719⟩,(R (R Z1487 u13 13) u25 25),Z2243,Z3105⟩,⟨Z894,Z1578,Z2522,Z3296⟩⟩,⟨⟨⟨Z267,Z3615,Z267,Z267⟩,Z1198,Z1857,Z2745⟩,⟨⟨(R u106 Z505 106),Z3874,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1357,Z2036,Z2890⟩,⟨Z775,Z1516,Z2345,Z3206⟩,⟨(R Z932 u81 81),Z1604,(R u113 Z2553 113),Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),(R Z1648 u28 28),(R u113 Z2612 113)⟩,⟨⟨Z310,Z3677,Z310,Z310⟩,Z1218,(R u37 Z1926 37),Z2780⟩,⟨⟨Z603,(R (R (R Z4157 u2 2) u43 43) u107 107),Z603,Z603⟩,Z1407,Z2066,Z3004⟩,⟨Z795,Z1547,Z2417,Z3262⟩⟩,⟨⟨⟨Z141,Z3508,Z141,Z141⟩,Z1041,Z1676,Z2641⟩,⟨⟨(R Z352 u69 69),Z3780,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1240,(R u101 Z1959 101),(R Z2813 u53 53)⟩,⟨⟨Z686,(R (R (R Z4305 u3 3) u43 43) u107 107),Z686,Z686⟩,Z1451,(R u106 (R u105 Z2147 105) 106),(R Z3077 u28 28)⟩,⟨Z817,Z1563,Z2477,Z3278⟩⟩,⟨⟨⟨Z182,Z3570,Z182,Z182⟩,Z1135,Z1784,Z2667⟩,⟨⟨Z403,Z3832,Z403,Z403⟩,(R (R Z1329 u25 25) u28 28),(R u101 Z2005 101),Z2862⟩,⟨⟨Z724,(R (R (R Z4458 u3 3) u43 43) u107 107),Z724,Z724⟩,Z1498,(R u106 Z2262 106),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z920,Z1582,(R u49 Z2526 49),Z3300⟩⟩,⟨⟨⟨Z286,Z3619,Z286,Z286⟩,Z1202,Z1861,Z2749⟩,⟨⟨Z546,Z3879,Z546,Z546⟩,Z1378,Z2040,Z2957⟩,⟨Z779,Z1522,(R u106 Z2367 106),Z3211⟩,⟨Z943,Z1608,Z2574,Z3335⟩⟩⟩,⟨⟨⟨⟨Z87,Z3451,Z87,Z87⟩,Z1012,Z1657,(R u113 Z2616 113)⟩,⟨⟨Z332,Z3688,Z332,Z332⟩,Z1228,(R u37 Z1930 37),(R Z2784 u117 117)⟩,⟨⟨Z612,(R (R (R Z4203 u2 2) u43 43) u107 107),Z612,Z612⟩,Z1412,Z2070,Z3030⟩,⟨Z805,Z1551,(R (R Z2430 u107 107) u109 109),Z3266⟩⟩,⟨⟨⟨Z161,Z3514,Z161,Z161⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1756 u2 2) u33 33) u42 42),Z2645⟩,⟨⟨Z375,Z3787,Z375,Z375⟩,Z1244,(R u37 Z1978 37),Z2821⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R (R Z4356 u3 3) u43 43) u107 107),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1455,(R u106 (R u105 Z2151 105) 106),Z3097⟩,⟨Z821,Z1567,Z2483,Z3282⟩⟩,⟨⟨⟨Z186,Z3577,Z186,Z186⟩,Z1144,Z1817,Z2671⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,(R (R Z1333 u10 10) u28 28),(R u101 Z2015 101),Z2866⟩,⟨⟨(R Z749 u11 11),(R (R (R Z4462 u3 3) u43 43) u107 107),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1504,Z2266,Z3180⟩,⟨Z924,Z1590,(R u49 Z2530 49),Z3304⟩⟩,⟨⟨⟨Z290,Z3642,Z290,Z290⟩,Z1206,Z1883,Z2753⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3886,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R (R (R Z1384 u11 11) u25 25) u28 28),Z2044,Z2983⟩,⟨Z783,Z1526,Z2371,Z3235⟩,⟨Z968,Z1613,(R u49 Z2579 49),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3393,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z979,Z1625,(R u49 Z2590 49)⟩,⟨⟨(R Z295 u69 69),Z3653,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1211,Z1888,Z2773⟩,⟨⟨(R (R Z587 u10 10) u11 11),(R (R (R Z4052 u2 2) u43 43) u107 107),(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,Z1392,Z2049,(R u106 Z2988 106)⟩,⟨Z788,Z1534,(R Z2379 u109 109),Z3251⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,Z1669,Z2634⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,Z1233,Z1950,Z2794⟩,⟨⟨Z617,(R (R (R Z4208 u2 2) u43 43) u107 107),Z617,Z617⟩,Z1444,Z2075,(R (R Z3048 u107 107) u121 121)⟩,⟨Z810,Z1556,Z2456,Z3271⟩⟩,⟨⟨⟨Z175,Z3534,Z175,Z175⟩,Z1117,(R u106 Z1772 106),Z2660⟩,⟨⟨Z387,Z3821,Z387,Z387⟩,Z1250,(R u37 Z1989 37),Z2832⟩,⟨⟨Z712,(R Z4404 u3 3),Z712,Z712⟩,Z1461,Z2240,Z3102⟩,⟨Z827,Z1575,(R u49 Z2490 49),Z3293⟩⟩,⟨⟨⟨Z261,Z3593,Z261,Z261⟩,Z1195,(R (R Z1834 u97 97) u107 107),Z2679⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,Z1354,Z2028,Z2887⟩,⟨Z772,Z1511,Z2329,Z3199⟩,⟨Z929,Z1601,(R u113 Z2550 113),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3399,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z983 u81 81),Z1641,(R u113 Z2603 113)⟩,⟨⟨Z300,Z3660,Z300,Z300⟩,Z1215,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2777⟩,⟨⟨(R (R Z591 u10 10) u28 28),(R (R (R Z4118 u2 2) u43 43) u107 107),(R (R Z591 u10 10) u28 28),(R (R Z591 u10 10) u28 28)⟩,Z1400,Z2063,(R u106 Z2992 106)⟩,⟨Z792,Z1538,Z2392,Z3259⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,Z1673,Z2638⟩,⟨⟨(R Z348 u69 69),Z3763,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1237,(R u101 Z1954 101),Z2804⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R Z4268 u3 3),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1448,(R u106 (R u105 Z2144 105) 106),(R Z3074 u28 28)⟩,⟨Z814,Z1560,Z2461,Z3275⟩⟩,⟨⟨⟨Z179,Z3566,Z179,Z179⟩,Z1132,Z1776,Z2664⟩,⟨⟨Z400,Z3829,Z400,Z400⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u37 Z1993 37),(R Z2839 u117 117)⟩,⟨⟨Z720,(R (R (R Z4440 u3 3) u43 43) u107 107),Z720,Z720⟩,(R (R Z1489 u13 13) u25 25),(R (R Z2246 u42 42) u43 43),Z3109⟩,⟨Z896,Z1579,(R u49 Z2523 49),Z3297⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3616,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1199,Z1858,Z2746⟩,⟨⟨(R Z506 u73 73),Z3875,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1358,Z2037,Z2891⟩,⟨Z776,Z1519,Z2349,Z3207⟩,⟨(R Z934 u81 81),Z1605,(R u113 Z2554 113),Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3436,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1649,(R u113 Z2613 113)⟩,⟨⟨Z320,Z3679,Z320,Z320⟩,Z1219,(R u37 Z1927 37),(R Z2781 u117 117)⟩,⟨⟨Z608,(R (R (R Z4168 u2 2) u43 43) u107 107),Z608,Z608⟩,Z1408,Z2067,Z3006⟩,⟨Z796,Z1548,Z2418,Z3263⟩⟩,⟨⟨⟨Z158,Z3509,Z158,Z158⟩,Z1042,Z1677,Z2642⟩,⟨⟨Z353,Z3782,Z353,Z353⟩,Z1241,(R u101 Z1960 101),Z2818⟩,⟨⟨Z687,(R (R (R Z4323 u3 3) u43 43) u107 107),Z687,Z687⟩,Z1452,(R u106 (R u105 Z2148 105) 106),(R Z3078 u28 28)⟩,⟨Z818,Z1564,Z2480,Z3279⟩⟩,⟨⟨⟨Z183,Z3572,Z183,Z183⟩,Z1137,Z1790,Z2668⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,(R (R (R Z1330 u10 10) u25 25) u28 28),(R u101 Z2006 101),Z2863⟩,⟨⟨(R (R Z745 u11 11) u13 13),(R (R (R Z4459 u3 3) u43 43) u107 107),(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,Z1500,(R u106 Z2263 106),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z921,Z1584,(R u49 Z2527 49),Z3301⟩⟩,⟨⟨⟨Z287,Z3620,Z287,Z287⟩,Z1203,Z1862,Z2750⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,(R (R (R Z1381 u11 11) u25 25) u28 28),Z2041,Z2959⟩,⟨Z780,Z1523,(R u106 Z2368 106),Z3223⟩,⟨Z945,Z1610,(R u49 Z2576 49),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3452,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1013 u28 28),Z1659,(R u113 Z2617 113)⟩,⟨⟨Z333,Z3725,Z333,Z333⟩,Z1229,(R u37 Z1931 37),(R Z2785 u117 117)⟩,⟨⟨Z613,(R (R (R Z4204 u2 2) u43 43) u107 107),Z613,Z613⟩,Z1440,Z2071,Z3032⟩,⟨Z806,Z1552,(R (R Z2431 u107 107) u109 109),Z3267⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3515,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),(R u106 Z1768 106),Z2646⟩,⟨⟨Z376,Z3789,Z376,Z376⟩,Z1245,(R u37 Z1979 37),Z2822⟩,⟨⟨(R (R Z696 u10 10) u13 13),(R Z4360 u3 3),(R (R Z696 u10 10) u13 13),(R (R Z696 u10 10) u13 13)⟩,Z1456,(R u106 (R u105 Z2152 105) 106),Z3098⟩,⟨Z822,Z1571,Z2484,Z3283⟩⟩,⟨⟨⟨Z187,Z3578,Z187,Z187⟩,Z1145,Z1820,Z2672⟩,⟨⟨(R u106 Z498 106),Z3861,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1344,(R u101 Z2016 101),Z2877⟩,⟨⟨(R (R Z750 u11 11) u13 13),(R Z4468 u3 3),(R (R Z750 u11 11) u13 13),(R (R Z750 u11 11) u13 13)⟩,Z1505,Z2267,Z3182⟩,⟨Z925,Z1591,(R u49 Z2531 49),Z3305⟩⟩,⟨⟨⟨Z291,Z3644,Z291,Z291⟩,Z1207,Z1884,Z2754⟩,⟨⟨(R (R Z564 u73 73) u107 107),(R (R (R (R Z3970 u2 2) u3 3) u43 43) u107 107),(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R (R Z1385 u11 11) u28 28),Z2045,(R u106 Z2984 106)⟩,⟨Z784,Z1530,(R u106 Z2372 106),Z3236⟩,⟨Z969,Z1615,(R u49 Z2586 49),Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3394,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,Z1627,(R u49 Z2591 49)⟩,⟨⟨(R Z296 u69 69),Z3654,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1212,Z1889,Z2774⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u28 28),(R (R (R Z4070 u2 2) u43 43) u107 107),(R (R (R Z588 u10 10) u11 11) u28 28),(R (R (R Z588 u10 10) u11 11) u28 28)⟩,Z1396,Z2050,(R u106 Z2989 106)⟩,⟨Z789,Z1535,Z2382,Z3255⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1033,Z1670,Z2635⟩,⟨⟨Z344,Z3760,Z344,Z344⟩,Z1234,(R u101 Z1951 101),Z2795⟩,⟨⟨Z647,(R (R (R Z4209 u2 2) u43 43) u107 107),Z647,Z647⟩,Z1445,Z2076,(R (R Z3049 u107 107) u121 121)⟩,⟨Z811,Z1557,Z2458,Z3272⟩⟩,⟨⟨⟨Z176,Z3536,Z176,Z176⟩,Z1119,Z1773,Z2661⟩,⟨⟨Z396,Z3826,Z396,Z396⟩,Z1251,(R u37 Z1990 37),Z2833⟩,⟨⟨Z713,(R (R (R Z4410 u3 3) u43 43) u107 107),Z713,Z713⟩,Z1464,Z2241,Z3103⟩,⟨Z828,Z1576,(R u113 Z2506 113),Z3294⟩⟩,⟨⟨⟨Z262,Z3613,Z262,Z262⟩,Z1196,(R (R Z1836 u97 97) u107 107),Z2680⟩,⟨⟨(R u106 Z503 106),Z3867,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1355,Z2030,Z2888⟩,⟨Z773,Z1512,Z2343,Z3200⟩,⟨(R Z930 u81 81),Z1602,(R u113 Z2551 113),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3432,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z984 u81 81),(R Z1646 u28 28),(R u113 Z2604 113)⟩,⟨⟨Z308,Z3672,Z308,Z308⟩,Z1216,Z1924,Z2778⟩,⟨⟨Z597,(R (R (R Z4132 u2 2) u43 43) u107 107),Z597,Z597⟩,Z1402,Z2064,(R Z2994 u121 121)⟩,⟨Z793,Z1539,Z2402,Z3260⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,Z1674,Z2639⟩,⟨⟨(R Z349 u69 69),Z3764,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1238,(R u101 Z1956 101),Z2805⟩,⟨⟨Z671,(R Z4269 u3 3),Z671,Z671⟩,Z1449,(R u106 (R u105 Z2145 105) 106),(R Z3075 u28 28)⟩,⟨Z815,Z1561,Z2468,Z3276⟩⟩,⟨⟨⟨Z180,Z3568,Z180,Z180⟩,Z1133,(R u106 Z1777 106),Z2665⟩,⟨⟨Z401,Z3830,Z401,Z401⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2002,Z2840⟩,⟨⟨Z722,(R (R (R Z4456 u3 3) u43 43) u107 107),Z722,Z722⟩,(R (R Z1491 u13 13) u25 25),(R u106 Z2260 106),(R (R (R Z3126 u45 45) u53 53) u57 57)⟩,⟨Z898,Z1580,(R u49 Z2524 49),Z3298⟩⟩,⟨⟨⟨Z284,Z3617,Z284,Z284⟩,Z1200,Z1859,Z2747⟩,⟨⟨Z543,Z3877,Z543,Z543⟩,Z1359,Z2038,Z2892⟩,⟨Z777,Z1520,(R (R Z2352 u42 42) u45 45),Z3209⟩,⟨Z936,Z1606,(R u113 Z2555 113),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1010 u28 28),(R Z1650 u28 28),(R u113 Z2614 113)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3680,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1220,(R u37 Z1928 37),(R Z2782 u117 117)⟩,⟨⟨Z610,(R (R (R Z4178 u2 2) u43 43) u107 107),Z610,Z610⟩,Z1410,Z2068,Z3008⟩,⟨Z797,Z1549,Z2428,Z3264⟩⟩,⟨⟨⟨Z159,Z3510,Z159,Z159⟩,Z1044,Z1731,Z2643⟩,⟨⟨Z370,Z3783,Z370,Z370⟩,Z1242,Z1976,Z2819⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R (R (R Z4340 u3 3) u43 43) u107 107),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,Z1453,(R u106 (R u105 Z2149 105) 106),Z3091⟩,⟨Z819,Z1565,Z2481,Z3280⟩⟩,⟨⟨⟨Z184,Z3574,Z184,Z184⟩,Z1142,(R (R (R Z1810 u3 3) u33 33) u43 43),Z2669⟩,⟨⟨Z405,Z3858,Z405,Z405⟩,(R (R (R Z1331 u10 10) u25 25) u28 28),(R u101 Z2007 101),Z2864⟩,⟨⟨(R (R Z746 u11 11) u13 13),(R (R (R Z4460 u3 3) u43 43) u107 107),(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,Z1501,(R u106 Z2264 106),Z3158⟩,⟨Z922,Z1587,(R u49 Z2528 49),Z3302⟩⟩,⟨⟨⟨Z288,Z3639,Z288,Z288⟩,Z1204,Z1863,Z2751⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z3881,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,(R (R Z1382 u25 25) u28 28),Z2042,Z2961⟩,⟨Z781,Z1524,Z2369,Z3224⟩,⟨Z954,Z1611,(R u49 Z2577 49),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3454,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1014 u28 28),Z1665,Z2626⟩,⟨⟨Z334,Z3743,Z334,Z334⟩,Z1230,(R u37 Z1932 37),Z2787⟩,⟨⟨Z614,(R (R (R Z4205 u2 2) u43 43) u107 107),Z614,Z614⟩,Z1441,Z2072,Z3034⟩,⟨Z807,Z1553,(R (R Z2434 u107 107) u109 109),Z3268⟩⟩,⟨⟨⟨Z172,Z3528,Z172,Z172⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1769,Z2647⟩,⟨⟨Z377,Z3791,Z377,Z377⟩,Z1246,(R u37 Z1980 37),Z2823⟩,⟨⟨(R Z697 u10 10),(R (R (R Z4371 u3 3) u43 43) u107 107),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1457,(R u106 (R u105 Z2153 105) 106),Z3099⟩,⟨Z823,Z1572,Z2485,Z3284⟩⟩,⟨⟨⟨Z192,Z3579,Z192,Z192⟩,Z1146,Z1829,Z2673⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,Z1346,(R u101 Z2017 101),Z2881⟩,⟨⟨Z761,(R (R Z5002 u43 43) u107 107),Z761,Z761⟩,Z1508,Z2268,Z3184⟩,⟨Z926,Z1592,(R u49 Z2532 49),Z3306⟩⟩,⟨⟨⟨Z292,Z3645,Z292,Z292⟩,Z1208,Z1885,(R Z2759 u53 53)⟩,⟨⟨Z565,(R (R (R Z3992 u2 2) u43 43) u107 107),Z565,Z565⟩,(R (R Z1386 u11 11) u25 25),Z2046,Z2985⟩,⟨Z785,Z1531,(R u106 Z2373 106),Z3243⟩,⟨Z970,Z1616,(R u49 Z2587 49),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3395,(R u65 Z63 65),(R u65 Z63 65)⟩,Z981,Z1629,Z2600⟩,⟨⟨(R Z297 u69 69),Z3656,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u37 Z1892 37),Z2775⟩,⟨⟨(R (R (R Z589 u10 10) u11 11) u28 28),(R (R (R Z4087 u2 2) u43 43) u107 107),(R (R (R Z589 u10 10) u11 11) u28 28),(R (R (R Z589 u10 10) u11 11) u28 28)⟩,Z1398,Z2061,Z2990⟩,⟨Z790,Z1536,Z2390,Z3257⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1036,Z1671,Z2636⟩,⟨⟨Z345,Z3761,Z345,Z345⟩,Z1235,(R u101 Z1952 101),Z2796⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z4245 u3 3) u43 43) u107 107),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1446,Z2081,(R (R Z3051 u107 107) u121 121)⟩,⟨Z812,Z1558,Z2459,Z3273⟩⟩,⟨⟨⟨Z177,Z3563,Z177,Z177⟩,Z1121,(R u106 Z1774 106),Z2662⟩,⟨⟨Z397,Z3827,Z397,Z397⟩,Z1281,(R u37 Z1991 37),(R Z2834 u117 117)⟩,⟨⟨Z718,(R (R (R Z4421 u3 3) u43 43) u107 107),Z718,Z718⟩,Z1465,Z2242,Z3104⟩,⟨Z883,Z1577,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3295⟩⟩,⟨⟨⟨Z263,Z3614,Z263,Z263⟩,Z1197,Z1837,Z2734⟩,⟨⟨(R u106 Z504 106),Z3868,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1356,Z2035,Z2889⟩,⟨Z774,Z1515,Z2344,Z3205⟩,⟨(R Z931 u81 81),Z1603,(R u113 Z2552 113),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3433,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z986 u81 81),(R Z1647 u28 28),(R u113 Z2605 113)⟩,⟨⟨Z309,Z3675,Z309,Z309⟩,Z1217,(R u37 Z1925 37),Z2779⟩,⟨⟨Z602,(R (R (R Z4145 u2 2) u43 43) u107 107),Z602,Z602⟩,Z1405,Z2065,Z2999⟩,⟨Z794,Z1546,Z2416,Z3261⟩⟩,⟨⟨⟨Z139,Z3467,Z139,Z139⟩,Z1040,Z1675,Z2640⟩,⟨⟨(R Z350 u69 69),Z3776,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1239,(R u101 Z1958 101),Z2806⟩,⟨⟨Z685,(R (R (R Z4286 u3 3) u43 43) u107 107),Z685,Z685⟩,Z1450,(R u106 (R u105 Z2146 105) 106),(R Z3076 u28 28)⟩,⟨Z816,Z1562,Z2471,Z3277⟩⟩,⟨⟨⟨Z181,Z3569,Z181,Z181⟩,Z1134,(R Z1780 u97 97),Z2666⟩,⟨⟨Z402,Z3831,Z402,Z402⟩,(R (R (R Z1328 u10 10) u25 25) u28 28),(R u101 Z2004 101),Z2861⟩,⟨⟨Z723,(R (R (R Z4457 u3 3) u43 43) u107 107),Z723,Z723⟩,(R (R Z1492 u13 13) u25 25),(R u106 Z2261 106),Z3135⟩,⟨Z901,Z1581,(R u49 Z2525 49),Z3299⟩⟩,⟨⟨⟨Z285,Z3618,Z285,Z285⟩,Z1201,Z1860,Z2748⟩,⟨⟨Z544,Z3878,Z544,Z544⟩,Z1360,Z2039,Z2946⟩,⟨Z778,Z1521,(R u106 Z2366 106),Z3210⟩,⟨Z941,Z1607,(R u113 Z2558 113),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1011 u28 28),(R Z1651 u28 28),(R u113 Z2615 113)⟩,⟨⟨Z331,Z3684,Z331,Z331⟩,Z1221,(R u37 Z1929 37),(R Z2783 u117 117)⟩,⟨⟨Z611,(R (R (R Z4187 u2 2) u43 43) u107 107),Z611,Z611⟩,Z1411,Z2069,Z3017⟩,⟨Z804,Z1550,(R (R Z2429 u107 107) u109 109),Z3265⟩⟩,⟨⟨⟨Z160,Z3512,Z160,Z160⟩,Z1070,Z1743,Z2644⟩,⟨⟨Z374,Z3784,Z374,Z374⟩,Z1243,Z1977,Z2820⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R Z4349 u3 3),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,Z1454,(R u106 (R u105 Z2150 105) 106),Z3096⟩,⟨Z820,Z1566,Z2482,Z3281⟩⟩,⟨⟨⟨Z185,Z3575,Z185,Z185⟩,Z1143,Z1816,Z2670⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,(R (R Z1332 u10 10) u25 25),(R u101 Z2014 101),Z2865⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R (R Z4461 u3 3) u43 43) u107 107),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,Z1502,(R u106 Z2265 106),Z3179⟩,⟨Z923,Z1589,(R u49 Z2529 49),Z3303⟩⟩,⟨⟨⟨Z289,Z3641,Z289,Z289⟩,Z1205,Z1881,Z2752⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3885,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,(R (R (R Z1383 u11 11) u25 25) u28 28),Z2043,Z2964⟩,⟨Z782,Z1525,Z2370,Z3231⟩,⟨Z967,Z1612,(R u49 Z2578 49),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3455,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1015 u28 28),Z1667,Z2628⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,Z1231,(R u37 Z1933 37),Z2792⟩,⟨⟨Z615,(R (R (R Z4206 u2 2) u43 43) u107 107),Z615,Z615⟩,Z1442,Z2073,Z3043⟩,⟨Z808,Z1554,Z2435,Z3269⟩⟩,⟨⟨⟨Z173,Z3530,Z173,Z173⟩,Z1095,Z1770,Z2648⟩,⟨⟨Z378,Z3792,Z378,Z378⟩,Z1247,(R u37 Z1981 37),Z2830⟩,⟨⟨Z698,(R (R (R Z4385 u3 3) u43 43) u107 107),Z698,Z698⟩,Z1458,(R u106 Z2169 106),Z3100⟩,⟨Z824,Z1573,Z2486,Z3291⟩⟩,⟨⟨⟨Z193,Z3589,Z193,Z193⟩,Z1147,(R (R Z1831 u97 97) u107 107),Z2674⟩,⟨⟨(R u106 Z500 106),Z3863,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1347,(R u101 Z2018 101),Z2884⟩,⟨⟨Z763,(R (R Z5777 u43 43) u107 107),Z763,Z763⟩,Z1509,Z2269,Z3185⟩,⟨Z927,Z1599,Z2548,Z3307⟩⟩,⟨⟨⟨Z293,Z3651,Z293,Z293⟩,Z1209,Z1886,Z2771⟩,⟨⟨Z583,(R (R (R Z4013 u2 2) u43 43) u107 107),Z583,Z583⟩,Z1390,Z2047,(R u106 Z2986 106)⟩,⟨Z786,Z1532,(R u106 Z2374 106),Z3245⟩,⟨Z971,Z1617,(R u49 Z2588 49),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38746 ok38746)
