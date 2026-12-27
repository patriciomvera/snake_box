import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s44884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099733975230) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 16107880560) (lf 35736342700049) (lf 35736342700049)) (lf 101717107875993) (lf 15101321431)) (node (node (lf 84122371432583) (lf 3490055) (lf 84122371432583) (lf 84122371432583)) (lf 100617059377319) (lf 106115557073053) (lf 7986798663)) (node (node (lf 7674638247921714299016) (lf 3440961) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 61026049810447) (lf 7121298999747529801888) (lf 62129856897071)) (node (node (lf 10604478619) (lf 3506557) (lf 10604478619) (lf 10604478619)) (lf 12483723443) (lf 16174948553) (lf 140204444672183))) (node (node (node (lf 9463472261) (lf 70926889590881) (lf 9463472261) (lf 9463472261)) (lf 123705863938201) (lf 1531963) (lf 12987084341976047943712)) (node (node (lf 7379454317793767399558) (lf 3490073) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 89464347826477860678582308) (lf 69823350956079) (lf 62129454243913)) (node (node (lf 117110136316053) (lf 3490121) (lf 117110136316053) (lf 117110136316053)) (lf 26941189365777) (lf 125358554259588) (lf 62129856716849)) (node (node (lf 88521223348365) (lf 954855490180153368) (lf 88521223348365) (lf 88521223348365)) (lf 65424633258007) (lf 14832804037) (lf 113643749955258445950943288))) (node (node (node (lf 2617368583) (lf 141304358904033) (lf 2617368583) (lf 2617368583)) (lf 55528894308389) (lf 138001260044443) (lf 1884388)) (node (node (lf 17043571204103) (lf 3375401) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 140200686117047) (lf 132506789404873)) (node (node (lf 87421443301511) (lf 3424613) (lf 87421443301511) (lf 87421443301511)) (lf 62125695639569) (lf 48933703852041) (lf 9445818464107210014928)) (node (node (lf 1288063580436160534) (lf 14228488236) (lf 1288063580436160534) (lf 1288063580436160534)) (lf 9076653869361651925142) (lf 9076798002144061472918) (lf 17047707834))) (node (node (node (lf 13745036271623) (lf 9482770506746634698944) (lf 13745036271623) (lf 13745036271623)) (lf 125906229436549) (lf 68723839311917) (lf 15638241445)) (node (node (lf 1187857) (lf 3522863) (lf 1187857) (lf 1187857)) (lf 90673421238057828838834188) (lf 9371810785588483047582) (lf 1941613)) (node (node (lf 48932092846101) (lf 3539313) (lf 48932092846101) (lf 48932092846101)) (lf 132504104607917) (lf 1712271) (lf 136905641074869)) (node (node (lf 18144022470681) (lf 14228717640) (lf 18144022470681) (lf 18144022470681)) (lf 35737953542169) (lf 123709622493337) (lf 9445872513899808129212)))) (node (node (node (node (lf 1089541) (lf 2105473) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 1080989269122482276) (lf 88521357631641) (lf 88521357631641)) (lf 106115288703129) (lf 15101321375)) (node (node (lf 110511187370119) (lf 3440913) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 139100905971885) (lf 16040927463)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (lf 91277957943850287122137102) (lf 9445602264933327044768) (lf 140203907735783)) (node (node (lf 33537050976269) (lf 3408255) (lf 33537050976269) (lf 33537050976269)) (lf 93089501971846011145191444) (lf 16174948497) (lf 140204310323415))) (node (node (node (lf 10000375941) (lf 70926889394241) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 103916399583387) (lf 141302345474209)) (node (node (lf 24740152582149) (lf 3440925) (lf 24740152582149) (lf 24740152582149)) (lf 89464347826477860678565896) (lf 69823216705591) (lf 57731273269289)) (node (node (lf 117110136283269) (lf 3211609) (lf 117110136283269) (lf 117110136283269)) (lf 62125695688745) (lf 14430052551) (lf 111225344864161882050265136)) (node (node (lf 121508719763613) (lf 125354526933016) (lf 121508719763613) (lf 121508719763613)) (lf 93696104730988573316399126) (lf 14295802005) (lf 113643749955257345633878072))) (node (node (node (lf 4765048839) (lf 141304224751841) (lf 4765048839) (lf 4765048839)) (lf 55528357404677) (lf 35738222026805) (lf 7047258181)) (node (node (lf 1215997189231337478) (lf 3506473) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 163831125213227) (lf 105015911309487) (lf 128108608430249)) (node (node (lf 118207768879239) (lf 3359079) (lf 118207768879239) (lf 118207768879239)) (lf 97318524526737) (lf 99135754527523827993837576) (lf 9445818464106941382832)) (node (node (lf 122606352326811) (lf 139649654702126) (lf 122606352326811) (lf 122606352326811)) (lf 1515577) (lf 66526963769369) (lf 1711438235534458940))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 40133852209159) (lf 40133852209159)) (lf 1368103) (lf 68723570810909) (lf 16443547845)) (node (node (lf 82209907356971112272592904) (lf 3424565) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 97318390243469) (lf 96718788228421268288241712) (lf 68726792429613)) (node (node (lf 84628054252196339615170568) (lf 3424633) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 132503030800529) (lf 1958111) (lf 134705544077493)) (node (node (lf 18144022437905) (lf 1026937276695609416) (lf 18144022437905) (lf 18144022437905)) (lf 66524279119897) (lf 136904298930377) (lf 70927023792191)))) (node (node (node (node (lf 4630585349) (lf 70927023841345) (lf 4630585349) (lf 4630585349)) (lf 88521357598865) (lf 136901614280857) (lf 140202699579551)) (node (node (lf 110510650499205) (lf 3178773) (lf 110510650499205) (lf 110510650499205)) (lf 127005338427527) (lf 35738356244535) (lf 16577847527)) (node (node (lf 29139004465157) (lf 3342661) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 178127595151364) (lf 140203907735727)) (node (node (lf 1279055281468375052) (lf 3539327) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 6936804533563976614036) (lf 132506252353681) (lf 1144050661371723990))) (node (node (node (lf 13221666949) (lf 70926084087873) (lf 13221666949) (lf 13221666949)) (lf 7084274890716363292816) (lf 105015911276699) (lf 8302034753247350751392)) (node (node (lf 95117487743109) (lf 3359007) (lf 95117487743109) (lf 95117487743109)) (lf 128105521160357) (lf 69823216672799) (lf 66527500738633)) (node (node (lf 954862087519248516) (lf 3408225) (lf 954862087519248516) (lf 954862087519248516)) (lf 35737416605737) (lf 127007083520135) (lf 132507192107185)) (node (node (lf 8117288054694580748428) (lf 954857689606094878) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 135802505339063) (lf 16577667287) (lf 9445854497302812360888))) (node (node (node (lf 11208302727) (lf 141304224555201) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 33539064504365) (lf 7315693605)) (node (node (lf 96217938927759) (lf 3391789) (lf 96217938927759) (lf 96217938927759)) (lf 12483674283) (lf 140200551866543) (lf 136904835899593)) (node (node (lf 118209782210711) (lf 3162479) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849705) (lf 7969930299079227113608) (lf 68727597867061)) (node (node (lf 122608365609119) (lf 125356405981236) (lf 122608365609119) (lf 122608365609119)) (lf 66524279136309) (lf 123709622509769) (lf 139105067180221))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (lf 30239321546759) (lf 106115557187757) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3506487) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304812884133) (lf 96718788228420168508112928) (lf 139104396091565)) (node (node (lf 119309428072601) (lf 3539321) (lf 119309428072601) (lf 119309428072601)) (lf 8855301943827497320592) (lf 1712209) (lf 1135041811574325428)) (node (node (lf 53328528793617) (lf 15436775526) (lf 53328528793617) (lf 53328528793617)) (lf 66524279021593) (lf 139103322218709) (lf 14093889002893308969022)))) (node (node (node (node (lf 2483200005) (lf 70927023743073) (lf 2483200005) (lf 2483200005)) (lf 123705863954577) (lf 136901614182553) (lf 1585337444088873040)) (node (node (lf 92919001391241) (lf 3375385) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981128999046) (lf 35738356211759) (lf 15503777959)) (node (node (lf 99516339658901) (lf 3375433) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959233624260750) (lf 125908377182341) (lf 16040911023)) (node (node (lf 121506572230805) (lf 14228176902) (lf 121506572230805) (lf 121506572230805)) (lf 9002857884217955877012) (lf 14832836821) (lf 1144050110474928310))) (node (node (node (lf 1543577607) (lf 141304359002305) (lf 1543577607) (lf 1543577607)) (lf 29140078370853) (lf 138001528610971) (lf 9445746396616225063072)) (node (node (lf 94567664820356) (lf 3490079) (lf 94567664820356) (lf 94567664820356)) (lf 6789194545579406164104) (lf 106115691405471) (lf 66528037642281)) (node (node (lf 30238247673863) (lf 3514795) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446957) (lf 127008023044231) (lf 141303419314385)) (node (node (lf 8117414157133615890572) (lf 14228455464) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 135801968418983) (lf 14967038103) (lf 9445854496202495295672))) (node (node (node (lf 11208417415) (lf 141303419248833) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 35738221977645) (lf 107598678076773038304034852)) (node (node (lf 10671480967) (lf 3522861) (lf 10671480967) (lf 10671480967)) (lf 59927477723149) (lf 140200551833759) (lf 136905372803241)) (node (node (lf 963870386419859607) (lf 3441009) (lf 963870386419859607) (lf 963870386419859607)) (lf 106114751766697) (lf 8560262142083443753096) (lf 139104933028053)) (node (node (lf 8191210140627843104910) (lf 14228602938) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 31339772715033) (lf 119311441666201) (lf 139104664527069))) (node (node (node (lf 22541666230281) (lf 3358983) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 103916399599773) (lf 7047274535)) (node (node (lf 97317584773257) (lf 3178813) (lf 97317584773257) (lf 97317584773257)) (lf 8707709976289488486540) (lf 106115288670369) (lf 138554573168812)) (node (node (lf 7969822186296669536392) (lf 3391869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32439284441139) (lf 62128917192721) (lf 66528440279095)) (node (node (lf 53328528777241) (lf 17047388286) (lf 53328528777241) (lf 53328528777241)) (lf 136901614297269) (lf 138553499295956) (lf 141304358887615))))) (node (node (node (node (node (lf 17314136068) (lf 9445881521099197104318) (lf 17314136068) (lf 17314136068)) (node (lf 53328528744465) (lf 16644751480) (lf 53328528744465) (lf 53328528744465)) (lf 136901614297257) (lf 140202833862871)) (node (node (lf 92918464454791) (lf 3326223) (lf 92918464454791) (lf 92918464454791)) (lf 96218610196615) (lf 139101174472877) (lf 7986798631)) (node (node (lf 7674638256168252850316) (lf 3473729) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91276186993368266130636814) (lf 9445602264933595545776) (lf 69826572574767)) (node (node (lf 12483526811) (lf 3539325) (lf 12483526811) (lf 12483526811)) (lf 12483739827) (lf 14027399313) (lf 136905775440087))) (node (node (node (lf 10000343173) (lf 70926889590849) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 1414164371881812018) (lf 12987084341976047943712)) (node (node (lf 7379454317793767399556) (lf 3522841) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 89464347790445215167578120) (lf 69823350956063) (lf 62129454243881)) (node (node (lf 99516339626117) (lf 3539273) (lf 99516339626117) (lf 99516339626117)) (lf 62125695688749) (lf 1630279) (lf 62129722499121)) (node (node (lf 103914654638229) (lf 963862689434894360) (lf 103914654638229) (lf 103914654638229)) (lf 93694038668630720082395158) (lf 16443482325) (lf 113643749955258445950812216))) (node (node (node (lf 4764852231) (lf 141304358904001) (lf 4764852231) (lf 4764852231)) (lf 55528088969221) (lf 7010609527555859234970) (lf 1876069)) (node (node (lf 25839664226311) (lf 3408169) (lf 25839664226311) (lf 25839664226311)) (lf 8560118009301034107016) (lf 106115691307167) (lf 132506789404841)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446929) (lf 99135754527527676485877828) (lf 9445818464107210014896)) (node (node (lf 1288063580436160526) (lf 14362705964) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 9076626847213796245654) (lf 1777753) (lf 2072701))) (node (node (node (lf 22541129293831) (lf 3293443) (lf 22541129293831) (lf 22541129293831)) (lf 1026915284316102788) (lf 68723839311901) (lf 16443613413)) (node (node (lf 44533509398543) (lf 3277107) (lf 44533509398543) (lf 44533509398543)) (lf 90673421238059478307602444) (lf 1581121) (lf 68727060930661)) (node (node (lf 84626873552489231146975240) (lf 3252619) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030833297) (lf 1827015) (lf 139104664461525)) (node (node (lf 18144022470673) (lf 14362935368) (lf 18144022470673) (lf 18144022470673)) (lf 66524816023605) (lf 136903762026697) (lf 9335178535360133824700)))) (node (node (node (node (lf 872488965) (lf 70927023841401) (lf 872488965) (lf 872488965)) (node (lf 88521357631633) (lf 1144052858045317244) (lf 88521357631633) (lf 88521357631633)) (lf 136902151184565) (lf 140202833862815)) (node (node (lf 110512261111943) (lf 3457297) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 139100905971869) (lf 16577798375)) (node (node (lf 15944596496389) (lf 3195205) (lf 15944596496389) (lf 15944596496389)) (lf 105015240155303) (lf 9445602263833815416992) (lf 16175194343)) (node (node (lf 1279039888305586188) (lf 3441023) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 93091568007182266614972436) (lf 132506252353737) (lf 140204310323383))) (node (node (node (lf 11074117765) (lf 70926621089889) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 138001394393259) (lf 141302345441441)) (node (node (lf 24740957921293) (lf 3473693) (lf 24740957921293) (lf 24740957921293)) (lf 101716705222823) (lf 34638576082975) (lf 66528037642341)) (node (node (lf 810733705035423876) (lf 3227993) (lf 810733705035423876) (lf 810733705035423876)) (lf 35737416622097) (lf 15503794375) (lf 111225898279995991998988336)) (node (node (lf 121506572181645) (lf 126454038577176) (lf 121506572181645) (lf 121506572181645)) (lf 135802102669491) (lf 16443416725) (lf 141303956299961))) (node (node (node (lf 79187223900077411688054791) (lf 141304224751809) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 55528894275589) (lf 35738222026797) (lf 7047258149)) (node (node (lf 87420906365063) (lf 3522857) (lf 87420906365063) (lf 87420906365063)) (lf 102816082665643) (lf 105015911309471) (lf 136905372803301)) (node (node (lf 118209782161559) (lf 3424615) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849709) (lf 99135754527527676485877768) (lf 9445818463007429755056)) (node (node (lf 88521357582479) (lf 1144030865262624814) (lf 88521357582479) (lf 88521357582479)) (lf 35737953558581) (lf 66526426767385) (lf 14020102025498824900668))) (node (node (node (lf 40134925950983) (lf 3424517) (lf 40134925950983) (lf 40134925950983)) (lf 30239724216359) (lf 68723570745373) (lf 16443547813)) (node (node (lf 82209907429028706310520840) (lf 3359031) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 130304007577765) (lf 96718788228421268288241696) (lf 1639378441600868396)) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132504104607889) (lf 1826959) (lf 1135043461982748884)) (node (node (lf 35736342749209) (lf 1753300) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 123709622395033) (lf 1720445434923499630)))) (node (node (node (node (lf 1409392645) (lf 70927023808625) (lf 1409392645) (lf 1409392645)) (lf 106113677910169) (lf 106115288604825) (lf 17114587295)) (node (node (lf 92919001325701) (lf 3326229) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298439) (lf 35738356244527) (lf 16040911015)) (node (node (lf 1243022086335823893) (lf 3162439) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 8781442908838841073806) (lf 125908377215173) (lf 16175194287)) (node (node (lf 10478020867438799912972) (lf 8412318852536101552132) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 9002857885867424759972) (lf 1080987069898621072) (lf 1144050661371723958))) (node (node (node (lf 13221798021) (lf 141304359002361) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773776) (lf 138001528610995) (lf 9445746397716005191840)) (node (node (lf 95118293082253) (lf 3408159) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222793) (lf 69823216607263) (lf 66527500738601)) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (lf 26941055115281) (lf 15503909063) (lf 141303419363505)) (node (node (lf 8117414157133615939732) (lf 14228373534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107859607) (lf 14564384919) (lf 9445854497302812229816))) (node (node (node (lf 13355786375) (lf 141303956250849) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 33539064504349) (lf 7852564549)) (node (node (lf 10671497359) (lf 3440941) (lf 10671497359) (lf 10671497359)) (lf 1417261) (lf 140200551866527) (lf 136904835899561)) (node (node (lf 118209782145159) (lf 3285391) (lf 118209782145159) (lf 118209782145159)) (lf 106114751783057) (lf 8560226109437932765320) (lf 66528306044981)) (node (node (lf 122608365592731) (lf 105565330604086) (lf 122608365592731) (lf 122608365592731)) (lf 35737953558569) (lf 136904298930391) (lf 141304224653533))) (node (node (node (lf 22541666164741) (lf 3490053) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 103916399665325) (lf 7449944167)) (node (node (lf 97316511015053) (lf 3522871) (lf 97316511015053) (lf 97316511015053)) (lf 6936768500368374268044) (lf 106115691389105) (lf 139104127590573)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855301943827497287824) (lf 62128917192777) (lf 2023543)) (node (node (lf 53330676293663) (lf 16107864176) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719541) (lf 123709890928797) (lf 1720444884563640382)))) (node (node (node (node (lf 4630683653) (lf 70927023743041) (lf 4630683653) (lf 4630683653)) (lf 123708011454623) (lf 7084382990303170461848) (lf 1585320401054597152)) (node (node (lf 110511187435657) (lf 3408153) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652230) (lf 35738356211743) (lf 9076870068535266164902)) (node (node (lf 117108525703317) (lf 3408201) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 125358554284229) (lf 17114718383)) (node (node (lf 103914386186381) (lf 14362394630) (lf 103914386186381) (lf 103914386186381)) (lf 9002857885867424645268) (lf 14564368581) (lf 2039929))) (node (node (node (lf 2617319431) (lf 141304358969585) (lf 2617319431) (lf 2617319431)) (lf 24741763391493) (lf 102816351084699) (lf 843877)) (node (node (lf 94568470151309) (lf 3522847) (lf 94568470151309) (lf 94568470151309)) (lf 8560118009301034123428) (lf 140200686117051) (lf 62129453998121)) (node (node (lf 30238650327047) (lf 3539297) (lf 30238650327047) (lf 30238650327047)) (lf 62125695672337) (lf 1035945575462789254) (lf 141303419314353)) (node (node (lf 1302559) (lf 14362673192) (lf 1302559) (lf 1302559)) (lf 135801968418967) (lf 16577650887) (lf 140204713140411))) (node (node (node (lf 13356032135) (lf 9482770506747171700960) (lf 13356032135) (lf 13356032135)) (lf 99517413499013) (lf 35738221977629) (lf 15906709733)) (node (node (lf 11745222791) (lf 3359023) (lf 11745222791) (lf 11745222791)) (lf 90671650296583557193433100) (lf 140200551768223) (lf 136904835670185)) (node (node (lf 963870386017198214) (lf 3457393) (lf 963870386017198214) (lf 963870386017198214)) (lf 97318390276241) (lf 1712327) (lf 139104933028021)) (node (node (lf 8191210140627843072142) (lf 14362820666) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 66524279136297) (lf 136903762043033) (lf 9445872513900345131228))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 56628003266567) (lf 106115557138605) (lf 7986864231)) (node (node (lf 114910844690577) (lf 3350935) (lf 114910844690577) (lf 114910844690577)) (lf 8707709974640019669132) (lf 141300197695665) (lf 138554371768492)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 168229171806259) (lf 1513262256791027728) (lf 69826975162423)) (node (node (lf 35736342732817) (lf 15034138720) (lf 35736342732817) (lf 35736342732817)) (lf 106115288719529) (lf 123160135106716) (lf 141304358756543))))) (node (node (node (node (node (lf 1106053) (lf 9445881518900173848766) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 16913186940) (lf 53330676293657) (lf 53330676293657)) (lf 136901614297241) (lf 123710025162911)) (node (node (lf 110510650499207) (lf 3375377) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 139101174472861) (lf 6912794663)) (node (node (lf 7674638256168252850312) (lf 3506497) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91277957943850287122169894) (lf 9445602264933595545760) (lf 69826438291503)) (node (node (lf 12483543195) (lf 3359103) (lf 12483543195) (lf 12483543195)) (lf 1482805) (lf 16175079633) (lf 136905775440055))) (node (node (node (lf 11074084997) (lf 70926889525345) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 1414164371881812010) (lf 141302345490593)) (node (node (lf 1155085) (lf 3375389) (lf 1155085) (lf 1155085)) (lf 89464347826474012186542088) (lf 34638576148527) (lf 66527500755017)) (node (node (lf 117108525670533) (lf 3211601) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622121) (lf 56629748359175) (lf 111225898279995991999184976)) (node (node (lf 121506840682645) (lf 14228324376) (lf 121506840682645) (lf 121506840682645)) (lf 93696104730989123407855654) (lf 14832803989) (lf 113643491687329514818043960))) (node (node (node (lf 2617434119) (lf 141304358772929) (lf 2617434119) (lf 2617434119)) (lf 29140078338053) (lf 9224227824150620029082) (lf 7315726437)) (node (node (lf 25840603766799) (lf 3424553) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 140200686117039) (lf 136904835915977)) (node (node (lf 118208171548823) (lf 3506533) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 99135164195684672269221896) (lf 8892402629997261095088)) (node (node (lf 10551816850933027094542) (lf 14228504622) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 9076653869361651826838) (lf 66526963769417) (lf 1711438235534524524))) (node (node (node (lf 40133315338247) (lf 3350935) (lf 40133315338247) (lf 40133315338247)) (lf 1026919682362613892) (lf 33538661785629) (lf 15906676933)) (node (node (lf 44533509398541) (lf 3375413) (lf 44533509398541) (lf 44533509398541)) (lf 130303739125925) (lf 35738222010401) (lf 62129722662957)) (node (node (lf 84628054144109948558278664) (lf 3375481) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106114751733905) (lf 1958087) (lf 139104664461493)) (node (node (lf 35736342749213) (lf 125357748158536) (lf 35736342749213) (lf 35736342749213)) (lf 31339638497305) (lf 119311307448473) (lf 9445872510601273245884)))) (node (node (node (node (lf 1409359877) (lf 70927023841393) (lf 1409359877) (lf 1409359877)) (lf 106113677910173) (lf 101716973658265) (lf 17114587351)) (node (node (lf 84122371432581) (lf 3490065) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360903) (lf 139100905906333) (lf 15638257863)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (lf 131404458746027) (lf 1613893) (lf 132507192058031)) (node (node (lf 1279055281669775380) (lf 3473791) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 93091568025198314593222676) (lf 123709085524113) (lf 140204310192311))) (node (node (node (lf 13221601413) (lf 70926621089857) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 138001394393243) (lf 141302345375905)) (node (node (lf 24740957888517) (lf 3490077) (lf 24740957888517) (lf 24740957888517)) (lf 101716705222821) (lf 34638307647519) (lf 62129454227529)) (node (node (lf 954848893111279748) (lf 3318163) (lf 954848893111279748) (lf 954848893111279748)) (lf 62126769446959) (lf 13490512007) (lf 111225898279995991730552880)) (node (node (lf 121508719730837) (lf 14228357148) (lf 121508719730837) (lf 121508719730837)) (lf 105015777091751) (lf 9003002018649834291348) (lf 141303956185273))) (node (node (node (lf 9597689991) (lf 141304224686305) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370608644) (lf 35738222026781) (lf 7852630117)) (node (node (lf 96216999387271) (lf 3195179) (lf 96216999387271) (lf 96216999387271)) (lf 11678351531) (lf 140200551866551) (lf 132506789388489)) (node (node (lf 100615985488007) (lf 3457383) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783081) (lf 99135754527527676485861384) (lf 2007157)) (node (node (lf 105014166282391) (lf 14228553780) (lf 105014166282391) (lf 105014166282391)) (lf 31339772813353) (lf 1549291054346862616) (lf 139105067245789))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (lf 25841275035655) (lf 95509714816837451367415836) (lf 15369543845)) (node (node (lf 82209907429036952849072140) (lf 3424567) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 130304812916909) (lf 96718788228421268288176160) (lf 139104396091621)) (node (node (lf 84628054252200188107194376) (lf 3473785) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7084346957107568115856) (lf 1958031) (lf 1135043461982748852)) (node (node (lf 53328528793625) (lf 15034122336) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023593) (lf 136904298930329) (lf 1720445434923499582)))) (node (node (node (node (lf 2483134469) (lf 70927023808609) (lf 2483134469) (lf 2483134469)) (lf 123705863954585) (lf 136902151184553) (lf 1144037465621446814)) (node (node (lf 110511187370117) (lf 3162391) (lf 110511187370117) (lf 110511187370117)) (lf 819750800968704134) (lf 35738356244511) (lf 16577781959)) (node (node (lf 1243022086335799300) (lf 3227975) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 8781505959783715651726) (lf 117111478853765) (lf 17114718439)) (node (node (lf 88521223397525) (lf 14228160516) (lf 88521223397525) (lf 88521223397525)) (lf 9002857885867424759956) (lf 1761493) (lf 1144050661371592886))) (node (node (node (lf 7231862348606289805445) (lf 141304359002353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624741008) (lf 105015911211163) (lf 9445746397716005126304)) (node (node (lf 95118293049477) (lf 3440927) (lf 95118293049477) (lf 95118293049477)) (lf 128105521225897) (lf 106115691405495) (lf 57731139051561)) (node (node (lf 17044108140551) (lf 3473761) (lf 17044108140551) (lf 17044108140551)) (lf 62125695672361) (lf 14430036103) (lf 141303419347121)) (node (node (lf 8117414157133615939724) (lf 14362591262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 135802102669479) (lf 14967038151) (lf 9187586568371679461560))) (node (node (node (lf 10134610055) (lf 141303956250817) (lf 10134610055) (lf 10134610055)) (lf 99517145063557) (lf 68723570860085) (lf 7852564517)) (node (node (lf 11745239183) (lf 3457325) (lf 11745239183) (lf 11745239183)) (lf 59926672416781) (lf 105015642808479) (lf 128108474212521)) (node (node (lf 819742003801809030) (lf 3375473) (lf 819742003801809030) (lf 819742003801809030)) (lf 132504104607919) (lf 8560262138234951729288) (lf 68727329300533)) (node (node (lf 8191075032088930599054) (lf 14228570166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35737953558553) (lf 123709622509721) (lf 141304224653501))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613383) (lf 103916399665309) (lf 7986815079)) (node (node (lf 97317584773263) (lf 3359035) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488486564) (lf 106115557171377) (lf 138554573168868)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8855301943827363070096) (lf 53331750363153) (lf 69827109511271)) (node (node (lf 18143888220177) (lf 16644735096) (lf 18143888220177) (lf 18143888220177)) (lf 101717107974313) (lf 139103322218653) (lf 141304358953199)))) (node (node (node (node (lf 4630814725) (lf 70927023611969) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 9150449853405433594024) (lf 1585337444088872992)) (node (node (lf 110512261177481) (lf 3424537) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 69823350956087) (lf 1908841)) (node (node (lf 99516071190661) (lf 3424585) (lf 99516071190661) (lf 99516071190661)) (lf 26941189365801) (lf 116561655931012) (lf 1144046262788341934)) (node (node (lf 121506572230797) (lf 14228258832) (lf 121506572230797) (lf 121506572230797)) (lf 1499191) (lf 16443449557) (lf 70926621139061))) (node (node (node (lf 4764803079) (lf 141304358969569) (lf 4764803079) (lf 4764803079)) (lf 55528357437477) (lf 138001260109995) (lf 23757373540)) (node (node (lf 94568470126724) (lf 3309861) (lf 94568470126724) (lf 94568470126724)) (lf 8560081976655523119240) (lf 106115691372719) (lf 66527500509225)) (node (node (lf 1252017190694215686) (lf 3309923) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 35737416572945) (lf 1646665) (lf 132506789224625)) (node (node (lf 34636696838159) (lf 125355600674856) (lf 34636696838159) (lf 34636696838159)) (lf 7010591510958326464662) (lf 14430036119) (lf 17047716091))) (node (node (node (lf 7305658333200028598407) (lf 9482770506747171700928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 68723839311925) (lf 16443580645)) (node (node (lf 11745353871) (lf 3440943) (lf 11745353871) (lf 11745353871)) (lf 90673421238059478307651620) (lf 9371810785588751548590) (lf 9150666052579047833768)) (node (node (lf 963870386419851398) (lf 3482023) (lf 963870386419851398) (lf 963870386419851398)) (lf 132503030833321) (lf 1827025) (lf 136905641205973)) (node (node (lf 8191210140077751713934) (lf 14228652096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524279136281) (lf 123709622493385) (lf 9445872513900345131196))) (node (node (node (lf 40134926016521) (lf 3424519) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137479) (lf 106115557138589) (lf 7449927751)) (node (node (lf 6493974569610265067656) (lf 3375425) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 141300197695649) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 3441021) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 102816619602099) (lf 1513271053890756624) (lf 140204444672231)) (node (node (lf 53328528777233) (lf 15302574180) (lf 53328528777233) (lf 53328528777233)) (lf 106115288719513) (lf 138553499295900) (lf 140204310388927))))) (node (node (node (node (node (lf 1097860) (lf 9408965512754617893054) (lf 1097860) (lf 1097860)) (node (lf 53330676293649) (lf 17047404670) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703145) (lf 17114603743)) (node (node (lf 92919001325703) (lf 3408145) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 103915996946589) (lf 108203214782563847118569510)) (node (node (lf 7674638256168252833928) (lf 3522881) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91277957880799342247591950) (lf 9445602264933595480224) (lf 1648379043718676526)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 64325524299797) (lf 15101206673) (lf 136905775308983))) (node (node (node (lf 13221568645) (lf 70926889525313) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 103916399648923) (lf 141302345474257)) (node (node (lf 15944059559941) (lf 3391773) (lf 15944059559941) (lf 15944059559941)) (lf 89464347826477860678582280) (lf 34638576148511) (lf 66527500754985)) (node (node (lf 117110136348821) (lf 3244369) (lf 117110136348821) (lf 117110136348821)) (lf 26941189333009) (lf 179227241013254) (lf 111225898279995991999184944)) (node (node (lf 121506840682637) (lf 14362542104) (lf 121506840682637) (lf 121506840682637)) (lf 93696104730989123407757334) (lf 16443416773) (lf 113643749955258445145505848))) (node (node (node (lf 4764917767) (lf 141304224751857) (lf 4764917767) (lf 4764917767)) (lf 55528894341157) (lf 1548349) (lf 7852597349)) (node (node (lf 25840603750407) (lf 3457321) (lf 25840603750407) (lf 25840603750407)) (lf 32438747504683) (lf 140200686117023) (lf 136904835915945)) (node (node (lf 100615582834823) (lf 3539301) (lf 100615582834823) (lf 100615582834823)) (lf 106114751783085) (lf 99135754491495030974873608) (lf 9445818464107209818288)) (node (node (lf 1288063580368977934) (lf 14362722350) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 9076653868811560468630) (lf 53332287234073) (lf 1711438235534524476))) (node (node (node (lf 22541666164743) (lf 3391749) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682631049348) (lf 68723570810925) (lf 15906676901)) (node (node (lf 82208726765350394861289480) (lf 3391797) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 130303739125901) (lf 96716463925156082222497824) (lf 68727060930605)) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132504104607913) (lf 1630351) (lf 139104664330421)) (node (node (lf 53328528793629) (lf 126457259802696) (lf 53328528793629) (lf 53328528793629)) (lf 66524279119913) (lf 136903762026649) (lf 70927023792239)))) (node (node (node (node (lf 2483101701) (lf 70927023841377) (lf 2483101701) (lf 2483101701)) (lf 123705863954589) (lf 136901614280873) (lf 14967038111)) (node (node (lf 92918464454789) (lf 3522833) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 1564735) (lf 15638257831)) (node (node (lf 29138736029701) (lf 3293509) (lf 29138736029701) (lf 29138736029701)) (lf 7010555477762724118670) (lf 55530236715013) (lf 17114734831)) (node (node (lf 1279055281669775372) (lf 3506559) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 134702322573477) (lf 132505178546321) (lf 135805189939383))) (node (node (node (lf 11074183301) (lf 70926620958785) (lf 11074183301) (lf 11074183301)) (lf 123708011454609) (lf 105015911276715) (lf 9445746397716005191888)) (node (node (lf 86321394720901) (lf 3522845) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 69823216672815) (lf 62129454227497)) (node (node (lf 954862087250813060) (lf 3375457) (lf 954862087250813060) (lf 954862087250813060)) (lf 62125695688721) (lf 118210990497927) (lf 111225898279994892218925104)) (node (node (lf 6936696433977169445004) (lf 14362574876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015777091735) (lf 14967054551) (lf 9445854497302812360920))) (node (node (node (lf 10134560903) (lf 141304224686273) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 68723839311931) (lf 7315693637)) (node (node (lf 9731956871) (lf 3375405) (lf 9731956871) (lf 9731956871)) (lf 12483657899) (lf 105015911243935) (lf 132506789388457)) (node (node (lf 118208171532423) (lf 3260781) (lf 118208171532423) (lf 118208171532423)) (lf 97318524493969) (lf 8560262142083443769540) (lf 68727597867109)) (node (node (lf 105014166282383) (lf 14362771508) (lf 105014166282383) (lf 105014166282383)) (lf 31339772813337) (lf 1549304248956297240) (lf 139105067180253))) (node (node (node (lf 22541129293829) (lf 3457285) (lf 22541129293829) (lf 22541129293829)) (lf 56628003282983) (lf 106115557187765) (lf 9003074085041038983332)) (node (node (lf 82209907429036952849072136) (lf 3473719) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 130304007577741) (lf 96718788228421268019740704) (lf 132507057823917)) (node (node (lf 101715631349911) (lf 3506553) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827497320616) (lf 1071978771065127054) (lf 1117027413064843444)) (node (node (lf 35736342749201) (lf 15302557796) (lf 35736342749201) (lf 35736342749201)) (lf 66524816023577) (lf 9150593986187843141784) (lf 1720445434923434046)))) (node (node (node (node (lf 4630618117) (lf 70927023808577) (lf 4630618117) (lf 4630618117)) (lf 106113677910161) (lf 136902151184537) (lf 1843297)) (node (node (lf 110512261111941) (lf 3211543) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981531660455) (lf 69823350956091) (lf 16577781927)) (node (node (lf 86321931657349) (lf 3342663) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715618958) (lf 125907571875973) (lf 140203773452463)) (node (node (lf 86322065875085) (lf 14362378244) (lf 86322065875085) (lf 86322065875085)) (lf 9002839869819446395028) (lf 1753300) (lf 1117028512710705334))) (node (node (node (lf 1006706695) (lf 141304359002337) (lf 1006706695) (lf 1006706695)) (lf 1351717) (lf 138001528610987) (lf 9445746397715736690848)) (node (node (lf 85771571798148) (lf 3473695) (lf 85771571798148) (lf 85771571798148)) (lf 128104984289417) (lf 106115691405487) (lf 66528037642313)) (node (node (lf 30238650343447) (lf 3490145) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 15503777927) (lf 132507057660081)) (node (node (lf 8117414155484147122316) (lf 1008922875367522334) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 100617327796375) (lf 16577716439) (lf 9445854497302006923448))) (node (node (node (lf 11208351879) (lf 141303956119745) (lf 11208351879) (lf 11208351879)) (lf 125906229469349) (lf 68723570860061) (lf 6778560549)) (node (node (lf 96217938911367) (lf 3506477) (lf 96217938911367) (lf 96217938911367)) (lf 59926403915789) (lf 140200551833775) (lf 136905372803273)) (node (node (lf 963857191877664902) (lf 3408241) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030849681) (lf 8560262142083443769480) (lf 139104933028069)) (node (node (lf 8191210140627843104918) (lf 14362787894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023607) (lf 136903762043081) (lf 141304224522429))) (node (node (node (lf 40134925950981) (lf 3547567) (lf 40134925950981) (lf 40134925950981)) (lf 30239724199943) (lf 139100906021045) (lf 7047274567)) (node (node (lf 97317584773261) (lf 3391803) (lf 97317584773261) (lf 97317584773261)) (lf 8707655931444491223180) (lf 106115557105825) (lf 131957302001836)) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1466419) (lf 62127843385361) (lf 69827109511223)) (node (node (lf 35736342732825) (lf 16913170556) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974297) (lf 139103053717661) (lf 141304358953183)))) (node (node (node (node (lf 78582687194285503361908741) (lf 70926889590897) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677893785) (lf 9150449853405299277976) (lf 1585337444088807456)) (node (node (lf 110512261243017) (lf 3473689) (lf 110512261243017) (lf 110512261243017)) (lf 89462576903014139050622984) (lf 35738356146207) (lf 66528037642343)) (node (node (lf 117108257235077) (lf 3457353) (lf 117108257235077) (lf 117108257235077)) (lf 35737416622125) (lf 125357748953220) (lf 1974385)) (node (node (lf 121508719730843) (lf 14362476560) (lf 121508719730843) (lf 121508719730843)) (lf 34638307680279) (lf 14564368533) (lf 66528440393817))) (node (node (node (lf 1543626759) (lf 141304358969537) (lf 1543626759) (lf 1543626759)) (lf 29139809902597) (lf 138001260109979) (lf 1892581)) (node (node (lf 1171471) (lf 3326247) (lf 1171471) (lf 1171471)) (lf 8560118005452542083208) (lf 106115691372703) (lf 136905372803303)) (node (node (lf 1252030385236402182) (lf 3391845) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 62126769446953) (lf 48933703852101) (lf 141303419117745)) (node (node (lf 1288047087694561294) (lf 126455112319016) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 9076653869361651925158) (lf 16577650839) (lf 16913490106))) (node (node (node (lf 1122313) (lf 9482770506747171569856) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 35738221912093) (lf 15638241477)) (node (node (lf 783713206245908614) (lf 3457327) (lf 783713206245908614) (lf 783713206245908614)) (lf 90673421184014633310388236) (lf 9371810785588751483038) (lf 9150666052578913616040)) (node (node (lf 1253401) (lf 3506545) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 1958097) (lf 136905641205941)) (node (node (lf 1318945) (lf 14362869824) (lf 1318945) (lf 1318945)) (lf 35737953542185) (lf 136904298930389) (lf 9445872513900345000124))) (node (node (node (lf 40134926082057) (lf 3457287) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109417990) (lf 139101174472885) (lf 7449927719)) (node (node (lf 7674566190327676371080) (lf 3408193) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 61027123585067) (lf 141300197630113) (lf 69826572574823)) (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 12215287987) (lf 15101206729) (lf 140204444672215)) (node (node (lf 53330676293661) (lf 15436791910) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184567) (lf 138553297895580) (lf 9445881521099734106334))))))
set_option maxRecDepth 524288 in
private def p44884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304e076800b01dd223624d83d709dd21d644682a910ea2322608c141041205d2607c72f171f2e3c4bc4c0d92f625e2605c0b5037121e643c804a981320f43058636980f1cbc599861e980b03040e28a95952a03ba571cae3074d300e016855096af09f424d83a716ae0712600c6870e5a2b6c4a44bff81822ff65fb82a697f70a9c5fcc6871182261c4a44bf791922206025887511012fd62788a45054d2fce5f6829e97e31fc45f7ca1f11f92fb61d388eb11812fae52282a897d305cc2cf817a97cf130c18b4be58dde1d125f1c6130e3615ba5f0c21717692f7e207824f05852f7610c810497b71df434d4bd992da2f5e4ad872c97ab12d41c04bd3907220125e8c34d05060b025e7c9710f512f3645c81c297971dfc2e04bc98ebe1ee25e3c6830f4d08ce08c8232978b29141504bbd95ee2ef25e1c7890d352f06387856e977f0da4160486d90da22725dec5810aad2eee2c1855695b32dcc56c4bb9909e1d2a453c869114d2ede5c38302976b0dac2c4810497670bd4217c42f07052ec614182b8975f22e40df4bad883205e25d5c35d05792ea601782c2974f2b742784ba5829605e25d1c68f05712e8625e83c4973f24fc32c4b9d8e261d225cdc84b17331d5c3dc4b978f0a1a6a5cac63f0ee12e0e1b2841304522e0c16148b19162261c4524b93909a1bea36fc8b1130e24ba36ec6df0c7e1b725c8c43b07052e3e4bd8956971b052c2e04b8b8b061542475c98711d52bde3608af6971322c44c388c0970f236c46048bf8ace1542432c865117d2e16247850494f329e40764b8380562b925c0c22315c92dee1a88b7a917321d445c4b7f850e0afa5bec34f16f70a0c15e4b798f4e25c643b897096ef033c1b28b75845e161c0824b738bb62dc62f3859696df10640bd4a6f89de29bc3d04b6d8f4219ec39648ad90ea22b25b5c34f05020af25b4caa909d52d9e24281b896cb04dc3bc816716c71e9c5b0c8a1127225ba5afc6c90daa19025aec22f06ca041a5adc88d1272257a5acc6ed0e812d462c3822b16a12d5e45a8b5592d623b25a9c5c30b812d4606a8104969f21d44464b4d87360e5c237838296972584396491392e6244a5a4c0af15c92d1e5738958968b2acc44c4b438aaa156c2ac4b418d8e1b4c3204b3f905e1ea259ec72d1677256c4814b398daa154a59bc0d502012cd63978b33926a256e4ae895a9663100c14486c7057d2cbe1b283fb05712cb606a87190add2cae36286d10c81237e066828d00b921c643888de91b7261c46d4b29891e070a4c8c87713212c861148b20964f14dc149805c964b08a455f4b23905e127c2774b2187fa05ea58fc47f1072140a58ec22902e5229e453818a963704042b6874492d315cc41589690f4e19ec340872d15aa150a4b4c96912da21b44388959123e1cb433e8542963313044024b17816200d258acae712652c4e3e587a9162325e4587c97b12cd2c3623882d0961717442ee859696130b2c18a4b078eb60e6a582c82b0e5d2c0e2ec85e50b2d2c06397896190ee258257fc98712c92bee57d85508cbf154432f855695fb11ec1cd4afb8aae197c2904af995ce2222555caab03852bde366864095eb126c41884ee95e7062c578ca27113528fe2978a3e95df1de43d34aed8baa17842cb4aeb8c462ba64828937927224da573c96b12d12b9607e8561020d2b8e2778aa7954e23aa570c40915bf05f42d9817295bb29344534ab984562ae256cc12115b12b6e4c3895495b310440be4a0f941e231a56bc54d0e5e2b5648e8ad392d62562568c20f0c1618ca567c6c30d9e1902566c6bf0d961902565c36705812b2625f83c4958f104c0bd4ac58d92154c2ab859b0a410c4625b834705960c42561c493058e0c0a560c76904ae0e6a55fc5db082e05ea55ec5630ab618c255dc141010e2ae62f08174956f03c42738ab5911625744814ab3930e22c2558c5df0ba6165a557c5d70bc6165a549c04b01ce2a4c43c4aad8a52175c2a74aab89de2aa64588aa7930e23f2552c1e9037d2a8e3be86c50f6d2a860ff845b09d60e3447f8a9f92f6239a54ec6d315371d7c3da4a998f6a19ac15f4a97850e0f1254ac8b11527261c4424a918ec2215c2ef87b2951f089c0dc4a8d810a02440034a8b947a03ba544c5e5012a1562543c255011e00d2542c3ed00de0aa2541c107009a040a540c2a9148a13c253fc8c714fb25744b64a7b866e03c41718a79910e23464bd88d094ef02a453ac0f1003e221c539c97b10cd29c614482c094df290c4b44a6d85120afa535c285057929a623f884f0fb9299e23f884f0fbd299602280390549298e464892192722482530c61f14bf21dc49d4a5d86ba093c17e4a5b945e03ba52cc8350e81295e4ae888a94ab229c4bd893094a71b0c3868a5186a21d12527c8d1149b25ec47f4a4b88fe213c3f24a49821605b2523c2a909de29164628a4392d62402520c08b0aa528fe2ec8550947b222c51dc95d126928e60ff83ed09e128de150803b055128d60778a33923a28c64b58888945f2224516c96b118928ae0c58a29910e289e4bd88a6944b10f43e048cf919e288e4c388f4944324bc50fc9871309235643888d4943b22744b589329437153450cc933142f25ac48e4a158e961a243a34a1384b6122417e4a11923e283e4ae889e85bb112c16382dc941b0d6c12880b105f9) (q (ReplayFast.packedGroup 6 0x28ee6fa8a3b0c3523de4bd88f69bbf05440ed48c78b5e18d244ec16b113a227c4b5895d116a231c6ef81be9beb231c48f8df3854e01242a54df1985a24d2530ca61111d37be0a282131b5d37b62f6862e9bd705146cf4de9818203ba586c2f7161a0bf26f3c75f16993796302821b02a2361a6f1c6e31bc31cbc5c787c49bbf01041534ddd926a24ec4ae8909118e228c153804502d5376e0778dd9807e05aa6ebc04702d53756567874a9ba704d46e8c1bf168a05aa1dec3fb05020ef26e7c6e7103e2c4a5e7cbcf11453556373846b0156063c6aa87c89b9b181410d86369b9712f42814dc9920e1f244c1c9091305371e10786349b8b1dcc2e04a35808e00fc51a854a952b030409a8a95037d370e24d8c049b83029c4534dbf90aa1d2a6afc78d1abd36f646182a89b7700541544db98f1a35726dbc4ef17de1fba684c3591a1136d620b8db390aa2b343db4db1843e04640bb4daf8c2236a26d6c611042e36a26d5c20d03b536a626381da9b4f204c6cc4da58dc61f126d1c82f1aee33426d0c21903b5367e55886050b8136763018ab10b81366e3bb8d998f4e365e62187ec9b2b04dc0e04d93893a205c3bb8d9189de2fbc3f64d8f8552363600c816c9b172b3c6c4c3670575361e25f81da9b0b216431a4d8388f60e026c0c685054d35fe12e86ef159a35f63af866e9af712f418b4d798f4e35de58a861c9aeb1b342a74d73802605b26b8c2cb070135be55887b69adb175c3db4d6b902e13ba6aec5d51ab935a6417861c9acf08940dc4d658f761f726b1c5750c3535863598c169abf17446aec6030b81356e26c81da9ab3022c04b800691d325ac4744d57831a355645689809aa7186450c8ce89aa3176429785c09a9f213c37d4d4d8bda18ca6a5c3a7154e13a26a4cacf1a520b0412982510c820a2c0034d47865e1c0c3964d45897a12d41684d43819a0c5a6a0c6191a7f2c543d44d3d882e33e2687c4051a1d34ee0c78013031934e63c185390b8134de4bc87c69a6b214c566874a94f31bcc53c4d33881e318c1614d3188fe0e6a697c4db03b534b6046811702e934ae10781da97630d145d84d29959e0d741614d2784ea0ccc1534d258aee03c2691c10b1a43029c0c54d1f878e0fcc1c04d1d907a201268dc2071983330430f4a33946603c2515c0710aee029c51580f09a331b7c0e14ae995d2187268bc54d007a150a68ac7690cdd344e37d87409a23009415d4d0f8f0a1eda686ca630545342e1b487489a13093c15d4d078f0a0a241e14d0585163402681c5310aa9340604c8bbe99f714e467d4cff86c61bea67ec5d9012a05e2519ca330a9933ee3c782930d3533e63c18cf292ef25e427648f591ea261c4bb4cf78f0e1eda67ac78719e7176c3db4cf181b214b46484cef86d20412476c0d318cd2376476896b11b931e606c8c7899db1c4c6384ceb947a03c2674c54b0022150a673c32d09dd3396163830499c703546334ce18506036c18b4cdf8a42154a66ec14115ff130c06b81da92931a1c3d38aff1291336e4c2872699b3088c6454cd79432186a66aca110a91334e1538a630a95334641787a68fe31c143f84ccf8cfe0a8a61ccc390a9533361ef845b17e9332e0a1817299930cc423084f0998f0d6c5ef4cc58e5e2cec2744cbd869e32f2661c0b10201330657484ee95a72b4c1544cbf8c8a1caa65ec0d101f932ee52782e2997312641358325053e29142734cb78552283c0b64cb58ea61ea2631c08318c52fce135831d17e532ce3d386470f4532be3598cae996328843f64caf8ea60f9c3d44cad810e024c0034cab96221f1a654c0c301dd329e0fc861c961f08a45724a7989060bf249fc1fd08ca02ac53c82e292472c3c49f487790ee248a4a1c95d128528c60b680f114622272652cc9702d9328e134805c994329540c94c9f8dbe071264ec2550585326e24c84e6993302bc0834c979422153264ac0cf0209324e23f850a992318242b74c8f81ba076a646c6550549322e059810699130d940824c87917626443f64c85871a320e54f889a90d3079422d84f090cf21a4433801e99030154027810498bb31742a44c7f92ba247a63dc6b318f5290e521816c98fb21dc4514c7b8ea61e9263cc21503b531de100816a98eb0fdc0bb4c73898631c606e8316914324e44504c6f8c7215743194c6d84820aa2635c32f018a03ba634c54b0c921512633c10300420412539c01f14e6226a53eca7d123d319661682a898c7023c0034c61888e0e6262fc7551829317632987a89807041408385671805316e05780fe98b3019c6258a3698af01cc0878c5598960aa25f8c81b09462fc42774c5396b603ba521c4ef14862272628c56b01fd313e3e58c4d92f213c2625ca0f02c5312604a8c478112001a526c22d158d25e65268978988b10040ae4c43943e2592620c0cd0692040260ac72f0cb230544ab4c3f91ce0aa261ec23908b20e32569cad3118930ee2a38c3995aa1cb261bc0b301f9239e473897b118530d6438830898671de41eb87a098631a9c3bc82730f4230be53f82a6985b25744634c2b944e230a614ca2712ad309e153800f054130962028c23828e05ea610c61f16672ccc396487b90f625243434adb908a181c31b498595b6261260fc7510f41307637f8c009837287c4604c198dc61d5460bc2a90cb2230c60ac97b127d) (ReplayFast.packedGroup 6 0x64a6dfc6cb1b7d3bb663e86209dd705146d74bd7926a1bfc5eb4edf8ebe1ec273ec6d10b7e3b7c73e4ee987d60cfc6ee4ee784ae1d94772c6ed0cdd3b8e20c87b492a31d5c4a84e239c4603c2770c2531a513b7e33487b49dbb11ec1794edb867e0a9a5bfc25716fd252e1ec894a9db31a042a44ed78efe1eba76ac36b1b7d150e3528935126631fc57385430d021e9a769c2571af93b4651782a69d9f12143f24ecd8f623b2e2d887b89d930dac111810292e71b144b94ec7903e1f126dec8671b793b16372824910e53b0e11788570c713b0640d84a3148d3afe3d48a7f94fe0aa275ec4a10fdd3aee096839a9d732ac47534be786d6101c5f34eb780e605b275ac07507de3292682c40d1a093ace50d86189d63032c10580fe9d5f0aa4328872e9d5b05240408b2497cf020c73d40d781ae2f9a26ec17f09b93aae145805c9d5311041684ea7882a215c3db43a187420e2a752c5db082205da751c54d14fa2cfa750c88f01e13a7e4c287ee9d3b0fb459f4ae1843e2b8274dc40d15bd25ee5a0897a9d3306cc0d8848d01713a5e041814904563a56206817a9d271dd43d346278fba189c3f1486390c622a2748cb5f013e1552747c3631a693a3652b80f08b1b163454685509d17022c4a94e898b16214c36b87409d0f013402883129d0b0ccc1514e838b162bdc2a74e218cb223641714cb78166121c17e4677905a1ea22a2c54d0cee1512463c8c70c712e7e00f88728b1f2bdc2c78552930f06c40d7848b0bf125ee20c8cf892eb081c19e80f092e72abc2a7496b819636ba4b1c3eb067e081465b495d867e0aa24a9caaf0db615524a8c8470f71253e427850a929b0fac154494b84e60a9a4a3c14503a925162ea814b02f525062608603125b1e3440248fb8a4a1de4710489391f6224a441c8fb1105000e4968002921f24b4487493992a6253a495c963125524364b1890c922b258c48a490b92ea242a466c975119924264b98950912b25cc44a46599212196200fc939003d1a1e4ae868690df2574437487d92d621f2435c96b10d5012e4b5804a90c725ac431493d92f62e7a43cc98710f11a1e4a6868690fb252c3434659928e1962439c9450cb121ae4a086588c7b24f431e404b90fa012a00fc873003d218e435801e8007218c0014a3b80d628ea707c3f91c1d340e0028d02913b019c44e438f87f20e3a5abc13b16ad37760338ddc946b00e451a4dd780d2375a62bc3e518ad25a63508968952b07a454a4d2780c6349a70fc0051c3d36763bf8d9c99730f4c65c4c038122300a591c1f316452c6e2c48b1a95eb07cc57a4a39905e28e2542c33d15092b1631f8ac49a0b1b0c6824c3d87be30f25c1c09917050b7618f82dc95870c7c5614abb842a2aea738c3591ce1397e0408e5e9ca708bc7294471868e11c22f5c22b0bd534262038d089aa305246a84d2d843a34b26d8c4091b6136e60a58db899b30d7c66c4cdd84263372678c57f19e12f860698be0947f022451f4b7d81062df25bbc08316ed2a762078a9c9523102c5484a898a2a2a2273fc1491cfd3a0656f85d91cfe00c42de855094e729cc0b64e7f8bb205ea311cceb0c4539f62d985bd0aa939ee3208acf1cf30a2c1604e7790aa1ee25d4c41317522b7a73ac35904a60b0a739c2b90cc20b02629cc530e5d247e4ae891f1a2d2d961ee8b649ce3093c23d82fc9cdf20fc3ff4bd5878a2f541e1494392861962736caef162a1862577c3d115dd2e8e5d182c2972b104c56f811d005e00142ed8abf168238542df82c3057e1ed43db834d0536212c5ca4e6b8eee1fb26a7c7451a9e1d22734c049054d399e13883cd054d39964158618970b111c5c24e6384e20f6c1534e618522017272fc14711bd397624788090a0d396e27d84f31009396606280ec9caf048c0dc4e5590aa1d22729c8590b2218d2728ca1d0c352d8e5b1816a9c9f207c23586e70f9132762038c9c9c9b04d445188bb02d600dc0df4e4b8216228c457816d0016062a724c14d03a9391e1a68e45850a0b02721c9350c3d39060ec81d5097e056a238c47105960bca71fc4c703b138f62478804923b38e407588c5911225ac462891d055238ee00e854c9c73005400b8d738552298c2a6493b8dc61cba445c61b126a24ec4ae89091116228c6b980f09c6f28a40734e358c0a053c57f4a338036004c5194e33802e1532543c11d0a362a1a718c35b016203f261bc35b186d17ae2c685eb0c6121fe4ae887f009507165b481c49c5f0a3c34d492392461962437c86f003d38b61498785078938ae42387709c5320ec3cc4e27857e389602c81789c4700dc0764a6d87ea29b2710c54b14fa1e9a70fc63f0a62337a681c6410a42340a70ec8f711fd386e22e87510f8d386635085250ae6152a555c49f1555385e06881da9b931b9c6e44e0b8942382a70ac14b080205ea709c25702612ebe5d789049c230fdc08e81789c1f2d043c38a9d0f6a19041c78b3102a609540034e0d893e070a63ec93b18fa05b2705c7031b6d33de2018cf69c13126c703c1371b2a2d140b14d07850e01721c7c75f0c822cc41c78d069a930d746a44e05821200d2701c68b0c81380602181be9bff111c0dc4dfd8ae6209430c4dd78b8e186c49a893b12ba242448f88a31bae152a6fdc7030fdd37e62c881029bef04d40b54df58eae19ba44ec1351139))) (q (ReplayFast.packedGroup 6 0x42260bf81d6a10f07ec7fa5085881a0e6a841c17f03b1420603e80f09beb1b2c6fa507f8be216b283ec5f30b5941ee0a28fdaa0f31bb442790778e96157c3a150758dde0bf2839c773074939762238e5ca047175420b885720462afa838c81f0ea21ea253cc25f016229e2837c6f90cdd41b6082821d01792c2625b8b08a0d70a0c73944d78e36135c80650698f1e0f1265ec2111979419e3b085aca0cb11ec1674d7b851e35ea831c1ed102a1872830c28f20bf135418b47fb9be20a920e8c1d10c4a1fec30a505d9d0e0c5c25b82cea0b71d1c32d8748a0b30bd428387dd086e0b4282bc70f0e91415641987bb0fbd414e1af80b315c92c1635b8b04a0a3041407f835f0179413e3b287e4a09b17540ba4e5586d63952825c10501fe0d8c05e4bc18a6a2f02824c60d0add411e29a856ea08b1da457e5043898e20125eec0cb17b94106115903f8baa05ea81ec60b1ab540ee300856ea07317542e050378b36155a81ac147164d40ce0a28b6e95472abc5515031959a1d22817c1710b8140b610b88eca05707b430e50298c0e18d2813cab11e9140963038fe496972d2c46550238b7e3cba810c2bd0586100c14d4d7d84c235f280fc229203b02340834c83990605b280dc36319152e962ed8ba49997100466550199512179428a868d0aa1405e0a585db1641188631090158dbe0702809c28f1741188640c8620a0231b142ab500f819a0d5c080500d869e0c5a805c28b201314e40a7805c95d720bc5758b22a00f176c76b500587f60a1c739500390a217d431a48e991d2139a800c5e1023e05f27ffc6f1142923a648088e9071137e61178df89ffb20b41f784ee9ff728b41514ff986d6216450a4ff7985a0a927fac46309e13fce065821901fd3fc6066834f020129ae1a78a6a8c7b2ac442486388007000c31e4e578916395a7f7cacf0e913fb641a87489fd7145429585529fd3158c2b4869a9fcf0c5c18c8347059d3f962f88ab10c5d3f8e3c588049fc30d9412a8ba29807160c6014a7187f629c27efc5c10aba155a7eec14b1c213f6e06e84c303b5391e72382851a213f66242848301793f5e557883f0f021b441ff87b69fab30b44ad8eae9447179c5114fd38e0209bc5fd4fd18f721a2c3d94fcf8d5e0cd47e6c23d146d3f2e4508eb68e2f131438b83168d332abc20a82c10d321a5c2aa85a70f693f261b28415168239e60038c631cf13f1e13982a48fef076c28287f70f2138fe3058e3e9d23144c7484fc5823617cc0d84fc3845a3dfa7e0c14302ed3efe3b4812115fb097457e4fbd84ae2b047d3866f08fe1be27ddcb410efa1eda7dcc12102f13ede35a854c9f6b17cc5474fb390b21d1a7d8c34100de090c3578f90862b131418a4faf89060be234ac7b90f6e169c34a854e9ed32224516864b854e192c14f4e7b898a0c5a43ac0f1003a21d273bcb411ed1288e3ae86cb082e39da472ca2311c91c4620980871cf50c5638883149f5b30b463f82a91f5700742a448c59c7223140784fa986660aa27d3c407049e2bf279ecf3d11913e961cd839907e60e0a7d1c14702f13e8655481c0974f2e9c69d4f9f8eb21f925dfcacf177d3e7641585c90c3a297c7254f9b98c63222453c61b143624c400b88a69f3321343f24f49959a3d227cbc48b0fc93e562878dbc884f109c0c14ad395a61cb27c9c6ff1ed73dac3964f9190ea03c27c7c6bd00de0fc42e58a33946638e45184f8d823630427b2c82b1ec93e2e2f280890aa9222e03783f10b92222a029c55900a6153a7c4c01719d6358a7c3c86504fd3e166f882a89d6717144158eb29f07286430c4f81882e179c08d821f1eff05dc027817c9efb1e143da4f7b891a1f92746c20107de172c519816d1d6a227c00b8e8c9ef3117437f8b3d967a13c27bbc5e104423dd608d817c9ee7206c7b8c49d1b213dbe431818a9edb1c0435085770eea204c6a38f6b930a1faa7b4cab110ae10547b3c75d0f7125f60878f6690d71f14435897c9ecf0fa40b64f6594c203c27b1c0bf01dd3d8615f82c11ebf0d641334a1b9436186a73dc3671cf53d762ba82030b8e286c6b14f5b8f6e3d662ce87b09eaf0a1c1fa82be984710046114f558cfa151a7a9c85717913d4642c83610dde3d3e57b858b0e953d3604382c09e972ac47a4c8530f7124562be8527122a249a6fcc36b1bf13d1e11d82a89e8b1e3426b88049e87180c420863694df1dd42518a6e8b6b16d47414f3f8baa105c42b8f3f0c6d3d0608c8ea49e7f16dc7974f3d969e039a79dc13702c53ce61298efc9e6f120c3f24f358f0e1702799c81b1b6d3cc6558885707fe1e1c797c7b71e5b19743d94b87970e0c0a795c77517e13ca6396867b0f4d3c9e20081789e4b09f409d849b00961a041d34f238c0a07525c3cb87054d3c865e382a69e3f1a142a44f1d86ce375278dc0c110f12f262058bc89e33030c43c4f17810e2b1a78ac72f0ce61caa5e2c6a707da09bc5e28b22991708746454f1393062362788c6dd0cdd3c1678282a89e1f2abc368840b17353c3620c8d489e1705ec0bc821f02613c2624482fa9e0f33dc14d4b6f8bb62dba782cb0111953c0e5ad8c6a9e0310f41684eff8a9a2b543944efd8586014415d4efb84521024649c84f19253be650782a69def11843e44ef5810208a40824ef3818a0c9c0774ef184d20a7a777c86f1156) (q (ReplayFast.packedGroup 6 0x158406c8e030e823c744cc836122ee1a744dc8d271381129640a89f90e1e165c306882113ee20bc4ee880903be080c0f881fd134a26cc4d6907b1dd605142638485138a02fc06c90d9100a141c282899913b21e243c6831b06c20d9c20489f113aa27044dc89cd04f6129411c82c70d4e018c5db8e84a31b22e449b881513f21c3c2cb860d105e2774404918b0c821e244029187898e461c4d9518b902a27e4387882113ee2024376918b0c3617144f085810d9a1d028c5c5710aea1d0457b89e0a31320ac2bc861ea30f123c26281c3018a27128c2c6ab0d3e45428c1c77f225a1ffc3d984bb0f9a1efa8c0c8590b0a18da8bfc4af0962271466e89b2a2fb0f444ea517b8d7e1e0c34d5179893a1dec891870511c323844c887f2a2ef0f5c1ed89dd06ce26e28bacacd159e459c4fa89b907b645b28b9c585064e0cf44e289dd22bf1c4c8af507b8c1e084c83d51718522035a8b7c26904e2035c4cc516d8c960a9c4f786a7229d4566030806d22b1229e08585c700ea229a8b5c07b0b96152a706c0c51c1945a60558edb88be063a661c35b198539ae13a8eda9b4313546d040e38d3a459c4e289f10d120c6c3478acf13720cf44ee80d7136618fc4f78005132a2bdc4f0850f00e22b344fa868b0d1a036c2cb83170e2e123c25e89f913aa1ddc8b5891901c622ec4c88e6b0fda170c2e585c5101226944f686010b0a08b431b40e38b2e070c0e080e3026645a42a6516b93e21a2418d868f0d3a459c4e28005132a2bdc56789b9159a27d419e89dd01ae26cc06d8317091e165c31f89ef13c2143c038868b0d1a2acc50f81c11cd604cc8b4c5c30b8a170430089ec9cd7459c4e2831b13e21a24346868f0b2e45944f6860101b615bc18b8585091e27cc1a189dd0e2e12f44fc89d5102639aa8b3c32f064e27cc56789b8a2cb15d450d4e1f93e218fc0028521132a165c2d7853316162abc581914113da27d44d291671c3e290402689b90ade1c6438589c513e60cbc8b2516796be2bdc4dc89f3068245962bc888aa2c7033c2c18a8d0ade1a2470f4ddb91422d3c6ed40278b0214a45578027223d45860f780c10385457e1aa885920b5012e02581bea2bb1ebc3318740a18b1364862515b8c82145c7414f358ba63cd28acc995000a266265fccbf0e59455e35686a122a145560368c7699d333a48a9c6b10d4a45464f7914f8c7e27c28a6c57700ca152a8a5c82d07ae1e9a8a4c6ff10261faa43ec7eb10fa262a8a3c7b1228b198c83b4edf87920fac1f289dd139a215476f514396be022c15f514196162c0c4f68203134944fe30786010c1a26cc4f689f903da1724831913d94be3932521c81707de12845215011951a160c2eb9010a2772a345dd4a898b022a221bac319062e0b2c1ba51398b062bea73fc595029239fc0ba8409026144de30085d50c6d44d658180950aa944ce31f868b0df61d0a701d05b1c061d22898c5890e8d44be3008ab1044a161c31b467787de19da857c637215e18ba896c77f100944ae01880230aa1268e55786d1168526864d18595134144a611280b3020523a618f8459048a23a2893c1ff1062301a21ec43d08660c62051c6750f45028605180050141000e00486410ce2000a892c6d910761dfc679c41919e5012e02588b4952704d40308a92a24712843828308a2431a842a58c7f142e25b44ac8f28a23f1b5c556511d8f06367a88dc6010b8144662628804a17b11f485e5117961644562a78027804e155a889c2092111432e10390caa223077c277510f88f60d84285510d88f6442e12d839aa2131c24875510788620e0a882c857220717cc113863896cf17dc5b351018efa1eba87fc75921f717c487d50fd8c26076a87dc11f21f317842d650f78a2a155287ac60f1a714176026905ca1e70d641278ba2a1e3047456f50ef90aa439a876c413045a4002875c7ff100a43a625d87bea1cf10547ad48dd860a23741d24d1184a20d642098093174529c61fd8d1114e1391e1a68e46a1cb0d6412882baa1c72b2c0128d8a978714cc5e150e1869a0c5a86fcacf06ce161442c870b0e9143765a087831d71436e1fd90129b53086c3058da881db07d405580eca1b3083484450d7841a420a86ac5bf0f29434e06d805ca1a3050406c805ca19f085480050cd8ece0e6a834c14b20d1432e41784eea19314cc3c7869aa18f116459e4b3b967613c2862c8411009417e1a8905ea1870a1434d50bfa17e05ea860cabf217f008c0bb50bd841a06e2783c2bf069a13fc7834b9b8da62e6c42585b10f6142ee28b80950069413e23f904ea17308b40a485d51e2d2e664248b9897371b4c20a8b9aa16f1dfc41987ae9cb307c472c50b58efe2a72859c147216317947dc50ad840642b2857c2270bfd42b603c80ee97731bb45dc50ab851a2e82528c71314a1345612b8d14a0d70d448354f3986ba3ce2854c62f214f15a43a050a58be6182431850a386ba41da850c6050baa18c2641cc830715427e2b6805ca13b1b4c84e4d719ae20c3a84ec253082a0d6477e4b09868e2c2284dcaaf168512de2fa84b6a133022473f44b5896a13043e050978fca1f8c41c87c0a12b05346835093851a0c5a848c7651f2d12de24282270fc2141c25b84c50f81423e369866ea11b1b545a1508b8b7e05e2239c4730705408e1169022885b200c0c1842d0a09) (ReplayFast.packedGroup 6 0xef625e83bc97772abc0428b2b17754796326872ea3c7117441384f0a3c314842aa51df8d02152a58ec081163946a68d484e6a3b308a48ec4ae389320cac5714881818222028eec149010e434e14190d2a3b7104c1ac8500a3b302048ebc35f15c947561a68e72a3a7176c69c443b88760bea8e8c6ef0cdd473e1b58ef4a39b0c9c8e5c07d054d17b62f68636a3930dac5dc51c7961647162bf865e970f0c741638b8689af0a0426b51c390761eda8e0c283019a318c02e4a999682100c54c51bf8c0246f638980db208d46ee05f86fd208d39ae3518e6aa37302242ab5009951a2bea5a2cb45037d032e0659008a36f080c30d51b590561ea28d9c21103a9339e4168ce699bf18fc2958cdea36315fc2b2854e9cd3095c1cb403d807a39a28d7c31b20b546b60308c76a3571c24567869aa353240c616864aa34f084c0ed4a7f995e090453f51a594ae03ba8d1c3411295468625c81daa33f21442fa8632a33b18048c0519b882e08b42f68176a1a714d48695199810e43a28cac5d5042a16147a1430b893209e4184419782ea05ec30781db03aa17041d68697232a065c57282ab06160a5a8cbc44909cd46561d68131030610342678296876b14d4067860100ba0ed42e04c2f985e1e9a8c9c6a522d5464613786a9054d184630885c0986b30d445b518f86d644c28c6c2910e1a1a6a8c5c53505161c2c02e85b90add3fc60418ff0a30f18140a785c0a2f3189c2198382a2ef08ac2c39136979718345e55173882e05da8b6c5250a952e6e3ab8415173543a60a98d069dbf204c74948018b2e186c2e185c90b8e27d44f08529165644ea255c5970b66170c3068edf101220c441589dd13ea176c2eb89a513c2455c2b990e9100244b43dd856d0e2a1c6c32089c50956349c4d944ab8eae27642cb85d713c2176c4d285b30b8607b4255861b125e2acc0e08d95026a27544cc83ff000a0f043d889950702198432d88a708fe3e944d687e52283069428250e9891e130426389d5136607b46ca86df0c353b7e2cb860d101227dc413881f104a27744fa89ed0efe174c857855f100a43a47374e1f84da0ca41534aad9656145c5564c478c1a1c3c41d912c976f165c2948af7188e001470f854f0aae44ec29086651ab20224026899d0c7e26e44d289f1176e27d48a089ed040645b48b9856f0e821d1430785b70c1a215418d89b31dbe27e44ee84a31b2219ec6db5173a2da311c2cb852915ee387c2ab8089134a44ec4ce914113da080c5db89f5000a153c290863f13e235644dc804f00be19944ca86fd0ad21c4c38785c1138a27e43b9878704de0c9c3f589d5131a12bc1ec8c2d1b220a7c4ee823b1b7e0d844e0516da28227b45db89f5188e00142cb852915ee387c2a785210c7e27c42ab8d591372017c3328669132a20243a0874b0f5e1ee437e87130e1e0c6c3b98787079227144fc89d504de203c40e84af13ee27743f98f0f131a2734616823f053d45065db89f5188e00142cb852915ee387c2a785210c7e27c42ab8d59137244ec4ce804f01121994334866d0c023a248b98f4910a6367469a85c11e6a1bf438983c90c6e27e43b989d5138a077c27c8279095e27741b6841b0fe645e46db898b018a20445aa89b313ee0e94107848906ee04b41cc4bb7988e00142cb852915ee387c2a785210c7e27c42ab8089134a35644dc913b133a013c026805f176e0fc44f6860122e617042b787730dfa1c4c38789c513f209bc8b688c1143e1fac3f98809102e12cc31b89dd043626ca70fcc470b2e17442eb89ed176e27d2623caf70b2e14a44cc8007004e44544fa85c3160617442d789a513da311c4ce8a8d0aa6145c320870b0ade02fc06989b303da04d40df88bb14be1874404882f0e920dac4ee4c478b2e14a457b8007222a17444f685c3004e27d48a084a5126a24cc52f8c2d10da311a5dbcaf7176e165c2948005132a387c2a785572276148402f8d590112267431f89b9134a015410189f107e21a9c2528935126630b44368ae702da1e9c00c86838d060a9270fcaf7176e165c2948b030b5e269470f899d22c6033c54689f10ade1bf438789f9102a1dd43f5898f126e18740ef8205176a277270fc5970b5e2bdc5db80551c3e450430e8671125e19045598a1f22ee1bf438789f90eea1faa8bbcaf70b2e14a42b780bf01b6013406c89c50aa626cc7068665038627743a091598966210c4fc4c4795ee165c2948999000e445458185b10b5e26948ac8c47137235642a985170c821c2c34d828913aa0f7478ec13902d5311e8ac83f11c9a05ac4d9804522da0c9c4e2871301ba15ba5dbc5970a52170c2e48557222a311c4d244a580aa165c78e861f0c3a15d42e185c913c226942948af70aae445462340558b2e0384404882f102a27744fc860d0e1e12945db87890a66201426384c5230e22ec52f8f1d0ade037c02b80550d36170457b85c31ac6278278ec5710b02186c2e289e0976f129440a89f90e1e165c306882f13ba2024320918b125e2acc8c388050b2e20544fc878d13aa16ec2528641231624bc559882113ee1bb44f8918d11921c3c306882f13ba202440187bb13b22edc4d984a7038602fc06280c10ade27144cc858106aa0c5c0028ce113c209a44ca89b90b8a454c03e916507b600741524bb78b2e16fc5db8d2783b607741068182976f)))) (q (q (ReplayFast.packedGroup 6 0x283c75b5071819e18042c3904700e60f9411f91bf0e1e1c2c4e289f913e209bc40b880b054a27744fb88c9045e379480188a1136626b40f0897c9837033c3008587208e1bf40a9807307ca08fc83889f3237e2edc387870b138a27844fc89f104de3e6c3ba82a518361faa804c5c30b9640244f05071a30a01cc1f2810f047e484415488c9119622844b8897d195e41c40ef89ef13ee18fc4f88edf13f240f441b89b3118e07842fa89aca4234614039833f06520cd44ee89c5138247a46f28719135a26cc4f881e1241b47dc75b51c9926a24cc6168ae7195e1e9c4f78683229d2e862cb81530a6a2e844f68bd18c023cd25d0c5970a6a2eec4f08f9b0f0e054c03985c717a2482c8e489f30ae6258c30c89dd126a0ffc61682a9054a0ca41348ba11389472606785892391482e30789b3205607b48fac93310da3ada8e4d0470dfa1c3c385871313f227c44e2826f054a232446088a1126e287c0b6902b0fde077c4d9848f03b52f462cb878702a614d406784ab13e616245668bd10b5e411c387870b13f2190440e880f13ba47244fb4bd190121e1c2e087b70c1a0ffc4fc881d13b912ae40c89f90c1a12ac2e04197939a265426e89b9047e165c29a80cf0102052402e82692416278403b8f9b032e15c42c4858713e627b45e889d5164e237c4f889c50e020ca415188cb12c21cb4415883113ea3ab44ee4bd19f36020429a80cf0292017413483cd054a23244658c2d126e25c44818b2113ea3ab42ed89dd106247d2590c5c5105632220cbc4dd137226542cb85352416278403b8081019e052402e89cd047e2f440cb89ed0c0241048bb90470b820ed43d5869310031fd43c941978b2e273426e89b9132a08fc29a920b13c201dc5e88081019e052402e880113ea3ab48f789dd13aa0f7c59088c9185a24dc4818197103a322e5e589f8832f065c1ef91f513e6480c27584ef08b6116418d89ad19162702901c48f093a311e62389f8832f077c0f98196a3eb15cc19f861f15ea077c0cbc19713653e6e35a91f49643165c75689dd0a6a482c4f08081019e052402e8269053e0a9419f83250d6a27cc4e2920313dd20065e880810a6a033c0a4805d04d2454c1f385c510020a9446488cb185a24dc4b889030c3a32240ef89d5020a065c46f8b21063626cc4e28b2313b92f460408535019e052402e82690b8616bc2ed85d5208e27d44f6869322a60f9c4f882a51192232c49b897110021e9c30c87750ae63e6a400c82b105e27cc8e789dc89bb27342cb8535132a13745e889a510022784905c583160640225e8c0cf18c6165c29a90e913aa01d44f08583177640245628bb713ea170c58589f113e61a7c5e889ed10562bbe6bb8aee89bb27342cb89952416278440084dd021e2692905c0cf18c6165c29a90e913aa160c5dd9009158a2edc4fa85c316162c0c4f889f30d3e27b44d2882b17a22bbc8f8cb6112f913760678c630b2e14d487489d5139a265440089a5079e1372400c0cf18c614d487489d5139a05248f8805d13ea0a2c8a989f11002482c4f685c51cda2bbc2b8857312de27cc49b83690c3a077c082520b8b0e4832805c1f30c392006067880922ee27b4417882b13ba27cc1b285891de913760678c630b2e14d487489d509ba27d48a985cb17a225f444d88a3144e297c4b8880113ba35a44f685870c02411c644882d102e3e6e4f9870f13f132263d48aef0ea64542400cc63019e0d945bb89ed100215c47cd81010446029490a4bd1819e318c29a90e913aa077c5e889dd16ee32245da89ed0ae227cc0f6882b136639b480589f097a3077c63180cf040a07dc0f589ed135a26cc2c386011fe62f740a7900b03b607548238369069e067438e87f9118d13760678c630b2e14d48748b412422190490581df17a2277410281f703d627b44d689b30b0e1804558918717ba053c0ed81d50efe0d3c26e4bd198c6033c20a8b77173642745e88c89176a27b44fb89c1138a15c44f985c722ae37f441286e706462cd2905c6410b2e033c90589dd16ee2e6c84e89ed13ee27042e3846702da226c4518a2714be34ec40089ad0ae2088c7cd520b819e318c2cb853521d227549058499093627144d9814f2381482e0678c630b2e14d487489d5242647044e28e071366183c90b816d0b86171c4f6858704322f7482383692415485e2cb889b10da289c480921713e60cb427384ef08b6202441889ad225e27b290bc58906d2040408280a5041648560c589aca42704cc0a781631366365644c8ab31b2948465a080cf18c6165c29a90e913aa0a2c8058fc90f061a6c4d989dd0dfa1c64385871503d6126c4e289f313f20cb479952038102033c3898acd201e0d5c901520f8292474a906cc63029208ac820805d05560412826c22b209947c6631814923e1482e0828637069e20f438e520985522324465892112c2481e2a3867d0e59481640e81f309dd480e0828745043a1bbc05e520194c6151a730c0cd1cc147fe40c87eaa3fb1af43d251fb8a5e2eea8fcca9f23d947de44f88a3185a25c43d386838cea1a0a8fac9ef0d52453a8f7c405028e020461291ef02f147ce1ad8266a3e3176c5b78bad23df087409840cb8516032a8f6c45b02220e3254cc287153137561b48dd4a3d708142e388311dd92d4e0b1816d02662d4a8f4c35f2251479e18e8239053d) (q (ReplayFast.packedGroup 6 0x27b4247860f18f10b3604381490636039c07880bf018a15d402e89b313da0aac10a903e8347454c038810f1d1a172c2ba897d148627b444f89f90c02295c38780e7017e411a0cac0e306ba0d442cb921f0636065c4ca89f5032a26940878bb7133a27144e089e100da0804054824508b2068c2738903120a295c43788a101e214fc0b641a3891e12846234195800e038c1ae8351059a19042cb921f09c626540a485db010e474c54c8419224a2dbc0bc837f03be042409881950346082427084430b2e27144e089d924060de4474521f800e0f841ef83e3079626944fa89b923a7165c32089d51533176c04387871531459e0448b0315f54566110913699eb2b3467a5031959a215467a4ded8b62014434d4dbf894636426d9c0891606197a3d1c3e904061e8a071c0e3032e26544ce89cd13ba36fc2cb85af0b6e1804306860f176e27b44fc89b313c215d40f880711b6626946da89f522a6015425285c522ca354c497850f143e27bc31f89f10eea19f43f54db380e2043c2e38d63126621b44be816d13ea0f246d94dbf81c627744e68197133a001c4ca8ded134a165c5db89e1237a271481886fd0e161c3c4f8864113f245644fa8acd10aa36fc5dc86e10dde27dc4e080a9048a119c19082e311b2260c3e4880f13da174c857515980da454c1f485cb0eea310c40a880b13da27dc83c8acf22ce26e48c888c9114225f40ef81f5200626b2621c7a718861faa818c5970a6a01b4087904700ae03644d981e92062416c404885510b227d44f683e90aea3bb2818c06d021e19044f7917b0496143c4fa875322a60fa42e58f5d02da27b444f885912861b8450a4ded939a165c6f691bd138937b65db89e100e20524818864113de1c4438591d30496143c4dc904713ea0c9c35a80d90ea60f9c1548c171366232437088b90e8e45646f651a7896627e2818c1490a6a18fc4f8917513f240c43b987750b82176c4fa51758e1e210c82d5031829240c424784b3136603648d350318c7e27c438281490fe626344c78989185a22e447b8ded1366036410981db0c7e27c425f84b913aa276413c83b122ea2ee44fb4ded818a070c0ef81f113da11562ea919c87630de422a842281c7001c0cb899501c627320eac8531bd9038e2cb8bb7133a278403880e313da46fc30089c50656075482380bf01b226cc0f78e0d093e22dc5598a57185a23f40738015076227d47f7c85320610ec61f1915309de0aa44048fef137107562cb91bf138a0cac30085350e1615b4387921f03be08040fd81ef134a26b44d981490baa428489b918703aa076c0cc88530f260ec40bb521f8e1e27e4250870b0c8227c437e8ebd13ea214c5668d3515621bb433186ef13ee1ebc4e0845d10221dcc2764ebd87c6205c6db40e3976e27841038575244224d44978a5f14ae2acc50f8907243e488c07186fd0e1e1c4c4fc8ebd1389038e1038535208e16dc306860f13f226cc25187ed1c1a1fbc33d89c513e20a448bd8fe913ea038c1f190caa44702fc06d8c130656271290fc80900aa207490f89f4a4432edc4f08575040e129430f89f51012207490fcacd20ae27e290ecc2d15091e8e03687a2a437227c4be4d3d959a215469e510990864422776c5c91dd91e8e2e4897d16c21e8a491c6b30ea61d243a288090dc2248c657521986ce1d2290bc713241548561ef9211853e19e41544ee18c7e1bbc770825306ba2944906c40105360af2905c6ef22df0d2c3a24ad3847e0f7c03786a315a540261ef86b5067a3e420cbc197000d32ee353920c8e971bb4423874a97df0da43a245e9965617a42a747f1997613c2276c31f094213b45f787f097cb1c3c82d4bc1968210641614a0f8e261e761b18be489bb0da438583a190a61d220cbc5970a6a033c4ca89cd09ba26e411f8197134a043c1f28073141e27541d089f5177627845e0879d0c02183430789ed13f226cc2588c1a97833e6c2b885890b0e157c4f989ed23d6171c4ee8bc111920aa4152831b065209a44e2831722de123c4d98c1b83da381a5e0c8a1126e05a430c8133095620645d0c77f13f11e767cd807307ca043c11f853518360a9446488a10f3a26cc09b816302d2077c0f681eb0b8627b44ee88570c6d1e761f28f9b00e608fc29a8c1b054a230450f88eb119222840679047021e053c3ce81df04323adc2e389ec8f3b1bf40ed848f19121dcc6cf8b5313da08144ee8daf13f21dec3f789f109561c2c4f943a180e60f94087823f0a6a033c8388ba1178227b42c38601208e402437e8c1b054a232446188c111422a7c4758a1f12fa05a40ef8133026e26cc0ed8c890f3a0e82644c48f0fe60e944fc837909a627625d0d07100e60f9411f8535174227b42c38601201232244b68c2d054a306e139826b13e22cb44e24ba1a0e201cc1f2810f047e1724644920b239225b44b7861d185a22840ef820503da0a940b489dd136609ac0998aff1389283e03983e5021e08fc2cb80cf02a62e844fa9071141e306c4f685c92416472430e81df040a07b44ee8d871365306e50785350b0e402460d4a0fa0e214d45e089ed0b0e40245074bc1819e20ac40a89f313f216243068bc0a0e31a9c3599150941f033c3008587208e01cc1f2810f047e41c44f9881f102620b44fb89f913ba1c5438d822f1bca400c4f889c5136626b413781e1054a) (ReplayFast.packedGroup 6 0x185c2c98ce50b6e183c25589b303e2187a672c5db0a6a05242e0856f0ee61dfc37e89f922fe1fca60fc5970a6a052410f879b133a27cc8c28d61183e2c0c0448afb21323c5c2b0857f0aba0f241fe89b900ba27b46a8823f00de1a5c3c982a91dd623244d9893703e2462260fc597043e27cc60f899d1ac246140a489e100e215dc67289b921723c5c4f685930b8616bc30c893514ae31fc4ad854d0e5a005c8dd80ea99cb165c10f8c1f230a08fc1f382a9119e2324465892112c225c4397872d19ca143c4f7863f13e219f433d86ff19d21e844fc85c50ea218344f6919f13ed33968c2854d0a8e171433e89ed13e2180431f919f13de2c8637189f6832b33944d6821f0b2e06544dc8077047e165c0a48e3913ea06544dc8535133a27cc2bb8d61183e2c8271cc5db22e5307e415881f13da27dc2ea8601233d2c868ab8597119e05dc1e4841707fa0aa44fa89d5119625c459089ed0c02467c2e089f70ee6307a467c5970b86176c2ea89f513da0f9c4674d61865e0d044e291dd137133962cb8149135a27845818089043e05d264bc52300b931f658191e0987f14bc8e3438b987e0e2a63cc0d91b5118460a78610988f20ac7764c1790361faa5dbc34300da15dc35b8e8c956f1e1c5ea4a99821e28862e3816c894b021c78642db8a1e1ac464b897c832b021c2098ade81c7081c195849901e22ad4865405581c615c40038197132a27344ce85850b0227b44f0855b0ac21574038805513ba081c0ca89a5021e0f8416d4195840e165c0a484a5032a170c2e285c113ea1dcc3c3877f13aa27e4901881d0fda288430f4195840e165c6b18935126624bc63f8ae7143e06544fa85db0b821dcc3c3877f13aa27e4901881d0fd906568a98ce9167e33443a9868122a10156071855f0aba16044f0858513da26540038597032a065c4ce89cd0ae201544dc8acf1532269404387110826068c0a48f0b20f227542e185db13ee27d43a8882107a2454c6a04a9980e2165c08782030b8e46dc499886d02da25f41e483cf13ea275442a878719f6451c320405580e208fc02a89a5021e0f9410182db8b8e31f48db40558b2e0b6c02a89f5159a483c2ed841710aa1904474d1450f7101567cd80550b8a233e8e486188e7f0ff481842db8b2e0f241f383cd13ea40c44ea41a3810e0a1c20082c0832b065c4ce89cd01c6265418d8195138a0d541a5835113ba27044dc80a9048a01bc1ef85710b0a16044f689e1040e3e6c7c8419581c61cfc18d8197133a27342b88007132a156c2b0855d0b0a16042cb89ed13c206544d281490346077c10381f113ba26cc1b3836103b646844dc89c1091e12fc4ec823f015227541bc82c708a2108c46782da8347165c0ca89a5029201c418d81a313ba129447489b9047e3e6c1548f91119238e449b85c30b8a187c2e089f5103a2e82474c31b06ba021c87489c113aa02a422c8499156d12962cb83df079626e48cc89d4834701c42cb831b06ce0d844dc89c1047e3e6c0548f9107920f9c1e689f519ea27520cac0710636043c10185c71ac624d44998a5710da03c40b680a907c227041b089dc81c7265400389cd032a038c0cb81a2860f1d4c6b041a38b2e14e418d870b176e26744f0830713ba068c4fa86bf22f633ec02b828b13aa411c4dc83cd2406180430689ed13f215d440e8d1a83470c1c4ee8bb713c201c431f89ef04960f8c8a984a5134a08042e581a312fa26e490e889e894b18fc4f78753176e27848a9830713ba0f8c125870b0b2e14e418d84a510121cec67d89d5153227b42ba88e8953320240a491bf0c02175442089c5208e17044fc849901b21dcc6c88a4383de26ca252cbb713c2454c1f184a5150a26e40d181df040e44dc4f644a587c623244618937153e47b44d684a522b227b2252c20709490c1e31f89ef176e278428780710496165c18d836706c226e44e086b501520c1c6de810f022226944d6821f1a7a27d43a98c170dd227dc427913713da15d402a88e98b8a3502183c59707920f9c1f289f5134a1afc42a8cf8832b038c0038197132a065418389f089c3183c6d785c103b612fc3c94307863626744ee8597176e0d9c1aa836113c226e44e289c100e23e6c11f826f01520a8c46488c111422d3c46d830701ce03c40628575136627b410d8859233a44dc2e189a5021e0f940b643078b2e077c2708307017e03144d9814f0c1e076c8d0848f19ca2762183c1df0b2e03ac18383090aea0b1c24789ed13b22164300919d226e16cc4d281f503d226b486c89b289c3077c2cb86fd0e0a27e4421860d208e46ec06c80eb136615d40f489ed226e26920cac9f1000e19042cb80e30636065c4ca8195137208fc4ce806f242a232446089371172287c27081df0402081c0f789a513da26cc300913701b21ccc82344e1976e27842cb84e113da15d42528d630c3e27d42e38809103a20a456689a509c727e44fb8757200d13862cb8535237e18044e28e0d1366053c06c90470dfa1c3c4fc84a10fe63af4166c7731b3e27d20cac007243e038c0cb8995059a0652221c08b238d0b362cb85350f3626740d18201040e07bc4d289ed1366052404385d50c02465406c90950f2617020d1cbb713c201c41ae89c108b202a41a889c50b2e14d418d81a3134a05241668885111e295c5598a5f1206383425284e71366))) (q (ReplayFast.packedGroup 6 0x11444fa8bd113da47ac4f085d7094e170430689f8894f0d0c100881b136e346c49984a310da26cc3078b5288a308040368597176e26244f089ed1616446a1c4c5970f0e1e344fa838913f10ef62cb81530a6a15dc2bc89e113da2c2c6af86010b8227e479a89f5071311444a342cd800e165c29a8995032e26740ca89a500da2734087805513e60e2416684a713aa054c25589ed0c023cd44fa83e908a223944fc89470b820ef4585857713c1251e3b9878f229227c21dec59702a612ac4f685350c023cd44fa9185139a0fa41c4806d021e17045a985c31616227c4f08a5718fe38cc1de48e58c02054c29a878d1abe31e44228b5313c226cc4a0889f0aee1c6c52b8c6b138912ae2cb8153071214d403689cd021e15e447289f90c1a1e34255861f126621b45a983c907ca2a5c4dc48e58af2165c40c861f126a24c44978a57144e287c69089ad077a02a44e088e5017e036c077832f138923960a988e5138a31ac4d9860f1b5523961468347062e0c3c37e82cb0fd60e043b983c6877b165c0a980f101d20c6c197833b068202fc4e289c113720a346b883bc894f165c29a806d021e0f3c25389f9131627d447289ed0af2206430f8933125e21b450f816302da04cc09b85c31366183c5a98d390ee627c437f87ea91cb18044a38e07242626cc06c88e4928f180425789469317043c1e784a713f201b42cb84510eee262440989ed0fd61fb43008703128f12c44e289b301b6053c472c21b03b5129e036859711ca27d44c489ed094e381c909898a894f01b44c489ed0c1a14d44a384a7131731e44d949898af2311a253c06d026e12b42538163138a276444f80db0e362c2452b856f138215c4054833b01e1251e30681330b7e053c0b189b3114612b452f89c523121c6c4f688451009239630685350efe20fc5a9880511461c6c52f89c511ca053c90984ad136523963bf8d9d0b8227b42e18579236d0b364ca8007032e267402a89f3032a26941c4806d139a043c4a389f5059a27e426088e5079e2752166c597139a26244ea83cf091e165c29a92131c0e26cc30784c3097227144ec870306f20b344c7898b114228ac5a982790f0627c2166c7ef059a20644f64a2b90da2d548398b529313123c0a983ff097e12f455b89b3138a09a419780c50e0630d40e14947891e01b408783e908a223944fc88130ede1fb43818777138a12f44ea48e5891e131c26089b31c0e27523b7c8130fdd11468c283e90b2e14d4036898d131e30b4450893712fa46242e185cb13da27842bf8afb011626e411f834105510e262cb8535139a043c0ef820303ea07a44f689ad136618040a780d91bca38d48d08da903b627544e289d90f8227e424783cf06f21c0c1c489c109020b344c488f7076227dc2fa8851233e1f7c3f085d30cc61dba166c5970fde1fcc40982cc87130914228838911ca108a0cac05513e606544ca8197000e26742cb8187026227340888c13183e05240c38d6113ba28ac0ef81fd03c627b44d9860101b246840c189469453062c51488ee983f26540cb8007139a06540c381311826307c2cb818703be07f44f689dd13c217540448e7e983f06544ca80a7032e001c4e681870262304c2cb8149022227744f08b03011239fc0c58f0b045a22bc20b89ed14be46244fa4c138b2e0524088845b0a6a267405381fb0686064c4558a2714ae23fc47789e11606022457d81790afe0f244f6883109e123be0388d24919f1ab42a346df911e25844448a170d42481a0cac00700aa26540cb81950b2e14d44d6899d13e61b7c2b8857722ce278236fc597133a27cc6b089dd0a6a05244e688cf13ea176c36f89b9047e01bc47788c9118224dc50f8c131062206c4f68d9d13f1304e4db89ed0c023cd46ce85c113aa27e43b9849d0fd926de103861e91df0f7c90a829f055227c4134869d1a721e0c7f446df8292021c8ee8b6f138a077c1048221136627b470688310dbe187a467c597133a27cc6b089dd0a6a05244e683e3105a461460f89f11aa233a43a889f711de233c4dc808723ba2714380872d12be25545a788db18260c2c0ef820713aa27b42008944919f46144168597047e01bc5698a85119e1bfc46489f9169e183460981df040e38e44f648ef939a165c4ce89f313ba307c4f88d51131a24d448188ef1ac226dc4dc823f1d7926de05f83e30a6a052404391dd00ba341c4e2826913aa1c040628779136e26cc3078c8903b53af64e68597029214d44ce89f313ba0f8c60f89f11aa233a43a889f7126a240c8c2882d0f36358414e806f15a6233c37f89f90c1a46ec2e0878d083a27544db90990b2638e62fa8dc5906e18ca4dbc82d03be08241109189111a26da6a8d185105a3584616895b0e5a1c044e291dd137208fc5424c1fa30a0f8c6b08535029218fc4f7824b0ea633a46168c1f150a02fc4dc80871d5533a68c2882d126a25b455f860113da33961039188983f295c6168c13150a07bc4dc89b3010e0a2c8684abf8f521e842e18dc4832b26540cb8007139a01540ca8131043e165c0a48c1f13ea176c20b8abf1e2e01444dc8ab7047e087c2cb81490bb63c5c4dc8abf009a017c20b90990a6a26744f989e113aa35847cd83cd055223244608937143e33944f686011b3a483c8cf89f913e227dc8bf86ff101a1fba672c99d13e627842bb85350292) (q (ReplayFast.packedGroup 6 0x1d9c525525d9faa24d2866c1292199496e0478ba2a1c72b3c871525988fe0e4a866c47f2199495e330865d072d484611d83312421477e49a893318fe2b9c8ef8cd08bc70da492a45598bc6156292ac259228d3cb67968d6e94ef092419d8a76a4a704cc1e25251844217fa0c9c0a7032531f656687831add28c6036833b015228c25a5cb4b054d027e04f8b5f18f9493e542801501e1493624c8aa6a49701cc4aec24312b949263b388e4a48f042c922c1f5014e29ca91ec0992479490e3da82110f0a0572920c8491fa148fe2d3854e9f7720f47dd523d869e0b0291dcacd1ecd48e626a81dc9ecf179c7b352378b22466291ac4bf0a0948ce2f18b2b0f7148c63c0883b0f612d1e5a380a2a45f23244508a9685ab08ec0398eb714e6227c61682d5128548b635783411b7948ae2328eee994307e465042d585aa0aa2914c2730d4e0a925b0cb610ced3a763598e9ca44f023c2555225828a34b26ddc35b020d19e6037833d14ae30b491189750cf236ea911c06f067a295c6168975002a0a7a8fcd1f91185488619f84f11faa240a90fc4870371487663f8c6898ab07dc5244079840201e462a5213847625644ab8a2d11a20aa400582e29ddf02b47775207815a29ca902c6e91279480e2ea859104563d0a8fbc33703de139a8f7c009000d3286056810b1942329a473c8e724293e5e3b38f96a3d717dc2459168a3a717942d651c995ee144c33751bf80e6042c6de519f805619ba8ccc22b15da18e27ccc5f11f31460e20887b8a2ff1bbc68a5173847e48528b4c127036d3a462f28e90a2cf21243dc5085849e4212880cacd2201458e22f87f0a2031d648804a638d4201dc19f827307a6151c5318c269dab2b3476a407f80fe3eda5b9c08d16e524ee412893aa2b328642a54b73882e2dcc08f9151845205f2876c25921d945260dc81b7041a0612642cc8502d9451e04782c2a28b120411181aea27f0f240b5513386d2041e0478106a23f1ad415450f39046421a877cab120cf04a483350ed823e024c01a50d9956a039a2acc0910ab1435e04690008c7b17c431e4c9b863e326a862c41306ce0b0a840c333210143065a084150575248e12089229f7b101c7de4b138e9e2c4a6b8c6b51ae129660f68a589dc31b3c770500984824022569c34315a5428e298916295d707cc5754f0d995a3c327cec1f91f393ad62e58eb49d5f1abc7574a6f902e29ba47dc6a511f52476038891c9d4717147514d658baa359253fc3e714fd2626101898881c70f5c071430784820c1a67ac40519e942862b991eaa0e71a9c8fb5063907e460a6edc0611bb50ed60a983b4952707a45494fd38d463f4a7eac6af1fa93c965aa8f249d1b01b47464fad80ee3eb2445c203111534c612d8d30832f01d40cb4e0983d6382254cc0751531229e00291ee89bb164426e46d783f2229a013c6d7004d417e3659146a0bb172483150538bb6430234cc6c50d313f7e2948fde8d2b178c34a4f5d80f63d725e2c32517892ea60498ba89b270f5c6c94c57847e315a618c3db186125a62e28968983f0fec60f44518db2114216dc6c105b540fe251920498f70f9c63d4edf8d2244ca6d0c69f1dbd03460688da08c17182c86250318b2a44fa80cc05120b92c162b98b04a00f0a0482f50038a2e2d0a7f0c4071fc13cfe1168f3e9cfb16cc73e4e81812a3a0274bc5d51d2d2a560308a9494e304a453847fd8d9e1ff23a5c6cb0e9538d610d8e349ff316148df4fed83f645a27f5c227233d330e0478cc29e271dd48a44e0d83de383277dc581223d3bae20390f29dbb12e486b4bc38e2a2f0a769c22320a53af610a90a09beb1bb46fa4e7f812643b271fc6d921dd38e63698ed2997b026465e4ba5880a2e92719c22720050c561aa83149c63086c71f4e2f812a40626ecc5911ff1308e0438c229b6b0dac77d4dab811e38c24a0c84512812b8608c8ae0932716544ca40038006264a589c6b10dd22c4a6b8c63b0a4e1522343c7750d0d091e12384591c4135962ca8145042a05d489b90a1022e21342ff4d61960631240ba4d5180d245b2553c4ef154e0e92698c47b05ea0bf416580291f492a26581858115ee34c40038a89222a14a42cb4d3196061604044852d0aad34962c48c6696e334f45b88db49a0f1e147174cf187d60c943254ce987d607dc0b14c9f84b63b72644cc63057131d613a806717f930d63878fec8147028c3d44c1f898220e41ac850298272b3c8514b018c8a193459f4ab79e260b8a54bc1f9149129c63b48261073529668158135193d28ae1448a708c9303c453a888f0c922c024c5c14b18e911de1bf84770705251e41a8d6491cb102469847fd86ce41e2308c061126a24cc52b886d1bb203a2255c125015e00d2253c6ed14b1114620c88470eb21ee21c4c28921910b6e2c08fea859b0a141a282bc832f172c16d419581b205fc0ee4055832e2654003899d032a01544e689f3134a165c087806d0a6a0b344ee83e104020d0c1c489d5094e27b43008e091366053c06c84510ee616c47b989f90efe1e244fa89f10c8220b48c28bb713c215fc678865f0ffa1c6c04581db138a26e41078279199a26b2228c5971b3e11444fa44a7868608042cb85350af220c468d91eb1312126c24e89e113ea26cc4fc85d7077b1dfc308438984020f842cb853500da043c0a983bd0712) (ReplayFast.packedGroup 6 0x2bdc9054b6387e21724353877516c518963128d24a60b2ac43ae85191bea17c401785ac9b0b18242f98d84a6072b3472a53018122160c08052ff8c0e15fc58592cea2331c6c88c47cb8ea21f2a977c519023e4bba97ec26121994a76092822325394b7e2c392cc807b151c516803c94f30d7c53c4a0d8de6283256acad50a8d2cee59d872e9e2312245384e3187da1e8258bc11f0a32023458b80050c7e165429d8aed21f6435c55c858704561eb437c8f1110ba181c31885a31c62057420086dd0cde00ac80e92df01fd4bee04885170b1d4be631f89f104d209ec13e89c513aa0d3c2008e72a5ef312436e906ea5eb165c08f851925de2dcc046800521f6161c86b8ab90df20ff40ae8f1109f640b20b8c369000a32b412c8acf057a18fc161840105361c4c28c811f0b12489c97680d502e22fba1ddc3bb0bf9135e06a84d6a5e715a482d515f8b0a457a767c22918052d362fb8ece876f39a41db8b4ca5e311f453852ef811a2c5a937cacd0eba146412c8cad0832423c5e087351ecd02ee2c28aed0b2e146408f8005195a3b8487680bb1eee17cc11084010c6205d4304815c8777146408f92e70bce09849378a71077606a485f5293800a18fc2cb851925ca14ec2f3875d0b0e435c3d6840525b22b3442987990f5d05c669286630dda05c494952ed811a001431f8259159e0da420082bd16a20a6a788c597023e023455c822b21ae161c5768519000a31bc8cf86370b4615ac30480ff02ba00ac2008f109c63034c5f1810501fe0dbc01582b50cdd10b6962855f258a158442b86070f02057471884c7085941be538847b20dd4bae30392c50abe43aa8cfcaed189215fc8e390ff8ac618da87dc5190ec643ea268c4d10f7d201e0a184db03b21e5c14c8183100e110418c4cd380d6334a3d6c5970a32047c0468b17157208ac86b858715da00143ae90ff080a1be40ae860901a618dc07f87ad233d1f4e65687d2a5d320fc5f187b30f020572837c51908121da413090cd20dd1f4e3ae851904b243b43e9908f05de2f02973c75d0bce16b2972cc4913454b8e5819288a5c3146408f808d162e02bc87692e08fa7047c28c875d0bce2d0484784190b5a3d9c3e986f8a5c3023410e80af01fe2b9496fc0d506dd4b7612c8bc0962f097c58b52db8be203d642086070e1e2f9407a8634a5b32104303870f17ca18dc07ac0f50add4b5e30392ce9e6f1bcc79b52d590b208bc1b58c6725a715b482d500781ba401a5f2c84117c94b46585809115ee400a967c5f1106e18ba79ecf3d054d39ee1a68e7aa59b08bc67152cb9026351a964d1810b323612963c34d0ac2157c2618fdb062e0a040ad52c595b61664814c84520514b0e382887aa58304a488680bb00692496370866e921715242be85111216249295bc463031d429e19e8e6b104e30b495b5057824a41f27a4c5850a3204942f985ad0c5e198c85342b38b2e1d745668ab110a61ebc7a4851923a2161431f92c1258616942f980bb159a165c28c863f04b2100c01a87990566415a961c5ad0c5e31bc092860904614b06201836920ae1e620eec15b05321e6426d81dc8e6717cc057860901a6040c31a87330add4afe1fc8798a35f31fc490896d11921e9c1538809235d4af62d680350be202c437c52bb90923f9295ccb0b25110ee61dc82baa56f240c84352b38b0e4aca95ac0d519854ace06a856e9cab162472a52b186ce2b3c12c80050c7e023c2f192b1057a0fec389829a983f120c60f52b186ce2b3c12c80050c7e023c2c485e3057a416c1fd84fd19c60a6a6bec75d0a3204a413090cd221a1be46be4be381ba2f8a671c35319c54abe2c18091254d4ab606980fea5571e5c40252a98e1e129a953c0d318b54a962c4902ca28f142c280885b09761314168442b882a09645a08365228d0c5631f829b0f321c4c8ba855d0ac20a6c3cc84c508560c52686c2751a194a8e5668aaf0b024454950c56520b534363548d0d10054a7e389905a90071aa48b6442b9006140c21582cea53b02bc5b3529b90620cfc78a51d1959a47420eec80303ba0c6422087bea3a3097c8e85299955e4a2294bc6a122d94a561a7829b057d1cde309871b09b620122acc5190da2160c2ac47318e6e1cc42b75231959a48c286cd0d909e13b963b18ee4a52717f42d652918ea2028a947c0f116b63c5277cc33d1df231da946c58115ee154a847c259211d1846499886d00c218440b68e05814a3812945c9dd134a08144f652898daa025c801528782a22b2263ecc490aa12fe64298c7c9253252c139877b17f1173e2e78511121624a2942c1df217d4a0e12480a90dca2e7a940c22f06be142a93fc47b049e0e42903c1f7240d335666a8c54a2cf1d648b350d78456435a34ac6c50d2949f61ef82a8a4f700747fb527995ce1e8293bc21d02322b7a93ac6e504923052939c11724d92c7e2628b1ea4e3051410890bea18b084c0a2905294eb096465690c48bc71b3c2f146498496029c08886490c9e29d25a6c2551699470e3be91c2a4df1d841cb4fc7879a3f1a433c0a910cd49863b29260a4db08a4046817ca18b1b3c8624d898db236226b6cb2b1ad949ae42a836b0a1549a61b292678446142a4a7c36b129d49961cb839308fa04b22ebcb2b0bae1ed2931c47d02460e6a92ac36524a9498623f8394a4bf215456687b09497))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfc5588607259e419c31989a713c6415c2d685710b0e273c0ef8069135e0424011802f133e0f8422d8343167622ac4548a5710da03bc01f816282c3165450089df000a266c31f89ff0a3212ac4dd8259077227ec4038b17134e359c49a893114be295c63f895b144e241c506899f068615e40308e2301de3c5405280c30dc2271c0b089af024a00d404b89e30b8e4a5a0b0c005133601841a18fed13860d1417e844716760634278809702c24a5c4f14a0d84b2165428c808f244e283459d89ae9acf165430f861d0ae6170c5c7d28913c52cee0c78e05031928362ca82590a32489c4d78463141a281258bc51904b2201c2ca8a01000a266c31f89ff0fa64b8c8768a0313c6029434f85c50a4a15cc30c8935126231fc513914d133e489c97789af1db6270a403c595040e07fc4cf9227135d0ee62ca84ab1376096450089df000a266c28c92b913c6201c58b899f068601942bb8b8f134e359c59d83c907c20fbc1ea89cf1406275c3b481291cd238e45388b4115621be417683b90f692cee2ca8d67140a18fc4ff800513364ae44f185250d4214646188a030eba2ac484790570dc226bc2318b3a9acf14642ca85f11ace17c43b1863f0b2a27fc002899b2572278c29286a10a3230c45018ab1211e419c37086f3139e2cec686c459138530c62e59120971f165495c89e30aee0d0c002899b0c7e27fc28c90fb21da28140528e23110e223c51389611e2a1b9c4e180b5256e26ba58bc8070b2a12ac4dd92b913c6096450089df0a32023c2c39227162e26bc4d38c311a1a28145c783e107de273c5018769025238e455892bc971f118c0028595133601a412c8519171e13c42e588ff140630343ae908f0dc21f22686c5952572278c002899b00d2096428c9227135e023c3b185f1141a34346b3c3e107de273c8778a029a1b2e3c27885c3120a16b44568109031930c619c832d13864ad44e34a0d8b2a096428c9227135e111c22f8a0d13852e3e2788905114222b40b68e05031d201e2ca8a010c7e27fc25589bb2572278c35089df0a32201c4cf8343040215dc0fd89a7135e43ec8768aed140a02d482b89c30e9a1b9c6f048078b2a4ae412c89df0a32489c58b87ad935e07dc4d344ab8b2a28044ef8005133618fc4ff8519067e09d435184ab140a1eb44fd8807171e267c0318579136e24d452b8c2d12b625d41518e6b25360b5c1e483eb07da0f7c4e189a71406273c08f92e714e2121c2fe4b8f8c7e16544ff86a3000a266c5c789c325de269c03383eb1a1a39ac50188c90ab224dc4f185730c3d2e3e2ca863f13fe1b9c77b897f1306256c483929b199215cc1f689e30ab2280a403c5950f5a27ec2558a051402277c31f89ff040a081c0ff89a7133e26bc97792e1138615c43738ef7171e4a6a3d6c5950956281450089df067e18fc4ff800513361eb44cf8063100e359c4d383eb1cd630c446485c30bba376c2bb89e29acf00142ca899b00c618fc4ff86a304ea0cfc28c811f15da30c41e483ed07be0f4c50189cf13ae1d7487792e504c20e5c4f1837d0a4a15dc4ed8d671e5a1dcc3c08c010dfe281a6b3c83d0c52281c0bb84970266050c60289b4986300142ca899b00c60cfc31f89ff0a32429c73589af185a415c481876923c6273a403c0050b2a266c3d6899f00c612ac50089df067e18fc4ff851903be08040fd81ef134e26bc4da811f15da17cc304905718de4b9c318874d140621742b08c3113ae050c81e47ad8b2a12ac5028a0113be0cfc31f89ff000a266c40387ad134e019c1f58e6b185a240c66484f123c6270c2238463139e02c44d78129147317cc6b347ad900e161c2ca84ab140a28044ef87ad21ae4bbc9708a030792270c4d78cc912f2393a403c5870b2a12ac502829d1402277c002899b0c7e27fc28c81df100e269c03383eb03ee07ac73589af136a230c09285f3015e18240698c0d037218c407f84470b3a177c2ee80250f921b74492480783be161c2ca89df0a32001431f811f162e1eb457692ef25c2467c6b0858d180626bc42e85650ac6159c1b781e5100e26d2255c595140218fc4ff86a3000a266c13a89df067e4c244fd84ab133e018c10385790c3e24d452b8c2d12b625d473582a325360f241ef82d7139e3c444e144ab8b2a277c500930913f628e4501863f13fe1a8c002899b0ab2278c2b984ab134e0fac1028dd6895716544ef8a01261227ec51c8a030ab2278c2b98005133601ac31f89ff0d4609d419f8519023e4bbc04684ab138626bc0ff845f199a187c4e7893104c2289c01a80a5031d28e62ca8a010c7e27fc35189df000a266c1f68d0d134e28e44cf8063040e39ac6f891889a1b08142e48ee91ad128e62ca89df07da280431f89ff0d460cfc002899b023e4bbc4e184ab135e07fc22f8a391206241461688ad1cd628dc0c7806b046e029485d89e28957023408f87630b2a28044ef833f0c7e27fc002899b0a324b8425585f70ae2160c11b85ad13c6170c0358d0ca6131d8c31f859513fe1a8c002899b04ea0cfc28c85f121f6269c03383eb1cd623244608921143e4c245018ab1109243bc82b8c6f139e26bc0ef8ccca613019c2f886a30b2a3c4c5038607106e4bfc4f185250b9645b48a68571133e18d40ef8219113a26d25a6c7630dda213c5a641a98fae06a42fe4df783da37da983c7130b02) (q (ReplayFast.packedGroup 6 0x2ac405188570c7e16544ff80051336161c117855925264b3431b89e3134e271c3048525136a1eb609a80c718e912ae1a08329133e4b7c4e340bb8c7e16544ff8a010d4600144cd8275014602ec4d38067054e232446088b9143e3c4c5038161133e124c96285710afe2d2c4f1867d1861124e0ef821b136a0ace0608171826a06fa0b0c587045e4b1205dc79b0c7e16544ff8a010d4600144cd8275053a028c97a822d21f6267c5028063054e23044658a1f12e23c4c503884525d6467c3b987970dba1e841fe906f0ea2273a051c5190b2a277c0b080a3017626ec12c8acf1dca2814414882313f6280c93782b28177028c40481610b2a277c05d83c907d60fb44d3923b140502ee31f859513fe00144cd827501462024255816113be146405d89fb02e220bc414881d14062814503875d159a1bb46fa870f23a208dc01780250e82270c4d185710b12278c4cf85250d5201ac7c88cd30156170c4d781dd8bee16b205dc59513be02ec4cf833d0b2a02ec4cf863f13fe00144cd8275014612ac0b089df0a3228344d381dd0a76278c35491cb119230b445689030926280c3ae8ab11249124e31f859513fe1aa42c288091046205c2e58a05140e22743b186ed0be21f943ed89b5088e1eec5f184e713b6124c4e341dd941a02ec0b08585053a028c404859513be1464002863f15ee2c2c8d8915b0f5a1d043a485630ace198c37686ef06da18dc5028231104620445018a070f5e1e040ee4a0d8b2a02ec4cf863f13fe00144cd8275014605844ef8519151243ec57689e3140a1aa48e588231192280c456875d124b415c8e889af07773fb44e140bb82c21614051859513be001431f92d10a7602ec5018ab1260a4b645028811140d02ee2c285951046205c50292db140d028e25581610b2a277c28c80a313f602ec4dd8259159e3b945028807035226044568937141a187c30e899f0b8615d45c741a98f9224943e340bb814605842ca89df0a3205c405d83c907d60fb41ef83d3134e280c4e789d7023e1d7456685e725ce25441dd87b482e305842ca89df0a320c6c192833d0662271c4cf89c30e2603542c4825f0dde02c497793070f3a44c4692810120ea2b3432e80230bde06a42d640bb8c7e16544ff8005133609d405189fb095605844ef85190176267c55e89e315122bdc4d3838714061d744d191d1004a270c772866f140a1b8466489791ded02ee2ca80bb135e028c4fd84ab000a266c31f89ff02e202bc0b085890c7e16544ff8005133609d425589df1512023410e901d13c603fc1ab86a900d602fc06989c7054e26d4464849f179902ee31f859513fe00144cd8275014627ec255816113be14640c380bb133e2af44f18a8915ee269c1c38a030eba268c5578025004616b477285fc957b1aa42ba91cb11ff37c44db40bb8b2a028c4fd84ab000a266c31f89ff017605c64d38387140615644f185c70d5205c21c3c6a70b9205c66ee861c817718fc2ca89ff000a266c13a84ab02c2277c54492ef13c6270c354806b08be2fd2051c4ab02c216544ef863f13fe14642c28171133e0e1c4dd8259159e4ae405d8ee513c6269c1598a051406172c1f78625100e13c448088ff15ce303405187c9124b1d344924807959e165422e8461139e45fc4e1462586560cdc1dcc9c7242e270a1c3c59502e2267c25589df0c7e27fc002899b0a320024321827500c60cf431289a707d60ee44d787ad13c6149435491cb1192232c61688a1124225c448184f1070e280c3ae8ab120ad0e1e2e5854902da028c28883871222224c08a47ad8be612ac0b0859513be18fc4ff851915ee2c2c7418f4920ae2af442988410e9a083c5018a07136a1a9c53743b98b2a277c31289a707d605c44cf833d000a266c031863f13fe09d425581610a320ee43538a030eba4c148e88a051386421c56e8fec8c4b16544ef8171133e0cf4002899b00c618fc4ff827502c216142558519023e2a2457689e30d5218944d785f30442415c97386390c621d3450188410c120fb45038a6f136918962ca83b9199a0f241f689cf14061da4813417182c21614255859513be18fc4ff92d113c605c44d3862513760da42f18a0d05662f941e488a91406281c57385cb0d4a3a4a312c59502c24b444f18005133605c44d380690956277c31f89ff04ea1aa41f58625054e0ee461689af120604942f980af044a37fc2784625800a18fc2ca816125a214ec4ef831b064a0cc44e389c30e26035495986ef0c4a44c21dcc595054e333461689cf12061da4278844708c628143768f9882e305842ca817104560ee44dd44ab82c216544ef81df0f5a27ec2c284ab0e6620244cf8807134e07dc0f589af136a17cc58bc6090c69201e2ca90fb252628144118a028f5b077c102820703fe07cc4d3899f135e26d40468589254d12ae0b0859513be14642c28733133e12ac4dd825902e2489c3d6473383be165410081fb03de269c4d789b515da4292255c1610b0a077c2ca89df000a18fc968853b0772269c0fb81eb135e1ccc4da43b9800a16544cd816125a2278c035863f13fe1494354853b04ea16144ef811f21ae4a4c576808d25de0f2450192d902ea270c503813306621dd45fe887d017e1c146928357138d05862ca89df000a266c28c8a0102c22024413882d1062206c5028a0313f6281c3b185f121f6) (ReplayFast.packedGroup 6 0x15d42e389c7064218740618a8a876f00142ca899b017626ec051819d2562267c53a89a700c21ff45028367159e096431f89ff076e27ec2e482030c3a24cc5738a71012e278c2ba86a508c929c61618c9d07924a444e743b78b2a02ec4dd80a3033a0d9c002899b0c7e27fc2c2915f257245d44e389e3140e09ec38285250d4a0ade3ba887c833b165405d89bb014600144cd863f13fe28040ce89e30d420adc5018e770fa627ec4d385730b8e01a42b242b78c7e16544ff8005133606744f1852514021a8405d89bb04b2028c28c83b7133e15dc032846513f639fc4d3916b12322acc50f84931e26281c4228a7107920fa41ee89cf13ae1da409492f11f7a130496082b70a1129c642285250d4215dc8b58c7f12da172c0328595186223ec3d3833b13ae1dcc4e18c1f25d511962e28564876f18fc2ca89ff000a266c0ce89e30a4a280435080bb13760964051851906ca489c04789af076e269c03485cb08ca27ec2b1c5730ac91196002899b0b0e4b345ba902d138e02fc4da827b026a078402543b78b2a02ec4dd82590a32489c4d7808f01460d94500863f13fe06744f186a1023e39fc2098b8304524bbc4fd8c8902e619744e185730b8a0edc30c89cf126211947368a2713ae2cec66581e7136906762ca8a01017626ec12c80a3000a266c31f89ff0a324b8c04b928925724a6436a89a70b86167c2ce89fb14063ef434f89cf07d206744cf857904061844492419d8b2a02ec4dd929914064ae44fd92890b864b8c4d386d504b2028c31f89ff0a320d94913858324aa26bc81683fb03f204344da8b6513ad02ee0518595000a266c31f89ff04ea02ec0ce89a700ce158c4fd8a7913c6149435485c70aca15c42ba899f06d64a9453889b5140604d40f68acd1caa012c3898b63818e271a53cc0050b2a266c0ce89a700ce02ec31f89ff04ea028c28c858115ee29e4501875d10aa4a8c9198559155e47441aa83c907fe102c4cf91151386271c4eb89cf1527148c06191e702722fda53cc0bb0b0216542b189fb033a269c002899b0c7e27fc1f88a71133e080c1c383270666271c98389c294e316542b189fb000a266c0ce89a700ce02ec051863f13fe0dac9529175136a281c09a81ed16c5158e0028595133606744d38067017618fc4ff8275014616148af92d5138e267c061832703b2278c29286a90ac6280c3ae902707920ffc43fcbfd0272275a2b1c6a900ce09d42ca83f10b960a9c61788c90eea22e450384932589076600285951336028c2c292d5133e457c4e380c310b218fc57b8b0b1ea2456c7a489c30a46158c4d780ab23022a4c10d89b4833b02ec31f859513fe00144cd827501462a2451189e314061494354806b03b227ec2e285650ae215d44cf836b045245d4671819c8acb3e0c8b641d98b2a288c501863f13fe16148af822d258a06764e38a070eea1c1443e40bb8146165431f89ff14021a8c05d89fb03b206745018565079221fc4d383e5139e04a482292fd1afa29c44e18a051656111c37389e30f9215cc607487f8aca0f242ca819d1406280405d89fb03b2028c002899b16e6179c4cf857900c621fc85f81df0426187c4da89350182469243fc63f0b2a27fc002899b033a280c28c92e513c614940518b73133e018c50080bb13f615e42c9853b0aca07643518275026629e430f893512b621fc39680bf01821bf437f856f136a184c5034a798792028c2ca81fd03e226bc4da92f10286273c1e689d68acb16540ce8a03140202ec4fd81d90c7e27fc3518005133609d42b289a700ce0a9c4648937124a267c2ac89e30a4a15cc2e38cd2924b15e4101861e8acb16540ce8a030eba280405d89fb03b218fc4ff86a3000a266c13a80a30a322dcc20b92e50bce267c29d89e30b2615e403191cb1696232437f8701126e281c4e3861f25d24a120cec595140202ec4fd81d9053a028c28c879b033a0f241f883e7134e273c08f876904c24bc4472906f0bfa474c36e41d98c7e16544ff86a3014600144cd831b06820ca419a899f138e270c06a8a7901624bbc5029301134e278c03385c70a4a15cc8ac8dfc833b165405d89fb140200144cd863f13fe1f6c4f1819d134e0e1c0ef81ed040607e44da899f255e26ba0cec595000a266c31f89ff140202ec4fd87db13c61a8c13a80a30a32047c5818c4920061594330865d133e42ec2d6857900c602941538b4b11921bfc3808937169e281c4e3861f01d613140ef81f103fa02fc4da89af0c2606740ec47db8d4609d429285730b8a334a2b2c08d014608a408f879b0b2a18fc4ff858316063b3c32f8ce324da148c2b28563138e0ff438089d70f2e1de472d887d140d02ee31f859513fe28043518005133609d405184ab01760f243ed8a030eba215c55892331e5a278c3b98525124a269c1ec89d70f02281c37f887c924b165450080a325ea24944cf47db87920a7405185950f360fc41f389a7139e047c1168aed25ee05f205dc59501462804255863f13fe1a8c002899b04ea0a7428c80bb14061d7442b8ab120ae26bc3ed899f00c60a9c4648b4f117224944d381f5092631bc2d285f1140a35544e1825f141a278c0508577006a02947114a0d8afe43fc2f449258a322ac43ae90570146215c31f859513fe00144cd811f082e466c11692e51e5a10b44f18773140e14942bb8c1c8fb7))) (q (ReplayFast.packedGroup 6 0x19451a816aa0af20dc4025029897e054410d850103ae11bc23e81828cc72154331502190421ea2801c0af044a44ca3a5c6011562214c3a5862f225e17fa7ebcab110ae2d043dc4fd384c21d7c9314f1187e63c4214cc299062d3e6623a83829ab7034c6ad4f83811e00141ad8cc301aa4082765c6011562161c7c14663a0ee417c3318eca92a342bc4a884f90e95383e0478b4104b2001431f840f1a66383c94a4f8390ae08bc31b4f51898e44b27a4c83f225936b60698dac9e7b1a9c1938f3c9e5b210c38784a721d53c6e1b2808f15c90a660a882989da3019c06183271da242b259cc517012e2ce278cc69f04ea0d04031819c9e23211426090290a0a11f4787c47f0bfd3c1e2ff86309de709d419e82a69dcb17d48484edb8c7e1744294915a9d9f174428b85290b193a6e1ab929e9ccf02c459b4c7d8bb2145c2948c7c9cb7085426a4a2f80fa09bc7798a2f23992cde1ab8b369c47077c27848e98bb62b3442a88e89c0b1bbc83b4209828a082485f4dff933a27d420b8bf5845216241b5808d17ea407a496c4c112591156116845497f71494354827517f507560ea8de98b0a214c89b41d58b0a180411085ff03a9376e13a84a109d2240c6168871242a00dc8914d89959a1dfc387883b22b935f642991769acf176c3af811d0822422c3da4b1b8dde0d8c0588b1a9a5f0234002863f04b20da4567920d0bc5335e1368325054d33361ab80d51a49323e130811d11c9307e1a38316983b02c48eb4b9584b232b45ca4c0f995a176428b908c928b0ff44a24bcd90ae2f32472c76511c92fde1fe814b217d2fd60148ade972b2d0496e8f0717292f3620b85db1e5a16fc8cd4b8f811a2e0e114836508262b7c0148ae496c7145c9724aa5811a176428b852917152a4e114808d081243c2545c5d50a5231248e24a0d83b6133c0c1487f8d7614949008e6a900702d424681b88fa7037469745bd823a3a6a28cc83722ed135626a8c8e892707bc6f4442f811a16f42b38175005203fa1dbcd45085d0c5603081351e35076633e8b4a833b30bc33d8b4a81770fac73540a3800a18fc2ca8519133627fc05180bb101206740ec89fb076e269c24989e30a4a01a42e387d3133e15d41018d63126a31fc40191931376280c20a87fd06ce38fc3ae90e3140a474418a880f2462281a3e9c595076e269c002899b0926278c034863f13fe14940ec89fb033a02ec40480a30b124ac41b592a51376416c4da82750e2604d40f68b630095124e2ca83b7134e07644fd819d01762024051863f13fe00144cd85190b022bdc249899f00c214ec501875d254648cc94c8aaf179247441aa83c907fe26ec88a89cf1386271c4eb8275152514ee57b858110422054255ca052552281a249c58106d64a8497d43b78b2a07644fd819d017620240518005133618fc4ff8a8914ea288c4f189bb140601ac3548821102a17145028a070dda2d3438789af231e267c2ba81fd19ae45b20ecc19d0176028c2ca8005133618fc4ff858522be4b544e3899f04f6030c0ec89e30a4a019425589a7076e280c3ae8e77204e26ec1e483ff064e1aa443f43b78c7e16544ff852522be271c13d85850d4a124c4dd87fd06ce28148ba83b68927019406185850b2a0fc419391cb17fa232409a88b9136a124c30492c8895706742c280bb01461654511822d21f6280c9628a05076f202c50341d9800a16544cd863f13fe028c0ce915f138e09ec2c292d5133e2a2495c8f51134e26ec4e1833303b106762ca8005133618fc4ff8a01076e27ec255899f0a76269c101819d13c61a8429285c7229a28646b1419d8b2a28041db89fb0956267c29d89a7040600144cd8061017620945028819140e0674501875d1012028c31f89ff0a324a644d19233155e3f5c78789bb00460f244eb89cf04ea1a8c1a085ad054e04e42fb88c9135e22842acc10d02c514ee2ca8a01076e27ec255899f0af202ec4128a051032281c0ce8a030eba2024051863f13fe00144cd8519023e105c3e992e50bce4b9c7b392fd0f6626ec29d89e30b2617dc34e89cf0ee61e041a0806b0a4a26bc4eb81fd079a399c7e988c9138e2d3c5f180ef018226d2255c59501760edc4fd8825140a067450180a3000a266c31f89ff0ab22dcc94e89e3134e26bc35085730b8e07e4216ccd71aa10ede2ca819d14061d7405d8809014600144cd85191cee2ac44dd905709560edc4cf8a0d13c615dc21689a7152a26d4304821b0c6e31bc2af85610be239045028183101a12e48d08a071a3a1e040ad442d8a3216540ce8a030eba2ac482b80bb1012028c002811f082e08b487d919b1e5a2814216880d140d28362ca80a31cee26ec002899b00c618fc4ff8275156202ec40485190afe4b942f48a0d134e148c0ef821b136a030453cc13500950ede2ca819d140602ec0518587045e058431e8a07101a28120cec0bb01461654002899b0c7e27fc415881f10261a7c4fd8a05140e43ec97f8161134e278c4cf80610a4a172c8a6891912422acc4648493258a06744dd83b7136a29c6060813515490ede2b0899b134e018430392c71b52271c099827b1e31067634f8005133609d41f884ab054d02ee0518595000a266c28c80bb137609640ce8a7525620d9c4d3899f00c20edc501875d1cee215494c8e3f082a36248e889fb13c60c5414089c30406) (q (ReplayFast.packedGroup 6 0x2784050857710fe03bc078850d007e030c0528163138a042401a825f04c219844e089cd09a211644fc881b09e10b662bf8aac8537028c31f89f1137227cc35182750536278429285cb214d0a6e051863f13e227744dc806713e602ec4608a1f1e2627e41008c2d12060cfc41684f10412232c4b088c91172165c30085290ba2471c2bf80250042445432d829b0e362f8c2b789b3017e05c214dc44713ba27cc41689b90d460cfc13a89c506e61c040618f3d05fa1c9c16c89c08413028c31f89f11372019c4f980bb185a240c46488b911821a8c19f85970c0209d4767858713c214941048ab10536202440d863713f208643bf842f13650a6e2c38a1f0c020a6c43d8773085e26cc10c80d3181227e43bd87ef13aa123c6ef442f83d604d40e0848f0946127c4fc89c50e36347214dc5870c021bf437f87db13f216ec41e8d1d0c6e123c8884209814618fc4f885971d9e278429289b900ce27cc05d88cb12e2258446489210d460cfc4fa86dd105a172c2a487a70f52143433d87790e9a1c9c4ea86e10cde009426589b303d622720eac0a30b2e26943e989f516c6278421789b9195a106496e831b03aa27b410489f3224a178c1a889f9133a271440e85750942346a104c0a303aa27b42cb89a50fa627d421789b9168232b46b389cd25ba0c6c20c82590c7e27c45b189e10a4a176c8ab88310ae60a6c4ce8065136e241449a89ad14ae082424989b2853720c418d9271069e0d6c4d989c5138207cc38090c683ab028c4d287d313ea10bc4dc8cad25ba0c6c5a0825908320afc5b189e10b2e176c31f89f1000a2e644fb81d513e6209c14d899d00ca15dc55a89b3042a40ca14dc22b069e385414d442f814626943e989f516c627842cb85db0c7e27c413a842f13da173c4f98acd11fe267419e8abd1012207441484e291ff028c2cb863f13e2176c5b189e10b9e27cc5668f9b011a162458d8d671b1227044e689f904720cc422c881d146e376c61689c51206388c66645cf80d609d419f8e6b106215cc4648abd126e267430f81ff03e626b491289b2885f028c4d285970fa627d42ed863f13e210bc4f98acd1afa37a40ea8853133a1d5c67a87af13aa1dcc619442f8c2e028c32189a50fa627d45b189e100d618fc4f882751f3614942cb8009067e39ac460842f133a15dc85385cf10fd10be30082750bb602342c3822b22ee2f342178631109227e43ed85ff10f6045c3bd8ba513a91f4e051863f13e2165c3e989b9181e278435288ff13e62b744f685c5105e2d5c4ce80650aea15925abcacf014618fc4f88597181e27843528cad04b2162469785e316d6294420689d50dda27343bc8cab13ed2b7605187d3137223fc4f98acf195a18fc4f88597000a161485d8d651dc226744d989c103de03045ab89d515ba208c40b8c0193ee4aa44fc4b578ef22d5a56ec3370baa052c70a8e11044227344d68fed15ba21a255ac0c103de03bc55a88891e4a275247fc0a30c7e27c42cb87d31372303c4f086a5105a23fc4f685c50ae642b430c899d126a24cc4ad8ae71b4233444fc867b0ef21cb44ea832d09ae271247fc82d014618fc4f885970fa626e460789e10d4a149465682590c02175447f899d00ca0d0c2bb8ab513aa1de461985bd139a32ac4fb890504fa30044d686ff0bea37144fc490588b607ec2788903120a31fc45685470a1a2cea655c75108ba32ac3d04c3383be08544d980c116ad2ad62ea814b1c2a384410a8221139a26cc4d68493156a21a247fc0a30b2e1754300882d0c7e27c460789e10d4a14946568587045645dc97c85bd1c2a10bc4e689d50ef21f6c43d887d12ca27e461988370ea227da3edc6fd0e024acc4e247d3814618fc4f8859720e209d43e989f31512278403587db13da171441785650ae215d44ce808d11fe0cc419289c11cce271247fc82f20e20a9c61788c90eea1de449b89f913aa1874805860d0296077c6ad89b28fb7028c3e989f31512278431f89f104ea41c42cb86010b0a1f6c4ce833d2396232446088b9143e23fc4d991611c1a128c24d89c513f2275438988411e8923fe2ea8145042a465475e863713f2202442687750fda17fc2478497222627623edc06b0456480c66689f9138a1dd4192870517f51f4e051863f13e2165c416833f11fe1f4c4f687db13c22a9463e899d0ae23c623e9c0a30b2e17543e948ff905a028c838863f13e2165c2e187d313da17144f08aa518fa26742b8806311fe3bca3e9c33f105a028c31f89f104ea41c42cb860115162784292806b1cd6232446088cb169e287c4b08f1313f22f344ce85770e5a124c38089b3138a051410a87d2979b18040468587045645dc31888370bfe34b4057813301fe02fc5fe49538a2e14a404b8952972b105c2ed80050c7e2e52011d02300462f32878c529012e471a877c5290b022ce2265c5870c02086406981511e46076c07f84cb015e060a876c5290b062ce20cec6a7033942ee97685e2a15b20b429280650aee0d0c89050a7868215dc66949518c0216144a84fd388163f4a852c26f23990a667ed84c3053124a637f8928a11f14a497d49a38a2e02444d1508d897e14024a8c859159a2ac44a88636a1171c4c1a8905aa10f2154566875f179216c492f506f844e142a833cde50ada2502268c6010efe20f438d87af225a1ffc3ab84d0946b) (ReplayFast.packedGroup 6 0x20ac2e481d5070e187418d8a5f205a39344d941d583be07e40f68208805302ec051863f13e2165c01489b9195a303c5c18a75172a104c4f0899d13e627d4292915700ca0a6c4f685d5045a2514563817d13aa04cc0a2811704fa26cc4d680c103c6012a014c0bb014618fc4f8859704ea07544f6802913e62a244f085251f3601ac12f85c513ea37fc20b873f218a23a44ea89b3063604ec5ff425f814600a44f98a8913c201ac7cd863f13e214940ea89ed04ea02ec2cb825f09aa26742ba8d63143245b226ac08d17ea08a45da8be107fa02fc4d989d50276012a12fc0a3005227cc54489e11f3618fc4f8852503aa27b413a80bb0b2e097c4ce857503e2334c4d9832720f6271212fc08d0b120dac5f0901f136602bc0f389ac8053028c0ea89ed0c7e27c413a80bb0b2e1a8c12f89e10a4a15cc035829b13ea176c20b90c51366134c26a899d011a08a460e926d164a27040148133066a2b945fe8353018e271226ac06b0682472c0608a5a89a7079c0f889ad24e6267214dc5731056119212fc0a30c7e27c435181d513da09d405d8597154a2d8c63e899d13ea15c42b0834100c620ac1538b4b11921bfc49b89f90c3e37bc0f889b283ab028c31f89f104ea02ec2cb85d515161154116802313c227cc4fa85251f3601ac08a89f9108a2b6c8bb855b0ac226746dc8def0682472c4ea89b3119204ec44041159e261bfc343898c8177028c31f89f10b2e002432189dd03aa057c05d825904be27b4945829b13e62b3c87789e100d2171c26989f509aa186c49a8933126231fc4368c0d0a8a05b428685111bea24444fb8893105206a422e84630229135605180690b8e134c4fa8acf0ae215d4130899d0c3a178c499840310da3c744ea44d3814618fc4f88525159e0964352882f08ca35a42ba8935126624c44ce8c7f15ce30340478549167e2c6c286874d138219bc37086ed1dee27da14dc0a304be27b405d89dd03aa18fc4f8859710620a6c4fa895313c201a42e391570ac50a6e05189dd03aa057c12f928b13da18fc4f8869f0536278418ac5731bad0a6e05189dd03aa057c12f928b13da17246b480bb04b2165c28b8529167243b404b85710c22267212fc0bb014627740ea863f13e2165c12f89f3159e161414d89f51562214c6c48cf713f2275413e8139093a1dec1d388f313221fb43f988110dfa2d644fb429b814627740ea80bb04be27cc2c28315159e165c87889e10c2e18fc4f880090c861a942e5829b136610bc4ce84d313f2205c3ba8d9909ae310c25083370dfa271490589c089a71614300870f1082129c26a85b1100a1ffc26987be89af1dd46c98d991886275425086fd200e271226ac5850c021c3c4208f43094e18bc10785fe89a3172c35285252326284451a442f8b0a0da410c88ec862b08040fb899d200626b214dc5cb0d4a01a429281eb1ba6393406088771216354212fc0a30b2e02ec87889e10c0227740ea863f13e2455c14d89f515622d0412f899d04020d0c2bb8a9513660c542ad855f085e27e437f881b1b6e3dac24e877313aa132e0a885c0885f1dfc41e8d1d0f5e1ffc26987570f7d0c565a083151012206c31b89f9041e132a18acb410c7e27c4217820f135a132c4fc86ff167a3dac22d831489971dfc41e87af0c5e1d5c2ff442f8c7e27c4604863713f2212437f89f7167a3dac22e83158ee62a744e6425f8146165c31f89f121e2278414d89f516822ac4034860104b2161c0478e0f1f06097c4e689c108b20ce418a89b3026a10bc45a8ab310da23f40b184f1021a202489789ac885f04d430081c1085e126c24bc78713a90c562c3821901a603fc31b8631015e0bde42485fe8537455c0348525105a172c856899d0b0e023c12f829b136639346e98971018e36843d389c513f21de426b89d48537023c2c3821901a6132c63389d5069e09f43bc89c50e02252212fc1df03ee07ac104c9ad254e26ca05dc0a313ba07540af8597137208244f6928b017627cc12f89f5004e2b344f08f9b0b8e375c2b88575133a098430e8ddd06620c944e08a0f1389098640e88291801097e05180bb13e6019c31f89f10b2e40c42e4882f0c3a0e1c4998a5f06360cf4198832510da39344ce89c1138a05ac4d9825f0dde02c417b8ccd01aa04cc09c820b059627540c192388177019c051863f13e20cfc41880bb070e23244fa8937124a187c4ce857313462782104c0a30c7e27c44dc827513ba075403385970c02082476d858513c214947cd826113ea2ac456688530c6e18bc14d899d067a3bcc46083151366083c2ff86ed0eae1d043d786fd0ee62fea14dc1df0b0a18fc4f8827500ce3a6c10c89c51366031c53c4261814626e42cb82091db627847cd863f13e21494300827513ba0754033815f0b960a6c4ce80a104020cf47798ef9113a23246168133007e04e44d988a1124222b45a7890301ce27540b68549014a0424286803504be09843308667138227347f68459135a13c4107880909aa0db483b429b81463e6c31f89f10a4a161438f861704ea002432180e105360c6c198832517ca27044e289f904be1bbc05882f70eea0b2c4ec8817092e366214dc2a719a623242be8921124e152448685108413028c4ee81d51372019c0af863f13e2165c4f9833f0176232461688a1169e240c104899d04020a6c4fa8ab105b2)))) (q (q (ReplayFast.packedGroup 6 0x439a15bc0ab21010ace034806b134100c60fd8030853734344e7428188020a0464440a384564072011c0a3000a008c4cc4299995a293213eca2d239509ee2b9827598621a140ce425981aa0514108860f236634b4506424d981a1f1208ac355173902ee2ba803680970fac033813904e23be201bc06b006e222407780430082334a01bc06b142e28b46f9403188be02ac86c402996221f12011c0a30b2e18fc4f880290792008c4d280311372096401b80bb13c214940348115133a012c4f682030b8e15d46b1893518fe464c70c8d5113ea27cc34e83670cc5012e31f89f10a4a165c02589f512a227cc8ab827c80971804034863f13e214941e483e907ba27344ea824d13e60d9c8af8d8b2052271413489b3018604d40f4804a849b172c3528525229a24645598a1f1e2627e4833820994e226ca08ac069014618fc4f8852504b20f2421592b106ca49544fa89f319121a741f483dd053609a44e689d513da045411785871e2227e205dc0370146165c31f89f10052008c4d28031137209641e485170a521b5459c90ed012e43c42aa8571133a0b0c4f685c300c246dc18d834d040624d44e28a57195100de05185970c7e27c40148023134a00c44dc83c913ba0fbc1f083d513ea27344ea8b4112a61d7c3c387b50f6227842e18ab1101201a44f6928b0c3a24d44978c7f143e38644f985e3246226744fc85751aa219d433987ea80630f2405183f107d60f941ec89f513ba27344ea875f1fa6421c7988787135a27cc4f685d703f21a8c4f085c70ae610b2011c029014618fc4f885970176278401189b9195a00c44ee8b8314ea2e544ce89f313ea01948ab829b13da175411685bd1c2a45f44e640318146008c4dc8cad04b200a405d89e1079218fc4f88597006e267410489f50bb62d046b389cd079627543c38ba51c2a33dc3da81090062045c0ef88090eae26b44fb845b1aae06a2104c0650d4a0f5c1f189d5139a052c70885d513da15d44178464806f32b412c83c90146178c4f99157041227b42b98831006e27d42ed8bc124e20c6c1a789b3138a07cc3808c20806f08244f688310ae6455c14d85c507c600dc01c8619139a24bc2de8ab303be08440df89b284130f24820822b029616f44ea83cb1399008e051863f13e200a405d89e10a4a0f242cb827500d608244ee824d133a008c4f6857504f627d42ed90c51366134c060804b0276275439f878713e63cbc1a0880914c203ba13dc06b01463e6c23283e71042273464789f680470f2405185d5045a008c85f89f502960f6c4ea424d811a2a4c4e683cd07ce275480b89f48413028c01480bb13c201ac7cd863f13e209d429283c90b2e002432183df07da0f4c4e689f513aa04743af85db02961e1c5d28ea51e5e1ed404681df10122b344ce89f3068215dc10489ed0c3e24d452b8c2d18fe256c4ba82a30a8e4a6c16b824d0a22243c45e42099012085441e89b313f2124c25186ff110a075650f87ee8177028c2cb85d918922d8c60789f513720f6c1f389d51fba2732014c0a30c7e27c42cb80bb005226940ea820913c201a414c899d04f627b42ba82030b8e375c6b186a122a624cc4f989f510da0d9c42a841502d6417c09c849684f718fc4f885250b2e0acc4f983670ffa25448af88590b0a2f944fb89f5138a416c4fc880b0d4a09ec37e82b68567165c30080690c7e27c429291570aee09f44fa85cb23260acc63f887709a2227c726832f02d626cc4e2813304363f6a13ec63f13e2165c5a08b9b15623cc475389f713aa1dcc3bf827d13f21bfc406887c856707a44d981f5135a077c2bb860100d214942e591931232287c78989f920ce275413e813911f621e440f80bf13ee36bc2d98fea853301a4051863f13e210ac9588365011e27d44f9869f0b960a6c4f6858716ea2d7481680bf015e26cc4d6825f83c2374a104c1d504b2028c01489a50b2e145c29486d5167243b404b90f1168615c44ce89ed0b8646dc101861083ab028c01489a50176165c4dc806703aa27847cd820913e6097c4ce829913da15d41018dd685333e6c31f89f10a4a09d44a8915f13ea27140618327214a31d44608139026a27544d9906713f21dd4961425f814616241b592d5205a27b44d985c703da39346e98a5f018e40ac4e288091d35082605189b903aa27847cd863f13e2149413a8029134a019c05d8597041227d412f899d068215dc8538a950b86171c4d989ed0c1e086c79888570c6e27542af8f51125227e212fc0a30b2e18fc4f889b9041227d47cd852504ea019c0028ecb13da15cc2e38dd719a615940ef81ed06360ca440c89b3138a27e430780d30e360a62104cf9b0a4a09d403385cb0536045485389ed13f226741178587259a2b6c4e285b3065236b43d689b283ab028c01489a5017618fc4f885970a5207544f98edb004e423c2c08af713da27d44ce91150b92080c81890710b623cb44fc88150eea35e20eac0a30c7e27c413a8029134a019c05d85970d4607544fa82d913462ab44f6899d0ae2157c2ae8ed106822a544e282a7136623242618937124a202440c912d13f10756051863f13e21a8c13a8029134a019c05d859703aa26741a082a71192230449b88b9143e3c4c4fc820913da080c8c442098ba215fc4228adb1b9a077c15989b283ab028c31f89f10b2e3b3c2c1809113da) (q (ReplayFast.packedGroup 6 0xf6c43d8821102a27dc4fc916514d2005c43a4a6986360c9c58f89c48bf3165459285c50d4e17e440a89f90c5627524c3c59513b917e62ca8b25133a01bc27184350bf21cc243dc6a707b609cc3bc87a712da30b463f8e3b05491cc62ba9165002e188a2fcc4e30b2a0c6c19389c510f6275221ac0230b2a015420485350292077c0fe89ad15c204646d8847d009a16bc21a83610e6202e44c381b90bf2213c930876514d2141421f84b5070510d6011805508fa142c280884f0bf206cc0dc80b90dde097417a8391086a35141c14b258b2a27b258dc69f113e228c4ad89711e5117b611585ec96230d948024add86a6350a563c283247907660ec8a62957b183488c41ad8ae6081465241318bfe06b40988504956b328c6134aad84a60d6c77e4aa5882a2d0401181490bb632b452d8f0b12a213fc5e44563829e158a54dcd9d23821c72545c53502a62f4253cc22504a602f23d5c6010a6a05243d585c094b7052452d475788162f243308de68263008c3ab8feb173204c4330865b22f249620d6c1ad1e1e04c253ac77f107e43aa506c5fb026229d42448a0c94eb02dc784813094b732b45b74473872e11cc1cd47ab829202048bb87ab2081283e0408b50886710cc3e0496b8c1e41ec4b5419d867e283c33f819c825f089c0974a4d84e60f6c8e54a1998fe24844b688c91e41283e19f869f105a2f6434f882d07da2f1c0ce48018d3e1de48a546f3900217020cec82d07da0672186c30d0de6097417a466b8c02053c50c44b7868e372a0dac14916063c5a097c851090a17d4097866b0cce1f92097c851004612140da8407025e3a6454780b906b21bcc28384b70fc20bd421c82d0836b214401184850a1614141ac80b9151e06d409787650726283c3ef84310f8128966248c3e943331e47ed871c934301dc03a89a094230a0c8ea44e18a6a053c06c84e0941f101c12b87650a0a496426084bb070528361c98f010fc5268e2098023017a04c41298e7508f6476c32e865b17660e4a4b5c0d91bde25aa4cac023000e020429a8b03227125ae38e904692a71e04503495184ae103477e494987920f5c1f189d716fe273a4a2c463140924b603b89e2925326d466e89c69233240c8fb49118d9e3ce2066c0cd06ae0412487c75f121b1044813490b80de0cf48b9490582ea05ec208813091ff102c93248fb8b1203548368b3691e7122c1cc48e9819e052429a808100ba3fe41da8296914f08ac082479d819e165c0a48535010201742c480230c7e176c36588e9043a229c14b8713201e1e7405e48a78bb610143c38a9b114d0ed604081490baa0ed482048e9810204146128357052d239e1b08e04917b121c46d88eb060a0e94162837705f606841cc45658bfe02dc09684890aca0bea00fc01f11920a7a449c40b210d2206054908090ff12f41468fe690fb183c6c3487b8e26036c25e909290f30e6c1cc83f707051f6e30085d5109a18da3e9c5890a6a033c26b808306d204048748105004618fc10e87d3017a3c343c947d38b12020c1b480cf0202041436785350046052410e80bd0f3a35242b4902e8f5b3564946473f810e165c0a486cf0a6a008c31f86010baa170439f8793050e100470a82bf02f20884709473f8baa18042c288410e1e3d0c31784a724a11a1e2cb853500462abc6ac858115f519d640b8e928cc704b42fd80bd09121f8c17a8a250731156e1ae8efc892f138c2ad863f13ea26944f989f113721a9c03983f1092e2774268899d0402173c4f685c9105e187449a8933185a21b46c68a848b9f14d435386011ff216144e286111192230445c8a1f1c1a26cc06c84d7208e27e437e8775102e1faa268c9dd0a6a162406784d713f21dd440b84d113da4a2c2e48da28b172c546b444d1819e14d430084d5208e278437e85cb1885125e27189a513e626e429a83f100e618fc4f886a709a2267424b89ed0b92080c27b89e10b022bdc2c5816d0026173c4e2871306aa46f498385af2032197a2e7c6a704de184479e88c9017e24dc26b861d102a27e22c5c89f114630b452f86110c3a2714404811489ef080c7ae8d63003647d224bc99d0a6a269401180550c7e162c57b85d1092e467474184f709f2089c33686691d75162e03983f10d4e3fe44e2861111922284137853513c202842e585cf02da05ac00981331e7a02fc062805d0b1626ca2e7cff90a6a077c0f4919d136616cc2e744d18a6a162406784d713f21dd426889ed0b9220543d38c4312de1bf449b90472056183c4d944d18a6a162406784d713f20dac3008ff909aa08bc6fc904713c2134437e85cb13ee202c621462b8e1e1834421892c8c2309bc19382a68bc702cc54145cf81b216d602e858b9bca0a5a2bec26f064a30ba09fc777027d15961cc8f010fb9158e10b896a8ab7008c4ca452586ce101c77e45178dde304a288c5850c0214d456780230c7e020c1b480cf17ca041408090e9044a02f43c982530dde304c15e862b00b21702271c023000d135e387904889ab02148e344d384de3cf2268c85900461bb483c8e331fb2198432e90590179125e42c85d10b163d3c5dc86650b6a42ba05dc207067a0fb435e80ba88cb05142e0442d842e385a11cc23911ce30f2215c60502a23cd2014c0290f510e1e19e882308c634dc87942d98d3e2d1c39642d7904e07dc7fa42c3907e) (ReplayFast.packedGroup 6 0x11c425e8382885b008c2ca805500e603e4351842d10ea2abc5958b3d17922c7c40491a3086b232449b8924885b080c07c85790682008c2ca8055081601cc3af86a30b8e28cc39883d91012209440c8b1f0dae3b344fb89f9135a198432d848b160e13048a0909084f7138c29a859504c227d407c86a3164a008c02a85db029210445e5827b133a47ec0408ead10ea05ec4c3857303be0cfc418861f17ae27e213dc59504c227d42ed84e30a6a05245e580f9164a0d04037857904f6261c4188207085a21d459e8b1f07a619e2216c20701f220c42bc806f06821a8c2ca8a6101e227e400b86ff1ed61a0461d427b81f22c942bc84e30292176c2ca802300aa36c44d685fb03fa029c078888f14be187c01180551012209440c8bc91416196c827426181f21a8c59284e30b2a008c29a8261019e10d44d2807307e217242168987067e0674102827b0ae221d45468d6915f624d42d98c2d156910b603980f9092e160c43a842d04f60ca459c44978b920fc403980f910561a8c27185950046125c13d8875151a2bec2d9805d04d230bc6138775119227e449b85630c3a07b40d3427b8b920fc4415827a892f172407c882b0d46138c2ca802306360ca459c842d10ea2a3457d81050b66077c111821711be26b40d38b1f02162d92216c5c907e201cc07c882b0d46138c011859500aa15cc43d8b1f02a60fcc85584bd0ee616dc21687a7034e25b44b781ed18fe22842a2801b02d910d627180cf0a6a03e441586a30b2a05244ca808110ea017403b85c50ae621ec1348b1f1cbe2ce438083290e5a257c4ac8921145a151414fc01d0545098607c8b25105616544ce8579053e2694130898707da0db61038678853f03e414bc5790682222a130c0f9164a16544ce857900de0d0427186a30e3e008c02a8149081209842c985d9213236c40ef89ad014e3d92130c4e30a6a03e4415871f0c7e25ac0d381f10bf221d42ec8c490cbd069e2ca89b281f3165407c89f304c20a5c0d3914e852f1b3c011859500aa1d7c2078f4a834f165407c89f304c2138c0d385111339069e2ca89f5034e269407c84e30b2a27cc01180550d9e095c2928987040210d413085351ff218042218b390a3a21d41958ee70d4a172c4fb8823052e1e9c4b78ae712e2228445c89011c96455470684ef135a04cc4d9848f01b234aa14bc4e30a6a008c2ca805501f2095c4f986cf04c216143ba877913f22c7c26b804d1ead069e07c84e30b2a27cc39f826081f3165431f80f913e1069640587c481f316544f982610b0a125c4298ab1004601543af86cb0f5e16dc31b85bf0b761ee41fc84e30c7e3fe414b81a5019e1d2c07c805c834b165427189b9004601544f984971126261c1308ff916720c944298ab10ebe1b2c3dc83f9163e1264139863f052e16143d785b70c6e077c31785bf0b761dcc20883c9053e139c22384d11df619b43328d351d120db437e8565034e069417d8399058a0ddc46e44d18046015428e80a11afe01741b692d2853f16544ce84e31372008c02a89f3092e224c4c382611ff22ce4192885315621d7c36587b907f22c7c24c82730822269403985850f5e16dc31786370ee60f2448188fd185a18448c8829f0ce621d411b8efb0cca34d41b688bd0ac9125e2ca84e3137227d424b826113e62a2431f845511d2261c43a899d07da01dc2e742618b2a27cc31f826113e22c9427180230b2a0154367825709a21d7c2078efd1d9a1cd471c80230d0e1472268c59513ea138c01180550d9e095c2928987105e10d429a879d134a172410287d3133a16241b4808316fa033c15e810502023d5c59c84d704d22c7c3bc849909a221d43d686690cca375442f8663091632dc10581a107320ddc55383a5063e23c44d88937201513462ca84e313ea269435284d08fa7138c011859500aa1b3c12b8525130e1e744d282050b9220bc21a87d310ea35645bd8b3906563d5c58f849915d2432a59cc595138921d62ca89e08fa716543ce89a500da138c01180550d9e095c2928987040a172441784350d4a15d443a479d89c6008c2ca80550d9e095c2928987105e2a244a887d30636267410389e10ef71a9403885f8886b008c2ca805504ae138c1e483ef07ae269465682bf050e2c7a130c5950c7e27c42ca89f3086a138c2ca89b90ef626748fd85890046015444986cb0f3a2c944c389a513c201cc1f582050b2a1aa42e382610c3a24d44998c2d18fe21b40b6801900363c7c152477b8b2a2ce44d2802300aa224c5928987040a0cf41f58a330046165402a8893130e1b2c4f08581155e36244fc8b3d163e1dec24e82611b212cf6011859500aa1d7c3c383f90bad19e633c8e42946701bc35485750b8e28ca59cc0230b2a0154449875f0d962a242ed84110f6a1ee43c388090b2a2c944c38b1f04e60f4c4f082070aea488c7214b1f8b2a275221ac59513e6125c4fa859509c626e421a8589151214d40678b25239e135c4c38b3913c20fb43538b1e9673020429a8149019e01742ca85890046015431f80cd01fe041414b836307ee49dc05e4b1f8b8a20bc2ca821113f226cc3ba84a31b3129a62e2882f10eb477c30e44358d4e1654544899d00de10d419e8595164a20bc10389e10bf3171439844358b2a2a244c389e109c616544ce8b25086a008c02a840900de1a9c2ba85c50bf2))) (q (q (ReplayFast.packedGroup 6 0x3c0c39640e3964a16544fa8177134a080c2e4806d01f215e4415802300aa04c412b84e30356261c5db834307de21d458d8c7716be35640b681331eae434c0098b1f01c62ce20d5cb250b2a27d40bb89a50406172403680f90af220ac34f802300aa04c412b84e3080e06ac2fc887516be35647ab8e75163e06643bc83dd01521e9c57c80f0835704c4011859500aa101c12b80f90e3e138c18d833b065e3bf40cc8b390cba196c23d8afd05ea39c409682cb034206ac84b914682ef04c407c857910561a7c27191dd16721c04197872d12be24dc0bb8ce5130d05de07c84e30262477459c832f0af220ac34f87010e5a257c5a78595195a008c02a8ae1135a07f4053877b1cb221d40d38213036904c62ca863f026227c20a7c2190c0a18da098c0f90b2a138c4dc86a304c214d430081310b0e033c26a904710ea1bf403b817715622a2c76587ab163e261c4d2833f07d6252c46488c1185a228450f8903029e20248978637135a077c10c810b1e76069a0a7cab101f2138c2ca83bd156216540ef81eb0c6e069c41e814f1b3e27e43b98c1682ef138c2ca853509aa21d403b80cf0c02161c82380f90d461c7c31f89f502ee26941f885cb076a2024416881f130e08bc33581a7085a38cc4d681e11492227c616830d1f5a136e3428c26861b008c2ca805508fe03e418d83350652141c0cc830d167110b62ca89f6876b138c2ca853509aa21d44fa863f019e18042c3904702ee26942e583f100ee1bf407c86a30e3e0ed44c3833f092e2c7c0a984db085a069c2708b390e363cac4fc44e1867e464424f8a4519cd10b610c842c89b718fc0ef81eb085a069a24bc2730ef230ba216c0d1207a1c721dac4e30b2a14d426a887513ea18fc06786010b0e411c0bb89a50b960fc403b86fd01f21a8c38f822f0cd6069c1da89ad0216078475b889b20e6289c00a818a876b16542c380f91c6647a40cc823b066a0aa446589610e4e1b9c4fb41998b2a27020bbc6010a6a17540a49177076a1bca098c2610c02138c29a80f90b2a26e4351802300aa26741a0806f02ee1d7c5588a8b163e10b44048131134a468c1ec8199119222845a78497130e206c26d88ef10ea2cac76b89f889b716540098ba116a504c640484e3151614d407c85950292367409889870973206c4fc41318046165402a84111562180479f919b1b6208b40988632885b138c5458b1f156201bc07c83410a6a1a8c2ca842d134a468c1ec88c9185a22844818199092e261c1dec4ef093612740d383bd13f1125e55880230b2a01543af840b10ae1d5c7668109025a19840b1822708fa23fc09b8505070612e40d3419989c62a2c55886010046165402a81df03d207d410081a7135a261c0a780d91e46215c3ab81990c6510b655880f90682180427185350d4616540a48a251b3a170443a87730aee0eae7c989f882ef165427189b9133a01bc13086010a6a03e44fa8177134a0fc41d58809105a204c4c384970ba230fc2bf842d1b9a42bc026804f208e069c7f589ad021627e46af871b163e2ce42568e06892f03e42ca89f504c2138c4dc899d075620b44c38177134a0fc41a085350d4618fc43a80a10aee3e3c2e581e9085a24740d385b3017e38d42da43ab8b2a27d40bb89a507e201bc07c83410c02138c29a86a30046015413a88750ba230fc02785c1092e261c10084db135a04b40858ba71a42117c2318447115627044fb8c2d04ba1d948d1839907360eac58f44db8b2a03e44fa84e300de05dc4d2827510ea30fc02686010afe411c37e8497130e08042e88535009e17043b983f10682136c4fc8d9117e2123c69581a689b716540bb89a5092e261c10080f900de27d413a88750ba218042718535187e013c2e08773009a15fc82383f11abe1c6c3fa8b1f167218dc1398ae3041e04dc0d344bb80de0d04396895f12b22d3c516924e892f138c2ca80f900de27d40bb89a504ea21d461f804f0ba214d4351842d092e26b40858d21115622946168a1f23463c4c58f8d5f13f1125e2ca85d10c02138c29a8c3f009e1704026857f208e27d40bb89a507e201bc07c83410d461c7c01180550c7e089c23e8adb0e3a1e4c4fc84bd07e63c4c280898d068e30b47a389c0885b18fc0ef81e909c2069a13ac3f1068215dc2e5827482ef16544fa806f01f20d04271802300aa18fc2ea8149092e20b44c384091b6208b4270842d02ee26b40d388870212078c6e0449781f2138c51288750aee17542ca89f500de0d0430086a304f610b44c383ed092e23bc00b80152411125e2ca89f507da138c29a81490b8201bc07c83410d46008c02a863f03be07bc0fd81a7135a03640ed811913162c7c3c9827309b62d2c3808b38885b03e42718a2510ea15dc0a485d50046165402a863f1b6208b427089ad034e029c0f180f084f715dc03783410d46222444786df145a258400e8ccf0e5909862ca863f13e216544dc859504c227d407c86a3164a138c13d89a5085a261c19f8831092e26748fd88750b8e134224bc3eb040a03e441885790cf110b62ca89a5004601543af80f90d46138c205842d133a47ec43a85c70ae6125c36b89ad044611f4268880910323b3428289f90cc212ec260838311fd13462b98d530c3219f4599449781f2165418d833506522ce44e0802300aa11ec12e8afd072604b411180b30a02) (ReplayFast.packedGroup 6 0xc6c4b78105126e077c6b4426180ae0dc44f185c500ee162435383c906d60fcc8ba89d7140e09cc3bc881518861e9c37e867d12da46bc6168fab245104f635381310792016c2718057133e0c2c4f18af70b022a242898053027a14ec4d385c31386080c13081b4861701bc35383c90b8a13dc2ba89a70812277c417823ba3be26da07dc35501f504c602b863f026227fa09ec769027906d6037823b1f5104c602b89fb09c604c42c48057019e280c353830b13be20bc1f6837113c601dc2e281b506360d5c1b182c9138e270c4eb826f232208ec61788c9178a1dd449b89b5140e35a426c814d0c26077c0ed437180b6138c54685130a5a163a0dac3ed0d4e015c03b85c5036a269c1028d69061b24d44998c2d10da2b9c75b8cd100321a0a0dac05b09c6008c067876900ae020409081b50202077c10e80bd1ad226bc12e89310736289c2238d3a86171a9c02d84e3019e16243b4805706d645d48e78a07134e1dd440a807307e217243d38c4312da25bc33f8c2d11420a9454b823705da26ba182c46b19410ade2fb9090836b020464081728343048458e413180ae27ec09881a100ae0adc0da89de856f015c4cf805b00ae270c501853b1042278c50285c50aea2d344d781fd056e28f46b141ab8dda292a098c1a100ae04c418281ab13f50c1602b899e8357016c271805713be081c4e18a0304761a9c1f68a850cf223242b88575126e278c6b48af70a26170c0294131834204c402b899f13f6270c501823b015206ac2e285c913c62a244d341ab80ae280c353806f0592275c0d589a707e2080c15482619be218720d5c05b0ed2138c02b863f1512048413089e3135e15d40d542ed88fa049c1cd426188fa09841be839485931a9c1ed849684c3051c10f8db102e6166402680510366061425f87f7159106ae0fe86228343016c3b480570dde09740d088090356277c4fd81b5905e280a0d5c3610331068602d87690dde09748e4813100ae267c03789fb1406278c35385c50aea354c44586850d02269c617812107da2bf44ef419988f60e4c17a83b70a0504c602b8131067a267a09ec6ef04ba4722098c05713be0c6c02d80230262411412e847b024e02dc83a413180ae04664cf8333138503ee389901881f31b8439440e38446041202dc59700af18fc2ca89f109c6008c2ca80550262095c0718b41081e046404182bf00b6016402b80f90e3e18fc07d8b250b0e2ac454d8a9d0b6e411a07dc4e30046165402a813104ae038c5a0840f0232020c15f805b00ae3bf41b289871eae2ab45be91fb06361d7c766880901f21c7c31f851d10ea2c7c71c86a10ae61b8437c872f10661f544af871d0736228408480fb134a01d42e3820507aa05b207dca5b0bb63b8c07d85b70add04662ca863f13e216544ce84e30262038c5a0802300aa103c3af8ecd02322ac47eb8849153a261c3b985bb0f0e110c00084e30262038c5a080230b2a015412b840f1dfa0c6c3af8ecd101203e438f8b1f0a3a21d471c85770dc21be478a82d3068a0bb44ac895516720e4c5aa88db0e021264185827906ee0e0c1d283a9060a031421083d5027a0b24466889682332c942ca899d09c604c40718b410046015412b840f1dfa0c6c3af8ecd101203e438f85350332261c10381a110ea2abc6ac8e8b167a39f42eb9143216a199458f90d30ee609a44308b3906e2122424c8473141a0e4c08c8377134a0f5455341a18332261c10380f90af2138c09880e31682008c2ca805504ae103c77e831b0ebe3b3440486a100e21cc42e190b5153a27e43b98f92833303e42bc84e30262038c5a080230b2a015412b840f1dfa0c6c3af8ecd10122e6c84e8aa5085a06644d280a90dce01b4101928e81c7165431f80e313e105de2a68a7d0ced038e2ca89f501c616542718131004601540bb8b251d2e26940418c3f0b0e03e434f871f0c7e14d43008b77019e21d4823898721d2172c03a86fd105a0fbc58f8779229625b44b7895b114231544d68225186e04140cc831b069e1c9c38e86e10dce10b441b8ee482ef03e4271813101061a7c2ca8535019e43a458f877902ee261c0d089a50b9208142c588008343138c09880830a6a033c8748b1f01f21a7c3bc8177130e0f5c011859500aa10344ca91dd24ee21d459c89ad0ae60cb40ff8a69002225a20bbc4e30262020c29a80cf21d203e441580230b2a015412b840706ca322477e82690daa197443a85c502ee269493283dd06ee0e0c3d3846f12ca0e6c475812d074a088c247850082ef0d942ca802300aa095c2038c8900b2020c29a80cf21d208a458e8ae113462b92097c5d5195a052474a40e38b2a267407189f500460154098825701f2138c29a844310ea05dc4d28bb7130e101c0d0881f085a04bc3b2847f1d7506862ca89f501c605dc27181310a6a110c43a80f9134a2edc4c381a10b9601c42bb869f03562c7c3bc83dd18621e9c33e8bd8835703e42bb869f0b2a06ac3b9878d075506ae271815302620a1c011859500aa101c07c90ab078a2ce42608f6d13f1068609880230b2a0154203825701f2138c18d833b065e3bf40cc8b390cba196c23d8afd05ea4994738812d059606841c18d450a0105de27181310a6a110c43a807101f215dc34f8595004601542ea8cad029242e420691dd02f6261c59c81df042a20b41a18701034e)) (q (ReplayFast.packedGroup 6 0x181c37687e50a4618d484884471f5a077c4d788ab1a7503462e5807309c6033c1f6805707520b240ef81eb13ae26d40a6903d0c12034450389c70eea13821b9c58709c6033c1f686a700ae0c6c19f8325066228044e389c317ca3a6c8948a07101226bc3ba81f716f2392a139c05b0262015c0ec899f0b0e138c06780e913be26ec1f686a7024202041158ab9020a04cc0a381410636275c4da82730ef2134a0ecc00900ae03a44ef89bb07da04c402d84e30ed2038419e81d9134e080425d89e30a5a144c2ee857f0a22153c2e7865b0cc216d42d68127016e26bc5d3845f089a111c4e182cb93b60bec17e82cb06e516d602d80570be217cc50289af08c62e9a25dc05701d2277c0ec89a704020cf403783ed0d4e04c402d8769176e3a342e58a010ae20ea440488230b9e28142cc86ed1dca1f944d7844718aa2bc469d43a98b960ea400e801b1975076609884e300ae07642da89e283b3015c07489df0bf22804416833d07da1a9c098857704f6076425d88ef0bae19f400b83f714c6275a0ecc0570bf228042bb80e913be20b402d81310bc2048419e806f07da1a9c271876903be07ec7bf89af07ee17cc4eb85ad04e614340ec45f980b604c42f0805701d2277c19e83ed0d4e1e6c271863f0b0a144439989e30b9e175c1fb89d70f2e29346c98c2d140e240c30388410e1e38f427745d780b6178409084e30ed2015c7bf8221135e2e9c223845f073609744e145cf902e208c50392d7140916ee04381210bc23e8a2dac52d0afe0db22c5c1210bc210341158f7e8afb021c09085e1081a389a2aac083177d150e2c290a8888714b4221452582422aea264c3170626132416744e187da1a9c2be44d389362fb461343a98d4a138450c8f1e835714b4289808b251903a602d84e30ed2015c0d58257080e0eac176846f02622ddc24b899f135e269c50089e30aee029c08581f500ea348445588a514ae287c47780e91e260cbc05f8a07138e1c6c1418e7a826304c41d4446f87561da429685130daa022c7de859f0aa906ae09883a9077a016c27184970f36015c31f86a7134e01cc1f881ab140214944f1852d0a2617742bf855109aa013c026899f09a6281c789898d185a18440da91a3138e270c23789d689a7016c02b8607108a2b6c6d4856f2206077c4da871b135e271c05380c509a5149602b81ab1402016c2718497134e01cc3b485431012204c40f8a07140a05842f8847f0a6a267c3ef8667068215dc3dd85251f1d150e2e583f10d4e09d44cf8161140e1dd437f8c428357016c271849700ae269c1f880730d4e16148af85110356271c4f18a050b96150c4058a0702c24b144cf81df044e18444d788c9021622b46904543a2be271c13788590b0a1a9c2a1831b22ea416c50385658dfa15163ba8c428a87216435382c9185e275c3b98775140e181c3878b188a6b17c4827452583be3e942cf8c6e88df0d1c1f990ab08de21143c8451d88f64a02237c3f301b612f41468503061e11bc83241ab8be206aa288c5850a5a144c2ee8d7489c31a9c50c8ed9185d125e09085e108123f0a1d4c05713f504c63cd861702620ea4415871f00b6138c3b48057077a095c24b85130a5a2d7c6ac85551eae29042e1859f0ae23ef44ef89d70c322c544004497877a095c415869f09c6015c4f185c50ae6134430c8d53126a24cc291867d0d02256c57387250f4e0f2424b89df06860cb48a583ef133e271c4eb8e5f134d125e2b9805b0ed2015c17689af0dae269c090826111ca270c3738a04875304c41d4842d80b6138c296851300ae0ef43d68a00877b015c4dd43a982620ea21dac589019e473a1d5c2570d9e14921d4c4e300ae26ec50089e304ae1b3c29286a50b8a277c1d489a707de01d41028d69126a24cc63f886d15ce05b4668801b1db10ea641786cf04ae016c3b484e300ae32b4206895102420ea47ab82bf16f62524734831b135e275c13489c706ee07fc3bc924c8753016c09382570ed2138c656840d1eae2b047cc8e688263015c31f813113fd0dc6624812116060fdc7d1430b8b861862098c0570262280a130c4091f7d068623e80bc8263015c4fd813103420c2c13083c90d4e138c02b852d13be280419f882f061a0dc41b6cdb309c50c3602b85710b060db44cf42618d4e138c02b82610a5a28044ef882b067e0c341b8c9a700e61724102861d126a24cc616886d1b1d0c3602d805718920484581817d0cbe077c2b885830cf2267a185c6a700ae0984500882b061610241f989a713ae01cc2e48f9d059226bc1a08335133e270c5468ed2861720ac02d84e30a5a144c3b480570616269c03985c91f3a26bc09382ed15fa08dc33089c3066a0aa44648937124a18644cf8571151a154a185c05b09c614b42898769189204845818f8b02fa16b4330821f11ca17f2130c05b09c6015c1e483f107b6269c4eb8c492165068602b826103420fb44ef41a184c20f240d042618d4e015c4f18a0100ee17142b9882b0c32354c49a85430d0a49ea0d0c6a700b61da4271805707e20f6c4f18a01134e275c2e2882b0242051c2688afd03420462098c0570c7e27fc02b8a0300ae04c44fd413d8dda0ada098c6a702620f242718057027a1624067837113c601dc2e2826113be20bc18589a7040a0c3430e430b905e1a9c1e4808107ee275c3bc849719a2) (ReplayFast.packedGroup 6 0x18fc09e82570da6103c54e8efd204e1ee43b9831b101220f40ec87990d423d5c041899f140e15dc7c941d980ae28020ccc057140504f607480d100b6015c50189bb0bbe01dc35482b7140204f40cc89df03b2269c1f5827b133e0b244d781f7073620244248945174d0e6e2c380570736281c40d86ff0b6a36dc63784a3043226d21cdc05b00ae181c967862f140a209c2da42c98b0e17cc112863118de181c3048809140e26d437f84a303d636da13dc057137606644ef81d9134e0fac02d80e901a2280c03b86a9056e280409e85df0ed208042bb84d1135e049c2f985ad0a1a19943368473111203c444080a51386121c1cd8399036e0bec1fc8b9083b3015c0cc89df00b603a40688a03137601dc35482b7140204f42ef84e303b211bc0ef8221133e26bc05388ef04f6202440d8827140e0b24502419980ae016c07480d1140626ec03b86a9056e280409e85df09c61da42058a91092e215c7a98773134e196c330853505da28144d784d1133e05840cc8a0713861bfc40687eb0dce336a268c10b014e07d4514413d867e0d0419a89df133e04f44e142b781d2016c02b80d11406177c3b4863f0d96214c2c2890f204e0adc7a987af134e0fe418d89df0f32275c303870f094e252c3178637140a23242f981df115a26bc2318d3a88e7285c51684db0a8d11be2ef822b03b10ee63c087b2875717cc56842b78b0a18fc3658853204e2f9495f87ae856b020c1ad8473050e0ae214fc52d0a2615fc2f441d9824210447bf413d90ae0662074c05713f6034402d84e300ae03a409e8a0313c62cac2968513155e053415a84d51f16153c4cf8a011376269c2b8820710620fac33c413d81a2016c2718057140604f41de82570da6103c2708efd134e0c6c2e3820503b2280441886a109a107662e380750636138c02b891106d2270c4cf80a90aea33ac8db413d80ae0344501805b09c601dc354813d140220c419f857309a2170c2e389a7024210447bf81df0c3e24d46168c7f12b61cb433e867f053e151a09ec07700ae0344501805b09c61da431f86cb056e267c2c481d9134e0fac2e38205060a0dcc44f8935152e18744d78809105204f450243738d5201dc6168d811f59007603b8a1b0c3600747c24305864a0cc41dc42b780ae034450186cb0d5201dc02d8769040e15d419e82b70b86171c4d384111ece1ed4404883b0ee6187c5038935125e295c63f8a1f12ea1fac00b8f54856f15d47c48a1a84c3118453d40e981a2016c271876900ae03a44ef8a0313c6102c595852d0a2611bc557814d056a48cc4dd854f0f6a267c5008809107e15c43b986a3068209767c98a0681d3034402b89df140609844cf80e9077a095c36983651a6503a602b80d1140609844cf805b09c6066c4d385c701d228042b9840b0ed21aa436b89af05da097433389c3066a13444048825056e2812074c05700b6138c0cd89a700121b2c42a858906d60dcc8ba8bb9138603a45038a050446203c18289ae84c3015c0688a030816016c27187690aea09841de82570da60eac17684e1140226bc4d386a10dad09862ba805701a2280c205805b09c61da4354857d14020d042dd85c30b8e269c0908f7f04c2077c4e180a9210209ec40488190f66254c3ab45bb8aea015c0688a0300b613444048819104a281c50282c9134e080c7ae91b7002e24d452b88ee8afb15d4205805b0ed2015c3658a2310aa269c3dc85c704063d742cd91b7002e35fc49a89c314ae420226ac6d309a9138620780870242179c71344d58a26022c84d44d3824e179c208821d1efd11de1f5807324210b263b481210bce104416487b30cc2495c3c08477160d12ee29685130da23e2a0ccc40b0ed209741af8afd0332167c32d8bc886e70d8c70242c988223d9a15ac6cb04e714b42898aaf0b02153a0ecc1210102179c20881790f6a1ee40a38e28834316643f2419b881604842f382291efd05362968bba826304842f38f7e81d3102c1b5858924d6068454140d180b6138c02b80e90262277c068844313c603d40a6899f0106033c2c3858b134e172c03a81a906d22804416805701a205344cf813101d2277c02d84e301ea020c06785870b16269c22189e30b9601d40d4835b13860d3c4e3836914020c6c12b8769033607641398127135e117c5d341d9888e07645d389ae84e70e6c1cc83f506ee275c3bc827924990766223848b09e23724502419b86d228041a789c70e020d6c22189e30b16269c2e58587019e020c07a86a503be07ac0fb80ff136a26bc30485f30c6218d42cd819b07ea0ad44eb8d150ef21be46218837140d066e0938769158239a423a819b1c920e0a0d4c1050202077c11280a5135e042c5798c54829b015c271813101a2110c4f180e913be05344d38bb714021b3c2c281a9102e208c25541a980b6015c06880e913be138c098844313c605344d38bb714021b3c2c28625040203d42da81a90cca166c5288543138e21045038775094236420d4c6cf04ae3b9c5028807189a06a20a6c05700b6138c07a8257010e04842f0840d0afa05f436781df140220b41a185d681eb0f241f783d7134e16ec4eb40d18262138c02b81d9133e03444f1852d09a9034602b8273134e016c09881d9133e161c07489df13760fb435387690b960dcc0688809105a205c41185cf1402281c502859901ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c29089dd07a60c9415088c9185a2484481852f13e615cc57a8fb71d6626cc2e190f50cd914be2ca858909ae15bc4fc860f207e26ca290c5950012001c75683b50cda27cc26fc5731d6500662b9833f0d76171c1f5807700310e5e12180771f29059e5a28166813f01342188407013d08ce1e2823307850c0606786010a4109fe00480070a72165454690a30b5e44e2119c37d09bd06b61f5924a825f077c673412d86be325204fc00906ca1b2473c40538f1e4a1a026c4310012001c026828b00a61b1c29c87830d361bf42ca86d1134a03442978875081e26744f7870b0e32143c4e289f3065e1ab47ae89ed0cc63ae46b789c113ba202437281ac80a71654218899d009a002433680530ae2027c43a86c90dbd027e2ca8009000e15d42bb89ed13e6437c11989dc80a71bcc218866d0b2a26740048007009a027c09689ed00a621d4038850f13ba08cc4f98bb7134a10346568149025e2bb40bc81df021216d453b89c08467180414585390b2a2b3c11985851ff21c2c4fc89c519f6411c19589d501b2290c6c9412d886216540048007009a0a2c29c80d10e1a027c379866d0b2a267403886b10a1e17148b2820713b9027e37984310cda16544ce8009000e013414580d1080e027c4d2806d0df227b402988750d62143c2e5854d1236285c468888912b2180486f89f3025a1bdc4e0824901521b9419d827f072e03ac17182df1dfe1cbc3a6874f021202fc22386fd060246ec404839513ee271433286268df31654218804d0012001c145853901a21be4386c8750d9235648f085b10b66427c34d46f98cda165438689f30de61aac04f89a5133a080c2e4806d0df11c362ca8431013e26944ce82030cda1724036804d080e1bcc004800705162b3c565808b13c21ac437cc50f22c9027e37984310cda16544ce8009000e013429c80d1013e42e438889f313da2784355850f00e23aca379c59501a227ba36fcd5919bd198e207828b0d8e093c15f804f0cc51b4614586c70a721e0c34d8cad0292427a365c33924e91a1e1278baa872f0924433412d88f60d641278407072e089c096927f1f4e1dac4288503076e02dc179439788f60d6412784070a02142c428876b072e19de1db86f505e916d61458539049e0afc345911a8a4f1ac475a45218e16411a13fc54d12423b12119c789235501362ca8431133a002400389b9009a1e0c29c80d1046609fc5958aaf23c20144027869b0ad234e213fc595086227cc1a0806f0f060024003853901a227844f786b50aee090c13f89ed0ba6461c3318a8b136604cc0a489d5134a0f640f48fb10552004c625427f8b2a03444f7850f048615dc35a834100de10c40048001000e14e43388f5d134a05242ed920f1796183c4fc89b3103207c430f893514ae30b463f8fd518d623bc1518527014e245c4d688650b6a09fc1e989dc846714842ca8431133a002400389b9009a14e4068870b046627844f7917b134a1ad428780591eba27b4331c5d30c0234e2119c5390e1645ec02880590f06176c208920f16e205e43318bf90c1e08ca331c5950bb63d04482404d8b2a0344026866d13721acc35c86bd141227a4290c5950862034400485210cc50a5e386916e809b1654026866d1372165400480d10a4210c44ce89a513de19dc4f080530cc627b414b89f28cef090c1f8806d0b2a143c2e58f5d13da19dc4f98577068235ca33bc60100da002400385950e163fe42c289c5208e0c9c05f80d9055226cc46481e911422d3c75b801301cd19ce4378b9f12da1b843d488091429198e3858009000e14e42ca858115ee337c6f6854e80a710c45858009000e14e42ca80d10a4218042bf80530aa21a2c02785c0809b16544ce8595086219b402689f30012001c0a4853901a226e4037834113de1484121866313c215dc2878eb313da2bb430085c10ee61e243c789f913aa204c1ed8fd5055225b446587a112c24792293c06f000215dc28785270a8d19b62ca89f4809b10c454485950012001c29c80d113721c2c03789ef13c2143c121804d13ba2a1446488b9003a27b42c286011ff215bc4e280d91c1a26ca00ec33d07da17141038575003901362ca8455009a27b44d685c503fa4592335c7891ab919a630090388ccb10f41c18f450f81198e0a485390b2a2c0c0448a3f1a061584311c68f00b901363858409029214e4570847d043e36c4028804d0b6216bc34d90470e7a1ce42854397849e188c1cb42b582421034127835b056a0ae42ce8e248cc3042c90343938ece049c4794391872616ac1c8465d8bce10447dc465b8456320455c4633881204841c846238726121c09646058efe180c3ff45fd881e1b642ad452f8b2e022c557852f0db647822fdc6d90f7238a43da457d86d615f22fcc5bf1add175e23e92668b7711f483745b58292087c7a0455b849e156a2bec5911f6514d61b28b0e89c317c431844db82421794204915084df0c941378c2688eb03340ef861c88e716443a044318c82034631f805701a227fa12bc12720f906b610085770152095c3954019835a00646b942b7824e17cc11280b3243d09ee03b88c484af2d6c47741d98dde3a3a0e9c4750309064e08581f5032504f61ca85050862074c0c240e9824243e2068c05b09c6015c06880e9033204f414f89e2827b03a402d80d10332177c271876900ae) (q (ReplayFast.packedGroup 6 0x179c08d821d02ea304402c8bdb0c2917ee1b4808708321b642f38d01034617ec02c85ab175921fe20c88531ecd21ee0438acf0012033c2c48369020a39e40b788648f9711743e54867a5e618da3d9c6410516021c5678419094a1eca432c5371d55199e1b3841510aa3bf4333907690c310645a087308e87178408d8f770be608840ba874318dd1f862f0811b0be6088463785ad10a621343b6474b959a20ca3a1c14710a610721b6c52d0b060db2283c35711f510de19e874a85eb11cc67f874881af213c10f84850bee2d9c0d980b906c21bc428382f50e861f8421b868f05a2035c0c244c581b62c24262855d10fe4aaa42fc751204120ce1498b96900f087c7ba47f98136160c58182290e7605f482885a9117d1a668a18f5f0d311bce29b87190e2e45c4379479781121e5a3fbc78517a91fd620b85e71fa11f560418b108fa708a45f447b384ce0afa3d6c77d0e2a1eae30990428f3b0204114814707fa2fa23cbcb5f082619041458f608f27177c42b8417045a1e467bf85a518dd03262f0822d01910c1e1f383068f1b177c42b8417045a3f442d18c6e825b17841168009019e161c0408ef5025a03fc05e910309f61cea3c3c0cf010a2dd23bdc1df18451da6037824b021e0f9491646db8be631ba316c0870832179c36d8e8b0aae169c2d487b90c5a3dfa2b1c0090ac51d961e58f728ebf17c44248c6e8e9708fc1ef874a8eaf08fc3a5c06f1f211d1e2968e908e7f14b42898f8a8e7b0d245a8473b823608740be4739904e317a398c0830c7e0a2c398473581060d3c5be8ff114f20412399c23f0e491cc615f91f305811cae04182c117ba100c0ac46938b0e020c0678009083208ac3498f7701fe0d6c05e4729840a0f8454c4725867e49f238ec5df0eb217c431e85ad044a04aa386d037148119be1748ab902fa0bbe0a3841c85d316a42d5811b017a0ba4177866e8d6f033c2f0822b010240d420e8be91efe01642d286310c0e1e547f441778d6e01d42e581768df3020c06790350df10346004800716ee2a3406846399da6098c176458d80e60fc415440d18862160c0048007019e14dc00c859701a22dd411785dd0b1a0d7c07f85a70b42098c05e863909f60bb237cc2b5081a04841b282290a6a3dfc05e859d0b3211f41ca8501220e06ca379c6150add1b7e004858315891b46218828b0012034429b85210032033c2c38083029a017428f86c70ec2331c2ef830104ae056405e8ff28d27033c2c388a68ccb0bbc37b443d887a1f8a331c5e702622b3420891c304221852237c1210102033c38585370ade11bc55c822b0c0e051c02c8c8101fe43541b1869b017a1cec2f991988c530d8c2f18749041620ec30a45e386c6178a313c8470df514761b5822f1bb22164649851d0df516d614987851fd116be1b186f10e8906b635781ac88671d842078e3f10aa0d9c3be8fd11dbe16bc2cc859f08fe299c21983948b5f11fc42785028ac7356429cc57f1589077609381dc8a5f0cf41f68f908a43177c3b08411024204c47e8862d0c5216b428f86c5237104c62088130871f1dcc34d43838b3a48fa0eec76703b90c061fc8f7c8393122c0dc81c923d508ce378874683ab11f485e817f05d242341c141538ec2177c065c40b10ae3f42064c8510be231ba04fc0d9192101361ae86fa803310c40048595000e14e4026801913720a2c63180cb019226940ea89f3013e0c043368783081e1b1c73c869b06360d3c37e8153178626cc4ee89c513aa27e40f5849f07aa3cca0a9c28b0f0614e4363869b081e054c716838f04650c0604f8595086203244d28009000e013400c89b918c6032c1458539019e09fc4f089b313ba43a402e80750b9607ac1f789d50266126c6ca816a813f1bcc2ca843103aa27cc06489a50012001c02680191372318c0658365080e3f2404f8e790cda21d434e80750b96143c5bb89b313da07b42b98a1a846708cc3fc8ecc83ab16542188009000e013400c89b918c61624067918a819310c40048007009a165400c89b918c60a2c29c8149019e017200cc595009a10c400480070a7203444f780cf04fe278435a8521134a00644f68587060218044f98b2d208e271437e871513f203244ee83eb2496206c25081d5118103262ca8431009a00644f685870012001c0678601208e1c544fc830113e614e459689c506521a4434986fd01a227bc29089a504fe278435a807704863b2c33683f10b96204c62182a90eee23044ea8a1f02a60fcc1e2848f0fdd00662ca8431009a03444f78521134a09fc4f086b50a1e01dc12180090002001c06780e10a72185c2e3852f13ba4a2c1f58019143627cc2b8870b09ae15bc4fc860f103a26cc81584a3126a24bc6168c7f15660aa46b881c3064a245c44180c88a5f10c4026859504fe278406889ef0a4226942e386b50a1e01dc00480070a5e27cc2b9807f143631fc0f68935136618642b1881913f114be218804d0b2a09fc4f080d113de14844d285c70d6a01dc0048007019e14e42c4870b09ae15bc4fc860f136607b4981866d20ba0fc440a893314be21b45738e4b02d61ea44d681370e9e088c23e89d513ee0fcc4a745218012001c06785950a7202040a4805d0d2614844f68587207514860048007019e020429c814900ba1a4c13485951cc2271459389d504fe278435a850f00ee) (ReplayFast.packedGroup 6 0x1aac3a9824b0c82001c07189bb07ce05844d38089160605a44cf834105522324461825d115a30344fd84430192281c50288131b4909761a08595105615e47ea89350c3e07c40fe819d936a3e344d741698012001c044838500aa165406782290b061d8c82881050a1a336418d83070dca270a0b0c3e70d561d4c1258009000e14dc1c280550b2a043c0b089fb0afe17740b4899f06820aa41c588c9118623044658377115a2a7c50f897108860e34503844710261e843b9877713ae0a4c0ce8551009e0f1c24784bd0ede1c0c4e3419d8b2a14342d485a11b7a02940538a8f135d05a6004857f000e033c0428787045e1d8c18d80ff0a1a23320b0c10f07ce1aac3a98385001201542ca8007105617247ce89891a821f2c4d7899f0ae20c6c11180cf010a0412071c00900aa16544fe86ab000e190429b828b01161b242b187971ec22b144fd89a7079215c441585c91a8101ee1c2800900aa1654501871f0c7e27fc34f80e3077a08fc1f3807b134e058436e89e302d227ec576830d13be0cfc90a882d119625c41d4899f0aee1de4569819d135e19ec29a825d0f410ea600380550102033c2c3822b01fe19bc082430d870a002402a8595047e0f9c0b489fb0d3e001c09680c9133e28141a08577103e1d4415488cb12c225c45b641698b8a1a120b0c63f13fe1a7c004800706da0224581852d133e197c1a085710aba15fc15489fb1192232c415893712c20c34396861f13be1c040f8892880f70f9c11f8385001201542ca863f13fe001c087816113be0cfc90a882d1192230446588a1143e25c47898a070a26278c2e5807b075242840b48801133e077c0f589fb0266275c067903d1369144e004838500aa165431f89ff02c2277c19f823f242a230450f8f13140e30b4481810f07ce1a7c00385130d021d8c4cf82011312478c4fd92ff14091d8e296808517151a062e18b0b12c627ea0b0c10f07ce08fc1c2800900aa165431f89ff0d3e05844cf834113120aa44fd88c91182232c49088ad143e25c47898a070886278c2e5857712d6464c34091fc888721141c2800900aa16542bf85dd25fe4b148818a0503be26bc2348d3a82c3165431f89ff0886278c2e58975140e1a140b089fa8d0b1a7c41585731aa6186434287fa8887002400380cf0b2a18fc4ff8513010a14b42c185510b862c2c4ba89fb140e20ac7ce9073135e3adc0b4822303da04cc4da84c721f9038e1c2800900aa165431f89ff000e038c4d380870e8e278c22189df105a0f8c3b189fb15da09e44cf83430ef226bc08d8f7704422aec0ba8401136a04cc4eb81ef09360704554888c84bb1a7c3a88a050f3e20dc12e477988b607ec5d3427987c620b40048007010e0e1402a85950c7e27fc06782530b0e08ac61180ff020a275c1ad834f0ef2270c05e89c708b2046c24c8279157204cc6a54763905a1a7c2b985c523be1862129c82d070a002402a8595000e1d1c4f180870c7e27fc34f831b06720cb44e189c704a6283c5d889fb080215cc2e28e6d13ad110e2ca8009000e1d1c4f180870c7e27fc34f841300b228444cf89c70aee0cbc3808f6d140e110c4fd8aed045a21143c844439056171416ccb330c31038e1c2800900aa165431f89ff000e043c1f480e3133e26244fd844313c6172c5db857713be25ac4ba8a07108a0a0c4e3832f0e02134416c89af103e17cc1138a0518de1d8c242859f1e6e02e454742838506036c38d49758d3e1bfc409854492d70e1400480550b2a267c5db89df0aee172c1f4810f0e9a1d4450288510be23cdc4e180b9067628c426881df135e31bc2cf8b6681c70fa40878385001201542ca863f13fe1a7c0038083019e038c4ef882d0daa278c2e590a113f6161c0d4831b06b60d3c4e189c708b21c043ea89af044a15142f98a0712ca28143a88dce92cb181c41b86348fab07dc5d340e38012001c067808307d20e1402a85950c7e27fc34f836516ee1f544fd89d7105617247ce8e6d135e15c4071405986ca021c02c471b8e3639ea36ac6d50a5a160c15a495596c205a2439c6e30eaa21ca4a9c6c7051610647a6495190923f9447d85b508351af625e8c1e803b1af400e45278a1e149a1c3c3ed070d253e3548a2e8dbf09b476845fb848a48aa03cc33d00f101f603e90088a7316542fd451d8c7e14720e4c5f70391027604e86de872f14ac29c42758d6a0e5a03dc07b04e900c619b803084730cc411c487f8d5e492a3e5c6b314fd1c362c28d648a5314a480846d98db221fa369c8230f95199e3698666856b022c386409981320ad205dc5c5017521f60a8887c8fb716143ed494b907e3d424a4c6091cb525161a38d30918b0f5470444dd8d7e137229ac5e11189136e04c85348137026c26d475f8bbe1d7a0ecc59103b124762c48b369223162474d490f8b0a2f922dec0930b7924160588dba91ff1afc8e148fb8bbe459a479c0b3228923c62fb8f9691d3023c7f048e5a3f21cca23cc4790309237e3578c1891bb08a420b8f7e919b02946de42f590a60bd2443c887020101662098e7300b21f4a34cc28b082a1a62228c5e708a123162f9822118dd22fe42685f1246d22f65278c9a877310141dc48a7880a3f0244bc1a31c06224e4208794910f088c05e851709fa2442285c8530bbe1eba178c367082a21546c590770a160bc413348838102))) (q (ReplayFast.packedGroup 6 0x18fc3ae89ff0d4206544cf83430aee080426889af0be606f4637820f136a23144eb825d137602844858c57086e253c4648133002e271c49080db051a325c2a3425d95622d0412e41bd901206f212ec7b918de100c10789d7118a26d20dec849107a28147bc8a06832b2ac41c2800900aa165400380cf0b0e065419f832d1376271c5a08734832b0e1400480550b2a18fc4ff83e1059226bc0fb845b073620243ea40e3870a002402a8595009e277c03c800716562abc296814d133e0d0c07189a7097602247c5864113fa155c2d485710afe15844fd90351062081c4db89d70c92297c1e589af120e30440b4caf51369038e1c2800900aa165402789df000e01e40a6899f068614b45578b2b02be0f8407189fb053e15fc32089fd0bd20ad4125850d1376237c4a88a0481c708041f0810f06860024003852d070a01542ca88310af2249468d8779126a24cc52f848f135e295c436890701e203bc0b184f123c602940de8133088e112450289b513b617dc0bf8195036e15742d4854e809f01e41c2800900aa1654003804f133e038c4f1857702d2269c3c98f8113f626bc08880a703fa348445588af14ae297c477861f06820cbc40c89bb138e0a0c5034169870a002402a859501c6278c027899f00f2001c087816913f62ac442b817b135e07d405384d11a420c6c1a088ab13762d0473b84151dfa27f411b850f10dd05ee11386da82d3043c1c2800900aa165400382030b8e358c499892f10da287c54c816507920f941e781331376275c14387f717aa27fc3b98781140e1bfc8ff40e3870a002402a8595009e267c03c800716562abc29680e3134e12ec04487971f161e4c20b8f8113fa155c4dd85a713f648cc4d78571068220240fe864881c70024003852d00f22abc595838500aa1654027899f01c627ec14f857f13fa17a488282b50a1a26bc4dd80a70ed1038e03c8aaf16560e1400480550b2a013c4cf80070af2080c071864113fa092c07c89bb06820f947d880170152029c46f89c3135e28142408759109617dc3f287af0dc21df43578f051032281a07cc08b0d31038e1018579070a002402a8595000e18fc3ae84d513fe0ef411f86a306820f941548757119202a40538937138626bc30f8809104a28142fb8f36809f01e41c2800900aa1654003814d13c6013c32089fd04961ab428780e313f615cc03e89a70bce020411484171f0223740bd89af0b5605043fa89b51012212c0f38a050c3e24dc43940e38b2a2ac42c3822f15b618f45038a050dc61d54406886a80fb15cc2e38a1b0a9a07b463f89b5126a186440488190f5a281a027c385001201542ca800700f205344f1863f13fe1a8403d83bd047e013c4d385e701021e7409684171f0223743e989d713f626bc08481411f8e26d446481e7115a062c05280ad23b2270a027c009070a01542ca863f13fe01ec1de823f0eba043c1f2804f13f62ac442b8587045e2b6c881863d0c6e281c4d78a050c121bfc234880d136a078469d88ab114a30b450f86830fd5013e35085950012001c2b985c70dae26bc0278373055224d446488cb1bfa18644908961140a20242a584850bee1f9433e80f8809f088c067831b06520cd44e389c301663b4c081804f00a215742af8aff0d7a2b744da89d7091e306a03dc5950c7e27fc3508009000e01645bb808306ca105484e89a713f628444e185c70ae6271c36b83230e0226bc1118ae505b2202441292691fb2281203cc385001201542ca8007140601ec32089fd04961d4c355807913c6143c26f89fb01c6277c41683e302d2267c5db83430aee1de44d39275182a26bc57689c30dc617cc08d82210a6a28147bf8837091a281c0dc80a504ba26ec20e873300fa051c46581ef12c226d46a38949138d09761a185951576308c4da89d703de1ddc7b94169870a002402a85951406277c41686ab13c6143c26f89fb000e1c7c2c3816913761b7419f86b70f96172c4d34169870a002402a85950d56143c26f89fb0b0e001c06787530a6e0a2c041805d026605a44d3822b01fe0414052831b06b6270c372824682d30f8c08785cb12a9038e1c2800900aa1654501807b13fa1aac03c89e30a1e137c4fd87530496001c071899f0aee05a44d380c904ba28144dd881f0dc60f9c1a08f0482d30fa40b4425d8b2a021c20980c9045a2bb44038f7f140a26bc08486e3014e2e7a0b4c577070a002402a85950d56143c26f89fb0ea6092c003810f0b96065c94192450a9a07a44e189af123624844da84810be624f443980d90c123b743708a05212e16747f540e3870a002402a85950d56143c26f89fb0ea6092c0038b770b0e04b411789bb134e4b142e58a07102632bc3e5896d18fe250c391807e80f30e1400480550b2a280c03d89fd0d561d4c1258641000e038c4ef882d07c605844dd8265067e1ccc47287cb1192232c61689af0b8624dc4b889031c621dcc0b4899f19ca27ec03c89a70112046c1108f7705de05d203cc009070a01542ca89bb1406277c1f1815f021e080420f838b00f213bc1bb839f0266123c1e089d682d3165404285830ec614342d485a70b420c1c46f86e10dca28144e180b3091a310417d81b71d521f8a0b0c009000e14dc145808b0d92158c04e8ac513f6267c2b8855f136e1a6c499877324f1038e1c2800900aa1654501807b13fa) (q (ReplayFast.packedGroup 6 0x228c606897105f619d450342fb8b0a1c3c42084a70e82281437086d285df16148f780cf01060da40d442c9870a002402a8595033a277c0878007105e1724102861d126621b43948eb7085a278a0cec007070a002402a85951402043c8f7819d137601cc35382c913f616148af8511048a271c4f1899f0c22172c46488a11d6e077c0fa81e9135e36144da42c9870a002402a8595033a26ec3538073047e001c50085c9051a281c14f899f040613dc4be89e30a7641ca14fc58906d645d2146c6a70eea205413fc7a70a8a25b433f8ff6833b001c1c2800900aa165450091ef0ffa06ac1b3819d140a278c4cf87510b961a9413c89fb0b0a2164487905b140e202c2b24279904215d46a0426795ee02142c7859b22750976361921884a72bdc2c08748848b21642c2836b045e416c43385690b32394a0cec3670106033c2c48887176905263a9870b04061e8c40487490ae216040cb807a828f1e0c2ca85db19f238ac3da405b810e10040d182bf06ba099a02cc3810785013e04383672009002e054824508b20cdc1714007870a0024006804f000e267c03889e300120e1402c86430016001c027899f00da038c03781990832017c5a091ef0c820a2c7b0895306362abc2988e8b158a165c31685a70ac227ec4ef8ee3206a081c3b9877d13ae1d945034059870a0164003804f133e01bc038800b0012051c02a805b0c7e27f202dd1ef0c8213544f3404f870a002400683850016001c027805b00ee066202dd1ef029a278a027c04f070a47bc0058059001221844ff404f870a001c07180730332001c1c2805900b5003e3ac884b0fe9002e1c28009001a0e14003805f00b2002c4cf807100de01b4071800f0c8619040cc91ef001201ec3cb839714061d4c35589fb13be20ac1f18160801f051c00789e70c7e2792007d1ef001201543a389fc80170e14004800b001b165402a400b8b2e0e140a48007009e066403980e300ee1abc321864123de0034007805f019e14dc81a807b16061d8c89d85a90b4e168434790d1033a280c4eb89b513f61d4c1f3882b0016277c20e849b0e762a844d7400b8b0647bc0678643000e003c005801100be1c7c00482291dea1fe407f831b06be13ec27a866513861f943728e2108ce28120ced1ef045604b420e8f7e8333002402a85951375052602c8007009e051c039814900ee066431f89e504fe27f20ccd1ef0c820db44f34149935618fc4d44147937a18fc4df404fa3de0164003801100be0e14067805b009e190c320828b0a6e219481a812b21a204cc0a486ad140626d44eb875307a2051c4ef882d093606643d485c50a8227ec365822b0b0e270c1ad81048333001c007801100be25b44b78967128622e454f86e5038247b44e181df186e26ba0a3c0cf06ca2ddc77a89fb0ae217144158d40809f0e14003805900b647bc067805f009e18fc432814913f9013e02c804f13fd016e8f7805b0c82038c03a812b8a6e027403d40e3801201542ca89a680f721d44f1405b8c7e016c27189ab00ea1b544f340598ce21904338804f000e138c03c80590332053403d892d077901ee02d84e3000e01e402c8199029a19c402789e300ea01ec4d389df0d2609744fd40798ce2013c03c899f00de0ef203cc4e300b619c4027899f00da01c44d3874713c501662718671009e001c02c83bd00e601dc4d3836d13c50166271805b0ce2013c00380110daa278c03a89a700b2277c1f1825312d227ec5768278809f015c320401583ea3e42003c38500120154003859500f2013c4ef80e313c604ac4d385e7032a00544fd814713760f7c35d87331192230c61688ad181a240c0ce899f050626bc08d82210a6a3dfc3af8809107a10145028a0713ae117424e84e8850704440fd8d20833b179c2ca808104561d7c6128a0513ae209c22e87c909d21b9c24c89c30e7a271a0a3c385001201542ca8007010e10643498f77133e26bc08880a703f628a200ac385001201542ca8079009e277c09589a7032a179c07189e3000e20c42b9819d133e081c4db8935125e295c6168ab311de005405389af0236051c4dd86bb0e49051e0438bad182204cc0a389b50382126c4eb419d870a002402a859501c6278c2b9804f13be20c403c812b134e179c003808104ba26ec11f86bb0e4a232449b861f03e607fc0ce425d8012001c040857310620e1402a8595032a179c5a0886108322b1c4ff8641155a1cec4e386a1138626bc380845903fe1cb46148d3a832b0024003833f06860cb44dd899f138e2d0420c8ac682570e1400480550b2a038c4f1804f13be01e4003815f021e0f8485089fb1562065432089fd0a3e14dc12586ad0a1e06f412e89bb10fe237c4648a05169e1d6442485f10ebe16b47e881df0256106c62b8225052604cc4cf80a100ba15dc7b1425d870a002402a859500f2013c4ef815f021e0f8407189e3214227ec0ca8641037a27f428786ad0496147c0038b410506267c2bb84d1135e17cc1468a050eb2212412e428d8dc61ce2143c5950e9a1d6460a86e314090a0e14585370b2a0e1400480cf0b0e020c398805d0e3a100c3958a0502b20d6c37187551fe6270c0528246837b0024003853706360cfc1a1832d1376267c4e38b410516161c39591c0832b01e41c2800900aa165402789df021e0f8407189e3214227ec558815f000e) (ReplayFast.packedGroup 6 0x26bc5028111014e11a4431819081af00244cf863f13fa143c358870b23de17148b2827903fa281406b89ae80f3280c0038a01070a002402a800b23de27fc320807913f61614576811913be173c072899f023626ec485833d11861de460689af0a6a213470d8a04823700240038a010b0a47bc1c2805503b2278c35286cf0c4a1de44d7811b0a6a2aec4268841136a281450381ef0ea229ba072c5850102033c072822b19dd04660048007140216141c2805523de0ed411688590192457c0bd899f258a28144e389af140e202c3828111014e11a40c887750fd62644457407993fe280c8f78009070a01540038a0103b2278c35285c50232277c41781a3133e01e42ba823a8347280c00489df105e47bc1c28055000e28040ec89e30b8a1a9404080cf0b12068c4dd823f00ee09fc50381ab0c3a402c0ef89b50282184c5f481db09b210720d5c935126630b4573868319a1068e04086cf06d2068c08289d703be2bba08cca0323de00241c28055000e28040ec89e30b8a27fc35283b5133e01e40d58575137608fc1468a07023209ec1b981fd12da26bc42f8b4d140904663878843133e47bc18d8119064e45d426289c683b31b3439f41ab83561ff44f18a050d4a17143a882788333162406780810e160a441ab900f0a0e0a5c1738312822b0ba4608410f8b0a1c2c29b863f0d860a2c34d805b112e1e541ae860710824b3c68940d78236035a07cc08916062ef2072c5850102033c11587432095002e1c28009001a002a00fc3850331002e07291ef000e0e1400480551402269c566810f001618fc29b870b1066275c00f89fb10a61614558809f0e921d044da819713be231402f80750aae278a00fd1ef0012002c29b80e5000e2804566870b1066275c31f89fd0496269c087838500aa007c4ef820501f226ec20d8073118a26d408a899f067a0674503877d10763d6447f419d893a20746c884ef0ee6240c34d8c2d1de104568f780d9040a001c500814d0b12278c2b785c71532184c4518a0714be207430e40f9840a47bc0048537000e2804385883313ae0e1402a828b0d361dcc3be8a07093a20743f6898f114224dc394861f13c615c415a401f8c7e27f4125800714021c2c0878acd01f226ec0398e55133e007c2c089e30d6a171c27b401f90aa47bc29b870b1066275c31f89fd022a1d244e3831b06c209ac4e180a904ea007c4f1850d12e503e60038a0110aa1c2c31f8acd23de0e14004828b01f20bc412e89e303be15c42e38e511531002e4d3810f01ca001c5008acd070a002402a91ef13fe19043ae827313c601d40ce89bb0d5208e44fd88531562409c2858773048a277c20d8781140e07644cf890b1192230c45688d1050626bc2f985430dc21bbc00589c283b3214c0ec89111386271c23b84a10e0a230450f87f2848b16144298115048a44144e3899f135e18440fa8c2b1a4108e64ff91ef000e28045668009070a0154320827313c606744dd86a90b8e13dc4cf823913be1ca4102889f114630b452f826f0c3a271c40489108473001c5008589159a21541b5829f1daa04545dc88e7140e1b844e38a051386203c233831d0f920dcc4bf419da3de001c5008acd00120e1402a864104e6278c3ae866713be06744fd88530b0a2ac4813850b0a2e422c20187991386271c4eb870f121e181c22c874106d218dc370899f03be22f4005419d800e28042e38729040a228c52f861d0c36358c40488290ae2267c6ea86ed1409065e1b086fb0c7a13e447d41498bee3dea072c38523de001c004805501c616540878a031402067431f85370e1627f4125875301ca277c0a489fb0b0a027c4da81eb032e26ec3598073118a275c149823913c6172c2878eb7190a320c16a889f08ba11241bd894311c624e437542398b2a47bc29b800714021c2c2c2809f136a18fc4fe8af71616099c164869b0b9e267c4208773067a36fc50341978c7e27f43a9800714021c2c8f785370d860a2c2b1869b13c61dcc2e586b100ea47c43d24149a3de002429b8007070a01542ca8a01021e20bc2e482050c3a24cc43687291d6e25f44f189bb00be160456240e5870a002402a8595033a18fc4fe87530496001c500870b23de14dc087814913f6161442c809f04ba26d44dd86b300e608e44cf81e90592278c2e5850f032e25f4539889f01ca3192164c58515ee2c2c12987411d060c6c370850d060d08e62ca863f13fa47bc29b80cf04ce37646fc89e30dc202942878b9e82930e1400480550b2a067431f89fd0496001c500870b0c2e17240a489bb04ca1acc0398239133e080c27b897d13c6227c4518c2d14be0aa430e831b1012094a11cc0730b2a18fc4fe86b30ea6092c0038a010e1647bc29b810f019e16241b5826713c6143c49186730d1e02943798ec9150626bc0ef85fb1c96270c32c86e1161905261c2800900aa165431f89fd000e280438591ef0a6e1b0c14583670d361dcc0a4899f019e16240418731176a13f412e419d800e0e1400480550b2a28048f789ff0c8206744ef82c913f614444f185cb0d4a01d417d89bb047e09fc503890f04720c6c4cf83730402486a13fc775102e09fa11cc595000e28048f7851113c601d42e58585021e243c18d836306e6270c44f823918aa3adc3a889af03be28142f9896485f7001c50086cf05de267c100897d1136)))) (q (q (ReplayFast.packedGroup 6 0x2c4ff801f13f608ec4d781fd018a269c12584d1101220ac40c807b14062a8c50340c58af2002c4ff91ef0516001c4e789eb0a6e021c86889b5018a3964442888f1566297c0df918902661974501423b803e27ec00389cf080e016c50091ef13d6049c11d824b134e087c043880704cb16640dc424b8af201b41018ceb124908ee00389cf13d6202441288f11409007e02d8a01001627fc00389cf23de27ac29b84970ac6269c00f89e280af001c4e78407001627fc8f7828b0c7e267c02d8a0113fa092c11d85030a0209944e18eeb00ae093c684805f0116269c860869d13c6280c28784d109be26bc11389fa84cb077c404805b1402002c4ff863f13fa1b940548265140a35544d78227043e27ec4d385790c3e01b467542659012016c500800b13fe18fc4fe8851109627ec50185790c3e1aac59a424b80b6280400589ff0c7e001c4e791ef13fa111c23e847b08fe26bc4e18a05014e092437282e311ae236445689830326393c4d38953140508ee00389cf080e002c4ff91ef0516002431f89eb133e016c50089fd04763bac16080b90d3a1b1c5af8a0313c601c428784df13f6125c4d3801f89a2007c4d7423b800e273c2038009001627fc31f91ef13d6267c02d8a0113fa022c04389e3134e143c26886ad1eba26bc4fd81271f6a16ec05c8851049e19dc93f405b9402002c4ff8007139e47bc4f5831b00b6267c1a0833b065e26ec4e189c7080e3bac23d824f0e323a1c1c883b719c1016e18d8a0123de002c4ff8007139e27ac29b8009019e08ec502824b135e11f4111826513760a2c37c840700b6020c5bb85d70a021b1c02e885b0982131c0ac4265800e273c4f5812723de002c4ff80cf06360ca419a89c713861c648b88b09030a23ca125c00b13fe18fc4fe86e323de033c18d824b13760ca419a89c713860a4438c871716122b741898a0713b6123c162880d08ae109447a87c88497002c4ff8007139e47bc4f5800904d508ee8f7800b13fe001c4e789eb019e2804004823b135e092c13289bb04d70a2c37c840700b62ddc09589a70d3a27ec2b986d684cb001c4e7847f13d61d9c18d91ef001627fc1948335138e270c14887190e2e2c2418987c10fbe1f742d282e51f49092e00589ff0c7e001c4e791ef13d627f4004884b10a2280c4fd86ab047209164d386f9013626ec4f18077047f143c26f4239801627fc8f78f9d04720fc42b9812b137508ee00389cf08fe27ac3b391ef001627fc067831b140218fc09385f7044606cc0dc80b30dee270c84b87e3066a0c8c21c84411376271c145830e8473002c4ff863f13fa1aac8f786d71f3a04ac1f889ba81af1df441f80d683b30fe43d841ab881e043a0d1cab1029106663b088550fe906463b08acd0bce460a0bbc74f240905263b08acd0601046e3b0830082331d84486411586622fac66441118ec2103c813410f85161552072c7670bce10444238fd081c71acc1f8874f10422f3c54b40d7881e2d043d84079a45e0aa202dc36501060b0202bc0871dd5013e2e5850f00ea1aac41681770c9a2b5a00ac073014e005200fc1271f6900363728f048017001c338863b0862274402b89ce800f47bc00383850012002c02a85951402013c320800d0a6e1c2c5018acd1066275c1e783cd01c61ecc00f404f800e0e1400480550b2a280400583c923de18fc4ff805b134e013c5018acd0eba288c2f38f6713be1ed441d83df0f320ef43bd8114809f0e1400480550b2a016c4d38007140247bc1f183e707a2277c1de804f13ad016e1c2800900aa16540038a0123de0f841f283e913be0ef43338a02801b190400591ef070a00241f483e307ce0f44071801f0d860a2c388805b13a5002e1c28009001a002c8f78007070a002402a8a0100f22b34087863f0a6e1ecc4fe80f91376092c28f89e300ee143c35a811113be035c4cf833d055223244568937169e0a0c4d787e113f615d410389b71102202441489c3140a1bc43ac814881af001c500870b23de14dc41989d70c7e27f4125838500120204067858901ca066406b856f13f6271c4418cb903fe26ba088c00714020e14004805523de1e4c7c083b513f626bc4cf8111014e07f47b7410f800e280403c8acd070a002402a800b13fe190451189df021e267c08c89fb10a61b6429a89bb135e242c615828282330024005838500aa01e40038a01159a27fc3208a2313be043c4cf91ef0976278c3ae8575040e04544dd86a90cf210dc40488290152029c50289c3135e1bb40a441158eba179c043841908a212947718f6720d628144e18773101220ec4e3845d09da281a087d1ef0976278c0038a011446179c1c280090a720204067858901ca26ec4fd823f00ee0c1490a8c2d1206035c08784f1103a20a4255410fa3de020400481df03e607fc08280ff136a04544d740d788b2116c4e1901b135d01e60038a01070a002402a800b23de280c03c863f0a6e27f407c87530a3e278c358850f01ae277c08c899f00e2046c4fd858515da043c3f085cf137626bc19e8778823715d475141198c7e27f43a991ef000e28041c280090102162443d80e5137627ec03b85c5105e3a743e5896f064a24dc23a89c681af01e431f89fd23de002c0038a01001214dc07c89e30a1e147c501875304960e1402a8711076a09944dd899f00ee035c4fd87e10192) (q (ReplayFast.packedGroup 6 0x47bc4f58009002e277c29b89a7024203e428f89e3003626bc05e845f015a007c4cf833700e207ec7f688ab14ae235407882e30aea1ba44fd8a0515da015e3b3907e803f47bc00589ff000e273c29b80f913c6005c4ef80cf0b123414040891d206a26ec07f89c713ae01dc0ef8cb88037002c4ff863f13fa00048f78007139e27ac29b89a701f2278c28782490012005c4ef81870036267c06785891a0a020410e84d308de26ec07f8a0313f60fb419886b500ee02942e282a91b7a232408989211122244c6b8401ba3de002c4ff8007139e27ac29b80f913c6002431f851f13fa092400b89df00e202a400d8a030262046407281df13f628142ba86e904c1006e038800b13fe18fc4fe850f000e273c8f789eb002e277c29b86b1003626ec145840d010e43447bb89b513f607bc2e291648037002c4ff863f13fa1ac42878249000e273c4f5801713be2a1400e88c313f605dc576805a802f002c4ff863f000e273c8f789eb0a6e27f40048017003e27ec00d89a7024210240cc8711076a03e450189bb133e278c358806f0aea143c2e28a1b03be07f40f88f7f135e26d42cc859d018a02e485e401b803e27ec8f7800b13fe001c4e780170e1618fc4fe801b13c601d428785c700ae280c3588f5d133e16245f3836b137601e406889af01c62814427823281a3088c2f14079801627fc31f8007139e47bc4f580571406005c00489fd0036278c287801f13f61ac47ae899f17ce26ec1f8824306d61624067815f0bde171c03a851f0e16270c6a7868f0de6271c18e858d00f2230c4d7817700b707745024057801627fc31f89fd0036278c287801f13f647bc00389cf13d6005c3858acd1caa267c7ae86b5137617f4219401b802e002c4ff8007139e27ac2c0801b1406102c42a86948037002c4ff863f13fa27ac8f78537002e160436082b51376090c00f89fb04ce267c10185c90d660fc402d831b06c2163402b88c900363f2a02dc00b13fe18fc4fe89eb23de14dc00b85810d820ad44dd86b30e161d243a28809109e1b84502874f0051015e00389cf13d6002c4ff863f13fa47bc29b80170b021b0415a89bb04860024133899f00da0fc400f89fb0b92491c4d781270d66080c1c189c30172098c0da82ed1192230c1f988a102ee275c0b58a05026e17dc85e89b4803f47bc00589ff000e273c4f580170e1618fc29b89fd0b0a125c0a9885904ba269c50189bb04861acc1f8801f00f6099c1298b0b133e0c6c1b0817b1d06270c4d7850d015246fa00fd1ef000e273c4f58497134e002c4ff863f02a6280c00b88590e16161412e89bb07e201cc4fe82430a6e027c004853d0a1e172c00f899f0142491c4d7812708fa089c2f9817b03662a3c31a859d027a02e42b583f306c205643118748803f47bc00389cf13d6125c4d3800b13fe18fc0a98a03002e2164385858504ba26ec1f8807313fa1acc1218537013e26d4067836b0a3a15f4117810507e64b144eb8a07096204dc3bb8d991016281437889c301f62fcc4e34017801627fc31f8007139e47bc4f5853713fa280402d8017003e015c4fd8587025a2ddc0a9822f01a24b144d389bb1406278c36e8a0704861abc03983f10b96163475f88cb0c9a25844b887270f4e1bf43818773138e0a4434d4057802e280400589ff0c7e001c4e791ef13d627f4004805714061aac122800b13fe18fc4fe8a01000e273c8f789eb00ae280c355801f002e033c02d8009047217244d7822301ae01ec0958583010a26ec7698105048601cc1f886f71d7e1d343a78639140a13ec47840d78d5601d411f4057802e280400589ff0c7e001c4e791ef13d627f40a6819b13c6269c03a850f0d5a01f200fc0171402002c4ff863f000e273c8f789eb13fa007c4fd882b1032280c5038761029a066c06b89e3134e26ec03a850f0d7601f200fc0171402002c4ff8007139e27ac2c38153045e280c9628813140d005e02d8a01001627fc31f8007139e27ac4fe899f003e26ec12186af00ae269c00b89fb02a6280c2c688c911862484606823b140a09ac4098a0725fe278c2bb850f0b9601fa135c007139e002c4ff863f13fa47bc4f58a01002e27ec0a98a0300ae269c02d801f13761abc121858d1186303411d8a0508fe1d9c2f888510fca1b844658961119222b44cf85370e5e1c9c2b885770dfa01ec04f8b0b136a05ec0f48d23135d08ee371874f1d8d075600589ff0c7e001c4e789eb13fa1d343b38a050dc6064e40f8de0818b11f409381b305da07541ca401780ae269c00589ff0c7e001c4e789eb133e007c4dd806f140227f4357805b0af2080c4458a030ec2102c062893514ae256c078893b002e28147ae884b246601ea062c579124a46dc40485c31fa1015e00589ff0c7e001c4e791ef13d6267c00f89bb00de28044fe86af00b6125c4fd857900ae26bc0fe80c5014e3a82062c00b13fe18fc00389cf23de27ac4cf849713f628044fe801f13761abc0378057135e07f42bc805b12c2297c49d9189140a003c5014057a3de001c4e789eb092e27ec2048121001627fc31f89fd1f02087c5018f7f0bca08fc4f1401f8012002c4ff863f000e273c8f789eb133e016c50089fd00ae0d341ac89c70dee270c05c82490dca02a400f844708fa0b8c4d788d7115a34ec0c981fd134e125c4fd401f800e273c203805b1402) (ReplayFast.packedGroup 6 0x4c00b89df159a198c31489a7135e081408580791a75014600589ff0c7e27f4121801d13f6005c4ef8207067a01bc0368a03159a0142036c82f0d660fb4540405180de002c4ff863f23de005c4ef833d13f6081c4fe8243003a1c2c29b883313ae0f4c65c819d138e281c3be918c803b27ec8f7800b13fe1c2c00b89df0a6e0074502882908c626bc00f899f00b626ec02883ed07a6280c3a589d680b7004c00589ff0c7e001c4e791ef13fa0a2c36185fd0d0e280c045808713c6269c28786b11eb9014600589ff0c7e47bc00b89df040e20a4385853713fa090c19e806f00b618744db85710aea01ec07c86c100a2269a02dc935126230b460682a90c8a191c3e24051801627fc31f89fd048647bc00b89df0a6e170c2e4855714060144419869b13ae1df40ce8a06803f004c00589ff0c7e47bc4f5801713be14dc4fe8001019e162413383630166178c4f1810103be082c10e850f00be020c4da89a713760fac2e382430d6a187449a8933185a31fc43682a9054a35c40b58325122e04dc7c3401d888e27ec00991ef001627fc00389cf13d61c2c00b89df0a6e1d9c378801f135e07fc22689db128e281c40e801d019e162413385af0ade278c35f86c30d1e185450189bb07da171430e8a5f1c96269c04090d0803b002c4ff863f000e273c8f789eb0012005c4ef89af03fe004c378870b0a6e27f44cf80b7014e29744dd8243067a01bc00e8a03159a039441989a713ae0fac0ce401d80de002c4ff863f002e277c19e89fd0486207400986b307da00742978a4700f615c425086c1052e271a00fc0130de2001c4e789eb0ece1f0c22382d30e3e002c4ff863f002e277c4fe8001030e049c2fb88f10fc6202442388351406281c3e0842108da23e44848895003e02cc4cf820700b6269c2e483ef00da1874499886d15ce455409f8cb280db128c82e892f1566287c70687070fdd016e009800b13fe001c4e791ef002e277c29b908501f226ec00e89e2803f004c3788007139e27ac3b385f70fc623c441a87c1140e002c4ff863f108e280c4048127002e277c4fe91eb14ba06e4220817f1376077c17c89b504861acc1f6831b06c6128c4cf801b80de291a009c007139e27ac004801713be270c00d815f003e26bc09380130172016c036844708c2112c50289db0bee47ac0bf8235037101b602d89fb001627fc31f8007139e47bc4f58009002e277c00d8013133e08044e180a900da0cdc05c801f135e049c0af89fd04921c2c29b80ad140a17dc24581b9046a03640e4856f0ae216040628a7a815b20a43748ab70f91016e00589ff0c7e47bc00b89df0036004c4cf8201138602a4036833713fa092438585370b0a016c0568a050dd20b8c46b88d9169e260c07387c9017e20442b78607140d02b602d91ef001627fc00389cf13d614dc2c2870b013e26d400f89af0be6270c004863f0026267c054801713be0cdc05c812713fa09243b3848b23d621340c287e50fbe1b843dd843f05c6281c1ca88d509460f2448c405b800e273c4f5801f135e17cc00589ff0b0a002400980b9024e270c385863f002e277c2238461089645a450289db0ece21343ef843f07260e5413182ad05621d22009c01b23de002c4ff870b002e277c29b8589002608140f589fb013e26d2009c01b019a270c05e91ef001627fc00389cf13d614dc13389e300ea002431f851f0e16033c2c4856f003e26bc0af89fd0492005c4ef8013088e11842258a0513b61d9c2fb81dd00b627ec2f78acd035641542da89bb140e06744eb405b800e273c4f58009001627fc31f91ef0a6e099c28f801f135e270c00b89df08c228140ee85c30bee1d9c22589db088e006c06689e300ea049c112884d05de06cc3ef8263087e0e4a009c01b019a47bc00589ff000e273c4f5853704ce03144f180750b12007c4d789c30e16038c0528013015a016c4fd889f1441038e05e91ef001627fc4f5853704ce278c2c4863f13fa0924385801713be0b8c3f888d3101228b4068911f137503463618d0a819b002c4ff91ef002e277c1e483eb021e26ea062c009001627fc31f851f003e26bc00d815f1386001c4e789eb13fa1b843748a0511e20774423884d0bdd02f68f7800b13fe1c2c06785370b1215bc00b89df06360cc418f89bb138e1b0c0418ce10e920744066405b817a004c46a91ef001627fc38580cf0a6e16242b7863f13fa270c124801713be016c17182e106360c7c16281011d0e271a05ecc2d001627fc31f89fd23de001c4e789eb0a6e099c4f1850f003601d42c480cf003e26bc4e182490e16005c4ef886f014a02b405e8eb10416020c08189bb06361ad44a640bd803647bc00589ff13d614dc13389e300ea1c2c06785890ade18fc4fe89c30492005c4ef89b50c2a23144eb82930f1646ac34d89bb0d3a0cc44a640ad824e08942f9809f0362074c0dc4079915e297c454886d23de002c4ff8007139e27ac29b826713c601d400b89df0b8e35a40b68a0307d606ac4dd405b800e273c4f5801f135e049c4e1800b13fe18fc4fe86e10dd2281447888350392213430a401f8036002c4ff863f13fa270c12491ef13d6005c4ef853703ee117c0858d3b1156235400f899f04ce278c03a850f1ddd007e056810b08be07dc124833700da0b8c3278eee8037002c4ff863f13fa270c1248007139e))) (q (ReplayFast.packedGroup 6 0x444fd88310a6e143c2b985c501ae137c30c89a700be01dc0388a5f1376267c483828b019e02648689035138626d44eb833903e6223200ac00b13fe18fc00389cf23de27ac004801713be0004500801113f620c44fe8761002a269c0908195082204c42f38fd103be006c28f89e30b5a1ab42b9861f126a24c4616895b144e24ec3978a050dca07743eb89c3135e0e548428d3b1376113403b89db12ba0df41e989d68037001c4e789eb002a269c2f384110ec2002c4ff91ef002e277c0008a01002227ec418814d16560dc404490b1133e1ed44eb81410af21dcc3be89b5136e281c24d8cb0802b002c4ff863f23de005c4ef8001140200444fd883113fa081400d807b002a05344dd899f086a06b200ac00b13fe18fc4fe8007139e47bc0008a01002227ec00b89df040a006c418840f1682004c00a824f138604ac4cf80a90495006e28786ad0ae6171c03a8a1a802b002c4ff91ef051600444fd8001140218fc4fe82bf2286020c4f1899f0a1e1ab47ae40138002280400389cf23de005c4ef831b06723bf412789c280230004500800b13fe18fc00389cf23de27ac004801713be14dc00885630a3e278c0098a030ec214840de86d11562269c4cf825709a226ba009c011000e273c8f789eb002e277c07a800b13fe18fc8f7801713be0004500882d13fa14dc008856313c61ab42878013134e01d42e58bb7133e033c2c3808310ca06a4099831b06b60d3c4e189c704921b9433089af044a03fc052801503d626d404f90950e2a275c503849d1b350056416816b113e21b446a895b12020b7c39382ff1ff9004e00589ff0c7e001c4e791ef13d6005c4ef8001140220b44fe85370022158c4f186ad024210340438aed0b1614947bf8f77133e26d40ef89af068615dc5d3804f03aa111c84289c280230004500800b13fe18fc00389cf23de27ac004801713be14dc4fe89bb0d5e0cfc00a80110dfa1c542b48719140e271c40d84a10fde263450f8c2d12b623f40d68727134e1b8c5768521140a280c2f883ed025e18c2008c9bb002a0004500800b13fe18fc4fe86af0486001c4e791ef13d6002400b89df0a6e027c4da8011140614844d383eb00e607ac0d6801d1192281c45c86070efa15bc68e80bf165100464dd80150026270c8f7800b13fe001c4e789eb0a6e027c4da80011402005c4ef833f0f360fb441680110036007c4d38aed009e26bc2f981dd044214d4318860710b9013e22f81e5174d007e00589ff0c7e47bc00b89df0002280441683ed0a6e005404f89b5067e27f4357824300e607ac08a801d148e2814503848f093620dc3038fe313ad006e00589ff0c7e27ac004801713be0004500882d07da27f435782430a3e006c03981eb022a007450292ff140d006e004800b13fe18fc28f853d000e273c4f585a123de005c4ef8001140220b41f6833f13fa1abc1218617134e0dc44eb849b0036267c2bd85eb124e181c4958a070b9a366a008c00b13fe18fc00389cf23de27ac004801713be0004500882d13760fb44fe80150026270c37282630dee0cfc35782430a6e007c782872f00be004403b806f00e6255c909807b133e269c0bb8447160644ec2a880cf024221e432d8a050d1e16841cc843d06dd00560008a01001627fc31f8007139e27ac004801713be0cfc4fe86af048615c42bf85870a3e278c4cf8071003e005450183ed105a013c78289a70dc603a42f88a04802b15c400f8009001627fc31f8007139e47bc4f58587133e15fc28f80011402005c4ef833f13fa1abc12185370a422ac44d3825707d600544d7401f8002280400589ff0c7e001c4e789eb002e277c19f89fd0d5e1d840ea8a0280270004500800b13fe18fc4fe89bb0d5e090c00389cf23de27ac004801713be14dc04f89b50026280c2908ab1134e0fac03981eb003a281c303883d0c5e15bc31b85f3019e08c200ec33f1d81004e8f7800b13fe001c4e789eb0a6e027c4da8001140218fc00b89df13760cfc4fe86af04860fb4416801313ae126c00d899f019e0adc2b789af0c0e07946c98a06803707bc00d4013801627fc31f91ef002e277c0008a01105a26ec1f68537013e26d419f89fd0d5e090c1498013133e07bc0378a47091e125424f89db138e036c1ba4013801627fc31f8007139e47bc4f5801713be0004500882d07da14dc04f89b5067e27f43578243019e0adc2b789af0c0e079450384a3148e017c0399035134d000600589ff0c7e001c4e791ef13d6002400b89df0a6e27f4000871f0e16004c00e86170b0a027c4da80511376007c4cf8267056e11bc4f189af134e268428786b503ca042c1f588c513ae068c50185cb0a4e245466a405185161b0c2fe835d0ab61a6c3a483f51125007e00589ff000e273c8f789eb002e277c29b801d0b0a1c2c04f89b503de004c19e801f14061d84566902710a6068c28583c90e82275c3b9877d0de2281c50288111ee1007e00589ff0c7e47bc00b89df067a27f41218537003a1614385809f136a07bc00986b307da2a144648c2d1172240c70689c70522036c1a583170ade123c30384ef102e281a00ec9fb003a267c02d80511375007600e89fb001627fc8f789eb002e277c29b826713c601b4501882f0b8a007c4d781ff1a76295430e406da3de002c4ff8007139e27ac38580cf0a6e16242b7801d13f6) (q (ReplayFast.packedGroup 6 0x1dba043c8c1143e232445c89370102165400980051332007c4d29031004619042998087009e005c04489b3042e21f44ea808b138a02744f6858700da15bc4fc86fd095e1dba04ec8cb12e2232449b85950026008c32089ef0b9220ac65986190eee15c404cc06d13f1022e59692df0ae227b42e48e64811322e44508013000a16544cc801f134a019c0408085138a4b7c4f685c91bed021600980050b2a266409a80230c82031c04281c70e2a469a043c595017e15b406980d513662714042c595002600144cc8135038e06fc25684b303da2754041c9f9128227b203bc5c92369007e2ca90710102004c01189ef011a007c4e687530482020c4ee8229183a270404280771366034c307805c810b008c4f7800513323f3c51b89f3063a33344e240778b2a004c0468229183a270404080051332232446188cb117230344b8808513da01dc3d4882b102a27cc4fc8ccd176a18ac4e280bf13aa12b409d81c680ef004c01185950c8214cc4f785c30b8a27842c1855100ee143400b86e5127902162ca8013004627bc8bb845510a2005c11d89f681071654009802313de007c4e682410ea641c404086410a6600144cc808313da18042c39177165a20244e2808504da0c944d982a1018e127c46488cb117225c40e38133157d020e2ca8013004627bc00f89cd048241c404086410a6600144cc882f010a26cc0f9807313c2160c581911500ee1a2c00b833f146e020c616805b120621a44d640858b2a004c01189ef003e2734120875320e202043208533000a2664069860f028a013c55f801712da0cfc6168a36803f004c046859520e2020401186410a6627bc0028999152604744ee8085003e146c4f0806b010e27b441785c500e607cc0ff89b3135a034c30780af00b6013c07e80350ae2005c18d82371a8219347824087802600142ca8999003e2784035808d023a021456f83f713aa09c454989dd20e2020401186410a6618042c3904d165a04cc0a289c51366031c192849f038e2e24153401f802600142ca8999011a04740428adf07ee27541388a9313ba41c404080230c8214cc4f78583160615440ba8077180600b409985b9028a005c18d80ff165a26cc05f89c5095a071c45b88b3156630b44ad8c0d11fa007c11d8af513f227dc28c89ec810b16540098a9313ba023483880810046190429989ef000a26640ef8211045626cc4f6882f00e627842c18b03222a01dc3458689002e0cfc041806d0ade27e42dc8d931c222752041c0810026008c2ca86410a6602fc2b580d50b8227140998baf164501ce2e2806b0c3a24d44998c2d18fe2b9c3d486550ca601cc15240818026165404089dd010626e41f383f1139a2a4c4d240838b2a02044ee8013004619045c788e9134a0fa44e640818792004c01185950c820fbc1eb83e307da26944ea89cd137202340a5811d051209542de8cfd057203dc543407b8162327a038c6c900e101e6416832d0e4d01de360913a80eb1b0c8614073809200ec2a440718ba244ea02ec211028a076c8d9808d2342060c02e84f300df088c05780fc80db14cc38a904880bb023408b821d15bd016e046821d18b501562c884730c6e18bc11287d90bfd014640c8703197d013e38585890add007e409870306521c9c32882a080371afc3858e54802b13bc00a88090036005c41686430cda19042ca8999003b16544d9877f0c061c54402848f0a662ac45e581330ffe165400e8155099a0ebc3df8fd11f761f3431785710b0e26e44ce89a500ce301200ec1330b2a25ec8bb814b163e26e44ce81c104e2018c5c4864a803700044c980151012190c00d86411562180c38486bf002223fc89683ad2191006e33680151012190c41186410a66161426b80bf0e12180c3c48805091e1ffc2ca89b313ee1eec0e1818513b22acc47e84e7232e111c226844b139a26b44e080b50bea048c0db40158b2a006400a866d102e27e200cc5950972005e2ca89f2802b00243c18ab10c022024321859517f22b343d7801507f21dc42c2870b0e821f64317401590120044009c001132500465fc8783156200142c285330c6e17040b781548013190c3204001801200042ca801900a9002e3039108800f17c44b24001802e277c0008a01002227ec41880151406004c00389a7040a172430e4007801627fc00389cf23de27ac00a8a03002e277c29b801b00f60004500801113f6004c672899f013a26ec1f6833f010a033c58183712276275c34790d100ba26d409981f309363e8457a4013801627fc00389cf13d618fc8f7801b00f627f40008a01002a280c355801113f6005c4ef8537126a297c6168907002615e44cf809d010a26ec19f81ad07da309c4d3826906e243440b489d6802724cc573893512b630b400d800b13fe18fc4fe8001140247bc00a8a030d56005c4ef801113f620c400989a707de17240d68b0113761cbc0958343133d004e52f8907126a256c616800b13fe001c4e789eb0c7e47bc00d807b13fa0004500801514061aac00889fb002e277c29b83710112275c1eb801313760cfc6138af504d243444da4013801627fc31f8007139e47bc4f5801713be0054501801b00f60dc44eb83d713fa000450086ab002227ec418840d02c21b2432680130e5d006e00589ff0c7e27f40008a01000e273c8f789eb002a280c355801713be) (ReplayFast.packedGroup 6 0x2c82037c5950026008c320805900da27e400f89f50a5227844f786ad000a26640378ecb001a27b44d285c71bae18640ef893518ce338c4ad831b00a22712037c5950026008c320805900da27e400f89f50a5227844f786ad0a6600144cc89dd010201bc30080790ade271437e832d09423a7c39640818b2a004c011864100b201b44fc801f13ea176c046805b135a020404389ed0c0217b411582f70c61021e2ca801f13ea176c009802313de07fc30f893514be256c4838051207e271412c89b281030c6c19c81010162270202cc595003e27d400980230c8214a44f089ef0d5a14cc3c18005133215c42c3855d13da01644ee806f0bb617040998145029626cc038c04f13a901be4f689a52516375a02cc5950b0e27b42b8801f13ea004c01186410a5227844f786ad000a266400689a50b8e01a46eb861903be07e449a89ad185a31fc0578d1718d23c6c32b8049054a26e2006c595003e27d400980230c8214a44f089ef0d5a00144cc808d171e08a454989b9183a273403589c104820cd4006404f83e6126c80a861e806b0c6c1968323065227744e089b9082a094492d401f8026008c0028595133227bc3208081006a007c00b918500b227e403685710b0e160c4f689e11056171430c8d41126a194c48f401f806a004c00f808f0102008c2ca86410a6600144cc870b0b120da436180d1009e319c0808cc3071220242db860f03be02bc4e08d4f13aa01d44d989ad13ba04ec24d89c5018e117c0e24059806a004c00f808f010216540118641102601bc4ee8059138a0d3c03c89ed00e2077c0ff80fd015e26b203cc5330c02161c5964071803e00d400980230b2a1904040881300de277402c89c5050a1c64806848f0a6601c42e185c513c2160c03bc6c9222901c64098595230a004c01186410a6627bc00289991ad2366449a8933125e297c3b98c7f15ce287c483869b167e1dbc2778b5f0ca61c8468b89e080df16548c280350026007c0478081004619044f78b8f11d20d9403789a5139a2dd44d6875313da07e403b85c91aed01663818813230a008c4f7832d0942022c6db898d03be256c6d587270dca270201ac01f0b2a004c01189ef01aa27140438017230a01c41b2835b13ba2704372803513f21c0c045898500f100d62ca801f00e20d944ee80f30636004c0118641010e005c06a89c501a626cc2b680bf011e020402c89d5051243245af851b13c200d44f685c50ae62baa02cc59501a626cc06a89c5003e01c41b289dd093e004c0118005010e005c05f89ef133204ec13b81c700b222cc4fb8083981a08ea01ac013004616543208533000a266414490c91b720abc4d28035026a07ac2e5810902cd01c60098595000a021c00b80d5138a15b44cc807104ee2754044882d1056204c04189dc811316542b6856b01a626cc06a89c50026008c3208005133201c413b89d50f1e27bc0438017003e09a4022809d1166303411d89f7014e2acc47e88bb132222d457390c916be27848c280bf010202a44ee832d011613bc0f981eb13f227b44d2808922ed02a600f80810026008c2ca864113de2e3c47489a5139a172c65a40a7891e127c25989dd17a627e204ec0d5138a034c4d980bf011e06fc0e381df093e2b944ee802b165d01c62ca8013004619040438017230a03544e280d3136615ac2b080bf003e023c040853313de01c44fc878900b227dc3a786e30476207c01489810b8622e42e08133037e071c0ef849f095a2b944ee89d500560fec5d140718966204c38187ef131a263c43888b90612070c191809c80b3004c01185950c82021c00b80d5138a034c4d9856b0ac215b405f801f011e0204299878901121ffc40287bb091e276402c88b3014e289c416882b13ba27b45c788e900e22d7471989a5139a146c01589ad08a6078459d40598b2a004c0118641000a26640e381c3026604d409d81df134a27542de840105120162053c48f0b2a004c0118641000a021c00b918501aa27142b580d30ac202fc00f80810a6627bc45a8ae7014e27745c788e9096a05544e68753157d029e55988fd116e21c41968ac309de02764e081df120902264048837107227b44ee81f3065a2aaa043c59501aa271406989b30ac215b405f801f0102004c011864113de00144cc83690d8603443a2838910121b844ea84ad027609dc0e388b511662d5460683a70eee27e461a89f70e9e1f1200fc0810b2a004c01189ef000a26644dc9071003e26948188067010e027432582a5063608dc32a8651047a270405880a70ada158406980d513662714192832913ba27cc0448b0d13021bc44fb87c51012202c70190eb13f1029e0098595004627bc4dc80051332007c4d28067010e0204838809d054a08f44e080b10cae192c18d90310c8214cc0279301002e278419f8e1f09be27744e292df13d902760408595002600144cc89b9003e269481880230c8214cc3cd826904e209b44ea89c50f1e035438c8b2d009e1a6c2c186dc810f02042ca8013000a266400f89a52062008c32085331192230c4608c2d126e22e46068a1f1206021c4ee809f009e005c19f809d13da4a2c2e48d68813f02fc06989b303d605c204ec5950026008c3208533010200144cc90310b0e2cb44e289ef047627dc04589f90f121c54036883701a620144d9848f03d63ff2045c4a10e06))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac4fc40cf87fa052c5818cfd0b82157489540cd92de23242ca80bd13c2004c0028999001a2674031907101121e3c01189ef0a6617241f89031018a15c42bc89f30e1618ac36089f9222a1a6c40a85b304d2323455f40c5840646dc36f8a5f1bba2714726831b06820a3c25e89b319da27ca05ec013000a16544cc800d133a018c8388089004627bc2ba85c5018a24d449b8c2d18fe02f468b854b138a195c024828f097a0a941e483f120d22692062c5c50b2a00344ce85751ac646dc30c81df03fa07c44d28809104226b44d980b9090a27da05ec005133209b419385c500c641c401189ef0f3623244af864b05460f241f883e70ca208f432b89a5139a2c144e09165023a44344f9836103be324c3b540b987fa48d205bc02d0042154a059c213175102a60a28117015102b61f88df68153104c0498172814f105c862409f845a105c2fc9052813b20f430240998efe180c68e40898026021e0118640810320f43ff407ba2320a5203cc60d09823d22038c5330e1645ea02ec7151a39007e24f84a3139100760468229183900563078464801b007c0098023000a16544fa86410a6600344f9870b0b121afc8bd8015011a015402e82950296007202ec6bf0f0633cc20c836917de211c0a38bdf0df501562c48023123a0d5c05880358e8a189c3a4401d8bb61afc01184051c22051a00ac5950026008c3208533001a27cc3858589003226cc00f89f50f061afc00a89ed0036277429489e1000a26644d28069006a4a2c2e38df71c9a226452f8ab32016027c40e80988033034c307856e802b165455888530c0201543d7400d8b2a007c4fa80130046190429489e113de00144cc8015003215c42c389ed003a26cc00689a500d207b409a85c70c3e24d44978c7f15663804634400d8b2a01744ee80190aba003400980230c8214cc00f89f50f06176c5c78a930b8226e44e6814b079a275202ec595003a26cc00c858713da15742b88015001a004c01186410a66007c4fa8783006a26942ed85c10266052c038401d801a0f2400980230b2a190400f89f5003a277401a89a50bb649c201ac3e107d60f544e689b913aa09540478b30803b165400c855d0ac2003400980230c82085c02e887d134a27541ec83cf137223a44e64019802a165400f89f50026008c320852913c227bc35685330032277476589ed0ae600744d980d30c1e0174816856f134a0c6c37e85c705b100762ca801d13f2007c4fa80130046190429489e10032277476589ed0ae6005400683c90a661e0c0028999006a27146718b2d03be08a42dc89a5202604d42e389d50962188201ac02313de00d4381805109663a7a00ec595003e27d400980230c8214a44f0801913ba3b2c4f68573002a27bc35685330f0600144cc87150c1a01b453a8e6f107e3d248218b2d017e1eec24784c1136627144ec82d113aa00d413b813b038e22dc438895b06061cbc16386e1138202c41af8fae803300542ca801f13ea004c01186410a522784299801913da15cc00e89f90c1a01b459680bf01a627144d9849f03e6346430f401d8b2a007c4fa80130046190429489e1003227b42b980150a6627bc002899900de26cc3078b2d138a00d400e406f894607cc30f892f156601660e1803f0381007638184a11d3e014200cc015001a165400f89f50026008c320852913c227bc3568079138a00d400c8849107a27dc4fc86e30e06128466d87ee8033165430083c90026008c320801f13ea1e0c2f68d6f134a2d041f589b8802b00341e4871f0026008c2ca8641003e27d43c18809002a00744ee88310032209c4f687150c1a1ffc4fb8ab10c5e1f347e8401d802a20240068013004616543208533003e27d43c1800513323b2c4f68819104a27e44fb87150c1a01b47378f4920862cb405f87bb091e13044d989c513b20b444ea803504ee04ec0e388b710e20c0c16389c101620d7c03d901f139a0f3c4d240159012003400980230b2a190400f89f50f0600144cc85870aba157c4f68819104a20c44fc89f713ba39bc7a4904322321eec24784c1136627144ec82d113aa031c01a82770276071c45b887106060b1c4e080b106be120c03d82f3139a09441e689b8801b004c01185950c82007c4fa8783000a26640068809003a161c2ae855f13da2064412883113f227dc4ee8e6f1e92410c88c87bb091e13044d989c513b20b444ea80c70029007600688090e3e004c01185950c82007c4fa89ef000a266402c89dd106200644f6860d156201e431b814f138a077c01a801c80b300344048013004616543208533003e27d43c1800513323b2c4f68819104a27e44fb87150c1a01b47378f4920862cb405f87bb091e13044d989c513b20b444ea8015806a09dc09d81c7116e22d44388b5506060e8c1638379138227341af807a801b165400f89f50026008c320852913c227bc35680051332016403780bf01a615ac06a89b3138a00d400a89dd1d9627b42b9800d134a07b46eb40158b2a26cc24f801513da15cc0f98cc0802b16544d9849f0026008c32085330f0627bc0028ab10b8204cc0e388bb1566264447e801503be18dc41e8dfb13f101be02c8595003e27d400980230c8214a44f089ef0d5a14cc03689f900de15cc4f68ab11d96180403c89dd0ade271437e832d09421fbc6db898d03be256c31b87271092) (q (ReplayFast.packedGroup 6 0x269401c89ed001a2674009800513320224299878310ae01e400b8341016627541ff842b1ada26cc4f08577152902ce2ca800d133a02240098005007227b403c8017068218042998ab10f06170409988571332027c4d28061004627bc1ce83d904e205543258dcd1192230c2b0855f114223dc4a589f90166032c4e680bd135a3b747f589d913ee12a41d840bd83ea1562059c5950026022401c89ed0c0214cc55887830b82001404f839d02aa215c6e6855f129627e44cc8271001a26744d2806100f2005c1a0802313de0f6432588c3181a1abc099874d015227dc3ad8feb139a26b4120810d03ea3162054c80d1b49027e0098089007216544f68601001a26740028999004627bc29985d5045a11545fb801713aa02cc4dc834100c609c405486af0cda1e0c42b809f1a9a105c8298deb0c6e1a248318133136615c44fc80c10962071c60288b703c630b44ad89ad05463fac32889f7101a1cba054c595016626e4009803913da17541168bf713aa0f6c05440b3807216544f6822d0baa00344ce8013000a266404480931a22104c14c89c115be04cc0a28109022e26cc4d680c103c602ac0df88b1031502a62ca80890026001401c89ed08aa005c8c2879b0baa08b45fb89d50c0200344ce8999004627bc299829d0682018c73188c3119630344b08971047627dc42886370ae2157c2bf86dd00f602a440989f90f12446414a8bc281531cbc32687a080f727543b987770d3601ec4fc40a78b0a0972042c19f084d01e62c288590e1618045588bf90d7e460427c8748807302a400680130b2a27d44ce8051007207c410189b3014e2692028c595001a267400985750af202f201cc0890b2a02a44fa8783002600344ce8005133200e430f861b1012021400b8051103222dc4fc871500f21eac4ea80c5136502162ca80a913ea004c04480271a7a27842e389a48073004c0028595133200344ce8039138a030c04480a913ea1e0c49a8931125e295c6068ab300a227cc38586bf004e34f442a89e1134a019404280ef13660c6c19383210f5641dc4dc89c113f21b8420a86f124be27dc3a6880f0f8901464ad8a57002600142ca8999001a267401c89c50186022405489f50f06008c4f7832f01de0144032806113f227844d2883f082e35b201cc0890b2a02a44fa8783002600344ce8005133202cc4d980c1019e005c2bc80d90c3e24bc06b8ab3007206fa06cc0890b2a02a44fa87831012206455e89f881af030449a892f14ae2acc07780c5037e0d044ea813321b626e2067c08900261c642ca80a913ea1e0c006899d000a266429986bf004e34f403a8d0713c226944dc89d50aea3e6c1ec8dd68167022400987190b2a00344ce80a913ea14cc30780dd20f6252c2b789a513f215c4059861f236e20642e380bd93e6009c4f040b38b2a02cc0a889d50b6604cc0098005133200344ce808920f6269403085330c1e1c6406e856f0ae202a44fa894b13f21e0c01189ef0c2e24d44998c2d12b621b405e80170b262064595869b050a26e41a083d91d5d02f600980050b2a2664006899d00c2022405489f50f061afc013885513c21edc2e3913e81670224299860f0e3203742b785710986165405489f50f0600344ce86170b823f6c69385c3155e0834584861b13c2164c4d689c1126a01d40558a57210226e2054c089002614cc00680050b2a26644ce80bd13aa02cc2d885b70d1616fc06c80a9138a033c00b80db01ae462206dc1df03e23f6c4d940a98b2a004c0448533001a267405985b10d1603643c489f9102a1dcc05e89d5000a266425787ed131a263c61689370c3e02a44dc907100c60c9c73140d98ae215d488a89e08167165405e89d500260224006899d000a266429980b30ae215d42bc89e113e61b0488a870b0b862c0c4d28203019a22644518ab314be031406c861c8167165405e89d500260224006899d004627bc00289990a6602cc4dc806307b6036c00b882b06823f5449a9189124a18640f889a50b8600544d940db8b2a02f44ea8013000a266405989b904e20f6c006899d00c641c4044802313de14cc38580cf138a0a54193869b0c961b0446489e1126e171451d861903e20366404881513661eac4fc40cf8b2a00344ce80cf03e2080c4d9907b1349033e1aa8595017a2754009800d133a00144cc80cf01af24cc497886d156603144d9907b01ad033e044870b0b2a0362059c0890b2a02a406789f30e161b0c1b380b301b3186c30f85c51012094c4f040b38152165405e89d5002600344ce8005133224cc497886d156603144d980b301ad033e0548595001a2674067918881531654006899d0026077c0fe81f1040626b44d980a91349033e4978ab3126621b42ca80bd13aa004c044800d133a00144cc8533018a26cc067801501af26942e480cc819f16540098005133200344ce892f156603144d9893310da24d452b85c3019a269483d80cf01862712066c1390199033e2ca800d133a004c002899901122c0c68889e11382019419d80ee819b01841ee816a818b030409d81be817b004c0448595001a267400289990f1e02f44dc828907f6438c0298017136615e441581f10182187c4978ab3038606fc2479252817b02243c780130b2a00344ce8005133214cc83880bd13c2033c4d282030b920fc406680c5126e15e430e89f3102a) (ReplayFast.packedGroup 6 0x181c02e4161810e2b3c51541598ec207620aac78507fe3d6a0a7c77d0585053601189ee829701a42e3816a828f030c030832f0af203ba0a0c70b0a66162400c413f90961d6c7e840038e320d4c06a8d7a80030004001413d8002265a09bc1f70ab101ee299878f00f504c613691cc825f021c0388596825b2384184412b834e26d2093cb0300d9048e1a88e44824314ac089caaf2229043e202815c82170244295851516161542082cacf17de24145c980d08207024416d41018a66180438585850add00be1b48acf0126021c011800508322f045df802f04aa0a240a3815d0b2e179c5d640fd8afe38ba07dc5f3037101b6295806c812b025416d40e98b2a03a207cc58510b23ffa01cc039010d03de0578b8081eb023c04385830a5614545af855281e706bc1cc843b10f103a6049811f000a05d4622900081c7179c07140e786ca136c209802b1745038e20c873a81b7161496440d98be2213431a40d790a61d040cb874881971abc1208f04817b01a463440b3883205f2053c26d19e101563898054813f0fc470f40898f1e132a03bc7830d8e1a6a03ac02314a60a1403a835100ed01ee30085d5171901de15e8e0304a22e4a038c53316061b04036c5812229004600980050b2a00444cc40538ba2014a01cc5330ba215fc03b4011826a03040f481bf1176297c45a886d00c204d40f481bb0112004c2998595007227cc036866d004e01c44f080790f0627b43008ab117f217041d98853002101e62e38d6280db165400b89dd0112004c29983ef02d6170c2e485cb13da27842c280538d82445201cc0130112165400b89dd004627bc55988fd116630340f4853306862a542b885790aee27b44f086010ba24454362868b0d1227d47fe823b091e128c4fb905713f1005e0098089001a008c0028595007227bc4cc899d13da027c4d28079137243744fa80531012211442c885113f2005c4fb918504761b8c4bf898112b622e403689c50e320a141a68c73041101b619787030e4d014e2ca8079137200e44f6808900a627cc38580a680a701ec2ca80791372027c4d2803913da00344ce8013000a2664044853300da275414483fb00a626cc54a85710aee27842e88b5f222901b60098089007216544f68601001a001405e80cb13f21e2438a806d0166446406f40cb817a165404f89a5011200e44f68079137243744fa83dd230a004c300800d133a00144cc85330eee204c06789b31b9a032c2e1856f0dfa310a067c1e90962321c06240cb8b2a022401c89ed00f226e486e89f50eee027c4d283dd1b9a03742e189c5095e366205ec595013e2694044803913da01e44dc90dd13ea0f748c2807b00261804006899d000a26642b885610abe15fc54a89e11366172c05989f90eee204c0428d99138a123c14290e081671e2482140858eee204c3818f6a80ff0a14639407b8b2a022401c89ed00f226e486e89f5010a275403d807f0b0a461400b40858636165403c89b9001a267404480130f1e0a241fd8a2b21c61a2400b833b065e27044e28311097a140c6c183be80ff0c6c2ca8089007227b403c89b921ba27d404f89a5001a26741ee807b0ac2157c2c2857f002e278419785cb138a0a1418b871b091e27e43bb8da680f7165404f89a5002600144cc8139011200e44f68079137243744fa83dd073a0c6c006899d00c21804299807b002e0cbc4e28719050a31cc4d9815503d2031445a886d02d6170c2e585c113c21a2c88a407b8e16097203cc013000a16544cc800d133a027c4d28061011200e44f68601004627bc03c89f50d660fc405e808513aa09c403d82a51cc61954328823d06360d044e089f30e1616141298a151c06278437891090b9627dc05989f880f702f40428595013e269403c89f507e20a740098089007227b4300802313de14cc00288c9119624844b880d7019615c42af857f13c21b742e5807b00fe194c8fe40cb8196232445c88a10b2a02f404289d500f227d404f89a5002600e44f68601001a267400289991c6626b40fa80c5019d035e06588c9117222842ca809f134a004c0028999017a02144ea813900f227d4044803913da1804006899d0a661c2c2c2856f1c6602fc4d681f5037e033e06689b30b863732065c8cb12e2230c60680bd0b2a027c4d2807913ea0fc4009802313de1acc044803913da18044fb874f047627cc2c290af0b8616c43d49109101627e205ec595013e269403c89f507e2004c01189ef0d6600144cc800d133a018401c89ed10b2214400b89f70ed61bd41a0823b12fe30b451b8e1f1f9e09044e289c1128a2732042c595013e269403c89f507e2004c01189ef0d6600e44f6800d133a0224042831b06820ccc4f989c10e1616141298a150c56278437086f113f2172c4fb874f0167202c014408581121e3c2ca809f134a01e44fa83f10026008c4f786b3007227b4300800d133a00144cc8533016626cc10d81511bca419c25f85c11fb602fc2b089f903ae170c2e889c5118e278413691cb1182232c46d8971010a0fcc4e68caf18f61f9c3f48308810b0f0404285048167165404f89a500f227d41f88013004627bc3598005133200344ce8061007227b430081e9152a030409a889d037e15c42e188b70c6e42bc52b8c2d044e039c51b82a7135a02ac120826d138227344e2848307e612da03cc595013e))) (q (ReplayFast.packedGroup 6 0x1c2c03e80ad13f6161442c80a9133e018c152864b046e1954328823d04820c6c19381e1139e094c3a48e03138e03e4094847b13c61a3c0058a050622281c4058fa50052168c2ce85cb18de08b44d340ad80fa003c50186b30012004c2cb8005133602b44cf8063054a192c11b86550cae08f4120832703c2273c4e3812908f60484104852b0d8201b42c080b70b3a11c47d241218b8a09e47ae8a052492269a056c07d001e280c35980090026165c002899b020606741b589e3025601ac1528655047a09040f089cf003a02c411a89a7140a07b40ec407d8012004c2cb80051336003c50188c9114224dc03e812113f6049c4cf8103033a0dac4f1812b00d61714056861b134e079c096c183135d049e03e812113f6232c4b888c9126e2484004870b0026165c002899b001e280c09382090a561b042c091151c5e170c8db89a6824f1acc2e28d170c32186c3298809102a07c48fe8a0702561dcc3d54121919222e45a780090026165c002899b001e280c2c288590152267c03180d701b6031c30486e1025628540608a71063603bc4d381e30a6a26ba03ec8c91172230c0078a030d6600240098597000a266c2b8807d13f62164054899f01ae036c06386090dc21944327812b142a29c41b089a7138603240bb8a0481af08b410d89a7019729c409540c79186303446488b9258a036c5038609025629c44d380c9140a1d3c0d240a9845e061a03ec571117222b4450800f14061acc00480130b2e00144cd801b133e040c0ce836b13c604ac03585c5015a269c0c18229203e26bc05281e7031e01cc72e8058803715c445c893711421c2c002899b0b2e15d4104852b0d82049c88a89a70b8629c4101812b019a18744eb8809102a0774503400f8012004c2cb80050c86006c4cd80a9018e28043858167159a01f44dd815513f6275c13880cb01ae003c2b885750242082206bc013000a266c03180090e16165c325831b04a6278c35a82a50cae09047ae89cf0322269a007c6430012004c2cb80c714022b34385807d13f6006c4648937001e269c10191b700f2170c0368208801f230450f88c3181a232449b86430012165c0638a01159a1c2c03e89fb0152003c2f3841716e2281447f8773140e203c30f81b50fda077c5c240cb87b20f344d38199139d031e05480090026165c002899b0036032c06389bb16821054723814f02aa3d6c4e38a0713ae1dcc3818277095e030c197812c819715c42bb82090d8a0482063c01b068202a400480130b2e00144cd80c7019604ac54a89a70f1a003c4fd88251409032e3d68a07103220344fd8a0504361d7a063c013000a266c00d806306821abc05480090b2e031c37086510c9e1b8c3728287140a07843fa8483134e1f942f8859913f63f4449283c924b9031e00980051336006c03183410d5e02a400485970e5e257c49b80c7134e24944fd81530196273a063c00f0fea28143a68de08153004c002899b0036202442b8855109627ec5008a050af21b8c054869d16822cac4dd89e30682018c0c5872f1bc201244af86531242233a054c01b1012215c4fd88551402212c502883f140e02a44d384170012004c2cb85e7023e1b8c2bc80051336031c4dd86af0682018c0c58de104e21d347be89d681531b8c2bc80130b2e24941018931181a02a432986471eba301c1048341010e26ea063c005012602cc0bc821309fe28ac0ae407d8b0a035a00dc0090026165c4cf817300362dcc03e8587045e4b7c0bd85df10ae054c56d875f07920ffc20a91050c6e1ef41bf856b0c12319c095818106be13d42798445002600144cd8a0113c6271c50389d71376270c4ed82b30d5a09b425780c7170d01f600480130b2e267c5b9801b02e60014321899b13f628044f189a70ae61ab42e3806900fa193c32981bd140a4a744d781f90c36375c49a8933079231fc43680bd008e04fc0b2810d139d04fe42587591fa2167c09f910d0ded06f641281bd1bf9032e1f280ca828f080c0a342398d6a0fac19e8036846b1bc4509403d924200f2119c8270aee0704397804315a903ae2bb80ea844f08f408a422384423f1209ec523071d00d63218acd0069004e009813c843b0c9c0d44145828a04aa106c2251931082e13883d30c9508262ca89e283c316544e141dd8f161eaa043cb41010e14ac557809721ed07662e488211a7e18720ebc5c91042187458a885e83ab15d46eb41d38af2301a0e4c95b18fe295c356857701de1cbc021864f0a8d071e2e5889c838b0cd478241c38b8a20bc35880650aea081c6a08653143507061a1882718a506f61268930836b1f1c32687c8831720941a0872f1bc2256432a8ffa829b062c0a640b3812602ca087c175021e05f204fc6b900ce027a0d9ca59025506be095808f015e161c95641ad8c12037410784cf210506ae05a8b6683530194654419b840e066a0d3c28f0991068e429858506a21d220bdc5df10ae05ea0d0c3f721ad067e2f98c0a820b1624043870b004604120cec58906d640b20cdc0c3065603ba0cbc841259e01363a0804d0e9106560a189488317165401189fc830f0dac692856b01b506162c18e2e8307023410e8b4882f73f442d185871d8505ce28a852b0b0625ca0b8c759248104fe3b0884b027e11fc0d0416f8f16182a0b4c70b0b0a3fba0b3c087082a438c34b8e3e80bb) (q (ReplayFast.packedGroup 6 0x1c6438a855f0ad228ac87289c7140e0c6c4e180c310264b2c3728ad712be194c5a78de101da281471989ae8077000c4dd800905120fec009800f1406165c002899b0016269c00d89fb0092278c86f8a0100821aac030803b06360d341ac89c713861b9454a812b00fa281c40992cb00be2b5c4ac82af0ca62b9c3d48de107d2281486689ce80fb21140ee405f90261c0c7b5813d187101262958b5f0afe445a020c5710aee08242958b5f222d00ee00189bb07f60024009800f140600144cd800b134e006c4fd90df140228ac34586c913c615dc01d812b02ae2a54809832f138d00ee00480031376004c0078a030016269c00d89fb21be280451586c913c615dc1fd86ab043612fc03f8509138e2024428832f140a1b8c3a78de0803700144cd85c90406006c5009189126a24cc4978a5710da2acc0a380cd14e2271c4eb812b0e320a3c00ec34d18e5006e10185c9000a266c2cb870b06ce05844eb80cd1146297c30e8d631012094c104400b800626ec00480130b2e00144cd800f1406190c08f84131cfe024c68889fb1386002c4eb801b14021c2c1b38acf21c60b6c64e8ba31a9e391c34b89e3139e08dc01585710aba271c35885c50ea60f4406183211a8209e44048815140a41dc50386e10ffe24fc3e887cf0f7645244d7401b8d561b9441585790676074c39781df12be05f449b830a8017000c4dd8009002634444e185971cfe27ec0498413023e003c501828921c6280435586e510560cec0e981df03e2332c09540038012004c2cb80051336003c5018643001609a401d804104e209b402289d7138e1c6425e8003133e01241aa834714021bdc4e1805f1f9e232446188b9181a08ec502801d003603244fd401d9336269c538801d025627ec304821b01ba17c44288e411fce0c646378441085216743f140498012004c002899b001609c44eb826d138e000c4cf84bd0e320114020803b04d2165c0078a0318e60c5c09585610ace01240f0831100fa269c0ab83f103d237442e185cb041244543458d1f202501f600980051336002c13689c704d209c44eb84bd00121c6418b856b0ac2000c4cf800f14061acc2cb83fd003638bc4fd89e3045a032406d8509140a280440486e30e9e0d042bb8de08093004c002899b001609b44e3826904e2275c25e80090e320c5c2b5856118e604ac001899f0076003c50186b30b2e08f41998049134e0ff400d8e2f13f6278c11680c901b614245028a0110121b8c02f85771e09012619986b307e229c45c48fcc803b1724101816b1ba2228c0958a5f18e246241aa8a008037004c002899b001609b44e3827113ae00ec0048597001e280c08f83fd003a267c02483551402017c00d40498012004c002899b001609c44eb826d138e00744cf84bd0e3201140248041007609a42cb800f140631cc18b812b0ac207c471781bf13c622dc2ba85c52439007638c801d01aa0d4c0d3401b90560d042bc8fd5126a026c8c4400b801e280c35980090026165c002899b00160f241f383f107b6273c4d389d700be280403e89fb003628146da884f219a11fc4cf8237004a096c03182db1386278c74285c5119224dc6b181df03e202e4095401b80fa27ec00480130b2e002c02f8a01001e280c1f389cf02520f6c4eb83f1134e0f243a7882101221b8437481e106c2007412d847b05fa267c31980b500360df44d7898113b6115c3e3409180fa27ec0078a0310421d3c00480130b2e002c02f8a0107ce273c09483db13ae0fc44d383c90f8a25fc4c088d5126e006c4cf858906d60244046801d19c62b940c189c3138e02944d7823d08d60c74171401b926e006c30f809b8c32077c0f885c31f8204aa03ec0130b2e00144cd800b00be28040078a0307e2269c1f389cf07921acc2c28859015208b4064899f221e281403189c3047a1ba40638e8480bf003c50183f1134e0f2435980090026165c02f89fb21ae03f4064899f13c628141a085770dc61d3c0c9405f801e280c1ed89d707e2269c1f389cf07921acc00480130b2e20ac02f89351262256c606823b140a433412d80ac80bf003c501882b0026165c02f89af00fa267c0fe918880fb04a4936809b0b86278c2b9861880bf004c2cb8129001e280c10f847d00be267c93680af04c9017e4158579231218640f885c30256050c6d8400b801e280c35980130b2e002c500807d13f620ac02f88c91186232c49b8c0d12c208ec502809f133e0d042bc9189124a1cbc0ef81fd134e1b944d7811f0356078204fc00f140620ac35980090026165c94e89af013e269c00e80ad93861b9419a8b050e5e08242b88e2e813f1724653409183be08a430e85c9134d017e0058a01001e280c03e89fb1056004c2cb800513363f3c0f08091133e007402f89a703be085c2e4861d227a04aa048c0630682192a02fc0130b2e00144cd800b14023f3c0f0807d13f6003c50186b3183a017c04882a513c6195c26f407d801628040098597000a266c0078a0300fa267c2c3822f25be271c0568fcf013e078400e89a6815b4b145038703118623046068a1f04761dbc50284b30be2214458b812a80fb1acc03183410c9623244618921169e22e460680d7047628142f880c910a231bc4d385c30b3e17744f1857722d600dc02181f501d626bc0528b668017003c50186b30012004c2cb80051336) (ReplayFast.packedGroup 6 0x444429801b139e1d240268a0706360d741a88fe51386271c3048459094204ac273809595520162043c0090042278c03e85cb14062d0402489fb002600144cd80c3138e1c6404381a31401021e0048013000a266c06189c7050a1c64060812b017e00844f1807d0b96280c02489fb00d2000c4ef8343010e0724455890309de123c18b8319068a0b3c4e181ad1fda26ba043c8091036281c3be873680fb01244fd8013000a266c01089e300d2000c4ef80090b2e01f44cf808714020d0c02086ad146a227c52b8c7f01de010c8a6408780fa267c02489fb002600144cd802113c601a400189df0012165c3858585159e021c2f8884d0e920c6c1ae83511386271c0618dd3025602544d78fed015638da04ac6091b8d021e0048acf0b0a1c2c01089e30b2e190c502804d1012214c50186b10e9e00a437086e90e8a0d740f0407d809227ec01089e30006277c0098005133601f40438a03012a28143a788230052027c371812b085e280204ac04913f6161c004809514021c2c42680d0812b01244fd80130b2e17c40438a0300fa161c01089e30006277c002899b105a027c09580d30432319c4b2831b069e0254503409f80d204d47268dd110ee25c40218c5c810f01244fd85870006277c004859709ba280404380979012209c40d8a05204a281a043c009009227ec26e8a0100262ac40478587000a266c01089e300d2000c4ef8597012e027c10689af015a28143718086815b05c43af840f080608644e789d702560434462409f801213745008ab11682161c00189df0b2e0c6c1ad89c30dca026c502875902e23f943d784030c0e1dcc4eb8f73140d026e2308c4d1ded025e004804913f6137450085870006277c0098849107a281450386e3010e0c6c1a780959c16271a043c08f000a266c10689af08c61f244c08983115a39340c7812b014a0864083407d8042278c00486b10d5a280c26e8a00809300844f1800313be004c002899b001208142e3804914062d0404a80870d5a28043858079133e023c2c4807c80f3171c03c8575126a24cc63f886d017a011c0a540958012004c002899b0006277c01089e30092280c5a085c7040a01a42cb83c907c20f544e789d704aa0a243c2815914da0aec404808f063618744cf89350aea295c63f8c69008603ba043c009002600144cd800313be00844f1804914062d042e382051bae07542b88573133e2804047870b00fb0da40688055006a202441d89c71986281c05f80d3094206ca024c5c7040a01a435883ef1ad224d44998c7f10da2b9c0a58b3f008e194c2a440218006277c00480130b2e14ac28a8021137603d4043804916be025c03e899f140627ec89a8b430aa6280410386ab105e269c2e185710686074c1f7864d1a81008600480130b2e1454295800313be00144cd8021134e0614717913501fa02544cf8571165627ec5008063067a081c50191890107024449a40218012004c2cb85150a56000c4ef80051336019c1f580830212026c4fd857f0bba17a408591150aa23a0c501899f0d3a1a2401280211402173c19e8201013e23244618c2d117230344818a71047613bc0958a050c124bfc2b78a0701ba12844e3409f8006277c4cf833d053a004c002899b0b2e190c51b80851f9a195432889cf03c2015c50286f5189e113c22382ca8137000c4ef83eb002600144cd80670012165c28a852b0136280c0b98b2b12e6267c03f8571067a02b204dc00313be08141f58013000a266c00485970d6617246b48ee91bba280419e8103133d020e00189df07d6004c002899b00ce00242cb85150a56026c2b889731406020c4fd82050b9205b450e8d688107002429580130b2e145404d857112e6280c359800313be0fac002899b00ce0a742ee810b0b9e4454741912b133e1a2c3478a01067a080404f8c2d010a192c4e7804500ae058c50280831135027e501815f13be227c481897f02c613bc11d81330272123c50289d700ae107c1e2409b8006277c1f58013000a266c03380090b2e1454295809b13f615fc2ee85e902163a0c501899f14020cf41008091113e058c01f80451ed203ba04dc00313be0fac00980051336019c00482050136267c19e809f14062cac03f80ad940220c4054cfd5126a249204fc205105e3bb204dc59702e6040c5018c47140102461f6882d1fa902161ef8c6c80ff2abc036407d812e0b6a01dc0af0be6089401d406180121c2c3218acd05e9017e1b18ffe80773144318401d823e00142f38b4108321d645d692430165006e2c28607032d003e11e81c480172b3c0914003801e00240098597000a266c50180031376002c4cf80f5011e23a41b289e301ce273c07b86b1134e0fa44d780690b96006c4fd81f91bae075c2b88573140a2804427870b01a1006e2c38b75205a02fc12f812a8017000c4dd80090026003c501800b134e006c4fd804913c6172c00480130b2e00144cd80031376003c501800b134e006c4fd90df1402010435580610076275c0ad813907ba017c00e8a0700fa271c1978a950256086c6d48561258901f6142834d1cf601fc05f812b03d2374200ec3dd10261ddc6cc80cf095e04ac4e382850039017e38c8715138e281c19780848077002400980031376003c5018597000a266c00589a7003627ec02489e321be280402086ab00c20fec144803b0d12)))) (q (q (ReplayFast.packedGroup 6 0xcfc0358597009e1a2c346868f0092029c042820b138e273c4eb80d5165a1d841fc831718ce07447e84049802600144cd802113c6002c4dd86b50006277c1f5831513f60cfc0048597185a01244818a0509de1d7c247821900ba04ac2518a06809f0104500802113c615dc4cf857100260024002899b001626ec35a801b134e000c4ef83eb062a27ec558833f0b2e010c616890309de123c0248a050be21d7c4248759043218bc3d7812b0ad6181c34b8317003d01266168903118630340098005133600844f1800b13761ad400189df07d60c544fd833f0b2e1b8c04d81e1016206d416b8447135e049451c40438042278c00589bb0d6a004c002899b00d6000c4ef80090b2e021410589cf0236275a020c00b1376000c4ef801b134e0fac01089e30d6a004c002899b00121c2c566802f13f6171c6eb861d0ae224d449989310e921d14616886d181a211c370814b140a299432a87c4805f16141d0401b8012006c4fd802f006b05a4500402f803627ec00985970bce047c01089e3000a00742b88577133e023411588ed021d007600189df001626ec19f802113c61ad40098005133601ac2cb801d1192232c4908b4f12c21cbc32786e30a8e2814021875f01de08ac4cf401d8006277c00589bb067e002400985970bce00844f186b5000a266c03580850416273c4eb8411034205c44cf8a050dc6378432982328037004c2cb811f0042278c00589bb0d6a00144cd806b0006277c00d861f126a30b44ad801d14020cfc7578c07010a24ec1e486510c9e1b944e78a05050e00ae0f084892215007600d861f1262303449a8c2d14ae004c002899b0042278c00589bb00d6000c4ef80090e1600744cf833d033603bc249820b138e02fc095906113ad00760048acd0e16000c4ef8013030616244d78749108e281423181b48037002c4dd802113c6000c4ef8013001215c42ba8573133e280404681830e162b3402a8749135e271c423883b064a28145038463094225dc0da400b8042278c00189df0026165c02089a7023e006c4fd80490016267c00e8a0106d2060c4d781ff005618742e185c5140602cc108802e8057002c4cf801d14020da400480130b2e000c4ef8041134e006c4fd8049012600844f1893314be2b9c483802b17462f041e4840d1406273c35885c5196900ae00480130082269c049800b133e00745008acf0056271c00d89fb0006277c1b48183135e07fc2c4870b0b2e01241288255138600d44e78459063e280c1f184f0805724740158a6a803b002c4cf80130b2e000c4ef8041134e006c4fd80490042278c002899b0ae6007418d8339065a07844e3825101620a0465e89d7025604ec027401d8042278c00d89fb0ae61ab4005899f0012004c2cb800313be01044d38049012600144cd80691406038c00e89af140a1b8c89340698ae61ab42e28619126a31fc4ad8d170c9e2c12005c0090026165c00189df0082269c00d89fb0092024c01089e3000a266c03282070aea26dc49a8a570336271c034800b14020d0c0e44069879210640e18a02809320c441788291402280c2288a048037004c02089a70126165c08f800313be00144cd85e100d201244cf801b079205e47bb90cf02ba26bc0958087116e22cc0478a270775012602089a70456012200dc0690082269c00985970bc2024c08f800313be00144cd807d042a088409589af010e22dc4598ab3144e23f47f681e1011e275c0ae849b175a05e4501840d139e116c00d84eb105a2802047c01304a200144cd802113c6019402089a70126000c4ef800908022cc46948ba31406280418d882d0391021e06081bf018a04cc79389d6803701a402089a70012004c2cb85e10006277c002899b0c861c2c567801b016e281c501881709462da402c407d80d201044d380090026165c2f08093023e00844f1800313be190c80080b3081a100450189cf13ae1ac43a9807d14021c2c2c28acf0036173c503849d0eee365c3d0407d802600144cd802113c6019400189df0b2e0d0c41681c9120613c48f1845b08b228144d781e10be2200a034c041134e004c2cb85e10126047c00189df03be400405980e9079210342008609139e275c024899f03f626bc2f985350c6220242b8858514020d0c0348223037205fc22389db06f212442118e1d09d101a640480130b2e17cc01089e314061ac44e7800313be190c01680b50b5a270c3b686e508b220dc662849d140d012600985970082269c08f85e10166280c0499001081a273c3a9802113c61ac407486090792000c4ef8587020a241406985cf0c6228044e180ff0be21b9419c80a5140a00a4123853f1bc1010600189df0026002402489fb00d201040ef820103ee07ac4cf81af135d01a62cb83ef07c20f5450189cf13ae2d04558811a808301244fd8013000a266c01089e300d2000c4ef80090b2e01f42e185cb14062d0405b8a010082267c0478087140a209c371803b135e118c3e48981130622b4483818d05ae043419c89cf198e078201dc5870075021e056875f044a26ba020c02113c601244fd807d0b86172c50180b714021ab40098005133601a400189df0012165c043834300822a54077812b111221b405c8a0502e21d7c2078403041e273c4eb89af027204da05cc6e3038102de0048b410006277c00980051336165c321870b0b0a) (q (ReplayFast.packedGroup 6 0x1ac00189df0b2e00c44d3811f006a27ec10381f303fe267c09589af01a60d8c02d8a010ae200f450285f7100500d60148031134e077c00189df002600d44d781fb03ca267c0958587011a034c05880fe806b004c2cb80290062269c08f81df009e02d42f98609036211e40dc403183be006c18d8013000a266c01089e3001626ec035800313be165c10081f703d608144cf89af025627ec2c385f3056e182431889cf0b86177c3e58a028053006c01089e3001626ec35a8013000a266c035800313be165c01489a7006a281411381e1007e00844f18029134e24dc01889fb117200d4502801b0636002c4dd86b5002600144cd806b0006277c2cb80410552230c60681b5088e1174231803b139d010601089e30052269c49b803113f622e401a8a0500360c6c00589bb0006277c00980051336165c32a86510482313c4e7844708c600ee09489af016a00dc07d40358052269c00d800b137600844f1800313be004c002899b0b2e00d40f0803f126e00ec01889fa807f0c6c35a806b1192257c0538a37138e19441a583491402267c2bb872e8077004c2cb803503c200a44d3801b063600844f1800b13761ad4002899b00d6000c4508921007622740b5812b008e18242a585490ae2195c3298ebf2576280a01dc8b9169e22842f889a7063601ac4ef85c30b96280c3af8849006e26bc01d812b0c120864317899f0ae2161407880ef140200fc910818919d100ee4ef81bb00b2127c1188349138d00de112820f0196267a01ac029134e006c18d802113c6002c4dd86b5002600144cd806b0006277c2cb8fcd047a23246168a47114224dc481848f09e2111c22f8459089626bc4e789db024a17dc3b3803113f600d42e185cb00ae280c0168033109206dc1c9843f0fbd00d644e816b025604cc304820f211100c62e3861c8053006c18d802113c6000c4ef80090b2e00c4501802913f600dc4648c2d006a24dc4818a050c3e13c42ba8573133e28041b180e5053500de01489fb0026165c0188a030bce006c18d802113c6002c4dd86b5000a266c035800313be335c7e68043146e271c0f08acd0ca20d2450081d3133d00d600d800b137600844f1800313be165c4648c2d126e240c30f8cc90aea15cc0f0899f06c62802014c0130b2e00c450185e7023e006c18d8005133600844f1800b137601ac00189df005204ac10a875f114e28144eb820b118630b46068903036a3324223846303c2067c4d7403180360c6c01089e3001626ec35a8013000a266c035800313be165c03989fb0bc200a40958609042a0154502874f00fa18c42f989af08c613c44bc81b48053006c01089e3001626ec35a8013000a266c035800313be165c014899f018201045008035138e0d2c4e1823d006204544d78a05109a14d201ac13117123832014c1bb0026165c2f0811f00360c6c01089e3001626ec35a8005133601ac00189df011a2ae401d815d135e06844e78085148a21a200dc02113c6002c4dd86b50006277c00980051336006c50183ed006a01cc4fd8029025600dc4cf85870092269c115901d0306011405280b1135e28044e1833f0dca08f48b140498b96027a022c00b1376004c002899b0042278c00d8a030006277c1f686b5006a01cc4fd8037133e161c03585970456407445f80b1140a089c4e14037805204ac00589bb002600144cd802113c6006c501800313be0fb435a803500e627ec03580090b2e0cf406081c7134e01045008037140a1d3c1c389af0a6a210450384a3012a13ba020c0c1067a1ad403581c90aee22dc24981bf1112011413e40378b0a213429a8a15135e1bc401889c28053002c4dd8013000a266c01089e30036280c00189df07da1ad401a807313f601ac0048041042a086410789a7133e26bc2e5833d006e00a42b88577140a28044268a150dc21bc44e1823d08be02ac3f84041801626ec0098005133600844f1801b1406000c4ef83ed0d6a00d403989fb0c1201ac2cb8041133e0cf402485c30b96269c02a8a050e9e0e1c4d785f30c6201f62b885851bc6280202ac6090be218c463785710b0a20dc5008a070122364c4c689d7011606544e340498d6a01cc4fd806b006e15c42bb8a010052036450240298e9e00a43288ebe806b000c4ef800b1376006c50183ed0026077c02489fb006a04ac3048041133e07ec4d7804f0402269a027c0130b2e17cc0ef802113c6002c4dd86b5000a266c035800313be047c2f086310ae21614500803d140a200c4e1800f8dca003a020c58711d900d600189df002607ac0f781e50081006e004801b009227ec01a80130b2e006c0ef804913f61d7c5028ab10042278c00589bb0d6a00144cd806b0006277c01e85710aee267c633856b01a618c409585f303ca26ba024c00313be004c102820703fe01064d3812d133d00f619f86e31bc21cbc32a89571e0a303427281b4803700844f1800b13761ad40098005133601ac00189df0b2e006c4d383eb0082280419f831513f601249108447009e1cbc782895f12b2195c01e404f8dc21b8c50285f110923e7a024c013001200144cd802113c6002c4dd86b50036269c00189df07d60104500831513f62ac419f8577133e013c34486910092010a027c041140200844f18577133e15c40098009000a266c00589bb0d6a006c4d3800313be0fac18a89fb1562) (ReplayFast.packedGroup 6 0x277402d8145006a19ac3368d9313f1008e00b804d000a27cc001802100722784356804f00ca15dc4ee834300b614cc00882010046072444f8903003a00d433683ef0b9628d200ec01713ba0804008804f00ca016c09985bf003a27541ea8c7709de172c247849d13ea01744fc4023802e277402d8533101220b440d882713ea27e44fb8b41156200d438a8099013a008c85b401f83be07bc0fd8145135a007c0ba402380621f346374021802e27b401089dd009a00144f9882b0d5615e4001805b0686081c0e9861f009e01a43728935125e27844e08a5712b62acc6ac86c900ae0b3465f89c50e06051c70689f9134a05143c485d91fbd00864f689f5002e01345a0805b00061e0c00289f30af214cc4ee804f068620c4103861f126a24bc52b895b156632fc37e838900ee275414280c5138a051c0d489a500822782002c017009a000c02d853301c22b3c385838913ba013c4ea8021134a021c00289e113da15d401189f50f0625ec89285db002a202403789f880470f5c0e14021802e0134567805b00061c2c1c489d5009e277410083d5027200844f6807913c201fc036866d0b8635a450e91ac8043005c02680030022006c4ee8201159e016c385838913aa1614080800f138a0cac017866d1b2627e43c488410ffe20143a080230f9e00844b2402f809a016c3858acf000614cc3c188531ade45ec155802e800b04042c2870b0a6632b401b80750009004e0218012806f00dc00940898306004a026c14d0025008e011804c80ff01fc0094087825e004a036c06d002501c6038801280eb01d4009405380a6004a01cc039002502160518012810344ac0094027804e004a03ed0bf002501ce740801280c3008c37a401f822e004a002c005003d000601180050001017e011876a80b7008c3204025804a004a02bc2510025015608e8012805b00b4009404f800a266200bc017008d00ce009802500661542024c0131656044a023c01300060532011c023002500160028012808b175430085850fb63c1a021c6890abe4452020cb03002900fe0a0812a803300640954015802a04aa01ec089025500ee39b812a806f1c340954035a23a04aa018c1cd025500a60e5812a8043073c095401f8376037a00ec1510255006e307812a801f0374095400b83b604aa003c60b0255000e00485970006277c007800b03be001c501801d13f6081400d85e7134d00762cb800313be003c00581df000e280c4048ab10ebe31bc50285f3104e26bc50081fb0b0a01844cf4007905e20b4411881713f628045028a070b0a001a005c00f101200844f1800b13761ad400189df002600144cd80090b2e00744d383eb003e280c417882d0b96208c40b89fb14022814503870b0b0a17c430386350052267c19e804b113a275c0b7812a80530fac02f8219138604ac19881c6803f002c4dd800313be00744d383eb001e202401089e30d6a004c002899b0012007c4fd85c71bae075418a8829103a15c44cf8a01140a281c3858acd0e82017c3be87490dc2270c18d83571f9a08f444e89c7118604ac468861305ba1ffc3dd89da803f002c4dd800313be00744d383eb001e20240098005133600844f1806b0012165c558801f0ae2157c2ae85850b0e28044cf833f104e206c54a8a05140e04ac3be83ab0102347439b89af0f76123c4e389db04da11348d4401f80260024558801d001e202400580210006277c002899b0b2e190c04b8a010e162b343a0802f0636010c46488ad117200a44cf806106ae1d7c7f282190c0e04ac00f80588053269c002899b01c229c4050812b0c1218dc3178fe5006e168450286fb135e118c1758b3a803b003c4048013000a266c01089e3001626ec035800313be00242cb801d133e0cf40148a030bce006c4fd8535135e00c404b8a010e162b3408c802f1a1e010c4e789d71192090422d88ad19723fb44e3834b03c100c62f388090ae21614500882710362814503875f0eb20ee410a89d7025600ae09d8dc2805320bc41689fb140217842c285ce803b165c08f8005011a0074501882f13f617842c385ce803b20242f3801b13f6161c11586370c12043a00dc809106220a440e8a01140a4404503400f8042278c00589bb0d6a000c4ef80090026165c00d831b001e0f241f583ed07be0f4c4d38a03139e275c08f85e70ec205245008029003a267c86b89fb0ae6301c37186e50056281200ec0130012165c00189df001626ec00783eb134e0fb450183df139e0f4c4eb80290bce0524500801b063600144cd802113c601ac2bb81c9003a24d430f89fa8053179c08f81df114e2b64095808d03de267a007c01b063600844f1800b13761ad400189df002600144cd85970052077c01889c31f9a230c606800f13f600d44d781fb03ee079422f899f134e04ac0da85870bc218242708a04806b003c4fd80290006277c00980350ad61574304812b03d607bc4d3805b133d00d600789fb0026165c2f981250062270c01481df00360c6c002899b0042278c00589bb00d6000c4ef804f134e08044cf8587015e18c40dc85c30bbe111c5018b130f96281472b89ce801f00c44e180290042278c00589bb0d6a004c002899b00d6000c4ef8205040e07cc0ff89a7133e04ac4d780d300b615c42c4800f140100c601481df003600844f1800b13761ad400980051336))) (q (q (ReplayFast.packedGroup 4 0x46138859500460f4c2ea804d0b0a3d0c02280110416230447583a70eee27e2008c02306360cf4044899c800f001c000c001000616540274007800e01340108022800f013400180070b2a004c008899c802701340068002800f013400185950012001c19e833f133a00fc4f94007809a000c2ca800907d6019c00389e1003a00344ce8201002627b400d89f3004e1b0403689f50b8637746b4401b87d620c42bc80a88027006c2998595009a15fc2e880530092004c01e89f313ea15bc4ea800f0416271461684991206339a00ec595009a1acc35789f5004e27ca003c04d0006165400483eb0d6a001c4f68205009a000c2ca800d03aa2672003c04d0d6a16541f58067001a2674100801d0aee27cc3858029020227d400785cb138a012c05389d5185a1e3c003890313f212846b5401d809a1654006899d0402006c29980670472170c2e5803d13ea27543c18029006a082c4f988c9185a22845a78903003a0874404881b138a00ec4fc4029803614cc08085850ba600d442980290c6d00c62998783006100662c380188063176c00a4005808e1654002802b801a2672011c01713b900160268005004316540014005802e013402d80030a660014010803913e6013c4ee89e1068615dc0328023134a32b403d8aed13aa007c015802f802e) (ReplayFast.packedGroup 3 0xaa005c59500f627542ca80230016004c018400b802e00142ea807b0c02077c2ca80230a66002c4f080710afe312404080731ac200cc2a88631003e10740a2802d133a07945968085135a0dbc2fa848700c2017c079400b800a005c026859513ea1acc0ef800b04e2008c1e985d500f614cc0358011026604ec334866b00fa1dcc348841d003201544ce8175067a009410588c1119630b4475897112060e941bb89f9102e38c4274874d18c1002e3008595004614cc247849b093212740a2800b001e19ac4e5401180d60134138859500460f4c2ea81df0a6600444f9833f0416230447583a70ee60054009c1ef0055)) (q (ReplayFast.packedGroup 2 0xcf400080630012001c4d2800d13da01ec005853313aa082c01788c911720312006c04d0006002400080070b2a26940058023001a2674031833d001e27d405d89e100e227cc2bc808319c9003e2ca800d133a008c29985db00a200c40608493110a2acc02c81bf094604cc645400b8b2a008c00589ed040e) (ReplayFast.packedGroup 0 0x50002011c2ca89b88003013400185950056013400185950046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44884 : (runProg 6 (evenMask 217) (s44884,get4 s44884 0) p44884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1829 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 0 [37, 44] (by decide))
  have Z1898 := (m.upC 36 0 [38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.shareC 4 0 44 0 (by decide))
  have Z3905 := (m.shareC 4 1 44 0 (by decide))
  have Z3931 := (m.shareC 16 0 44 0 (by decide))
  have Z3943 := (m.shareC 44 0 52 0 (by decide))
  have Z3947 := (m.shareC 44 0 56 0 (by decide))
  have Z3972 := (m.outerC [1, 2, 49] (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4661 := (m.outerC [7, 37, 41] (by decide))
  have Z4662 := (m.outerC [7, 37, 42] (by decide))
  have Z4763 := (m.outerC [11, 19, 41] (by decide))
  have Z4764 := (m.outerC [11, 19, 42] (by decide))
  have Z4871 := (m.outerC [11, 37, 41] (by decide))
  have Z4872 := (m.outerC [11, 37, 42] (by decide))
  have Z4874 := (m.outerC [11, 37, 49] (by decide))
  have Z4875 := (m.outerC [11, 37, 50] (by decide))
  have Z5061 := (m.outerC [13, 37, 41] (by decide))
  have Z5062 := (m.outerC [13, 37, 42] (by decide))
  have Z5141 := (m.outerC [14, 21, 41] (by decide))
  have Z5232 := (m.outerC [14, 37, 41] (by decide))
  have Z5233 := (m.outerC [14, 37, 42] (by decide))
  have Z5251 := (m.outerC [14, 41, 47] (by decide))
  have Z5385 := (m.outerC [19, 37, 41] (by decide))
  have Z5386 := (m.outerC [19, 37, 42] (by decide))
  have Z5388 := (m.outerC [19, 37, 49] (by decide))
  have Z5389 := (m.outerC [19, 37, 50] (by decide))
  have Z5521 := (m.outerC [21, 37, 41] (by decide))
  have Z5522 := (m.outerC [21, 37, 42] (by decide))
  have Z5641 := (m.outerC [22, 37, 41] (by decide))
  have Z5642 := (m.outerC [22, 37, 42] (by decide))
  have Z5649 := (m.outerC [22, 37, 62] (by decide))
  have Z5666 := (m.outerC [22, 41, 62] (by decide))
  have Z5746 := (m.outerC [25, 37, 41] (by decide))
  have Z5747 := (m.outerC [25, 37, 42] (by decide))
  have Z5749 := (m.outerC [25, 37, 49] (by decide))
  have Z5814 := (m.outerC [26, 31, 37] (by decide))
  have Z5837 := (m.outerC [26, 37, 41] (by decide))
  have Z5838 := (m.outerC [26, 37, 42] (by decide))
  have Z5915 := (m.outerC [28, 37, 41] (by decide))
  have Z5916 := (m.outerC [28, 37, 42] (by decide))
  have Z5981 := (m.outerC [31, 37, 41] (by decide))
  have Z5982 := (m.outerC [31, 37, 42] (by decide))
  have Z6036 := (m.outerC [35, 37, 41] (by decide))
  have Z6037 := (m.outerC [35, 37, 42] (by decide))
  have Z6039 := (m.outerC [35, 37, 49] (by decide))
  have Z6040 := (m.outerC [35, 37, 50] (by decide))
  have Z6056 := (m.outerC [35, 41, 49] (by decide))
  have Z6099 := (m.outerC [37, 41, 42] (by decide))
  have Z6100 := (m.outerC [37, 41, 47] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6103 := (m.outerC [37, 41, 55] (by decide))
  have Z6104 := (m.outerC [37, 41, 59] (by decide))
  have Z6105 := (m.outerC [37, 41, 61] (by decide))
  have Z6106 := (m.outerC [37, 41, 62] (by decide))
  have Z6107 := (m.outerC [37, 42, 47] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6110 := (m.outerC [37, 42, 55] (by decide))
  have Z6111 := (m.outerC [37, 42, 59] (by decide))
  have Z6112 := (m.outerC [37, 42, 61] (by decide))
  have Z6113 := (m.outerC [37, 42, 62] (by decide))
  have Z6185 := (m.outerC [41, 49, 55] (by decide))
  have Z6198 := (m.outerC [41, 61, 62] (by decide))
  intro h9 h45 h73 h81 h102 h109 h117 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u38 := (R u45 (R u37 Z1894 37) 45)
  have u39 := (R u45 (R u37 Z1898 37) 45)
  have u41 := Z2083
  have u105 := Z2084
  have u42 := (R u45 (R u41 Z2086 41) 45)
  have u43 := (R u45 (R u41 Z2090 41) 45)
  have u46 := (R u45 (R u41 (R u37 Z2281 37) 41) 45)
  have u47 := (R u45 (R u41 (R u37 Z2287 37) 41) 45)
  have u61 := (R u45 (R u41 (R u37 Z2293 37) 41) 45)
  have u13 := (R u45 (R u41 (R u37 Z2294 37) 41) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u45 Z3903 45)
  have u69 := (R u45 Z3905 45)
  have u17 := (R u45 Z3931 45)
  have u53 := (R u45 Z3943 45)
  have u57 := (R u45 Z3947 45)
  have u103 := (R (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u102 102) u109 109) u117 117)
  have good : Claims4 f s44884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3260,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,(R (R (R Z6110 u38 38) u43 43) u102 102),Z794,Z794⟩,Z1447,(R u103 Z2413 103)⟩,⟨⟨Z172,Z3347,Z172,Z172⟩,Z967,Z1559,(R u49 Z2589 49)⟩,⟨⟨Z402,Z3616,Z402,Z402⟩,Z1164,Z1672,Z2794⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3878,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u103 Z2062 103),Z3032⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3276,(R u65 Z62 65),(R u65 Z62 65)⟩,Z816,Z1466,(R Z2460 u47 47)⟩,⟨⟨Z192,Z3437,Z192,Z192⟩,Z1011,Z1581,Z2634⟩,⟨⟨Z501,Z3658,Z501,Z501⟩,Z1204,(R (R Z1782 u97 97) u102 102),Z2850⟩,⟨⟨Z708,(R Z4763 u42 42),Z708,Z708⟩,Z1376,(R u105 Z2148 105),Z3074⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3298,(R u1 Z100 1),(R u1 Z100 1)⟩,Z898,Z1512,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨⟨Z305,Z3508,Z305,Z305⟩,Z1040,Z1605,Z2660⟩,⟨⟨Z543,Z3778,Z543,Z543⟩,Z1220,Z1855,Z2887⟩,⟨⟨(R (R Z747 u13 13) u47 47),(R (R (R Z5521 u38 38) u42 42) u102 102),(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,Z1409,Z2221,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z146,Z3314,Z146,Z146⟩,Z929,Z1534,(R u113 Z2552 113)⟩,⟨⟨Z353,Z3543,Z353,Z353⟩,Z1120,Z1623,Z2734⟩,⟨⟨Z581,Z3832,Z581,Z581⟩,Z1242,(R u103 (R u101 Z2007 101) 103),Z2988⟩,⟨⟨Z778,(R (R (R Z6036 u38 38) u42 42) u102 102),Z778,Z778⟩,Z1425,Z2262,Z3208⟩⟩⟩,⟨⟨⟨⟨Z35,Z3264,Z35,Z35⟩,⟨Z804,(R Z6185 u42 42),Z804,Z804⟩,Z1451,(R u103 Z2417 103)⟩,⟨⟨Z176,Z3394,Z176,Z176⟩,Z971,Z1563,(R u113 Z2602 113)⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,Z1173,Z1676,Z2818⟩,⟨⟨Z688,Z3882,Z688,Z688⟩,Z1328,(R u103 Z2066 103),Z3042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3280,(R u65 Z66 65),(R u65 Z66 65)⟩,Z820,Z1500,Z2477⟩,⟨⟨Z259,Z3454,Z259,Z259⟩,Z1015,Z1585,Z2638⟩,⟨⟨Z505,Z3726,Z505,Z505⟩,Z1208,(R u103 Z1815 103),Z2863⟩,⟨⟨Z713,(R (R Z4874 u38 38) u102 102),Z713,Z713⟩,Z1386,(R u105 Z2152 105),Z3078⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3302,(R u1 Z104 1),(R u1 Z104 1)⟩,Z902,Z1520,(R u49 Z2525 49)⟩,⟨⟨(R (R Z323 u5 5) u39 39),Z3514,(R (R Z323 u5 5) u39 39),(R (R Z323 u5 5) u39 39)⟩,(R (R (R Z1067 u5 5) u17 17) u53 53),Z1609,Z2664⟩,⟨⟨Z547,Z3784,Z547,Z547⟩,Z1230,Z1861,Z2891⟩,⟨⟨Z754,(R (R Z5649 u38 38) u102 102),Z754,Z754⟩,Z1413,Z2242,(R (R Z3182 u46 46) u61 61)⟩⟩,⟨⟨⟨Z150,Z3331,Z150,Z150⟩,Z936,Z1538,(R u113 Z2556 113)⟩,⟨⟨Z375,Z3566,Z375,Z375⟩,Z1133,Z1647,Z2752⟩,⟨⟨Z589,Z3860,Z589,Z589⟩,Z1246,(R u103 (R u101 Z2017 101) 103),Z2992⟩,⟨⟨Z782,(R Z6056 u42 42),Z782,Z782⟩,Z1429,Z2266,Z3218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3268,(R u1 Z39 1),(R u1 Z39 1)⟩,Z808,Z1455,Z2427⟩,⟨⟨Z180,Z3412,Z180,Z180⟩,Z981,Z1573,(R u113 Z2612 113)⟩,⟨⟨Z476,Z3641,Z476,Z476⟩,Z1196,(R (R (R Z1756 u33 33) u38 38) u42 42),Z2822⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z3886,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,Z1354,Z2076,(R Z3046 u121 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3284,(R u65 Z70 65),(R u65 Z70 65)⟩,Z824,Z1504,Z2483⟩,⟨⟨Z285,Z3460,Z285,Z285⟩,Z1030,Z1591,Z2642⟩,⟨⟨(R Z510 u73 73),Z3759,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1212,Z1820,Z2870⟩,⟨⟨Z719,(R Z5141 u42 42),Z719,Z719⟩,Z1393,(R u105 Z2199 105),Z3100⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3306,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,Z1524,(R u49 Z2529 49)⟩,⟨⟨Z334,Z3528,Z334,Z334⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1613,Z2668⟩,⟨⟨Z557,Z3818,Z557,Z557⟩,Z1234,Z1885,Z2959⟩,⟨⟨Z760,(R (R Z5749 u38 38) u102 102),Z760,Z760⟩,Z1417,Z2254,Z3193⟩⟩,⟨⟨⟨Z154,Z3335,Z154,Z154⟩,Z944,Z1547,Z2575⟩,⟨⟨Z379,Z3578,Z379,Z379⟩,Z1139,Z1651,Z2775⟩,⟨⟨Z610,Z3864,Z610,Z610⟩,Z1251,Z2030,(R Z2997 u121 121)⟩,⟨⟨Z786,(R (R (R Z6102 u38 38) u42 42) u102 102),Z786,Z786⟩,Z1433,Z2367,(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3272,(R u1 Z43 1),(R u1 Z43 1)⟩,Z812,Z1459,(R (R Z2456 u46 46) u47 47)⟩,⟨⟨Z184,Z3432,Z184,Z184⟩,(R Z986 u81 81),Z1577,(R u113 Z2617 113)⟩,⟨⟨Z497,Z3652,Z497,Z497⟩,Z1200,Z1777,(R u103 Z2832 103)⟩,⟨⟨Z704,(R (R (R Z4430 u38 38) u42 42) u102 102),Z704,Z704⟩,Z1358,(R u105 Z2144 105),(R Z3051 u121 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3294,(R u1 Z90 1),(R u1 Z90 1)⟩,Z894,Z1508,Z2487⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3465,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1036,Z1601,Z2646⟩,⟨⟨Z520,Z3763,Z520,Z520⟩,Z1216,Z1830,Z2883⟩,⟨⟨Z723,(R (R (R Z5385 u38 38) u42 42) u102 102),Z723,Z723⟩,Z1401,(R u105 Z2209 105),Z3104⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3310,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,Z1530,Z2548⟩,⟨⟨(R u103 Z344 103),Z3534,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1115,Z1617,Z2672⟩,⟨⟨(R Z561 u73 73),Z3828,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1238,Z1889,Z2984⟩,⟨⟨Z774,(R (R (R Z5915 u38 38) u42 42) u102 102),Z774,Z774⟩,Z1421,Z2258,Z3201⟩⟩,⟨⟨⟨Z158,Z3340,Z158,Z158⟩,Z954,Z1553,(R u49 Z2579 49)⟩,⟨⟨Z396,Z3598,Z396,Z396⟩,Z1145,Z1668,(R (R Z2784 u102 102) u117 117)⟩,⟨⟨Z615,Z3874,Z615,Z615⟩,Z1255,Z2050,Z3008⟩,⟨⟨Z790,(R (R (R Z6106 u38 38) u42 42) u102 102),Z790,Z790⟩,Z1443,(R (R Z2376 u102 102) u109 109),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3261,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z795,(R (R (R Z6111 u38 38) u43 43) u102 102),Z795,Z795⟩,Z1448,Z2414⟩,⟨⟨Z173,Z3390,Z173,Z173⟩,Z968,Z1560,(R u49 Z2590 49)⟩,⟨⟨Z403,Z3617,Z403,Z403⟩,Z1169,Z1673,Z2796⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3879,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u103 Z2063 103),Z3033⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3277,(R u65 Z63 65),(R u65 Z63 65)⟩,Z817,(R (R Z1489 u13 13) u61 61),(R Z2461 u46 46)⟩,⟨⟨Z193,Z3439,Z193,Z193⟩,Z1012,Z1582,Z2635⟩,⟨⟨Z502,Z3660,Z502,Z502⟩,Z1205,Z1784,Z2856⟩,⟨⟨Z709,(R Z4764 u43 43),Z709,Z709⟩,Z1381,(R u105 Z2149 105),Z3075⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3299,(R u1 Z101 1),(R u1 Z101 1)⟩,Z899,Z1513,Z2522⟩,⟨⟨Z306,Z3509,Z306,Z306⟩,Z1041,Z1606,Z2661⟩,⟨⟨Z544,Z3780,Z544,Z544⟩,Z1221,Z1858,Z2888⟩,⟨⟨(R (R Z748 u13 13) u47 47),(R (R (R Z5522 u38 38) u43 43) u102 102),(R (R Z748 u13 13) u47 47),(R (R Z748 u13 13) u47 47)⟩,Z1410,Z2223,Z3158⟩⟩,⟨⟨⟨Z147,Z3325,Z147,Z147⟩,(R Z932 u81 81),Z1535,(R u113 Z2553 113)⟩,⟨⟨Z363,Z3559,Z363,Z363⟩,Z1121,Z1625,Z2745⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,Z1243,(R u103 (R u101 Z2014 101) 103),Z2989⟩,⟨⟨Z779,(R (R (R Z6037 u38 38) u43 43) u102 102),Z779,Z779⟩,Z1426,Z2263,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3265,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z805,(R Z6198 u42 42),Z805,Z805⟩,Z1452,Z2418⟩,⟨⟨Z177,Z3395,Z177,Z177⟩,Z972,Z1564,(R u113 Z2603 113)⟩,⟨⟨Z470,Z3633,Z470,Z470⟩,Z1179,Z1677,(R u103 Z2819 103)⟩,⟨⟨(R (R Z693 u13 13) u46 46),Z3883,(R (R Z693 u13 13) u46 46),(R (R Z693 u13 13) u46 46)⟩,Z1331,Z2073,Z3043⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3281,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,Z1501,Z2480⟩,⟨⟨Z261,Z3455,Z261,Z261⟩,Z1020,Z1586,Z2639⟩,⟨⟨(R Z506 u73 73),Z3727,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1209,(R u103 Z1816 103),Z2864⟩,⟨⟨Z715,(R (R Z4875 u38 38) u102 102),Z715,Z715⟩,Z1390,(R u105 Z2153 105),Z3085⟩⟩,⟨⟨⟨Z113,Z3303,Z113,Z113⟩,Z903,Z1521,(R u49 Z2526 49)⟩,⟨⟨Z331,Z3515,Z331,Z331⟩,Z1070,Z1610,Z2665⟩,⟨⟨Z548,Z3787,Z548,Z548⟩,Z1231,Z1862,Z2892⟩,⟨⟨Z755,(R Z5666 u42 42),Z755,Z755⟩,Z1414,Z2243,(R Z3184 u46 46)⟩⟩,⟨⟨⟨Z151,Z3332,Z151,Z151⟩,Z941,Z1539,(R u113 Z2557 113)⟩,⟨⟨Z376,Z3572,Z376,Z376⟩,Z1134,Z1648,(R (R Z2758 u38 38) u53 53)⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,Z1247,(R u103 (R u101 Z2018 101) 103),(R Z2993 u121 121)⟩,⟨⟨Z783,(R (R (R (R Z6099 u38 38) u42 42) u43 43) u102 102),Z783,Z783⟩,Z1430,Z2267,(R (R Z3232 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3269,(R u1 Z40 1),(R u1 Z40 1)⟩,Z809,Z1456,(R u103 Z2428 103)⟩,⟨⟨Z181,Z3420,Z181,Z181⟩,Z982,Z1574,(R u113 Z2614 113)⟩,⟨⟨(R (R Z482 u9 9) u42 42),Z3642,(R (R Z482 u9 9) u42 42),(R (R Z482 u9 9) u42 42)⟩,Z1197,Z1771,(R u103 Z2823 103)⟩,⟨⟨(R Z697 u46 46),Z3972,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1355,(R Z2082 u102 102),(R Z3047 u121 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3291,(R u65 Z71 65),(R u65 Z71 65)⟩,Z827,Z1505,Z2484⟩,⟨⟨Z287,Z3462,Z287,Z287⟩,Z1032,Z1592,Z2643⟩,⟨⟨Z512,Z3760,Z512,Z512⟩,Z1213,(R u103 Z1827 103),Z2875⟩,⟨⟨Z720,(R (R (R Z5232 u38 38) u42 42) u102 102),Z720,Z720⟩,Z1394,(R u105 Z2200 105),Z3101⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3307,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1525,(R u49 Z2530 49)⟩,⟨⟨(R u103 Z335 103),Z3530,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1095,Z1614,Z2669⟩,⟨⟨Z558,Z3823,Z558,Z558⟩,Z1235,Z1886,Z2961⟩,⟨⟨Z766,(R (R Z5814 u38 38) u102 102),Z766,Z766⟩,Z1418,Z2255,Z3198⟩⟩,⟨⟨⟨Z155,Z3336,Z155,Z155⟩,Z945,Z1550,(R u49 Z2576 49)⟩,⟨⟨Z382,Z3579,Z382,Z382⟩,Z1142,Z1656,Z2778⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,Z1252,Z2047,Z2999⟩,⟨⟨Z787,(R (R (R Z6103 u38 38) u42 42) u102 102),Z787,Z787⟩,Z1440,Z2368,(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3273,(R u1 Z44 1),(R u1 Z44 1)⟩,Z813,Z1460,(R (R Z2457 u46 46) u47 47)⟩,⟨⟨Z185,Z3433,Z185,Z185⟩,(R Z988 u81 81),Z1578,Z2626⟩,⟨⟨Z498,Z3653,Z498,Z498⟩,Z1201,(R (R Z1778 u97 97) u102 102),(R u103 Z2833 103)⟩,⟨⟨Z705,(R (R (R Z4431 u38 38) u43 43) u102 102),Z705,Z705⟩,Z1359,(R u105 Z2145 105),Z3052⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3295,(R u1 Z91 1),(R u1 Z91 1)⟩,Z895,Z1509,(R u49 Z2490 49)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3467,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1037,Z1602,Z2647⟩,⟨⟨Z529,Z3764,Z529,Z529⟩,Z1217,(R Z1834 u97 97),Z2884⟩,⟨⟨Z724,(R (R (R Z5386 u38 38) u43 43) u102 102),Z724,Z724⟩,Z1402,(R u105 Z2210 105),Z3135⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3311,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,Z1531,(R u113 Z2549 113)⟩,⟨⟨(R u103 Z345 103),Z3536,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1116,Z1618,Z2674⟩,⟨⟨(R Z562 u73 73),Z3829,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1239,(R u103 (R u101 Z2004 101) 103),Z2985⟩,⟨⟨Z775,(R (R (R Z5916 u38 38) u43 43) u102 102),Z775,Z775⟩,Z1422,Z2259,Z3205⟩⟩,⟨⟨⟨Z159,Z3341,Z159,Z159⟩,Z955,Z1556,(R u49 Z2586 49)⟩,⟨⟨Z399,Z3613,Z399,Z399⟩,Z1146,Z1669,(R (R Z2785 u102 102) u117 117)⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z2052 u38 38) u39 39),Z3017⟩,⟨⟨Z791,(R (R (R Z6107 u38 38) u43 43) u102 102),Z791,Z791⟩,Z1444,(R (R Z2377 u102 102) u109 109),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,(R (R (R Z6112 u38 38) u43 43) u102 102),Z796,Z796⟩,Z1449,Z2415⟩,⟨⟨Z174,Z3392,Z174,Z174⟩,Z969,Z1561,(R u49 Z2591 49)⟩,⟨⟨Z404,Z3618,Z404,Z404⟩,Z1170,Z1674,Z2805⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3880,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1307,(R u103 Z2064 103),Z3034⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3278,(R u65 Z64 65),(R u65 Z64 65)⟩,Z818,(R (R Z1490 u13 13) u61 61),Z2471⟩,⟨⟨Z247,Z3451,Z247,Z247⟩,Z1013,Z1583,Z2636⟩,⟨⟨Z503,Z3690,Z503,Z503⟩,Z1206,Z1794,Z2861⟩,⟨⟨Z710,(R (R (R Z4871 u38 38) u42 42) u102 102),Z710,Z710⟩,Z1382,(R u105 Z2150 105),Z3076⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3300,(R u1 Z102 1),(R u1 Z102 1)⟩,Z900,Z1515,(R u49 Z2523 49)⟩,⟨⟨Z308,Z3510,Z308,Z308⟩,Z1042,Z1607,Z2662⟩,⟨⟨Z545,Z3782,Z545,Z545⟩,Z1228,Z1859,Z2889⟩,⟨⟨(R Z749 u47 47),(R (R (R Z5641 u38 38) u42 42) u102 102),(R Z749 u47 47),(R Z749 u47 47)⟩,Z1411,Z2240,(R (R Z3179 u46 46) u61 61)⟩⟩,⟨⟨⟨Z148,Z3328,Z148,Z148⟩,(R Z933 u81 81),Z1536,(R u113 Z2554 113)⟩,⟨⟨Z369,Z3563,Z369,Z369⟩,Z1128,Z1637,Z2747⟩,⟨⟨Z587,Z3858,Z587,Z587⟩,Z1244,(R u103 (R u101 Z2015 101) 103),Z2990⟩,⟨⟨Z780,(R (R Z6039 u38 38) u102 102),Z780,Z780⟩,Z1427,Z2264,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3266,(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,Z1453,(R u103 Z2425 103)⟩,⟨⟨Z178,Z3397,Z178,Z178⟩,Z979,Z1565,(R u113 Z2604 113)⟩,⟨⟨Z471,Z3635,Z471,Z471⟩,Z1189,Z1731,Z2820⟩,⟨⟨(R (R Z694 u13 13) u46 46),Z3884,(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,Z1333,Z2074,Z3044⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3282,(R u65 Z68 65),(R u65 Z68 65)⟩,Z822,Z1502,Z2481⟩,⟨⟨Z264,Z3456,Z264,Z264⟩,Z1026,Z1589,Z2640⟩,⟨⟨(R Z507 u73 73),Z3756,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1210,(R u103 Z1817 103),Z2865⟩,⟨⟨Z716,(R (R (R Z5061 u38 38) u42 42) u102 102),Z716,Z716⟩,Z1391,Z2169,Z3096⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3304,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z908 u17 17),Z1522,(R u49 Z2527 49)⟩,⟨⟨Z332,Z3519,Z332,Z332⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1611,Z2666⟩,⟨⟨Z555,Z3789,Z555,Z555⟩,Z1232,Z1863,Z2946⟩,⟨⟨Z756,(R (R (R Z5746 u38 38) u42 42) u102 102),Z756,Z756⟩,Z1415,(R (R Z2245 u42 42) u43 43),Z3190⟩⟩,⟨⟨⟨Z152,Z3333,Z152,Z152⟩,Z942,Z1544,(R u113 Z2558 113)⟩,⟨⟨Z377,Z3575,Z377,Z377⟩,Z1136,Z1649,Z2771⟩,⟨⟨Z591,Z3862,Z591,Z591⟩,Z1248,(R u103 (R u101 Z2019 101) 103),(R Z2994 u121 121)⟩,⟨⟨Z784,(R (R (R Z6100 u38 38) u42 42) u102 102),Z784,Z784⟩,Z1431,Z2268,(R (R Z3234 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3270,(R u1 Z41 1),(R u1 Z41 1)⟩,Z810,Z1457,(R Z2431 u109 109)⟩,⟨⟨Z182,Z3422,Z182,Z182⟩,(R Z983 u81 81),Z1575,(R u113 Z2615 113)⟩,⟨⟨(R (R Z484 u9 9) u42 42),Z3645,(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,Z1198,Z1772,(R u103 Z2830 103)⟩,⟨⟨Z698,(R (R (R Z4177 u38 38) u42 42) u102 102),Z698,Z698⟩,Z1356,(R u105 Z2101 105),(R Z3048 u121 121)⟩⟩,⟨⟨⟨Z87,Z3292,Z87,Z87⟩,Z828,Z1506,Z2485⟩,⟨⟨Z290,Z3463,Z290,Z290⟩,Z1033,Z1599,Z2644⟩,⟨⟨Z517,Z3761,Z517,Z517⟩,Z1214,(R u103 Z1828 103),Z2881⟩,⟨⟨Z721,(R (R (R Z5233 u38 38) u43 43) u102 102),Z721,Z721⟩,Z1395,(R u105 Z2207 105),Z3102⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3308,(R u65 Z125 65),(R u65 Z125 65)⟩,Z923,Z1526,(R u49 Z2531 49)⟩,⟨⟨(R u103 Z336 103),Z3531,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1111,Z1615,Z2670⟩,⟨⟨(R Z559 u73 73),Z3826,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1236,Z1887,Z2964⟩,⟨⟨Z772,(R (R (R Z5837 u38 38) u42 42) u102 102),Z772,Z772⟩,Z1419,Z2256,Z3199⟩⟩,⟨⟨⟨Z156,Z3337,Z156,Z156⟩,Z946,Z1551,(R u49 Z2577 49)⟩,⟨⟨Z387,Z3589,Z387,Z387⟩,Z1143,Z1662,(R (R Z2781 u102 102) u117 117)⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,Z1253,Z2048,Z3004⟩,⟨⟨Z788,(R (R (R Z6104 u38 38) u42 42) u102 102),Z788,Z788⟩,Z1441,Z2371,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3274,(R u1 Z45 1),(R u1 Z45 1)⟩,Z814,Z1461,(R (R Z2458 u46 46) u47 47)⟩,⟨⟨Z186,Z3434,Z186,Z186⟩,Z989,Z1579,Z2628⟩,⟨⟨Z499,Z3654,Z499,Z499⟩,Z1202,(R (R Z1779 u97 97) u102 102),(R Z2835 u117 117)⟩,⟨⟨Z706,(R (R (R Z4661 u38 38) u42 42) u102 102),Z706,Z706⟩,Z1360,(R u105 Z2146 105),Z3053⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3296,(R u1 Z92 1),(R u1 Z92 1)⟩,Z896,Z1510,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3495,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1038,Z1603,Z2648⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z3773,(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,Z1218,Z1837,Z2885⟩,⟨⟨Z741,(R (R Z5388 u38 38) u102 102),Z741,Z741⟩,Z1407,(R u105 Z2211 105),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z139,Z3312,Z139,Z139⟩,Z927,Z1532,(R u113 Z2550 113)⟩,⟨⟨(R u103 Z346 103),Z3539,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1117,Z1620,Z2679⟩,⟨⟨(R Z564 u73 73),Z3830,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1240,(R u103 (R u101 Z2005 101) 103),Z2986⟩,⟨⟨Z776,(R (R (R Z5981 u38 38) u42 42) u102 102),Z776,Z776⟩,Z1423,Z2260,Z3206⟩⟩,⟨⟨⟨Z160,Z3343,Z160,Z160⟩,Z956,Z1557,(R u49 Z2587 49)⟩,⟨⟨Z400,Z3614,Z400,Z400⟩,Z1147,Z1670,Z2787⟩,⟨⟨Z617,Z3876,Z617,Z617⟩,Z1281,(R (R Z2054 u38 38) u39 39),Z3030⟩,⟨⟨Z792,(R (R (R Z6108 u38 38) u43 43) u102 102),Z792,Z792⟩,Z1445,(R (R Z2379 u102 102) u109 109),Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3263,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z797,(R (R (R Z6113 u38 38) u43 43) u102 102),Z797,Z797⟩,Z1450,(R u103 Z2416 103)⟩,⟨⟨Z175,Z3393,Z175,Z175⟩,Z970,Z1562,Z2600⟩,⟨⟨Z405,Z3619,Z405,Z405⟩,Z1171,Z1675,(R (R Z2810 u39 39) u53 53)⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,Z1326,(R u103 Z2065 103),Z3035⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3279,(R u65 Z65 65),(R u65 Z65 65)⟩,Z819,Z1498,Z2475⟩,⟨⟨Z258,Z3452,Z258,Z258⟩,Z1014,Z1584,Z2637⟩,⟨⟨Z504,Z3691,Z504,Z504⟩,Z1207,(R (R (R Z1810 u33 33) u39 39) u43 43),Z2862⟩,⟨⟨Z712,(R (R (R Z4872 u38 38) u43 43) u102 102),Z712,Z712⟩,Z1385,(R u105 Z2151 105),Z3077⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3301,(R u1 Z103 1),(R u1 Z103 1)⟩,Z901,Z1519,(R u49 Z2524 49)⟩,⟨⟨Z317,Z3512,Z317,Z317⟩,Z1044,Z1608,Z2663⟩,⟨⟨Z546,Z3783,Z546,Z546⟩,Z1229,Z1860,Z2890⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R (R Z5642 u38 38) u43 43) u102 102),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z1412,Z2241,(R (R Z3181 u46 46) u61 61)⟩⟩,⟨⟨⟨Z149,Z3330,Z149,Z149⟩,(R Z934 u81 81),Z1537,(R u113 Z2555 113)⟩,⟨⟨Z374,Z3564,Z374,Z374⟩,Z1131,Z1646,Z2749⟩,⟨⟨Z588,Z3859,Z588,Z588⟩,Z1245,(R u103 (R u101 Z2016 101) 103),Z2991⟩,⟨⟨Z781,(R (R Z6040 u38 38) u102 102),Z781,Z781⟩,Z1428,Z2265,Z3216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3267,(R u1 Z38 1),(R u1 Z38 1)⟩,Z807,Z1454,(R u103 Z2426 103)⟩,⟨⟨Z179,Z3399,Z179,Z179⟩,Z980,Z1572,(R u113 Z2605 113)⟩,⟨⟨Z473,Z3639,Z473,Z473⟩,Z1195,Z1747,(R u103 Z2821 103)⟩,⟨⟨(R (R Z695 u13 13) u46 46),Z3885,(R (R Z695 u13 13) u46 46),(R (R Z695 u13 13) u46 46)⟩,Z1342,Z2075,Z3045⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3283,(R u65 Z69 65),(R u65 Z69 65)⟩,Z823,Z1503,Z2482⟩,⟨⟨Z284,Z3458,Z284,Z284⟩,Z1028,Z1590,Z2641⟩,⟨⟨(R Z509 u73 73),Z3758,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1211,Z1819,Z2866⟩,⟨⟨Z718,(R (R (R Z5062 u38 38) u43 43) u102 102),Z718,Z718⟩,Z1392,(R u105 Z2197 105),Z3099⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3305,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,Z1523,(R u49 Z2528 49)⟩,⟨⟨(R u103 Z333 103),Z3527,(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1612,Z2667⟩,⟨⟨Z556,Z3814,Z556,Z556⟩,Z1233,Z1884,Z2957⟩,⟨⟨Z758,(R (R (R Z5747 u38 38) u43 43) u102 102),Z758,Z758⟩,Z1416,(R (R Z2246 u42 42) u43 43),Z3192⟩⟩,⟨⟨⟨Z153,Z3334,Z153,Z153⟩,Z943,Z1546,Z2574⟩,⟨⟨Z378,Z3577,Z378,Z378⟩,Z1137,Z1650,Z2773⟩,⟨⟨Z597,Z3863,Z597,Z597⟩,Z1249,(R u103 Z2028 103),(R Z2996 u121 121)⟩,⟨⟨Z785,(R (R (R Z6101 u38 38) u42 42) u102 102),Z785,Z785⟩,Z1432,Z2274,(R (R Z3235 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3271,(R u1 Z42 1),(R u1 Z42 1)⟩,Z811,Z1458,Z2435⟩,⟨⟨Z183,Z3424,Z183,Z183⟩,(R Z984 u81 81),Z1576,(R u113 Z2616 113)⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,Z1199,Z1773,Z2831⟩,⟨⟨Z702,(R (R (R Z4178 u38 38) u43 43) u102 102),Z702,Z702⟩,Z1357,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3293,(R u1 Z89 1),(R u1 Z89 1)⟩,Z883,Z1507,Z2486⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3464,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1034,Z1600,Z2645⟩,⟨⟨Z518,Z3762,Z518,Z518⟩,Z1215,(R u103 Z1829 103),Z2882⟩,⟨⟨Z722,(R Z5251 u42 42),Z722,Z722⟩,Z1400,(R u105 Z2208 105),Z3103⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3309,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,Z1529,(R u49 Z2532 49)⟩,⟨⟨Z343,Z3533,Z343,Z343⟩,Z1114,Z1616,Z2671⟩,⟨⟨(R Z560 u73 73),Z3827,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1237,Z1888,Z2983⟩,⟨⟨Z773,(R (R (R Z5838 u38 38) u43 43) u102 102),Z773,Z773⟩,Z1420,Z2257,Z3200⟩⟩,⟨⟨⟨Z157,Z3339,Z157,Z157⟩,Z953,Z1552,(R u49 Z2578 49)⟩,⟨⟨Z393,Z3591,Z393,Z393⟩,Z1144,Z1665,(R (R Z2783 u102 102) u117 117)⟩,⟨⟨Z614,Z3873,Z614,Z614⟩,Z1254,Z2049,Z3006⟩,⟨⟨Z789,(R (R (R Z6105 u38 38) u42 42) u102 102),Z789,Z789⟩,Z1442,Z2374,Z3243⟩⟩⟩,⟨⟨⟨⟨Z61,Z3275,Z61,Z61⟩,Z815,Z1465,(R (R Z2459 u46 46) u47 47)⟩,⟨⟨Z187,Z3436,Z187,Z187⟩,Z1010,Z1580,Z2633⟩,⟨⟨Z500,Z3656,Z500,Z500⟩,Z1203,(R (R Z1780 u97 97) u102 102),Z2840⟩,⟨⟨Z707,(R (R (R Z4662 u38 38) u43 43) u102 102),Z707,Z707⟩,Z1372,(R u105 Z2147 105),Z3055⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3297,(R u1 Z99 1),(R u1 Z99 1)⟩,Z897,Z1511,(R u113 Z2506 113)⟩,⟨⟨Z300,Z3506,Z300,Z300⟩,Z1039,Z1604,Z2659⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z3776,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,Z1219,Z1848,Z2886⟩,⟨⟨(R (R Z746 u13 13) u47 47),(R (R Z5389 u38 38) u102 102),(R (R Z746 u13 13) u47 47),(R (R Z746 u13 13) u47 47)⟩,Z1408,(R u105 Z2212 105),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z141,Z3313,Z141,Z141⟩,Z928,Z1533,(R u113 Z2551 113)⟩,⟨⟨(R Z347 u69 69),Z3540,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1118,Z1622,Z2680⟩,⟨⟨Z565,Z3831,Z565,Z565⟩,Z1241,(R u103 (R u101 Z2006 101) 103),Z2987⟩,⟨⟨Z777,(R (R (R Z5982 u38 38) u43 43) u102 102),Z777,Z777⟩,Z1424,Z2261,Z3207⟩⟩,⟨⟨⟨Z161,Z3345,Z161,Z161⟩,(R Z962 u17 17),Z1558,(R u49 Z2588 49)⟩,⟨⟨Z401,Z3615,Z401,Z401⟩,Z1163,Z1671,Z2792⟩,⟨⟨Z647,Z3877,Z647,Z647⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u103 Z2061 103),Z3031⟩,⟨⟨Z793,(R (R (R Z6109 u38 38) u43 43) u102 102),Z793,Z793⟩,Z1446,(R (R Z2380 u102 102) u109 109),Z3258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44884 ok44884)
