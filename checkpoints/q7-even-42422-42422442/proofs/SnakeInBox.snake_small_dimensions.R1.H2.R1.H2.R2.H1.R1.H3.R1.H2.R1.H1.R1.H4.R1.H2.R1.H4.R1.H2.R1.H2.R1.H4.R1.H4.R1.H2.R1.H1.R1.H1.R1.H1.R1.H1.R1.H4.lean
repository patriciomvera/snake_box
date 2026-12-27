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
private def s47539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 16644735096) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719529) (lf 9150593986187843141784)) (node (node (lf 110510650499207) (lf 3424517) (lf 110510650499207) (lf 110510650499207)) (lf 56628540203047) (lf 106115557138589) (lf 15638241445)) (node (node (lf 7674638256168252850316) (lf 3359031) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91277957880799342247591950) (lf 106115557171361) (lf 62129722662957)) (node (node (lf 7969822186296669536392) (lf 3178869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 1810573) (lf 69827109511271))) (node (node (node (lf 10000343173) (lf 2105473) (lf 10000343173) (lf 10000343173)) (lf 106113677893785) (lf 7084382990303170461848) (lf 140202699579551)) (node (node (lf 24740957921293) (lf 3440913) (lf 24740957921293) (lf 24740957921293)) (lf 89462576903014139050622984) (lf 35738356211743) (lf 108203214782563847118569510)) (node (node (lf 117108525670533) (lf 3522881) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622125) (lf 178127595151364) (lf 69826572574767)) (node (node (lf 121506572230805) (lf 3506557) (lf 121506572230805) (lf 121506572230805)) (lf 101716973625493) (lf 123709085524113) (lf 1117028512710705334))) (node (node (node (lf 2617434119) (lf 70926889394241) (lf 2617434119) (lf 2617434119)) (lf 24741763391493) (lf 105015911211163) (lf 141302345474265)) (node (node (lf 17043571204103) (lf 3440925) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 106115691405471) (lf 66527500755017)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446953) (lf 127007083520135) (lf 111225898279995991730552880)) (node (node (lf 1288063580436160526) (lf 963862689434894360) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 93696104730989123407757334) (lf 14564384967) (lf 136905775456441))) (node (node (node (lf 13745036271623) (lf 141304224751841) (lf 13745036271623) (lf 13745036271623)) (lf 99517413499013) (lf 35738221977629) (lf 1884388)) (node (node (lf 82209907356971112272592904) (lf 3457321) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 130304007577765) (lf 9371810785588751483038) (lf 136904835915977)) (node (node (lf 84628054144109948558278664) (lf 3506533) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106114751766673) (lf 119311039013001) (lf 1675407239156768868)) (node (node (lf 1318945) (lf 14228553780) (lf 1318945) (lf 1318945)) (lf 66524279136297) (lf 1549291054346862616) (lf 70926889492541)))) (node (node (node (node (lf 1089541) (lf 1720445434923434046) (lf 1089541) (lf 1089541)) (node (lf 53330676293649) (lf 15302574180) (lf 53330676293649) (lf 53330676293649)) (lf 136901614297257) (lf 123709890928797)) (node (node (lf 84122371432581) (lf 3490053) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196615) (lf 139101174472861) (lf 9003074085041038983332)) (node (node (lf 15944596496389) (lf 3522871) (lf 15944596496389) (lf 15944596496389)) (lf 131404458762415) (lf 106115288670369) (lf 1639378441399468076)) (node (node (lf 10604478619) (lf 3408249) (lf 10604478619) (lf 10604478619)) (lf 93089501971846011145191444) (lf 62128917192777) (lf 1684415537855905846))) (node (node (node (lf 13221601413) (lf 70927023841345) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 9150449853405299277976) (lf 70925010280529)) (node (node (lf 1206988891270258692) (lf 3277077) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 89464347826477860678582280) (lf 69823350956063) (lf 15638257831)) (node (node (lf 954848893111279748) (lf 3293509) (lf 954848893111279748) (lf 954848893111279748)) (lf 26941189333009) (lf 125908377215173) (lf 140203907735727)) (node (node (lf 8117288054694580748428) (lf 3408255) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9002839869819446395028) (lf 1753300) (lf 66528440393785))) (node (node (node (lf 9597689991) (lf 70926084087873) (lf 9597689991) (lf 9597689991)) (lf 55528088969221) (lf 138001260109995) (lf 123709622460577)) (node (node (lf 1215997190170861574) (lf 3359007) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 163831125229611) (lf 106115691307167) (lf 62129454227529)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 126458200121478) (lf 141303419347121)) (node (node (lf 122606352326811) (lf 14362574876) (lf 122606352326811) (lf 122606352326811)) (lf 9076626847213796245654) (lf 16577716439) (lf 9445854497302812360920))) (node (node (node (lf 40133852209159) (lf 141304224555201) (lf 40133852209159) (lf 40133852209159)) (lf 810742502202318980) (lf 68723839311901) (lf 7047258181)) (node (node (lf 82209907429036952849055752) (lf 3391789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486540) (lf 70922862567481) (lf 132506789388489)) (node (node (lf 88520954929289) (lf 3424615) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607913) (lf 8560226109437932765320) (lf 136905641205973)) (node (node (lf 53328528793629) (lf 14228602938) (lf 53328528793629) (lf 53328528793629)) (lf 66524816023605) (lf 123709622509721) (lf 1711438235534458940)))) (node (node (node (node (lf 1409392645) (lf 141304358887615) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954589) (lf 16913186940) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184565) (lf 16980353237)) (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774343) (lf 139100905906333) (lf 7047274567)) (node (node (lf 1243022086335799300) (lf 3506491) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 7010555477762724118670) (lf 7121298999747529801888) (lf 16175177901)) (node (node (lf 18143888187405) (lf 3506553) (lf 18143888187405) (lf 18143888187405)) (lf 103916265447603) (lf 1513271053890756680) (lf 136905775440087))) (node (node (node (lf 1105927) (lf 70927023743073) (lf 1105927) (lf 1105927)) (lf 123708011454609) (lf 1414164371881812010) (lf 1585320401054597152)) (node (node (lf 95118293082253) (lf 3375385) (lf 95118293082253) (lf 95118293082253)) (lf 101716168319113) (lf 69823216705583) (lf 16577781959)) (node (node (lf 1237015) (lf 3260743) (lf 1237015) (lf 1237015)) (lf 62125695688721) (lf 15369543813) (lf 139654084812974)) (node (node (lf 8117414157133615890572) (lf 3539327) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638441930791) (lf 14564368533) (lf 70926620893241))) (node (node (node (lf 10134610055) (lf 141304359002305) (lf 10134610055) (lf 10134610055)) (lf 55528894275589) (lf 35738222026805) (lf 8302034753247350751392)) (node (node (lf 96217938911367) (lf 3490079) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 105015911309471) (lf 57731139051561)) (node (node (lf 118209782145159) (lf 3473761) (lf 118209782145159) (lf 118209782145159)) (lf 97318524493969) (lf 57730333810761) (lf 9445818464107209818288)) (node (node (lf 122606218076311) (lf 14228455464) (lf 122606218076311) (lf 122606218076311)) (lf 35737953558581) (lf 16577650839) (lf 9445854497302006923448))) (node (node (node (lf 40133315338245) (lf 141303419248833) (lf 40133315338245) (lf 40133315338245)) (lf 1368103) (lf 68723570745373) (lf 7315693605)) (node (node (lf 114910844559503) (lf 3359023) (lf 114910844559503) (lf 114910844559503)) (lf 34637904994343) (lf 96718788228421268288176160) (lf 128108474212521)) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (lf 8855234388183685070992) (lf 1712325) (lf 139104664461493)) (node (node (lf 35736342749201) (lf 14228717640) (lf 35736342749201) (lf 35736342749201)) (lf 35737953443865) (lf 123709622493385) (lf 141304224653501)))) (node (node (node (node (lf 4630683653) (lf 9445881521099733975230) (lf 4630683653) (lf 4630683653)) (lf 106113677910161) (lf 106115288604825) (lf 1135030266232471708)) (node (node (lf 7379454317793767399556) (lf 3260685) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 127005875298439) (lf 35738356244527) (lf 7449927719)) (node (node (lf 99516071190661) (lf 3408193) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715618958) (lf 9445602264933327044768) (lf 1135039063399366828)) (node (node (lf 1279039888305586188) (lf 3391869) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 134702322573477) (lf 14027399313) (lf 140204310323383))) (node (node (node (lf 4764803079) (lf 70926889590881) (lf 4764803079) (lf 4764803079)) (lf 8265006124671624741008) (lf 138001394393267) (lf 12987084341976047943712)) (node (node (lf 11610988677) (lf 3490073) (lf 11610988677) (lf 11610988677)) (lf 6789194545579406164104) (lf 69823216672799) (lf 1908841)) (node (node (lf 30238650327047) (lf 3424585) (lf 30238650327047) (lf 30238650327047)) (lf 35737416605713) (lf 56629748359175) (lf 111225898279995991999184976)) (node (node (lf 34636696838159) (lf 14362394630) (lf 34636696838159) (lf 34636696838159)) (lf 34638307581975) (lf 14295802005) (lf 113643491687329514818043960))) (node (node (node (lf 13355901063) (lf 141304358904033) (lf 13355901063) (lf 13355901063)) (lf 125905692598437) (lf 68723570860085) (lf 9445746396616225063072)) (node (node (lf 95668115988614) (lf 3326247) (lf 95668115988614) (lf 95668115988614)) (lf 90673421184014633310388236) (lf 105015642808479) (lf 66527500509225)) (node (node (lf 48932092846103) (lf 3162467) (lf 48932092846103) (lf 48932092846103)) (lf 132503030849681) (lf 99135754527523827993837576) (lf 68727597867109)) (node (node (lf 8191210140627843104918) (lf 131952938975276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953558569) (lf 53332287234073) (lf 17047707834))) (node (node (node (lf 40133852274697) (lf 3162371) (lf 40133852274697) (lf 40133852274697)) (lf 30239321546759) (lf 139101174472891) (lf 107598678076773038304034852)) (node (node (lf 114910844559497) (lf 3277107) (lf 114910844559497) (lf 114910844559497)) (lf 34637770711055) (lf 106115691389105) (lf 9150666052579047833768)) (node (node (lf 119309428007049) (lf 3457393) (lf 119309428007049) (lf 119309428007049)) (lf 102816619602099) (lf 1810629) (lf 1135043461982748852)) (node (node (lf 35736342732825) (lf 15034122336) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719541) (lf 119311307448473) (lf 9445872513900345000124))))) (node (node (node (node (node (lf 17314136068) (lf 69826975227967) (lf 17314136068) (lf 17314136068)) (node (lf 35736342700049) (lf 16913170556) (lf 35736342700049) (lf 35736342700049)) (lf 106115288719513) (lf 9150593986187708924056)) (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (lf 56628540137479) (lf 139101174472885) (lf 16443613413)) (node (node (lf 7674638256168252850312) (lf 3424567) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91277957943850287122169870) (lf 141300197728441) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 64325255864357) (lf 1941645) (lf 69827109511223))) (node (node (node (lf 11074084997) (lf 70927023841401) (lf 11074084997) (lf 11074084997)) (lf 123705863938201) (lf 9150449853405433594024) (lf 139653010940062)) (node (node (lf 24740957888517) (lf 3457297) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678582308) (lf 69823350956087) (lf 16040927463)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (lf 26941189365777) (lf 14295834821) (lf 69826438291503)) (node (node (lf 88521223348365) (lf 3539325) (lf 88521223348365) (lf 88521223348365)) (lf 134702322458773) (lf 132506252353681) (lf 1144050110474928310))) (node (node (node (lf 4764917767) (lf 70926621089889) (lf 4764917767) (lf 4764917767)) (lf 55528357437477) (lf 138001528610987) (lf 123709890961569)) (node (node (lf 25839664226311) (lf 3473693) (lf 25839664226311) (lf 25839664226311)) (lf 8560118009301034107016) (lf 106115691372719) (lf 66527500754985)) (node (node (lf 118208171548823) (lf 3244369) (lf 118208171548823) (lf 118208171548823)) (lf 62125695639569) (lf 127008023044231) (lf 111225898279994892218925104)) (node (node (lf 10551816850933027094542) (lf 14228324376) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 7010591510958326464662) (lf 16577667287) (lf 141303956283625))) (node (node (node (lf 22541129293831) (lf 141304224751809) (lf 22541129293831) (lf 22541129293831)) (lf 125906229502117) (lf 68723839311925) (lf 1876069)) (node (node (lf 82209907429028706310520840) (lf 3506473) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 130304812916909) (lf 1581121) (lf 136904835915945)) (node (node (lf 84628054252196339615170568) (lf 3539301) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 132504104607917) (lf 128107132035209) (lf 139104933028069)) (node (node (lf 18144022470681) (lf 14362771508) (lf 18144022470681) (lf 18144022470681)) (lf 66524279136281) (lf 1549304248956297240) (lf 68727329366077)))) (node (node (node (node (lf 872488965) (lf 1720444884563640382) (lf 872488965) (lf 872488965)) (node (lf 88521357631641) (lf 15436791910) (lf 88521357631641) (lf 88521357631641)) (lf 136901614297241) (lf 16980386013)) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 103915996946589) (lf 1892455)) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (lf 131403519221903) (lf 141300197695665) (lf 16175177957)) (node (node (lf 12483526811) (lf 3424633) (lf 12483526811) (lf 12483526811)) (lf 93091568025198314593337380) (lf 53331750363153) (lf 140204444672231))) (node (node (node (lf 11074183301) (lf 70927023808625) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 34638576115755) (lf 70925010280481)) (node (node (lf 86321394720901) (lf 3162391) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678565896) (lf 34638576148511) (lf 16577847527)) (node (node (lf 954862087519273109) (lf 3342661) (lf 954862087519273109) (lf 954862087519273109)) (lf 62125695688745) (lf 117111478853765) (lf 140203773452463)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9002857884217955877012) (lf 14832836821) (lf 66528440295513))) (node (node (node (lf 10134560903) (lf 141304359002361) (lf 10134560903) (lf 10134560903)) (lf 29140078338053) (lf 138001260109979) (lf 141302345441441)) (node (node (lf 87420906365063) (lf 3408159) (lf 87420906365063) (lf 87420906365063)) (lf 102816082665643) (lf 140200686117039) (lf 62129454227497)) (node (node (lf 100615985488007) (lf 3375457) (lf 100615985488007) (lf 100615985488007)) (lf 97318524526737) (lf 1646665) (lf 9445818464107210014928)) (node (node (lf 105014166282383) (lf 14228373534) (lf 105014166282383) (lf 105014166282383)) (lf 9076653869361651826838) (lf 14967038103) (lf 9445854497302812360888))) (node (node (node (lf 40134925950983) (lf 141303956250849) (lf 40134925950983) (lf 40134925950983)) (lf 1026919682631073957) (lf 33538661785629) (lf 7047258149)) (node (node (lf 97316511015049) (lf 3440941) (lf 97316511015049) (lf 97316511015049)) (lf 8707709974640019669132) (lf 96716463925156082222497824) (lf 132506789388457)) (node (node (lf 101715631349911) (lf 3457383) (lf 101715631349911) (lf 101715631349911)) (lf 132503030800529) (lf 8560262138234951729288) (lf 136905641205941)) (node (node (lf 18144022437905) (lf 14362820666) (lf 18144022437905) (lf 18144022437905)) (lf 31339638497305) (lf 136903762043081) (lf 1711436585663037500)))) (node (node (node (node (lf 2483134469) (lf 141304358756543) (lf 2483134469) (lf 2483134469)) (node (lf 88521357598865) (lf 17047404670) (lf 88521357598865) (lf 88521357598865)) (lf 101716973658265) (lf 14832803997)) (node (node (lf 110512261111941) (lf 3457287) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360903) (lf 9298023808194401697948) (lf 7047274535)) (node (node (lf 86321931657349) (lf 3522875) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715651750) (lf 9445602264933595545776) (lf 16980484325)) (node (node (lf 33537319477269) (lf 3539321) (lf 33537319477269) (lf 33537319477269)) (lf 101716973740197) (lf 1513271053890756624) (lf 136905775440055))) (node (node (node (lf 1006706695) (lf 70927023743041) (lf 1006706695) (lf 1006706695)) (lf 7084274890716363292816) (lf 1414164371814629418) (lf 1585337444088872992)) (node (node (lf 10537279629) (lf 3408153) (lf 10537279629) (lf 10537279629)) (lf 101716705222793) (lf 69823216705567) (lf 16577781927)) (node (node (lf 17044108140551) (lf 3342663) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605737) (lf 125908377182341) (lf 139654017630382)) (node (node (lf 1302559) (lf 14228160516) (lf 1302559) (lf 1302559)) (lf 34638441930775) (lf 16443482325) (lf 113643749955258445950943320))) (node (node (node (lf 11208351879) (lf 141304358969585) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370608644) (lf 35738222026797) (lf 9445746397716005191840)) (node (node (lf 86871083442310) (lf 3522847) (lf 86871083442310) (lf 86871083442310)) (lf 33538124849165) (lf 140200551866551) (lf 66528037642313)) (node (node (lf 963870386419851398) (lf 3490145) (lf 963870386419851398) (lf 963870386419851398)) (lf 132503030849705) (lf 99135754527527676485877828) (lf 9445818464106941382832)) (node (node (lf 122606218076303) (lf 14362673192) (lf 122606218076303) (lf 122606218076303)) (lf 31339772813353) (lf 9076798002144061472918) (lf 9445854496202495295672))) (node (node (node (lf 22541666164741) (lf 9482770506747171700928) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 106115557187765) (lf 7852564549)) (node (node (lf 97317584773261) (lf 3408175) (lf 97317584773261) (lf 97317584773261)) (lf 26941189316623) (lf 96718788228421268019740704) (lf 136905372803273)) (node (node (lf 119309428007061) (lf 3375473) (lf 119309428007061) (lf 119309428007061)) (lf 1466419) (lf 1810641) (lf 139104664330421)) (node (node (lf 53328528793617) (lf 14362935368) (lf 53328528793617) (lf 53328528793617)) (lf 66524816023593) (lf 136904298930389) (lf 141304224522429)))) (node (node (node (node (lf 4630814725) (lf 9445881521099197104318) (lf 4630814725) (lf 4630814725)) (lf 123705863954577) (lf 136902151184553) (lf 140202833862871)) (node (node (lf 1155085) (lf 3260687) (lf 1155085) (lf 1155085)) (lf 1035923583082487942) (lf 35738356244511) (lf 7986798663)) (node (node (lf 117108257235077) (lf 3440961) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959233624260750) (lf 9445602263833815416992) (lf 1957999)) (node (node (lf 1279055281669775380) (lf 3416479) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 134702322573461) (lf 16175079633) (lf 140204310192311))) (node (node (node (lf 1543626759) (lf 70926889590849) (lf 1543626759) (lf 1543626759)) (lf 8265006124671490523280) (lf 103916399583387) (lf 123710025212065)) (node (node (lf 11611119757) (lf 3522841) (lf 11611119757) (lf 11611119757)) (lf 8560118009301034123428) (lf 69823216607263) (lf 66528037642343)) (node (node (lf 1252030384833748998) (lf 3457353) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 62126769446957) (lf 179227241013254) (lf 111225898279995991999184944)) (node (node (lf 10551816850933027094542) (lf 14228258832) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 65425170161687) (lf 16443416725) (lf 113643749955258445145505848))) (node (node (node (lf 13356032135) (lf 141304358904001) (lf 13356032135) (lf 13356032135)) (lf 99517145063557) (lf 68723570860077) (lf 843877)) (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (lf 90673421238059478307602444) (lf 140200551833775) (lf 136905372803303)) (node (node (lf 48930482233365) (lf 3391845) (lf 48930482233365) (lf 48930482233365)) (lf 106114751766697) (lf 99135754527527676485877768) (lf 68727597867061)) (node (node (lf 8191210140627843104910) (lf 14228504622) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35737953558553) (lf 66526963769369) (lf 2072701))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 103916399665309) (lf 15906709733)) (node (node (lf 6493974569610265067656) (lf 3391797) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 61026049777679) (lf 141300197744817) (lf 9150666052578913616040)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12483723443) (lf 1941701) (lf 1117027413064843444)) (node (node (lf 53328528777241) (lf 15302557796) (lf 53328528777241) (lf 53328528777241)) (lf 101717107974313) (lf 136903762026649) (lf 9445872513899808129212))))) (node (node (node (node (node (lf 1106053) (lf 1720445434923499630) (lf 1106053) (lf 1106053)) (node (lf 53328528744465) (lf 17047388286) (lf 53328528744465) (lf 53328528744465)) (lf 136902151184567) (lf 15101305045)) (node (node (lf 110511187370119) (lf 3457285) (lf 110511187370119) (lf 110511187370119)) (lf 10847144912193109417990) (lf 106115557073053) (lf 15906676901)) (node (node (lf 7674638256168252833928) (lf 3473719) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91277957943850287122137102) (lf 106115557105825) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 3277175) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 1062970472298741900) (lf 66528440279095))) (node (node (node (lf 13221568645) (lf 70927023841393) (lf 13221568645) (lf 13221568645)) (lf 106113677893777) (lf 9150418326558640242840) (lf 139652943757470)) (node (node (lf 1206988890464952324) (lf 3490065) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 89464347790445215167578120) (lf 35738356146207) (lf 16577798375)) (node (node (lf 117110136283269) (lf 3227973) (lf 117110136283269) (lf 117110136283269)) (lf 62125695688749) (lf 15369576645) (lf 140203907735783)) (node (node (lf 121508719763613) (lf 3359103) (lf 121508719763613) (lf 121508719763613)) (lf 6936804533563976614036) (lf 1080987069898621072) (lf 2039929))) (node (node (node (lf 4765048839) (lf 70926621089857) (lf 4765048839) (lf 4765048839)) (lf 29139809902597) (lf 138001528610971) (lf 141302345474209)) (node (node (lf 25840603766799) (lf 3490077) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 106115691372703) (lf 57731273269289)) (node (node (lf 100615582834823) (lf 3178841) (lf 100615582834823) (lf 100615582834823)) (lf 62126769446929) (lf 126458200129735) (lf 141303419363561)) (node (node (lf 1288063580368977934) (lf 14362542104) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 9076653869361651925158) (lf 14564384919) (lf 141303956283577))) (node (node (node (lf 40133315338247) (lf 141304224686305) (lf 40133315338247) (lf 40133315338247)) (lf 125905692565637) (lf 35738221912093) (lf 7315726437)) (node (node (lf 82209907429036952849072140) (lf 3522857) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 6936768500368374268044) (lf 35738356260921) (lf 128108608430249)) (node (node (lf 84628054252200188107210760) (lf 3359079) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030833297) (lf 8560262142083443769540) (lf 139104933028053)) (node (node (lf 18144022470673) (lf 14228570166) (lf 18144022470673) (lf 18144022470673)) (lf 35737953542185) (lf 123709622509769) (lf 1711438235534524524)))) (node (node (node (node (lf 1409359877) (lf 141304358953199) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631633) (lf 16107880560) (lf 88521357631633) (lf 88521357631633)) (lf 106115288703145) (lf 15101304989)) (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (lf 100616656707719) (lf 139100905971885) (lf 7449944167)) (node (node (lf 29138736029701) (lf 3391803) (lf 29138736029701) (lf 29138736029701)) (lf 131403384971431) (lf 141300197695649) (lf 132507057823917)) (node (node (lf 12483543195) (lf 3449251) (lf 12483543195) (lf 12483543195)) (lf 93091568007182266614972436) (lf 62127843385361) (lf 140204444672215))) (node (node (node (lf 13221666949) (lf 70927023808609) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 11584834534455804051498) (lf 70925010214945)) (node (node (lf 95117487743109) (lf 3277079) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222823) (lf 69823216705591) (lf 16040911047)) (node (node (lf 954862087250813060) (lf 3162439) (lf 954862087250813060) (lf 954862087250813060)) (lf 35737416622097) (lf 15369674949) (lf 139654084813030)) (node (node (lf 8117414157133615939724) (lf 3473791) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9002857885867424645268) (lf 14564368581) (lf 66528440295481))) (node (node (node (lf 11208302727) (lf 141304359002353) (lf 11208302727) (lf 11208302727)) (lf 55528894341157) (lf 138001260044443) (lf 141302345375905)) (node (node (lf 96216999387271) (lf 3440927) (lf 96216999387271) (lf 96216999387271)) (lf 12483657899) (lf 140200686117023) (lf 66527500738633)) (node (node (lf 118208171532423) (lf 3408225) (lf 118208171532423) (lf 118208171532423)) (lf 132503030849709) (lf 48933703852103) (lf 9445818464107210014896)) (node (node (lf 122608365609119) (lf 14362591262) (lf 122608365609119) (lf 122608365609119)) (lf 9076653868811560468630) (lf 16577650887) (lf 9445854497302812229816))) (node (node (node (lf 13745036271621) (lf 141303956250817) (lf 13745036271621) (lf 13745036271621)) (lf 1026919682362613892) (lf 68723570810925) (lf 7852630117)) (node (node (lf 97317584773263) (lf 3457325) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488437388) (lf 96718788228421268288241712) (lf 136904835899593)) (node (node (lf 101715094462601) (lf 3506535) (lf 101715094462601) (lf 101715094462601)) (lf 132504104607889) (lf 8560262142083443769480) (lf 136905641074869)) (node (node (lf 35736342749209) (lf 14228652096) (lf 35736342749209) (lf 35736342749209)) (lf 66524279119913) (lf 119311441666201) (lf 14020102025498824900668)))) (node (node (node (node (lf 4630618117) (lf 9445881521099734106334) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 131956428636256) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280873) (lf 139103053717661)) (node (node (lf 92919001391241) (lf 3490055) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 1564735) (lf 7986864231)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (lf 8781442908838841073806) (lf 9445602264933595545760) (lf 15906676909)) (node (node (lf 33537319477261) (lf 3187075) (lf 33537319477261) (lf 33537319477261)) (lf 103915996995749) (lf 15101206729) (lf 136905775308983))) (node (node (node (lf 1543577607) (lf 70927023611969) (lf 1543577607) (lf 1543577607)) (lf 8265006124671624773784) (lf 103916399648939) (lf 1585337444088807456)) (node (node (lf 11611021453) (lf 3424537) (lf 11611021453) (lf 11611021453)) (lf 128105521225897) (lf 34638307647519) (lf 15503777959)) (node (node (lf 30238650343447) (lf 3375433) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 1026937276696404100) (lf 1974385)) (node (node (lf 34636831121431) (lf 14362378244) (lf 34636831121431) (lf 34636831121431)) (lf 31339772698647) (lf 14832803989) (lf 113643749955258445950943288))) (node (node (node (lf 13355835527) (lf 141304358969569) (lf 13355835527) (lf 13355835527)) (lf 99517413531813) (lf 35738222026781) (lf 9445746397716005126304)) (node (node (lf 95667176464518) (lf 3309861) (lf 95667176464518) (lf 95667176464518)) (lf 90671650296583557193433100) (lf 105015911243935) (lf 66528037642281)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 106114751783057) (lf 99135164195684672269221896) (lf 9445818463007429755056)) (node (node (lf 7010483411371519295630) (lf 14228488236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 31339772813337) (lf 1777753) (lf 140204713140411))) (node (node (node (lf 40133852209157) (lf 9482770506747171569856) (lf 40133852209157) (lf 40133852209157)) (lf 25841275035655) (lf 106115557187757) (lf 7852564517)) (node (node (lf 97317584773257) (lf 3440943) (lf 97317584773257) (lf 97317584773257)) (lf 25841409253391) (lf 96718788228420168508112928) (lf 132506789159081)) (node (node (lf 101715631349897) (lf 3408241) (lf 101715631349897) (lf 101715631349897)) (lf 32439284441139) (lf 1941713) (lf 134705544077493)) (node (node (lf 53330676293663) (lf 131954818023496) (lf 53330676293663) (lf 53330676293663)) (lf 66524816023577) (lf 123709622493337) (lf 9445872513900345131228)))) (node (node (node (node (lf 78582687194285503361908741) (lf 9445881518900173848766) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454623) (lf 136902151184537) (lf 123710025162911)) (node (node (lf 15944059559941) (lf 3375377) (lf 15944059559941) (lf 15944059559941)) (lf 1035927981531652230) (lf 69823350956091) (lf 7986798631)) (node (node (lf 117110136316053) (lf 3473729) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 1613893) (lf 69826572574823)) (node (node (lf 1279055281669775372) (lf 3441021) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 103916265447589) (lf 15101206673) (lf 135805189939383))) (node (node (node (lf 2617368583) (lf 70926889525345) (lf 2617368583) (lf 2617368583)) (lf 1351717) (lf 138001394393243) (lf 123710025113761)) (node (node (lf 774704907479523460) (lf 3375389) (lf 774704907479523460) (lf 774704907479523460)) (lf 8560081976655523119240) (lf 106115691405495) (lf 62129454243913)) (node (node (lf 1252030385236402182) (lf 3490121) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 62125695672337) (lf 127008023060679) (lf 111225344864161882050265136)) (node (node (lf 1288047087694561294) (lf 14362476560) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 65424633159703) (lf 9003002018649834291348) (lf 113643749955257345633878072))) (node (node (node (lf 7305658333200028598407) (lf 141304358772929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229469349) (lf 68723570860061) (lf 23757373540)) (node (node (lf 26940249612301) (lf 3408169) (lf 26940249612301) (lf 26940249612301)) (lf 97318390292621) (lf 140200551833759) (lf 132506789404873)) (node (node (lf 48932092911641) (lf 3424613) (lf 48932092911641) (lf 48932092911641)) (lf 97318390276241) (lf 99135754527527676485861384) (lf 66528306044981)) (node (node (lf 8191210140627843072142) (lf 14362722350) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 66524816023607) (lf 66526426767385) (lf 70926889558125))) (node (node (node (lf 84122371432583) (lf 3391749) (lf 84122371432583) (lf 84122371432583)) (lf 56627600613383) (lf 139100906021021) (lf 16443580645)) (node (node (lf 7674566190327676371080) (lf 3424565) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91276186993368266130636814) (lf 141300197744801) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 3506545) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12483739827) (lf 1613965) (lf 1135041811574325428)) (node (node (lf 35736342732817) (lf 15436775526) (lf 35736342732817) (lf 35736342732817)) (lf 101717107974297) (lf 123709622395033) (lf 9335178535360133824700))))) (node (node (node (node (node (lf 1097860) (lf 1720445434923499582) (lf 1097860) (lf 1097860)) (node (lf 53330676293657) (lf 15034138720) (lf 53330676293657) (lf 53330676293657)) (lf 101717107875993) (lf 139103322218709)) (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (lf 100617059377319) (lf 139101174472877) (lf 16443547813)) (node (node (lf 1220629) (lf 3506487) (lf 1220629) (lf 1220629)) (lf 105015240155279) (lf 141300197728433) (lf 1639371844329701420)) (node (node (lf 102815008792731) (lf 3375481) (lf 102815008792731) (lf 102815008792731)) (lf 64325524299797) (lf 1712209) (lf 69826975162423))) (node (node (node (lf 10000375941) (lf 70927023841377) (lf 10000375941) (lf 10000375941)) (lf 123705863938193) (lf 9150449853405433495704) (lf 1843297)) (node (node (lf 1206988891270283277) (lf 3522833) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 89464347826474012186542088) (lf 69823350956079) (lf 15638257863)) (node (node (lf 810733705035423876) (lf 3260741) (lf 810733705035423876) (lf 810733705035423876)) (lf 35737416622121) (lf 13490495621) (lf 132507192058031)) (node (node (lf 6936696433977169445004) (lf 3383707) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9002857885867424759972) (lf 1761493) (lf 66528440393817))) (node (node (node (lf 79187223900077411688054791) (lf 70926620958785) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 55528894308389) (lf 102816351084699) (lf 141302345441489)) (node (node (lf 25840603750407) (lf 3522845) (lf 25840603750407) (lf 25840603750407)) (lf 32438747504683) (lf 140200686117047) (lf 66528037642341)) (node (node (lf 118207768879239) (lf 3227993) (lf 118207768879239) (lf 118207768879239)) (lf 97318524526761) (lf 126457260597382) (lf 132507191877809)) (node (node (lf 88521357615247) (lf 14228357148) (lf 88521357615247) (lf 88521357615247)) (lf 9076653869361651925142) (lf 14967038151) (lf 141303956054201))) (node (node (node (lf 22541666164743) (lf 141304224686273) (lf 22541666164743) (lf 22541666164743)) (lf 125906229436549) (lf 68723839311917) (lf 7852597349)) (node (node (lf 82209907429036952849072136) (lf 3260715) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707655931444491223180) (lf 35738356260913) (lf 136905372803301)) (node (node (lf 84628054252200188107194376) (lf 3408231) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106114751733905) (lf 7969930299079227113608) (lf 139104933028021)) (node (node (lf 35736342749213) (lf 14362787894) (lf 35736342749213) (lf 35736342749213)) (lf 35737953542169) (lf 136904298930391) (lf 1711438235534524476)))) (node (node (node (node (lf 4630585349) (lf 141304358953151) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910173) (lf 16644751480) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703129) (lf 139103322218653)) (node (node (lf 92919001325701) (lf 3358983) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 139100905971869) (lf 7986815079)) (node (node (lf 29139004465157) (lf 3440955) (lf 29139004465157) (lf 29139004465157)) (lf 131403384971407) (lf 141300197630113) (lf 16980517101)) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (lf 93091568025198314593222676) (lf 62128917192721) (lf 140204444672183))) (node (node (node (lf 7231862348606289805445) (lf 70927023808577) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454617) (lf 1414164371881812018) (lf 1585337444088873040)) (node (node (lf 9731940485) (lf 3326231) (lf 9731940485) (lf 9731940485)) (lf 101716705222821) (lf 34638576082975) (lf 16040911015)) (node (node (lf 954862087519248516) (lf 3227975) (lf 954862087519248516) (lf 954862087519248516)) (lf 62126769446959) (lf 14295801989) (lf 131957436235950)) (node (node (lf 8117414155484147122316) (lf 3506559) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1499191) (lf 16443449557) (lf 66528440164409))) (node (node (node (lf 13355786375) (lf 141304359002337) (lf 13355786375) (lf 13355786375)) (lf 55528357404677) (lf 1548349) (lf 9445746397716005191888)) (node (node (lf 96217938927759) (lf 3473695) (lf 96217938927759) (lf 96217938927759)) (lf 12483674283) (lf 105015911309487) (lf 66527500738601)) (node (node (lf 118209782210711) (lf 3440993) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 48933703852101) (lf 8892402629997261095088)) (node (node (lf 87421577519247) (lf 98967321215016) (lf 87421577519247) (lf 87421577519247)) (lf 1515577) (lf 14430036119) (lf 9187586568371679461560))) (node (node (node (lf 22541129293829) (lf 141303956119745) (lf 22541129293829) (lf 22541129293829)) (lf 1026919682631049348) (lf 68723570810909) (lf 7315693637)) (node (node (lf 114909770817679) (lf 3522861) (lf 114909770817679) (lf 114909770817679)) (lf 1433647) (lf 96718788228421268288241696) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 3244397) (lf 88520954912905) (lf 88520954912905)) (lf 8855301943827497320616) (lf 8560262142083443753096) (lf 139104664461525)) (node (node (lf 53328528793625) (lf 14362869824) (lf 53328528793625) (lf 53328528793625)) (lf 66524279119897) (lf 136903762043033) (lf 141304224719085)))) (node (node (node (node (lf 2483200005) (lf 9445881521099734106302) (lf 2483200005) (lf 2483200005)) (lf 123705863954585) (lf 136901614280857) (lf 16980353181)) (node (node (lf 7379454317793767399558) (lf 3244301) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 127005338427527) (lf 35738356244535) (lf 7449927751)) (node (node (lf 117108525703317) (lf 3375425) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651726) (lf 9445602264933595480224) (lf 16980484269)) (node (node (lf 33537050976269) (lf 3375485) (lf 33537050976269) (lf 33537050976269)) (lf 99517816152213) (lf 16174948553) (lf 140204310323415))) (node (node (node (lf 2617319431) (lf 70926889590897) (lf 2617319431) (lf 2617319431)) (lf 8265006124671624773776) (lf 103916399648923) (lf 12987084341976047943712)) (node (node (lf 10537246853) (lf 3473689) (lf 10537246853) (lf 10537246853)) (lf 128105521160329) (lf 69823216672815) (lf 9076870068535266164902)) (node (node (lf 30238247673863) (lf 3408201) (lf 30238247673863) (lf 30238247673863)) (lf 62125695672361) (lf 1630279) (lf 62129856946257)) (node (node (lf 34636831121423) (lf 14228176902) (lf 34636831121423) (lf 34636831121423)) (lf 65425170161715) (lf 16443416773) (lf 113643749955258445950812216))) (node (node (node (lf 11208417415) (lf 141304358969537) (lf 11208417415) (lf 11208417415)) (lf 95119098552453) (lf 68723839311931) (lf 9445746397715736690848)) (node (node (lf 95668115996815) (lf 3326245) (lf 95668115996815) (lf 95668115996815)) (lf 90673421238059478307651620) (lf 140200551866527) (lf 62129453998121)) (node (node (lf 18143619768341) (lf 3539297) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 99135754491495030974873608) (lf 2007157)) (node (node (lf 8191075032088930599054) (lf 14362705964) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 66524279136309) (lf 66526963769417) (lf 16913490106))) (node (node (node (lf 40134925950981) (lf 9482770506746634698944) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 106115557187741) (lf 6778560549)) (node (node (lf 114909770817673) (lf 3457327) (lf 114909770817673) (lf 114909770817673)) (lf 61026049810447) (lf 106115691421873) (lf 136904835670185)) (node (node (lf 119309428072601) (lf 3441009) (lf 119309428072601) (lf 119309428072601)) (lf 168229171806259) (lf 1712269) (lf 1135043461982748884)) (node (node (lf 18143888220177) (lf 1753300) (lf 18143888220177) (lf 18143888220177)) (lf 66524279021593) (lf 136903762026697) (lf 9445872513900345131196)))) (node (node (node (node (lf 9463472261) (lf 9408965512754617893054) (lf 9463472261) (lf 9463472261)) (lf 88521223381137) (lf 136901614182553) (lf 140202833862815)) (node (node (lf 24740152582149) (lf 3408145) (lf 24740152582149) (lf 24740152582149)) (lf 1384489) (lf 35738356211759) (lf 6912794663)) (node (node (lf 99516339626117) (lf 3506497) (lf 99516339626117) (lf 99516339626117)) (lf 26941189365801) (lf 55530236715013) (lf 62129856897071)) (node (node (lf 1279055281468375052) (lf 3473789) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 134702859493557) (lf 16174948497) (lf 1144050661371723990))) (node (node (node (lf 4764852231) (lf 70926889525313) (lf 4764852231) (lf 4764852231)) (lf 29140078370853) (lf 105015911276715) (lf 141302345490593)) (node (node (lf 1171471) (lf 3391773) (lf 1171471) (lf 1171471)) (lf 8560118005452542083208) (lf 106115691405487) (lf 62129454243881)) (node (node (lf 87421443301511) (lf 3539273) (lf 87421443301511) (lf 87421443301511)) (lf 35737416572945) (lf 118210990497927) (lf 111225898279995991998988336)) (node (node (lf 1288063580436160534) (lf 954855490180153368) (lf 1288063580436160534) (lf 1288063580436160534)) (lf 93696104730989123407855654) (lf 14967054551) (lf 141303956299961))) (node (node (node (lf 1122313) (lf 141304224751857) (lf 1122313) (lf 1122313)) (lf 125905424130181) (lf 35738221977645) (lf 1892581)) (node (node (lf 82208726765350394861289480) (lf 3424553) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 103915728511141) (lf 140200551768223) (lf 132506789404841)) (node (node (lf 84626873552489231146975240) (lf 3457381) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030833321) (lf 114912455614601) (lf 68727329300533)) (node (node (lf 8191210140077751713934) (lf 131953073193006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 31339772715033) (lf 1549304248956297288) (lf 70926889558077))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (lf 30239724199943) (lf 106115557138605) (lf 15638241477)) (node (node (lf 7674638247921714299016) (lf 3473717) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91277957943850287122169894) (lf 106115557171377) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 3539313) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 1941725) (lf 2023543)) (node (node (lf 53328528777233) (lf 16107864176) (lf 53328528777233) (lf 53328528777233)) (lf 136901614297269) (lf 136904298930329) (lf 9445872510601273245884))))))
set_option maxRecDepth 524288 in
private def p47539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f661e82a0987f28d448b4c3d8782240648088da9877159c2be80fc987305ec2d88182986f132418c4c35899a1462619c14517c1305e60b8a90986302d4617c36d0b3e0412616cb570c45309e05a8c26985316642c1857b185203fa615c5991522040c2be8c2980aa15a2613c36115212c3e0668355161e15dc0814c25869e0a241604c2384da1dec0d687fd05d611340c64c21975a1ef260fc91f183b2ef40e04af9883e2be260dc8210ea930662b8856a982f160c3aa4c15816603f2609c0b50b0930463068584981f02d41ae80fe981b09643304c0b86d60b025a5c88311692c6658c84f495e72eac579443f90fe2d2a1bec43f06f9302614482b8980f0fe45924c05977a06f25efc005015e08ac5ef4c0385ce0c343a74c0186a60b025ffc7110b092ff620f818097f7097c3304bf982262ad25fbc02b05852fd63068ab497e710740c24bf195fa13d25f7c60d15c92fb63b285bc97d714341604be9890e18625f3c37908512f964dc85a7136d2f8e35482b897c3130c1e54bdf81fa04145eec35501b12f6e3c986b697b3197c3be4bd7911a23925eacac509e52f4e33687bc97a3095c15e4bcf9192269c45e4bcd90fe232a37dc8c9134e252a37cc6fb0cbe1be25e5c99b12e92f26130802e978f21c432b4901934e240258fc6dd163d2d6e46489a711b523665ad88da90f721ec46c4bc5892a14525e1c98b0f792ec61a98bb09783166c305864e977f167c07f4bbd911623425ddc8590e652ee633a87bc976f040c2bb80fa976b0a3415f4bb386a22ec614482bc975f1c7c3a04bad911a264a5d5c5ef0bf616a25d4c61b0c9d2e9e05c82e6974b0a1c15f4ba38ad215bc2e0854897431c3c5364b9f911623125cec36b0ea92e6e057822d0b3a04125cccb7b0fa12e5e14382b8972b12240d84b938e521d4a5c8c7bb171f22e44aa8990971b1b943788660971702bc2ce823117130d9c0824b87958613b2481c8cd131a240a5c2c88b114911ce1d683a908e60df25c1cb2b0e812e06582897696ff2d6c44e4b7d957e22c25bdc6e30dde19825bcc8470f792dde3a08b7596da24725b9c47f02552dc63a18b6f92a22db64bd897896d7102414786e3057d2da6594856d0dca19825b3c6e10dda19825b2c48505d92d8e2cf836d02052d8616582e696bf1a243304b5d819a0a4c02e4b5b934e23c25acc3f916af131c1e54b558456100c0bd4b53911a26c25a8c22b168d2d3e42384a509e52d361178b478806060a31bc58910862d1c31b4b4b917e06625a4c0ad005d2d1e3dd8b45960a253a5a1c7ed0f7a2d064cc899b13112cfe24187fe967b11d41674b3b86f20e9259cc5e50be216a259bc4f3166b22344904b3390861d0a598c5ed0bf216a2597c88d118d2cb63a18b2b911a25fa594c5670cfe15b2593c891119206f2592c47f07592c8e2b3856f0d4e1522483c8d10782222c4834b219576070258fc6e90cc12c76250884909e52c6e46884eb1633222c48f4b1783322c5651e88b296271c3c30b8ae8962304743ba85bc94b714fc52d4b0f819a0d5407d4b0d8f0a1eea585c5e90bea16a2584c91f160f25544a94b05931a262a581cac309e52c060c285c502f52bfe2758afd94ca22fa57dc46309d92be6116818295e704745794af78a6200ba57ac9a712e52bce20b818495e3287c4704aef8a7a15942b68087004a001a576c55d0e8624e4575c98d12ed2ba62478ae78ece1ffa572c2270b3a1962571c21115c3187c3294adf8dbe1bac3304add8db61b9c3304adb8b2e14942b44ad986d20b0256bc4c507952b5620c818295a712fc1a482cb06252b4642e861b0ca52b3e24c82c705f92b363ba825d07592b2e0d881a908fa0632564c5ef083a060a563c13f010617d40be4ac591462b0e4bd891c95832a9c0e04abf934e232255ec5f30bce16a2552c5eb0bee16a2447c04701be2a944474abb89e62ae646489a7122d2ade0f581bc956b06a40d8847703192ace3c586e10fa12ac64cd88fa955f1bbc3b587ce955b0a341e54aab837a2aa606f8aa791922a964d3889c95471db443785f30f992a862ce86050be6196254fc22903612a76040808d000d2a6e30285f10b792a662fc80910add2a5e12d808b005d2a562cf85230a821b74040856895270fcc03782aa952304140248100951f298427a4a8d91c22a2e4bd898e944b1c5c5124a89867203a416d889f11d3266c4744a8781d2007444f8a85933621f2541ca4305552a0614782c094ff297c4c54a7d808200d41534a7b91c629e64aa893c94ef18d453ac88d12ad29ce1af8a7184aa0bb2537c2ab148b29140734a6d8e4a21343a54a6b92f6228a534c8bf13362532533c6df0e4e0d4c3a74a6593362462531c48310ce1ffa530c8df14bf263448d4a5d810e15a252dc5ed0acd2966073863914af228c52ac97b12a1294e48d84f494a31c3c1b28a24949f0a8c01b82aa949b039c52485569497039c524c939148f26344504a459142290e4c688de9483066451fc89f147b266c45f4a3b8c5e28e64048a37929628d64d389a491db221c4764a338c6628c645a898d129d28be10980d8945b1574515c94f1453263449c4a278eaa1a8c3a84a258172098424682ec94471c5c1764a219276287e4bd88b6943b09841764a1b88a60b5e16382d694330d7450b82e9000e0b3c066805c942f0d7412b80ad05d9) (q (ReplayFast.packedGroup 6 0x16a415f8d6b987207844f18a0d06f2047412a884513d606044eb85d50bea114c50384f11ad32c243194a1593ca169c4f34973863a001c041814500ba2ab41e484951a7e05ec61c81830b5217a44f08379022a25cc4ff89df11e61c04183831d13b627c44fc89d50b120d743a080d70e42137450249df92fe248c49089f913d2271c100845509e125ce4238845142923ce4ff89f113f216243a14303921624344d3899b12e623cc39d830313bd34fe18380ed1a7d359632f8d619412169c4fd49cf879e35841fa83dd07d20fcc6b189139aca169c4e7891313f5359e2ae80390aa5244e4e786610b4e27944e889e102921e74047825b051e04640bd81811a920afc15c83c9079607842ea85e913e21ae456f831d06e60de424a89f913fe27a442385890c6625444ab897b124625e449089130e8613c421986fd0e02113c16289d501720baa4ecc005136d273e4e785310cbe169c00289e102322744047802f01722c040f080af137627940a481811a9217a44fc89f113b226dc2d38d670d8227f24ecc31d068a0ce41618adf13b1359e04d858b1acd273e133825f139d359e03285a7003e009c6b38c450a7227f26b3c5a70baa06040a489e49acb00142d489b913ce278c4e9852f024a023c12d802f013602bc2c08583016e02e44de89c913ae0ce40fe8d650cbe1dd43448a0b0b7a1ae43788adf0baa27cc506858d00ca14e46224d6588ca07f419c866114120a3c15f86b915be1b9450689f3033a2114380858d110e230a6b1c9c30b4e27126b0ca010b4e283a622cc450ab50ea60a283a907920f0c08a85c30b9a060c02e81cb01da08da6afc7750d1135762bb8571005d2e762cf8b9c9ab70d4c3938d598e9a15d43a94d57931a253c3174d5580460aea6a9c9e71aa30f444f14d4f8f261f426a6c2550575352e3c9828f0791025604a8c0a9a83150c6a04d498bda02440c04a59865a030c104806514b1351e14786b6949329242ae4d458bd205fa6a1cd390fa217ac04b4d418f3a0a6435b4d398f2234e269fc1cb01ad23de47b82fe9a7b2bf42784d3b8f2a1f4269cc5ef0fa134de392881d102a134c3eb4d35800a334a699c20b1a2934c614480d10631348e52b80e893631c7c628490587821a846918904921326c448483c0801f156c00785529a5f1cb418c4d2d827e34ae26480d103b9242649189089a5300642ac4d27855229ec2ad4d25908e1eea691c97b12d5348638d86a0951725e454587ba9a3f0f942308c4697731b3c46f898b1772293a68ec4a909e530560658c149a3705040bd4d198e661d3a68bc33308ce13d268ac11502f5344e0578006910f221c4bc874296eb1d0c5ba84ec9a170d446854d11815a03fa687cb0909e5343657582aa9a17033c07d4d09953a03f2448c891122e13aa683c49f04e60c9c1508a6109d5341652f81649a0732341544af185562bc40b34cab80fe32aa680c0cb01f930f6139831f1879240648082a099ff1eec33387b699ef1b3c67b4cfd8c5e33ee51b880699f30c743a14cf78eba0fb43de4cf58106023c0034cf3866e1d0a678cc5d129933be06180e699db014c0034ceb83f618ca674c033007a0a9a673c4c501b12236446893e92bf25ec4af4a4782ce03a452388b4944328840b34ce598521d52542c01d150a2532671c13f02f533860628ac19582037a66fc16519bb2df40df4cdb84b60b0a0e1c8b31196059401981c2944328842ae4cd993221eea66bc23119ab0d9c0814caf86aa033c6574b5391a62d4c4034cd38a4e2e8a668c38f156222ca667c1e710ff118427a487d90fe21f400e4ca98da20fc41248ca8999b014402581029997062c0eb4cc981122e6a663c97b127533160268021000d2f4e53580de9117041c0c04883908a1b1c1a283f5197e22d445c8883111625dc4c88bd30e85330e05d8a9e9983223445d414b82962b5a016c02d000d32a66548164997f080c0b24cbd820e058a37ac6f5012615ba65dc955117131062cd8c409973195c65bc5730ca532d612382aa99670cc406280e69963156c3348554995f040400f8102995b32341554cab8116001a654caf10555294e46f844f1106294a64ec067193a293a653c073021a32741554ca598ee1962651c0b51929236615488d9060932862a4856494bf297c45a4c9f8fda326427a4c9d95e2057a64dc085000d32665328998930f28d44c34c97868a118c6304c95819a0d2c07f4c798e8619e463c8974966b01440be4aeb95d6237a4c9c993166a13d2649c78507ba1ed2648c6c30f0a09ec3da8c8f951a0aa2646c97b11c1322e51e88dc9913102c643c145030532165b7874092cb22444b286a099071c743a04c8195ea269263fc8710cb131f651a88da98f70aac33c88dd18f3266c4ad4c778af2160463ac56700aa03f2639c60b0cb131c64bc874098df05f402c856698db039400580e698d712841ee84f28c1f2184307865898d3185c3fe4c6789d6246448d887f110623ec46f838f0cce0aaa632c8a50556222c4714c63827e082c0be4c618fda1d0c5e5cbcb1331317e44f8c5d9336266262dcc49054131664c787b498af1d0c5b7863498ab03040e18aa7954e039a629c98d13553146350874115ea2592627cc49055131361548c4b8d42236c4d389649893238c023888b1129311e27a8a610551311652480e898871654620c60d0cb1) (ReplayFast.packedGroup 6 0x17546d689f91b5f212431a4dad936e0d146d4874109e6200c24a81b9140a272c30d8dab842207726d4c83f1066369e50187711409369602b8289051a276c4f2849f07b6368e2798849107e211441989f9140628045028abd0ee1367e4d98007013a0134074806f00e227444f88b8d000202744db80e900b60a44038806d0cc227c44e185250bda15aa5bfcc6d16fe0c12177c9d104aa020c15c82bf063a0d6c1ae89ed13760dfc17789d1010600144d985a91b42271c0fe809d1b3d36860a381151a66060406b85c100b930261a38c089b3f00144d989d1171a27c40388adf13fe367407488a3114a25ec4aa891d12fa367c3718a01072e2114183849f09e5367e56f89ff0d7227f4330871f0dde1d044228a009b3b16a42c6858f13e227e42fe8b689b372b7c1af82c29b2b0d1419c832d13fe27544ed8adf04aa2ec20ddc1bb022604544d989e1000226dc0a3808303062da41e78407083e27c44f28a011b2a187430d89cb140a12844178783100e26944d3891718d613bc18e834508c627fc5018adf10ca36662cd8d978e1e1d526cac60d0ca2194c2c3859b104227fc36983451b1e25ec48e8c6b09e6272c24a84971b2707646c8c18713d1363e0388001136e228c49d897918da03a43a080bf002a155c29b86971b1b017414889fc837706ec4d98001136e051c041817c8377001404789b702fa061409885cb0292050c1e789e5139603042508d8d123e255446881ba9b1b183405b81b10ca6113c41084ee9b1700044d9808f045e10645808ad5022604c40a189c71396079406081bc9b1309f419a82a89b0f113c23f819d1b0302844ea4d2f93fe0d0c2d485c9000e26cc024804d1a5e237c4c688c11b06194430689c703ee3602697c9fd0b520aac154824104f609dc4ea8a1513b60d243cd84c31a5d1ac64d9806d0b521774500886f0f2a10143e88add0d620d0c2c680e8973316a42008b6913e21774500886f0f2a2e626b0c67d0cc12da604385950a7e2da2569c84f0c16247446185a90c3600144d9864f0ca6166c2ce86b11376360c4f683450ee3182c2d4861b109e193c2ca89f10b3a26ec002859b0d62194c0f085750b0e26cc6b08a010da621146c2895512fa1d0456987970f36198450a83dd0ee1361603881e1127a22940748015013a15744e385dd0446358a3b8c8450ee213d44f4844f0faa1fea6c1c1e1045e08a46b189c71b0304246bdc09d03311dc642284f5089e11443ff877113c135860f085a90f1a174c02d85430cc21d8c3e687f50ffe0f3c3ea844f0a0227a44f684eb092a125c50a83ff06f60f32569c71b0b52174c40e854313fa1c7c4ed84cb09b6137c4f68a151396211463548038e3626dc00289b31af235b44bd898f119e0a7c2d4871d0e4227f44ed865f0a860a5c6b082490556237c471898d12aa22844bb893d0e861bfc337866d0e02280c4ea8d7b0f6a1ef43bf87830baa28540a885d3100627b42618be115a635fe1e68d7d87f20dea6bdc60b136e16a44fe85430c4e00144d980db14021e4455e88610d6e1b844f8855d0aae14ec4968995128a178c0aa80991af6174c02e861d017e272c0f58c6c9af716a409885cb02a205343298a151396078425c81be9af301bc0318d7793b226ca3f1c44f0dfa1d5c33687e31ac2280c32f860b13fa1ffc38e8d75909e2812401c951123a35c42798635100627e46b9c61b140935c610481f113f218744e54d6f8d7e1b2c6304d6d92f2238415482ab0e861d04338869918c135ae32f89fc9a1f01ec2c68d0e9acb04c40a181bf139534fe0f081f11a7b05fc0a189ca9a1f23844bc82a905561d0c13d867118c335944fe4b2f8412343c31a4a49868212544108d3d0b520f3c1f983d9140228542f781490f2a204c0c085d3009e001c6a4854713e2197c35386d70b1a35843e787570ece280c37f845718c10ea62d48795068217bc0a3865f0532150c6b083c90796174c365824906f227a41d489f10a3e2cbc03e89bb0b1a204c3e687570ece280c37f883f18f1204e24a8821102634f40bf81cd149134f60838115138e11540fe8d3d03352cbe0c0818300ba0e6c0e587cd1026292631f862287530214370818107361f3a1cbc3cf07ba0fa41f989d1060f278450a85a90d620c1c4fe8007051a020c0a383970a861e7437285ed00ba2ab41608d3f03050c1e00388450b521a2c330830707512906038858d013a27d652480e887530514041818303c2060408a8107051a097415c831d057e1bc42d38845136627c44e383a9045a26ec03889df8b1a25ce04e8799948203a21d4c1450106060408a85a7138e0a3412e82bf0de227c40c181e1020e19f415c84e3075227e41bc85d713d218cc22a8957165e066a183c28d0106097415c831d057e1bc435c85a7028a170c2e085e9155a0f2402e8495060e34fc1bc817b022a277c4f889f913b616245d74397872e3592358c9ff0b4e28321cbc3970d9a1b1c4fa4397800e0a4404181450d620ae416086a70d4a017455683c9017e12543cc85a713c227fc1cb884502f606040f081cb0baa17a44e589f90c661bec0e04799800e020c0a285a91ad6278c50682550676275a358c0070522020c0a2831d12e61a94358879d0f320afc02e85a9187234fc1e18d6b13c6284c24e837913d525ce18e80070522020c0a28973155a0f242a186a7092a))) (q (ReplayFast.packedGroup 6 0x16c09783c906e60de44f48455033610bc4628955122105c60f0821f1376162c31a895712462484469817113ca102c0c083c90796045424a837b0382133c06289da82e3087c4dd81e1094205c40c083cf083e13cc19f89d082e3087c4dd81e102e204544f083d109de13cc22f8deb863a0cfc1a289d513a2366c4ff4de98cbe001c2a385950dda02446694de7904221044248847140627fc500876315ba1f226f1c62f1456003a67ec5ed0a7e174a0d0c5a902862b2450080cb176e07740eb84fb06ce13dc27c836d098213340c589d11602060c4ff8a050166068408a83e10baa17a46b7882b01fa27844fc85870aea37646ee4b638b12162c4ff89bb01962d8a480c5a9028601f40278085009226ec2e989f103ba17542f485ef092a13344fc8a01140a20b42c5878319f90efe69689db000a26cc2d481430efe170c0bf818300be020c03e804913a226ec0ee81d704e60ca424a84c113d2062c08a89e107a60dd41228901077d33160a18403198a077406a805300920f2c2e18182998b100c0a185bf0b9205fc0c18cc515ad378635586609ba701940388d768e8f165c42f85730cc227ec56e89f91376377c1e789f10bb215d44e189f71ba6102c20b841f0f2227b44f289e113a20cfc12386d1084e3784155874711be263448d894f0c6a20d45028de509d6125424b8de3102d379622784510ff6378e3ea89e89bc30f3c33086db10be27e44f885871bc217644e189f71ba6102c4f689e50aea167c3a689bb0e4a0cfc502883509462cba6f0c3cf13e2109c4fd86d10cc21b6c42f89f90b0e167c4dd85750e9a1c9c4ed83291bbe18c44a8897b11c224ec15586770ab9377e104820513da10744e14d9b95be366c160825904ae1984148800688b7113c233847113da271c11281ac8743083c22781ad0362061c4f4845908b627844ea836305d20bb416783a10992144250cc55b001e01946bb47a986621dee390874081df130c25e82ce80730f3c4fd86c70cc220843d285a90aee15d42b985870b3216744f889f90bae18bc4a8894f129a252c4bd898d1336269c49d8979131626644d280ef0cda1c0437f866f0f66275450185530aba1dfc17682e910a214dc02f8427007228144e889b70f06095414889e50ef6054455687fd08862862077c3cf13f61b1c33088210b0e1ce438d80ef0f521d643398a030aa615744288427007228144e889b70e42201c14889db092a033418c40ef8e3627ec363866110421ecc3f28a0310a22814390878313b6279426182950a2203bc18c4ddd8c5e376e5a287bc9bb31d5c3ad87ff1405375e36686c118c137562ec8079040a0f543188957124622ec0b28167026e04346bb4dd3883a34e26a7c40b1a9d37460ce80110335373e3c88d438a86174a5e8c31d065e0cec1a089db13aa2744371c08b05161b8c5e847db811e27444dd833f0fb6001402f85a90bd2311c4fd86611b9a21ac3c88add0f92350c20b877c9b9b28044e7883b0eb2372e27a8c9999321f9a623c59b000a26dc32f870b13fa09f43628dc91402273c41d8c469b9321ac6e3cadd0ea937162cb86e90b0a1d5443886189b8721b44388a0113f2175c0ff858b1889205639e87430e36208442188311402281440d881509961e2c4ed871f13f928be07f8a2f0209326e2d485ed0aca15b42938c9a9b83214c394874c9b7f0ccc15582a9048209f46bb4dbd882a32ac1614b3f83c208a411889c7137602740368d83147e03a2213c06b00ee35da212c7350a961e9414f86f904f61e141d786bd0cb627ec2c6807b06860aa446f88e311c226344aa897b123625dc49e898f084a27b42118427108a32443a187410f761d5c37e86970e3a17542eb8557140a27dc4fc851d0d12099c131800713aa051c38187711405109635e827b00f60d0c15488e112f6263c4718955127a237c4c689770b1a0a7c3c28425189a156c38e85d70bba28144fc89c310ba08bc6de44258b1a1e141d787a50d7a14e434b89f7136e1d0439e80051042210c41588370dfa26cc4fc8a051406361430d860b0ca617542f487b9084a1d5c59f4dbd8d7a01ec1a182a911c6255449e858d189a156c38e85d50bae28144fb89f917f3186c65c4b9b8ae6195a31bc9cb011202bc5cd89f90c6e07840f481f5020a271c4f6857317f124164fe827d015e30bc4ff83cf0b322ca40828caf0a6e17342e3831d0a1613e44ed872f103a1c7c5028c4d096e00d448246378bae18da6ddc005136536d62c4884903c2081c104820103ea270c4dd89c7139602cc0a18db71366001c03e80cb18c6060c07d8115079e0c744f08db514021b4c2eb862f12a2253c4bd898d127625e44c5800f0e821d0c3de86970cda31826dcc65f13f536d603e80cb01f60c740a18183079e36d464489fd083e279435e89d104f6091415188df131a25dc3a0871d0e3e28144ed862109be07726dbc089022605f26dac65f13f61b243c88143000a150c03e80cb1366174c0c18c8901f6017431083cf083e279418e8297140a27444ed84a30e4201dc4048db39ada36c64bd89ac9b5b21242ea862f0c66162410389f10bda270a6d1c91d136e015c1a28da513a20fc46d689fd05320a5c4f289db093e368a6d6c345136e24746d289d107e2254445b80051366015c02982710d7e0aa446f898d114225dc07480e71b3e00444e3815f02ce) (q (ReplayFast.packedGroup 6 0xdcc0868011002e27841bc83ff13d2280424e882f09e6247448c891712f6266c4d388a311c224344d280df054210cc40482c505ea1c6c18d89da89a7013402584d309b627b42018dfa89b7134c04189d1010a27c403e89bb009a0124027804b1bea37fc1e783f314021e3c1e585a9092a136c26e8dfd13b6272c4ab80c51246234c0e04df583c208240f889f9139637d42d44dff80be00144d984d30106274403e89bb067e02144f88e1b1c2e25ec4a8804f009616a46fec79b1c3227e4349c5e91c01134e026804b0d260f3c26989ed1bf7131c1e5879b0b51134e34983cf138600144d9804d0092012c02f83f107ce37ec1fa89d113c228046558dbf0f1e26ec4f883cb092a136c26e84d313b60b3c4e5832d0b520314670809b013e02744ea89c70382095424582eb11921c444d389ff113a16346594693938600144d9804d0092013c025805f1c261a4c4f684c71bfa07842d4879b07960f3420083f9080a27441bd8dff063a38344dd8a9d1c1627e430181ef0ba618844e54e0b90ba186c28b8439103137fe02f804b0092013400289b3098e16a43cd83cb080227446ff88fb133623741fc89e1048a10145008e0b055626ec6eb8a9d13e106ae0838109021a271c4f08481035537fe6fe84c70f3637fc1e583cd02ae0fe4202837313c20dec50082451c3937f626381670b5204343cd8dfd13c1382e2638e0b03c208140f589f91396384630f81dc9c17059c2d4810d002227841fc8ce08d27384c4e1800513660134024804b00be37ec0b3810d13c216a43cd86931c16274465583fb13760f2c1968e108d27012c02489c300be384c6fd85a9000a26cc0b3810d13c20044026869319560fec4dd8ce18f360f2c24a84db09ba276c67089ca8d27012c02489c31bf6384c00289b3009a017c4e8869313762a7471289f09bf737ec2d44e259c36385c4bd8951123a059c0838109021a271c4f089f70f3602cc711849509ba134c275818d13d2113c22b81af0c2e280a711c3cb079a0ffc1c88a011c3e27e4710c8470c65387e059860d044e06c2349c9d11c26270c00289b3009e012c02f80db040602640b38011002e16a4101879b1c0e380c4a889f912f6228c47080e905420aac2c786b90d2627fc4fe87251a81384e4e180051366013402588b3133623ec70989ed098e16a43cd83cb079a10041fc840506e627444f0837b140209140868e1d871a0e243ab875d0eb6113c4fd8a0310a21c4c3ea87f69c2722dc4bd800513660134024805f1c2626ec03f8a9d13a227c470d8e171c170c741a0832713fe276c26d8e0a9c371b443628c609c2f24ec47082ab0552092400d89fb0ab2197c34f89fc9c2722d44c6894f13860134024804f0096001406d82030b521e6c70389f1013238644fc8e130b521e6c45a898d1142385c1584e198b1618c270bc8210b521e6c00289b3009a013c025805f0c36174c55e8a01108a20ec4ff8a0315be166c387875506be0acc1a989d50796276c04f84dd01be03144e542b1916a263448d804d009613cc1588495140210241e54e079c06381c4fc4e0d863a0ca41a18e0c9c2b0d5c7054e13863a0cb47078e1189b6276a707c32d068a38364ed89ff1c171ca418c4e09904220ec40c87d514050ac66df89f11bae22e44aa8991116a263448d804d009613d427987bd089e12541e583fb05620acc4f0846108be1d744e389d513f602ec38a82ec9c0f080c31886330b0e163c423884113fe28045018b670bd638163878a6d1bce1982701c5e51c03186c2e94dff82ca058c08689e11bf62d644f64dfd87f20f2a6fdc1e1040e07b44fc89cb1beb186c26e81dc9be30f3c1f883cb098e27b26dfc0870126001a5dfc04f0a6e00144d985cd0b82150c29f89fd0cc227c43628077177e263446f89391b7e37c44ea823d048a006c38a89e10ab2155c3b585871bea0eb43e687cf0916208456e89c713fe37e66e8834117e137de53284f49beb1b1420b83ff138627942ec827b13f20aa418e83411b9227fa5dfc5430cc217042e385cd00aa016402780051366230448d8dd1138e2efc27a88211bce27e43068da90c9e37ce2cd89fe977f0c7419f8341137627fc0598bbe9be30aac6df833f06820c9c4ea89bb13fe276c6f7c59f19451c1e2e785cd1222270c383800500b626cc1e583cd02120f3c1ff840906e627844e88461048a066c1c488c11a93263447e47079222270c4db80071a920f3c1ff840913c22744230810b00ce066c45f88c51336255445988dd123226840b3815f00821c1c4f885470cbe27ec368824714f91c1e2e085cd0f4a152c29e8b6713fa198432d8def09ea0aa415088211bce1afc11f87c90bbe1d5c3b189471406260c3f5896f0e0d37be293833f066626ec4ea80af153a37b6132802e9a9317042e785cd07961ad433085470dda1f3c3e887570ec61dac4108a0313c211bc3f3810b0336334e5cf89a0922317042e785cd081606041e5804f0d6a001c6a4854682df271c0f086610b9e17340838def081605bc48884950796016c00385471bd2334a488c5cd0cc237bc0b7840b020e271c0f08ded1222085c003854719a727e408c86ed1bce278466984610b0e066c53486349bdf04ac09483ff0ed600143e78b670a8d37b627181e10cc2102c0b78911000e151c6f486ed046e16646694911820e271c2e785cd000a) (ReplayFast.packedGroup 6 0x1e542e185c913fa2804711831d066a0ca44ea89db09860c441e18511059611fc1bd4e239c36385c4bd898f0e8a1eec4ff8821105a27e42cd86569a8b100c0f08ad707920f2c4e584bd03ca07cc1bd89c713f204546a2445388a616a270ec76b0d11114e15889ed09a6281400289b3009a0124025805f08a636fc041840113e2270c545831d18361dfc3ce86611c262b7c15d825904ba27544f08323021a276c0b384c3062222d41e18319059a10d44c6871b0a2626ac41088049c270c744ff872d0662276c261831898370c742008be107920f2c4ed84bd06620c8c1bd89ff13aa2b7c6a64a8b880200144d98d610efe1e743ca89fd0cc22804360874513fe2b7c1b4870b0576096412e89d513c2027c0868167116a22e44c689551142264407487bb0b0e306a3a2c6c10b1a1c744158a8b0e81114e15889ed009a0124027804b13a2114c3a2831d066a0ca41a189d513b627fc26183190622165c39382cb0cc2149437485650b8635fc5f0474588a602144e189d1056227b42698a05000a26cc026804f0096017c3a2890b140235843bf879d0b8627f433086c31a5e27e441687bb1bff2d143194d2f8a4a013c002805f0b2a34bc37485649ac300144d9814b17c20e444e589db119203144d3889d1162037c52fc01102cd242e3ca85eb16ce052c2e987d110de188a3a2c3f9080a27845008245021a059c45b897b11c20aac26dc6cf09a31b0c630445393a2036c15889ed000a26cc02680490096017c4f880991c36100c229897b1c2e0c7419a8329068627544ed89ff0e2230cc261879d0f2a0c6418883c30cc22804165837b08fe098c28982ed104221c43a2857d13f21a242c587571bb9114e20188cf12a2263c70c89f90bd208bc1c8877f0f2a172450087bb104232e21c8c14b17c20f2c4e589db092a03140e042b189a62814026804f0096001402f82b100fa020c04289bb13a227c422983cf07ca0fcc4f08a01072207f42d489c70bde045469f43918b520fcc50083e513c20f3c00289b30bde1e541c883c907962b741bc89ff13d229241d48d610f99114e19f8453041216a44fc8d710bd2136c2e944538b5226cc19f8e1b1c2e25ec4a8891d09b638644fc85e90ba618744e584a909e62084419882f13fe280456e840b0fa10ac6269800513660124025805f13860ac40f08203040e07e40f689bb13f2271c4e5807f153a27444f883f10b52386c30e81dd0b3a1834059849509a2194432a810113d21f6455e8821063a280470b897b123a263c27687bd089e115c22987571406275438b87fc8563270c269804d00960ac41e783f107ce0fd44e889e1140232ac6df89bb13e22dec1c885a888530c7419c82bb04aa27521c8c79507960f2424a837306f227a43ec8391085e242c4d3894b132e38644fc8abd0fa21f3c41088610eae1f9c5014391889e115c2298455140627544e387170c2e1d9c3fe42b18b52270c2698a05000a26cc0268049009e012c02f82b1137601fc54e89d113e234a4214831d06660d0419389d513fe276c05a87110b3e2a441c8849509b2133c4f48a5f15ba37243a7875513f21c6c4108a39947218ca52fc9c3140a28044178cd9044e271c084845514bd336630186230ba50e461e58311079a0b2c1bd839307220bb2214ce1b1c2e25ec45b891d12a2059c0838109021a271c4f08e23092a13cc2758835089e387c4fc42b1800a270c2698a0513660134024804b00be0ac418e833f065a0ce41a289d113b627544ff8dbf15be27c46948429092a133c4f48cd907920aec12a837a99b30fec20489e114020434228882f14bf059c52f84ee88530f2c18883cd07f60b2c1bd42b1800a270c2698a0513660134025805f085236fc4f88cd91a520f2c24a8dff02ce0ac44108833105e20d44ff8a0113f22b7c55e87d09bff00144d98d29021204340088019138e27846fd8a01105e375c279891d1236245c4bd898d134e228c49d898b134a03a42ac87bb1012163434d871b13fe27f456f8d409bf737ec2798821106620a441a89ff140627e4387860b15d137ee48e891f12f62554451895301d238642c689f913fe2af456f886b0fa134a63bf879d0f2a27f450086c1105e1eec4c5898f132226344bd8955135624ec45c880502ce1a5c6944cd99b7e27c42698a05000a26cc02f83fb08122784500810d105e375c0b388b9056225543bf8cd88853036c00289c309a628144d9804d0092013c025805f13a2026426d8429092a37fc1e48dfb02ce22d44c6891b09e62084419882f13fe280456e85eb0fa137ee086801713c20de44f48dfb16ce17ac3e887cf10421d5c3b384f31406246422b8e0b933638064cc87e69bff125450284db1386138c4d98dfd02ce22d44c6891b09e613ac4108833105220bc41a844f13fe280c50089f90b2e2b74387860b0bd60ffc32c87fb0c9e159409687d9039a15f422281af046537f6086801713c20ffc6fdca01105e13cc48e891712f6269c47089a50556202435c86c31beb1c6c35b89fc8853274426d84290795136e3bf879d0f2a27f450086c3105e1eec4c5898f131a25ec4d588e1100a1a64154442993a2270c27183cd06e60bd40b388b5116e22cc4c6897b1336246c47088fb09b627842148245071a0e245b385eb05561d5c2318d6f0f92280c42f89fe89b70de41ff89e91402127441784f285eb)))) (q (q (ReplayFast.packedGroup 6 0x36664108845107627fc6cc8a029023080c1ed84f3123a247c48d897b12aa263445188b9131632fc0b387bb026a042400887851396271c07489fd0c1a08442c386b703ba204432a4d0784060f6c2c58e1912a2255c4bd8923114622ec65f8167026a00444e580e9190b0c741968e0f09be276a3dfc61b157a174a214c42f1b7e27c44e18203056227941ed800513660134027804b00be128c60b8a0116f610a43bf87910b8619843df8c7109a60c7419c82bb04b22752638c82110521f4c629c76314051efe3bf8b7b00be105415987bf13c204340b388b5131a26ac403880b10661c6c4ff870b0e99305e2518dd7105e1e0c4c3c7bb130e201a214c4a304060f6c5bd8c17131a22d40b38109021a00444e389e1082a10a46fd4c17919a253c70c89f9157a174c30e89cb0fef04d40df442f9386080c15889e507b6036c00289b3009a013c025805f13a2026419f842f140213f450287f70efe1e5c2e189fd04f61b0c15488e311c225544bd88b9131e32fc0b38d250f7604d408489f91042272c4e3821118851fde19f820307b6381c701895112ae27e44bd8923108e238445d8921197e059c279801707720a8227ec4a3105e1e0c269c4f3187e201a217c33f04060f6c2f58b67085e1e443c68661140a1494251856505e6165c4ff442f96ce17ac1ed85d3085e2814703862112ae272c4918135117632fa217c33f04060f6c25182f313fe165c2b2857d0af214944fd866104921adc38d872713b609cc68382a1089e237c471898d12aa23d448d88b9060a13cc0b380c5106a041c08489cb13f2271c10881b085e735bc41984f3123a247c4bd895511c222e4155801702cd0ac62d482f3079e0ac44f6804d009610bc4dd807f00fa27444e183eb07ee2784500879507962f8407789db09a60c74195831f0fed134e02582f3079e0ac44f6804d085e26ec03f89d100fa270c1fb8a010f2a2f844ed83cb09ee12541f589e1153a27c400284d3140a26cc27e888913fe0db42cf886d15ba305a444ce1b0e422f1c4fc859d10de2af432c87d10f9a182c3ab867d140627ec41282490a3e1bfc33c880918a6257227eca9d13e2386c02f80f701ea089411884fd138e27e40848bc713fe2b743e587550eae1dac37e871113f62754124851f0cf2028c00e896112aa22225e3c5890e4220c46428630885f0bcc1e782b113da134c502804d0092012c02f8bc71b7e020c4f889c31c4e10bc3bf879d0f2a27f43308a010d820fbc4f0825d183627fc2c6871d105620144d6897b1c2631c260dcadf06d20aea217c00513660e4460d83cb17c22b5c1e488c91196125425e89db13960dcc4d3899b13d20dec062889d121a037c636842f0136027c2c6844f13aa27fc3888a72978f036c17983cf056227b42698a05009a0124025805f13a2114c04289f1178e07846a287950b861724500817f07da38c64f08115138e07944e58e2f898a07725e3c005079e26cc717877f0f2a170c2e48a0107da27845e3831d066a0ca44ea89db08fe130c18c85110a261c6c117882113f2201451b8e18978f38c40bf8107022a271c04e8199117e266c44f894d01d238642c3858d13f22f1c4ff4e31845e08844fc89c70b16386404e8d229c5f00144d98c3307222b5c4ed88c913960ca406289a7113a252c06f8c6d1c3202742c3858d13f2271c4ff85e9045e183463f445393a20f3c026804f009600144e1809907ee242c50042f3856227b4269804d0092013c025805f08a626ec03f8a9d00fa274417985a899b321c432a42f3938627c400289b305e6078427b8cd90b8617240ee89cb03c607bc715c9c713f21674306865099b300144d989f11c3628144e182f309ee38ac4bd8e17063a24ec470888503c20f2c1e683f9080a27841bd8245021a0a9c717851f13f6197c4fe827713b60c4418c8435088e1cb428b81d510e23362717c55d003a161c716c09b152138ae0f0898f1c561dfc3ca85c30b9228040ee87bb13962084415882d03c627fc4fc8c41138d13de0f084c5097a272c0c681e303de271c4fc80b30b3a18340d684f7152138ae4c788ff07960f341fc840506e627845008245021a0e241c6844f0eba27ec32f89fd0f021eec410882b0a2e11261b689fe85e7386c5028e2912f6238449d8e17063a0bcc3bf879d0f2a170c2e489fd0cc2280471589e11c5a130c077844913b538b61fc8661063a0f0c1bc8e2d13b60b3c224c32b063e27fc4ea870b016a1122716c31106320b3439680b50e2211fc13182ec9c57386c122810d054e059c34f8699116a1564007898d002a161c46089ab033220144e38821105a089432b89f885e70c74714897b11c20bcc5f083c90796276c25e80ef06560c7c1bd87f793fe275405a8711089311fc17442f3863a0fe420289e11402091408682a702ce22d445988b9131a266c4aa88cd11f626442248495098a130c4e589db05e60702224c9e1079a0dcc1bd8389071a113c3ab875d0eb627ec501865f0e2627f43c082770f76276c410831108921fda714c8b712a2059c0838109021a271c4f082250166120470f81b113f2185c3198e23904e280a229c5a908a60ac44f680490096389c4e18083010a388a713c1e103d608144e589f9098a389630e81dc9c4727c422981e101b60ac44f684d3140a00144d9804d0092012c02f89d10132100c6a2877f0f3a) (q (ReplayFast.packedGroup 6 0x27fa71dcb171c32271c4ab89231176059409a8e3993961884266820f03b91cc62a583bd138610a44f680051366012402f885d0c361cc44dd807f0b3a08c44e886551c3616043068101138e0c7471bc1091c2e38d650f81668e630ef430d842913da21744e182b113ca00144d980490096017c06d8b170132271c30682290caa15dc3988e33899a0772398c9c313962ad4217812d092a10342408514877b270c21489ed0562279450283bd03c228ec4f8873107c60f7c50089d1195626ec0f5820503ee272c4fc89c70c3a2af4437860d0ca528ee0f08a9d137607ac10281f7139627e46f989c68e63078421489ed0562279402680490096017c39889f9040a07bc0fd89bb1396271c03f80b313a2384c51d882d08922802709c495095a36440ea44499062112451b4a3b800a26cc70989db06aa132418c8a910e36161c51d4e139c363214080831d06da385c4ff897b0e4226b44044c859c36161c2cf862f13fe2544195897b1c2d1cc60f0842913da0ac44f28049009e012c39189bb00fe16744e88e1b19be28043c18c851396187439881dd06da12544ff882b130d32163c181e103c612e44e389870c1a208464285bf0cb1337e0f08abd10de196432b860d0c3a271c0f189ca8e4707840f581f71396271c30e860d19bd0ef650289c3085227b400282b113ca26cc024804b00be1c8c4dd807f153a27444f883df1c36341c71489cb12f6086470b831d0e6227e41de882d146e28021dec3df0c660ef44ab8495095a248c0ea89e91176061c0b38d978212271a51bc8211062209c4ff8a030b3e2b746cb47318432167430e8a9103af07740eb80b30982062a391ca05138610a44f682b113ca00144d98049009e012c02f873113e2021c4e883df162e341c4e389cb041e37cc4fc872314021e0c4168633129e26344c58cff09a21eea391c20f1be627e42f58b671c261dfc2e4879103ba27f43308495099214944ed85650e46161c4058a370c61384e4e189b31c2618cc4ab894d1246266c45d899902ce04344f084110f9e1f443ab876b0ece21b44fd8a0313fe38ae37f87e49c27208441888270fa227fc50184110b2e122430b812d0aca15f40d843bd87be0ef26f9c5e50b2a3756306861d0ca11cc606d8a05138610a44f68005056227944d9804d0092013c025805f0a9602646f989f90b1638646ea895112ae252c4f0897b1246269c20688a3127622ec4d2873107c628045bd8e130aba155434889fd0cbe27ec36489ff10da356c4ed84b70f221adc38d87cb0ece280c41388089c27147c00a89fb01d2097418e82ba8e63281458b8d0702ce271c4e580110032120410780e90aba155418e86b91bae1a44288851b140227f4264886d0f221cc435b4df39be60f3c1ea83e313c228045bd8abd10de37fe3e887d30f221dac3304df3962e271c30682291a0e272c30e8cdf99be07743bf85c3092a1944329859b104221bc4ff8a010da6261a683c4b9085d337e2e98abd1402375c3c18c85130e125425c81dd13953216410882b1be61952214c005056227944d98049009e012c02f8429137601fc54e807d13a227c44e183d91c3632145028e1319be341c4fc877f0f1a28044238dff1a49384e70d83d903c2081c0fc81ed13f2271c4e5861b0b3a02cc3068dab03ba040432a84d7063a208442789e91c2e280c4bd8457123a13b2683c3d91386341c31089cb1c1f12842174d0793e2270c66f89f91c360f642e986031a0e385c67d897b092a128445b89cb02ce0774084820d138d341e18e833306820c9c4ea89ff13b61c4456e8dc099f7386c70b897b116e24744a8816709e636b4084810d104221044ff89c713c22c4e5898a0299bf186c66f84950942272c10d81dc99bf167470d83d9085e272c10d81dd03ae137c26b89db03160c9c3068e170caa25ec410891d09e5321670d83d9182e2804642877f0b86172466f81e1040e07e47154cdf894610bc4e58cdf13f220d467d863299bf167410d86510cae16044108101063a134a642cc85040e07b44fc8bc11395321625183d9085e272c5e089f9106a0ef6319895112ae252c4bd8923134e238445d89a502ca059c4038017077a0a9a5e0cabd0c3a174a217c13519bd10a615889e5000a26cc027804b00be10a4041808513a227c419f83d91c36385c4bd8951131e10bc502881113f217a43498ad30efe1e345018a0110761eea408c2091c3110be02f800513660ac44f28429010627441ec808513e20cfc70d8e1712f626b42518c17140217bc217877f0b92201c4108833105220d44ff8a03178227e2217c42905622794002808313a20f6404289f1182e28042f784a300be26cc19f8e1b1c2e25ec4a8891d009e012c2e98d711c3213cc4fc8821106620a44ff8a0315ba166c30587d102ea1962214c2b113ca00144d9804d0092013c025805f13860f6c101842f1b7e27c42148a051a0e27e430d8b17138e18346d58cdd139608440ee88110b86203c57148119a0e27e430d83db04062c5c4e38dab19ba272c64287bf102228026d5c495094236ac4e54b17813a2c5a408cd0713f2080c1ed88111042211441d89ff14062b7c2cd860b1b3219541af89d5013e33744e58211138e2c5e0848b1702cd337610183db026a337465f48119bae080c1ed881109e62b7c48e89ff12f61634703c8a31bf724ec2ae801501d1) (ReplayFast.packedGroup 6 0x134027804b00be1e1c4e88dbf13e21774500840916f61e5472187cf0fa20f2c5e08757104221ac4308495139627fc50184f30b1a247448c897b1336228c4cc8cb30fce276c22b84cf13d11e1e1d789e513da270c10180db0562175400289b3009a0124027804b00be0a7c19f80990b2a1e1c16ec59513da0cfc00285a91386080c2ea89b305ba196432888210c36187450289cb095213cc269891d122e25ec4d388e1134a202438d869513fa197c6a089fb0d721eae12482aa85bb16544f6833f0b52270c10180db0baa319c50082dd104220bc6b9864e85bb0cfc2d480db0baa26cc16e861b0c3a28144e584a909e6134c48e87810f561cb64bd89fd11c2197c549831b849227ea16ec5950b52174c327877f0f361e742228a050cc2134c29284a9094e15944e589db0cf61ba410885850e5a02f418c82dd0635319e2ca829f0b52270c4f689b30f2a2d9c70185d317821594502863f139608cc2be857b0a4a1f443e484a913f60ffc3be8dfd04922784096826d18ce113c228845f035e1fec4f489d5089a0baa1d7c9ed1386080c15880051366017c1d789d11b7e27c42ec85dd13f228045bd8e431bee15cc305857f0c1a280c4e38469013a374445f899b113e246407484eb09ea1634251849f104227fc50289db0e521d2a6fbc2b11b7e27c42ec89f90bba28044fb8e4304061754024804f009638fc72289cb0852208470986590c3637da722c61d03ba2f0422286529c7f0ac46df89f10bb227e42ee8a0113ee390c2ea804b1c7e12aa721c31d06720d14720c9d513fe1c442cd8dc89c7f2dec15885d5009e012c4108e130b92186c31e87d1140a0acc419882913fe280c3878dc89c2720842e9864f0f1a37de2cd8a05106627fa1d7c9ed01b60ac4002804d009e012c14f833f075e02626efc15f1203005c15543af93da270c10185d5000a26cc2d48901075e27e42ca8ddf0f0f182c2bc860d140615944e3846916ce374450088bf107637da1d7c3af138627b42ea85db14022d9c52085d31c2610a44e58621140a128c3c34e1393da208442087d10f92280c3b384209bbf165432886590c3a20846a6c429139524062d489ed1386080c06d85d51a9a165425589010c1615e4501856510762d9c5004d4d938627b42ea89f90472176c5008b671482174c3108a05094620d43c3c4f309a6245c3c389a713fa269435b871b101129063bf878d140a128c41a84d2920316a41d789ed1386080c06d85950956208432785c90c361874502823309fa20cc4148a0113fe280c5b387d10e1e2ba421044ab840600144d98429139608444e3809d0212066445f899b123213cc27a84a308d2369a222c8210efe125440784d3140910a62508abb0fed0ac615885a8877b0d6c6a642b1856227940268049009e012c02f842913da0ef403e8083010a26ec4e889f11482078422283cf07c20f4c50089e10bde05fc08a89c703ca07fc4e589f90c3a0efc5e0444580be012c0278049009a0ac44f2842913da0ef403e89bb0106274404289f11482078470d8005136611144fc81ff03e6271c4e58e15140a384c48085bf0b92377c4ff8e3d14021e0c2554e3d883a21b4706cadd0fa1377e2c58e1b068620c470b8d6b94aa18ba480c04b00920ac44f283bd00fa26ec02f804f009a10a44f6808313a202144f88a411c3611144fc81f3139607840ff89c71c2a28147098901077e1dfc6ef8a01095720b44c3444583c217a45cd8a05088a271c0f289cb0c3a077424a84aa888b2e6c50284450972384c4e54a419c3600144d98a411ad62e6c4fc8e1912a225ec70b8e0d0652132c4ed4b9b8bd208bc42e861b17362b42520ce1b079e0f841e98a0113c217bc52089f90b1638644a8895712f6248c49d88c70aba005400c8199138e38ee110811502fd29062f7822f10de05fc08a89c7148238ce2e48cb89ad7386c00289b31c6627e42c58e1912a225ec470893b0aba006c28f82a713f609ec6b54e33940a00144d9822f1c6638e625b84b913b6272c30e8d2c9c6708bc2f48a051c3611144e384ab0b9229045008783130e2084411882b140627fc305859b0cb1290670d841d10de1f443e68add0cfa27fc4fd83430a3e2902255c5d31c661dfc2b984ab0cad111611785e9140a183471985c91c76280420e886f0fa238e40bf87cd0cb2045433e85750aee1df424487fb035a11143ec4e3b8f06261c410882b188227fa71cc22f083a21bc3e8817f0f9a145408a867d09121df2719c5d30ca61dfc255c82110de261c50043bd885227b4024804b13860ef425581e11c2a272c0f581e303de26ec4e389f90b3a217430d860d0ca938563108e3289570ef44e1842913da0ac44f2804d009e012c25583cf07aa0f8c1ef89e1140227445bd878d10ae32ac6df87cb0f7e26ec4f8876b0ece27e44fd86611406162c70c86b712a21c6c395872512f6276c4ff897906621b2441e874089570ef44e1842913da0ac44f2800513660134024804b00be12ac4f88a9d13762c5c4e38e3b13f238e409a842f02ca125425a88b513b626344a786310b1e38544ff4e3b90ba1794398c229188512ae1de89c3085227b415889e5000a26cc02680490096017c39889f91c7626ec03f89d10956272c31082191c6512ae70d8135085e059424a84b5095622dc4ed89e912f60d5418c83110596385c39489d5066e))) (q (ReplayFast.packedGroup 6 0x12c02f830913f2176c5008b670c520c7419a834313aa27fc38885970f4f21b43aa462993f2176c50085d5102619843c8862913ca10145ab890a8c5327e42ed8a010baa204c330879116ce1adc6e78005136627ec12487a71396188450288fb0aca15ec55988df131a228463988210c5220c407489ff013e1d541b189d495670aac1508d6f04e62aca639c71b129e26ac31a88090b1e12dc559c9ff0e4e276a47dc59705ea20c44ff47a7836604d43d3481396ce14942b2859705ea27fc4108831107a2814501878d0ec61f223d3cb67000a26cc4fd86610492373c3c886b70c46215c5598725082227fc4f08d6f194d0c2606d829f000a026409d859506120c7419a834313aa27fc3888871163e1d523cec6dd0cc10c2602580490276036c14f8005013213044e5859513860ac42ea89b3009a013c02f83091402204c4f28947140a203c3ce8b53071a266c4108823117e280c6c18c728f3b1e746978660871b00144d98b530f4e266c24a88fb079a0f2c1b983f913c20914086838d07121d5c3ad875d089e280c4fd88690c16319e38987fe901f1ae436785650a4a27ea3d3c00513662d4c4cd88fb0f4e27841fc839117c223244ed89a7018a227446d880f01bd1e9e122810d0556237c4c688cd1356070440380c50f4e276c1c684c306e60f325a9c0051366232c46e839105560fe412289e0928f1e6c7014813826a204c27088210cae196430d860b140a208c50144c18c3a08746f981dd0982332a409c13509c2177c502885d0c36195a2efc4b90f062d4c3fb459192aa26ba270cd83045222fc4e3899b021222cc0af43098b2a189c2a585d50f4a2d9c43785df0aca251c2bc8525130619644fd8943167e360c1248591117e35bc4cd81c991ba0aaa09dc9ed02760c244e883f1138601f40e489ba861304ec1e789ed05621754026804f009636fc04189f1138617642ee83db07ce27dc4fc8a0113ca27843ca8b7b155a1efc5e083c9155e1f3c1bc8661073213846a083090575072609d83cf13da0ac42ea800513660134027804b067e0f641f883f307ca27944e18a0113c216a43ca85d307960f241bc89e910261f343e8867d15ba19841d489fe827727b415885d5027626ec03f8a9d00fa27444f889c30bb217744fb89f9140216744c081c915a707840fc81ed138e37544e54981863a0ccc1a089d513fe1c446e441c980fa270c1588a9d13e217644fc89f70b3a00142ee8a0100fe274470d85d513660124027804b00be07244e5831b104211144f287950f7e2814419882913fe280c56e870f0c161d5407a8658888b128409a87f71192269c45888db1bbd0c6e21489e50f2a1efc50284a909e6134c3c3891d0d2a25ec4fe88e10cbe0c6c15541c98b3a187410d81dd1782111432b413b93da072404189d1010a27c470d833f01b60ac42ea80051366017c2d4813b13f208242eb858b140221dc4bd89510c6a212441a884113fe28145018add0f1a1c3c47e8de70e8e29b4330487791462384074880f80260aaa09dc5a90106274404289f11c360cfc15885d50092013c025805f027607840fe81f11ae2271c4e585d30c1a07743bf86530ca21254410880f0b0e166c50289ff1b66201a09dc5a90106274404289f11c360ac42ea8049009e012c02f813b140221dc4f28693140a20bc025804f0b52017c02482b10baa020c4e8808513e2386c09d8a0110ee27943498a05000a0cfc4d989810e5a272c30e81dd0ba612543bf84d28d271e6c349472d867e1cb24c0c05f0096013c02482b10baa020c4e8808513e2386c09d8a0110ee279400285a9067e26cc0268175042e088c4e589c7013a3384502872d89521e1c26984f30d2a1cb448e4877800a16a419f89b309fa2814349879713fa09ec15488df11c226344bd891b15a621dc455c83b140504ee31385a90106274419f815505621754026804f009600c43d285e3128a2654455898113ca04ec205879517820f2c4e58495037e23244d3891709e636a447e8c3f95ba27fa4c0c1550c4e16a415887a50bc625144ca89590106274404289f11c360cfc2ea800513660124025805f0cce237c4c688c1123621dc4108da913fe2b7447e8175082e31044f089c7021e35ea47ec8210fa234e43c6866118e2281243bc5a9067e133c2798495094238944e5466785560aa4124827b0cb9133e19f82170446272c4e384a1013a13cc48e891f12f6255447088c505560ebe00b819883930ebc4f289ed1386080c15885d5009a0124027804b0062001402f85a9099e27e42ec85db13e22804043879516ce274419f87fd05ea15942bc81c90ccd1ff642488351082379c4ff8a05140619842cb8ba08ccf27b419f85a90f2a174c5b389f905ea15942bd85250cc2350438d86670c4228143c38495093a129c1e681d513d2276c21b844b0e4e23f41e588770f8a1ff247ec7d10f920ffc3fd877c8f0f13cc3b0cc3f1011199e4fc89cb0c461cac39289db13fe12942c78b2e85eb161c2cb863513fe25446b781cd92f635b20e4c9ed067e279450087950ba627e44e1820301b626cc11c823b036618840e681c9140a0f2c1e6883507fe0bd41b989e1025a09143c3898d116a237c47e815f05560e241c6813d08c6199c3b088ab132a26023c3c91b129e13d431a844f0b0e06bc2be8564899f16a41d789e513da270c10182b10baa) (q (ReplayFast.packedGroup 6 0x1c1c2e4861b13961f2450284290d0620cc3be870f13fd1f163068e43157a00c40038023004a26dc02f85870aea166c4ff87af13961c1c41088610f8a280c34489fb0d921d7c37f8c968f5f128462a47078c3a0844329442188c2042c1dfc19b162a057a09dc9c313da080c06d8031000e008c012805f053e0cfc04b85eb16ce04ec4fc83090aca173429e87fd0cc20e6c34487150e161c4c4ea89ff1406345c6b7858f039a24721cdc7570ec61dac50189e108c6372a184c59705ea21244ff413b96ce17ac4f68031000e007c01289b700be16542b285cd0a7a27f4330827d02761f3c3e886830ed62084435858513c227fc3068d6f1a3e271a09dc031136e09f414f800700460094010805f0276208442a886b0f8a28144ff8d6f0e3a0aa447289230d1225fc158c6fd0e7504ee2e385cd13da270c3e4864f0ec61dac3068a0313c210844e3846902161c1c0cd849515fd00c6025804f009a0ac42ea813b0736274418483cf006226ec54e807d13e2270c2ec85dd1c3605741ef815907d627dc4fc8a0113ca278443787950fa21f346f88bc117c20f2c56e867d0ece28144e589db092a27fc4fd8a030e4206fc19586ff104a232457a873a80630c241cd89d102760ac40268049009e012c02f83bf010a27c42d483cf0baa00144d9803113f2175c2c58a01096627fc1a1892d13ca0f4c4f08e3b138e07fc3d7492d8f2a174c56b8c2c8f5f0274074889f1146266c4bd88bf12a2066431a810f104220c441e89e1140a280c3c687670f9912ce1e7886d1c7a2b743ca87910fa6279433083d3076b1dac4f04031879e1754117817f00620ed4229886f14020f841f68e3113c9114e65b8c72876b172430e8d45139627940f283d30763271c08a89e080630f3c2ea822f02fe041c5cd8a05000a26cc0188a010f620f841f687af13ca278408a89c7013a066445f899b119626a41c888070b9212540ee83c313960de425989e88063189c0aa85d50f4a178c4a28995125a00c418e833506863902018c86f045e00144d980310cae19642e4860d1c7a271c4ef89fe806321bc1178e1b079e00144d980310b0e15cc32985c90c3a1f443e689cb0cfa27ec32d82490a3e14ec2ab8a4d127224fc062898d1246276c46688e518660a944f283b1076a06fa1dfc0db0b520e6c4e8830913860fdc50083df13ca04ec026804b08a61e546f843098b520e6c4e8830902760ac41df89bb153a01f44f889c30bb217744fc8a010b3a337a1dfc0050736274418481e102760ac42ea89b3009a0124025803100be036c4a9808513e22d4c4fc85d70c5607fc0f98a01138e272c20e8e1502fe281408a89e1048a0efc71e89ff068627fc4f889f90b16386c15588df131a25dc47987410f521c6c38e89db13fa132432f831913f60d2463ec70113a90efe20e85c90f2a0efc4f24b538baa2e6c5028b53140231f4665834313fe166c4388c729997386c0f08d2f18e62d5c43889ff0b1a332a697c5870b3627fc4158ccb900635b46d8880498fb1dfc3c18d4513c92d4e31381550baa1e9443785e3128a2654496895918e6166c5a9834313fd31ce0f086590cae183430e89c703ca272a5a9c86f083a386c0f085870ae6194c2e48d450fa21f344f2867d0cce27ec471865b0a3e255429d893d0aad254e1cd8005138628ec04c439b82760ac42ea8005136601346558dbf010626ec4f889c30bb217744fb89f91402106c5bd886f0fa61f442e487910cc21a1c60d82bb13fe0c742c68b3f19710c2609d82b10baa00144d9804900be0c244dd8a9d00fa27c44e185d90bba386c4fb89f9140208c4437859d0cb2195c2c0860b0c3618740808a03140a272c18e835506da0d844ed89ff13aa12ec39088250482202463e82aa861304ec158804d009e012c02f8309010a27c42d485d5000a0e6c4fc85d70b1628045a9831d066a0ca41a189d513b627fc388886d0b2338f456e86291b821dfc3a68635140a1c6c4a9859110092d4e20e858b1c360a7c4d9887712f6254431a88210c5227fc418883d140a280c3c685d30fa21f3431087570cfa1d9c4e589fb04da092428f82ab18f6237c37e8701131a27544508487196603a44ed809b06920bb2314c821083a38f456e878d0f221f4c50286610ec6388a1cdc0050baa26cc1178b9b140a0e6c18e8335068627544ff87110b3621c46e48c410eaa19643a88a01138e160438d86a316ae27f433087810d02201417689a5089e269c45e8dd087372e6c502822f000a386c2ea89b300620e6c500880b13ca100c0bf81070c522d5c5a9887113fe16346b6880312f6233c4d683910efe20125a9c0051366196432b860d0b92271c5a9809d087d18a600289b30b0e18a443b877f12f6233c1c8480b9736281411780051c3626cc3c1862916ae38e44054b579042208c559c6591217182c501480b9c36201c4d289ad134e25ec45e88db1a1e0aac4ff8013002e21c46208199138d18a600289b30062161c2cd887713fe25ec41589ad100620121cdcb9b140a08bc31381550baa1e9420e886f0bc605fc4a28107132a24b44ac862913ca1e541e583c90f9a12f41cd837a8c53386c33388df11c626344aa88a1118226ac49e86290cb218346bd89c68c53161c2b980e90ca6005430e8557139614ec34d86970972202a184c5a901b60a7c0028099138604ec158804d009e) (ReplayFast.packedGroup 6 0x1c00f8025088e271c26085870b1a27fc56f8369196e280c27d88710ea913ee37e87110e1627544fd847101421d640ce84d199a61faa260c031136e017c249ca4b02ca22d445b898d12f6228422ec93b01ce00fc50c44479bae17740188007003e0094010860d04522a7c55a844f0902122430e89e114061d6c22385850caa1bf44108b42888f375c2ee8031136e017c2c3859b149627fc0b28837184222ea0edc283140204ec4e180db0062001c011801f004226dc4e88097147617942ca880f0926271c268882110e221a44ff8a03178627540ed8131026604dc4e589e50c3a087426084c50ca2076406a857f03160d245b041db904221c44ff886914062f0c4ea885d140a036c01880070046007c010805f111e272c30e821d0ca215fc22383bf0216278423f82ed05d613ec2858349074a03540ed82ce888f00c40038023003e0084227846f08ba0bb417589e113d213ec2858349074a03540edc44703b52f0e38184710142067466987e8911f00c40038023004226dc02f80c10bbe06f44f288c9134e2274458899701be057c0cb80a102161f9c4ea89e10eae301a268c031136e220c4e5813309a1220e30e821d0cad134601889b700be03040de88c9134e227445888db01be057c15480a1021609e413a89d513c227944ed834908fe0fe426185128927183411482d315690a0e09d89c3006226dc02f8abd10de0e146df841b16f627c43e887d30efe17243c687950f2228144f289fd0cc204dc14185390ed61d8c4f08a030926195c11489c7021611bc66f83be8927161c2cd89ff0d7a1c744128c50870b21bc55e89c301b600c40038023003e00944db805f13a2025c51d8b670b2a159429b85cd0b8e14f43e886570c9e27f42028229043a1404284857f04fa27944e389cb05da04dc06089d50142223a09dc9c3006226dc02f89ed040604ec500838513f2176c423863312a2255c4a7897b1246263445188e1127622ec65f804300760104249833f13a236fc4f88dd70b16156a249c031000e26dc02f80e70b1627c404989d105522ee4268438593da00c40038023003e00941c2831d067e0cb419c834513a2276c4ea89ff15be166c65b87110e9e161453382ed05ce1834330830d05961a2415d839f09250e1609d8a01138627b410180db0062001c00f8025004226dc02f83850baa17942df8c2d13e2025c4e5888318e22f0c4e3860d042222642c281b10dfa113c3f884f51406332e49087e91347248c4d14c718062001c00f8025107621145018cb713fd2f0e50088831bae080c01880070046007c01289b700be31c4525858d13fe2b7c65b8a0308d2373427a89fb12361c2c344898d0eae2f0a65bc60b0e1e161244cc60d042219521c2c13b1402270c4f682030062001c0118025136e017c1c28dbf13e217746eb88831132208461689cb0c3a24fc4e38c71149616344ff8adf10b221945028a0308d2373427a89fb1236197c3858689131a27f43ab898b0f021ee2638cdbf13e2375c2ee82030062001c011802100be108465f89e1116a22e44c689551236264427a87bd089e11a42328757140627541d682b3144930b610180c1026606f45be8cbe9133270c4f6813b14020e146df89f11106375c2ee820301b600c400389b700be30b44e38abb0c16280c41d84691132373427a89cb13f6247c48d861d0cbe25544c685471172262c65f87bb02621dfc2e948839bae17741018031136e017c2c3859b13fe292c65f8883116e27ec4bd865f127627f429c8a189497010c01d8a4b0ab530b61018031136e017c30687c50e0e161c4e58aa7818204cc55381bc870b04ec50089c313da080c06d8031000e00944db805f13a2025c2ca8c2d1042203c1c289c71132272c30e8c550cbe14f44fd85650d4a174c0a789e509fa28144278a0308d2373262ac031000e007c01289b700be27f4330827d0552237c4c6891b09ea11a45018c338c161c4c2c248998406030409981bd1192269c44e88b1122e037c0af819709e90e161018031136e017c0c782d31396030409981bd1192269c05488b111b6245c0af82ab070a13d2407c6c3101e14f44fe42d3842237ca054c2030002030409981bd1192269c44e88b111b6245c06f815f055613d408882d3115202a44b88898985b036c01880970b2a274409d8a01138627b41018007136e017c3e289c71576182c501883b08d2373427a89fb123a197c4bd89fd11c21b0c13e82a89577193c32c861d04651f16101860d0e0e193c4e5861b018204cc50281bd105e12a455d413b938627b41018031000e008c4db805f027627446df8b7b13e21f144fc85d91022162c4a8895712f6248c45188bb197e00ec09b80e713ca0c74196840916a70aec14389da8f8b36fc4f88b7b040600c44db805f157a390c3e28953104221544358861140a27fc501858d149a2bd44e5861d127e271c23484f513ee246437e899b13321fa249fc60d127d2bd6101813309523152526c8210062001c00f80210ae615d432689f7089e11a40d889c693ef00c40038023004a13d448c899b13321f9c3f489df8eae1bfc4bfc68913f5254e3e887d30f1a1e44502866118e20e6a3e2ce43157a36fc4f88b7b040600c4003801f004a26dc02f8415081227844f281370842271c30687c50b0a24b441084291396187449fc2110ca124b63068abd0c9e))))) (q (q (q (ReplayFast.packedGroup 6 0xc745bd82bb16a627b44e1801f0b52249c4f083d513ca1e54143828f0f96276c3308683064632764ea8b3d85ce2cf417649278062001c011813b079e044418e8b7b0576009444389ff1ab21abc330870b1c39221e0188007004604ec1e78111063a2dec15d8b5313da0084198833d13b62754145847f0cc21dac1d64385863a0cc419e89db13aa130c23f851282232d4c4f6813b079e270c0188007070a27e4088809313a20fdc1ef8a0113ca221c2c789ff10da2b742d48aa51a75221e09d89c30062001c088809313a20f7c4f283f714020fac4f0838513f208145a989ed079e16a42f5c5eb0f2a2d9c3e887cf104221b4431876b0c6a27fc50189fb12a235bc37f888691531af42f3c6c918c104464e1838513f227c42ec858b01b600c404b820516a627b409d83cf000e008c01089b70002017c318895112ae25ec49188a3127622ec46380e7018600ec01f89db02c228642aa834f0d72375c33482bb140227ec2908287124e27944b883d511522784088876b1b0e0eb21c2c5a916a627b409d83cf138600c40038023003e00841c28dbf076a27c450083e307de27944f08c9d0bce07dc4e3860d09022a7a64ec5870b1a27fc56f836910e2306c3aa828f18b71c2c330438596a627b409d89c313a20e14628c3f71401179e5a989ed0276270c06d8031136e017c4f88097076a28041f185dd1bae27942f3882110e221a44ff8a0318a2039c45088a5131a255449c897d0ab61d0c29c86ff18c1314605f80c11396187410e8be9829e38ba2f3c05f006226dc4f889c302762d4c4f680db012e0ed450085dd1bae292c1f189e5079e179c073889d134e23240de89cb0c3a08740a784c50a3207741a780d48bcf030406189cb13b60874262834f0a310ed61e7886f16f6179c3e987d10f2a1e444f2866107aa0ed25a9c13b079e270c018800700460f6c1f883f513ca27445008b7b17d20c741968b5297d304ec4e183f113a236fc4f883f514020f9c4f083db13ca080c1e78031136e017c2d4879511f627e42c585d90c6225444bd88a301ce030406189cb13b6053c14384d9079523ee5bd87950bce1f3c55787d10eae1d9c4fd882110d6280c4ff858d0d92204e37f880f8e862f2c3f2413b827616a217ac0e7059f00f415441db939608444e3413b938600c40038023003e009409d81db13f20bd418e82cf0126274419a834313aa27fc38882ed0b2e16142428be8859f270c09d81db13f20bd418e820501b600c40038023003e26dc02f89f1012e17642c58e19120e25444ab89cb12f6248c49d88bb02ca04c402181370ab615544f286b91bae19a420084c5140227ec15d87950cbe0a1c1e389fd13b61af419189ff13aa1c2c17382ed086a0b3a17ac2050062001c4db805f088e27c404989d105ea20842af8a010bb6136c628455f90da218c4ff880f14050bd6018800700be26dc22389f10126274417a8205102628042ed89071396157c4ff84db11f6280c41c8c518c66301e4a8895712f6248c47088bb055201040b248fb8062001c02f89b7088e27c404989d109b6007c012870f0b0a23ec30b89c691f7176c018800700be26dc22389f10126274410288fb02ca059c01d8041026e042c15489e513c2237c262848307f2263428988a106c628ee6c080de91f700c4003809313a226dc02f88b5116e26344bd894f11c218cc154882d04fa28144fe86dd14d9157e6b7858f1086157c31848138062001c02f89b7088e27c404989d105ea081401285eb16ce159429b85cd0a7a1f443e489fd0cc21014208827d0ec61a0c4f289e1140604dc40789ff0eaa0d8c1ab89d513b608fc0618c5a901f35bc2c7883d0ac718d42afca551ad9111e2c5844685eb08140188007003e00844db805f0b0e15cc2ba844713e2024c2cb855f0ac2158c4e889ff05ea35bc47d8821108620f45028a0114061e3440987d113f6101420889e513c204dc1238c9d0216271c24481b10ff606bc10787d50319111e10285d91c320a0e4a8895712f6248c45188bb01ce00ec0b241db8276270c0ed8283138e07dc09d81db05060c740188007003e0094223880f0126274419a8329068627544ed89ff0e2221c465b87511b8a1c9c330480f888e076c18e813b1386036c01889b700be27c404b880f140217746eb89071396301c410887110d227fc501858d1476263c4c8897b12aa24ec45c8a191843010c0b24a3b867a275451d87bd0e2a1d644fd4c07843a1874141831d0062001c011801f110619542e2857f16c227fc198833d13b6275426482e703b20b2c0c54b6195be1d5251dc31d0062001c011801f067a20dc4ea87bd05da1d6c23f89e0920f0304447c133037a2df40b2480f8062001c01189b7157a21bc20d8b7b11061f4415d89cb0efe1e343ca8271018204cc50289e509f706f425c8906888f04ec0ed8283138e0c744e180db0062001c011801f136e017c2ba859b0b2a27fc04b8331067a276c4ea82e705da0b2c227847f13c20dec08583bf026204cc09b89cb13ca1324200828707850a0e0188007003e00843068229153e2ad4242861d13aa0cf427d41db8276270c0188007003e00841418a0103b636fc4f885dd1bae111c0f581f71396271c30e860d153e113c2408485091227844ea8a030eb6130427dc9ff0b3621c444c44c18e0620dc5a144479b7e27c46eb85dd0062) (q (ReplayFast.packedGroup 6 0x247427a844f003e008440084fd10e6279430583fd036236be4f08461138d36061f9833f0412175c423863912a225ec69ec8a311c20bd20b4c5a9012e17a40b481e11ae2114a0b4c0970b5217a40188007003e00940b489ff0b3632dc5018c5f970e271c5e0c22318812e1e09d8a0118e200c40038097011e27441f9833f012227c470d846918aa37346dc4169812e16a42f48031000e023c4e8813b14020fcc19f809113e2386c02f88451ada25ec48e84f3092a292465c816902ea085c11189cb138e12a4250849b199e28144f289e913c21e6c59dc379078d292630d861d1223281425489ca827700c40038097012227c409d89691042023c4e88e1b004226dc02f85a90bde24444f6841d10de21b442b8c5f13f227fc5028d3d06862f0431a898d12a2237c4bd82a512f223cc3a086710e3a31824b4c58b0b1a27e443589fe922300c40038097011e274419f85a90bde04ec410809113e2386c00f802100be24440f0820903fa34fc4fc89c7079e102c43588550c1a06c44f289ff140a113c2518b871ad924460188007012e023c4e8833f0b5217bc09d8821012227c470d8021136e000402f891113f218d44a8897b1146238449d80e701d2030401e803f13960aa4152855702860f3c1f286770a4205fc494820b1292271c46a80a104a524460188007012e023c4e8833f0b5217bc09d8821012227c470d802100be21ac42a886113fe2814501859112d20f641f289e513c205243ca817f0c7e174c2a386b512220f24524837913d125a60188007012227c404789d11c36008c010805f1ada25ec48e84f309ea1274251844f08c627a44f28b3b13c116461e7840b082e35b44f289e112f6128c231891d09d504ee04b813b13da10740188007012227c401085a90bde1ddc4fc858b0062001c0108097027627b420e85a90bde1ddc4fc8d3d011e27444b4831d066a0ca41a189d513b627fc388859092d300c40038021012e04ec4f6841d0b5217bc3bb89f91a7a26dc04789d118be02444f88e1b00be25a44ff8629096618d41548d7b991a254269ec1e103e634f24b4c031136e025c003808f13a204ec4f685a918be008420e85ef0eee27e404889f11c362f044c689691af61dfc3c68791140a27f429c871d0d4135ee01889b7012e001c04789d1027627b42d48c5f012227c470d805f004210742f7877713f22f044c688df054a24e43e887cd0cfa27ec123867713c2155c3b3803f1406039c41e8d4594ee229a62fc41d04e209e413a89e513b605243ca8be09783025c01889b700be22844a780e70c6a02fc0608831139628140a182151c291dde117817f0b9632e209dc031000e025c04789d1012227c4010833f02761ddc2c5858d13f227fc2ff8add0b5234fc4434b5384fa31823bbc13b0062001c04b808f13a20cfc04889f11c3600844db805f0b5217bc69f888715ba27fc3bb89f9109218d44a8897b114623844bc8d6d01ce1d0c1ec803d13ca0a943ca86710f9a19f44fd488792a61f441ec879513c91dde04b8031000e00842d4813b0bde34fc04789d1067e02444f88e1b136e017c44389e107ca254c3bb8031000e025c04889f1011e274470d89b700be27ec33082470f221a9c52788df131a228407380c11396050c5e04887812e00c400380210b5204ec2f78d3f011e274419f89b700be221c1ec89e502921e540bf87cd042e088c3ab87671396271c50180c108d220fc3f38c5f01cd221e2f78031000e02444f8808f13a2386c4db805f12a61f043bbc65f0cfa27f43e6853904fa1dda3e0c9fb0cc21e443e687570ece280c41f86ff1ada1f944bd899e827700c40038097011e274419f809113e2386c00f8025136e017c0ba840b02f2105c4f289e104f204ec2c3858b0b1a27e44ff8c41196e195c2d489c7140635c430d8d1f1052281209dc031000e025c04889f1011e274470d83cf00be0cfc4db840b13ca09e415488df131a253c20b817901b616a43e089ff15ba04ec4fc82091482204431a87c9106a379c3be8a050cc21c3c341c74714d904ee018809702ea05e43e089ff0b52166c34186571bd2172409d47c18062001c04b809113e2023c4e88e1b079e017c19f89b70816279413c82a911be26344a787c113f208246d747c18b5200c44db8007012e023c4e8840b13ca09e41e7833f012227c470d805f0d06197c6f489fd027614e43bbc77f0f1a313438e8a048d0716a43418097082e05e40ba86610f221f2409d877d0b8e182c32946838062001c04b80910f8204ec3538546827700c40038097012227c404789d11c360f3c02f833f136e102c4f282790552237c4c688a102f205b42e98bc11ae2272c088c0c101cd025e0188007138604ec1e78b5313da044418e8097012627441f583f7066a0ca41a183df13c228044ea89db13fe27941c2c47f098621b4289409781b600c404b868302220c745a989ed02760f3c4e18031000e008c00f802114020f8c1f789e513c2221c4ff8331067a0e144ed89d5050e11fc15d83ad05da19f43f78776910f04ec4e183ef13c20f8c4f2811116a627b41e78031000e008c00f8c1b050e0a3c4ed86610646275423f870d14e51a0e06d8031012e044418e8b5313da04ec1e789c3000e008c5bd82bb0d0621b44ff8331110e276c4f08287124f0f544f246838062036c04b8031000e008c09d83cf0222) (ReplayFast.packedGroup 6 0x25c4dd859d0062001c00f80250042113c70f89c708d2119450189d50c1605e638b858482d305a42c38031000e025c4dd808b13a202244e183f1153a27c470d8023003e240c0188007012e26ec04489c302d2161c2d4816d0c4e022c4e883f1153a27c470d801f004a2c0c4ff8593196e05e44a08a0315ca26540e289c712b228042348c711b9a3154345865c960700c40038097137602244e181690b0e16a40b6808b13a20fc454e89f11c3626dc5818b5b140217746388ae5138e315432f89fb1772263448d84f309ea29242348b8792161952572c60d15ca2d962df865496b72c0c0188007012e26ec04489c302d2161c2d4816d011627441f88a9d13e2386c4db805f157a32e432c861d0c1a272c4e38133027610844f289f713c12c0e0188007012e26ec04489c302d2161c2d4816d011627441f88a9d13e2386c4db805f044e086c4e389cb026604ec21089e513c227dc50085dd059f059445a88b7131a25ec46688e1059e06f24fbc5a9157a1e541ff87d10f9a1d5c33e876713f6280c37f883f08d2327a0b4c031000e025c4dd808b13a202244e183f1153a27c470d8023003e16740b48903863a26041998341064e28044ea89ff13b61774638871105ce1d4416587290e4e27a450289fd093a1f063c0898682d300c40038097137602244e185a90b3a05b404589d107e22a744f88e1b003e009401089b700be05a465b8a0302f2071450085dd18e21ddc4bd891d09ea113c2348e1f138d07162d48abd15ba32e432c861b149215fc502874b10521c6c3c341798062001c012801f012e26ec2ce8cb7140602244e185a902da022c4e883f1153a27c470d89b700be03d4113821b138e272c23481330276311c21089e513f627846e68abd15ba0ffc4a9416d83f207b44e389cb0c3a22620b4c9ff012e26ec2ce8031000e022c4e8808913860fc454e816d02d232e432a8abd0c1615fc3068a010df2280c4e38c7108d227da0b4c031000e025c4dd808b13a202244e183f1153a27c470d89b700be086c0b489cb140204cc2ee8165143e1dda0b6c5a90062001c04b89bb0116274404489c307e22a744f88e1b00be186c5248a0510662c0c6b64169957a16a40188007012e26ec04589d10112270c1f88a9d13e2386c4db805f044e086c4e389cb026610844f0813b13ca1e541ff87cd0fa219f43e0413b87e209e425082a916b61fda04bc1690062001c04b809113e205b409d858b0b1a27e443889fe827705b44108169027628040188007012e02444f8808f13a2386c4db805f02f227e42eb862f12a225344bd899b11c224ec4cc855b0aba14e402289fd0cbe27ec33b866f0ce60a943f283431406219c4ff417982da20842d48169027628040188007012e02444f8808f13a2386c010805f045e2e6c43888690bd228144ff8a03068605d40bf8149028627944e583e11a1e1e0c25c897b135a201a0bac3cf0806103c6b689e513c225ec3c1875b18b105b60188007012e02444f8816d13f2162c0b689f902d200c40038097011e2744011801f02ea07fc4e38179063a0cd41a189d513fe1c445b241798b52025c0b689f902ea07cc4e5814303fe271c0f08031000e02444f8813b1402175c0b4808f13a2386c06d89b700be07142e181790fb618bc4a8897b12761ddc2ad83e10a7227944fe8ad7098a0a5466247db905a20e45028a03099a122428a477791c224ec349c2a9078301142ad41c58b52025c0a18031000e02444f8813b1402175c0b4808f13a2386c01089b700be05fc1e7840313ca09e415488df11c626344aa894f127a18bc2ad882d0a6e14e450289fd0c421e5c2e941758062001c04b809113e204ec50085d702d2023c4e88e1b136e017c70c895112ae25ec49188a311c224ec469855b0aba14e401f8045008627f407381bd0cbe0c7419489cb13f6276c10a84c90cee14641e782a682db16a40b4813b140200c40038097011e274401089b7045e2e6c2f48a0519721ddc30e83cf0806272c4f280c104f212e43c181390782240c0e2416993da00c40038097012227c42d481690b0e162c2c689f913fe17a40b6817503fa07c46b889c7127e272a0bac031000e009400f8cb71406025c04889f101b600843ed416d8062001c012801f196e280c04b85e918e6317a0b4c5a90062001c04b808f13a204ec50089ed07e60cfc04889f11c36007c01089b700be36044fc85e902d220840ba81e103fa07c46b88d3f138e272c0b6860d035224fc0c381b10b3627a422789ff1ada25ec48e84ed092a127424b8a0513ca213c3cd86930fae151c356881e82eb27b402f8031136e001c04b809113e2023c4e88e1b027628046c089f902d2036c00f8025004205d42cd886514061f6e5c389c70c1a088c0d88585089e1d243ed417593da017c01889b7000e025c04889f1011e274470d813b140236044fc8169104216a42f483f3067e00844ff8d6d12f6247427984f502ea29340bf81490286279463589ca949b085c11189cb138e12a42348a05109e280a0bac9ed0b52017c01889b7000e025c04889f1011e274470d813b140236044fc833f07e605a441089ff1ada25ec48e84f314921be42f481751b6228144278a03149a2e1c328860d138d36c604b817513da017c01889b7000e02444f8808f13a2386c09d8a011b0227e40b48821067e0fcc4ff8d6d12f6))) (q (ReplayFast.packedGroup 6 0x18640f0809713761fcc0b489ed153a27c407589f90112270c2ec802103f6271c4a08a030116274470d805f136e07bc4e58caf13b609d415488df131a253c4bf89ff06da040405f88e112f6263c4ce88f513be1d543a88add0e361a8c500830513fa1eec3de84950f0a1d6c28c89e507f227824efc6fd0afe1fa44cbc44f036125fe2c4883d0c5d2506244861703611fce0188007012e26ec04489c301d627e430c81fb138e078454e89f10bb205a44f6808b13a2386c00f8021136e017c2c385730b3e06c44ff8485091227545018337107a35ac3bb46198062001c04b89bb0112270c54e89f101d627e42ec816913da022c4e88e1b0046007c4db805f0c321f042c3858913fe0db408080bf111e272c65789db0fe6275418f8c07128220843194941806226dc00380971376022c4e8805f0112270c54e89f11c3603ac4fc87c10b0e05a44f685d9003e16244ff836d020202fc44789cb195e276c13a8c07055218cc4718955117205940b3813713ca131428c8517080a0fe450089e11072042c5018489138d1f062ec863112a2255c4bd8923127622ec610855a8c3300c40038097137602244e18a9d13e203ac4fc85d902d227b404589d11c3626dc02f821901ee03d44e58133111e0594063803f116a22dc4ed898d12f6253c470893b0c6618c467485591042162433b89ff13f61c2c3aa875115ba1ca4500882d14090696390880881d705a44f68097137608c401880070116274404489c3136e16a42ce80eb079e0fdc1ef8a0113ca21bc55e8cdf0f2a220c65c86590fa21f344e5861b0c162b743ab867d026606940de8a05140627fc4fd88c9104a1bfc4d389970fc903ae04b89bb0b3a05a44f682310062001c04589d10046007c075831d0c321f0465789db12070c7c19589d513fe1fce3888b3c8c3300c4003801f02d227b404b89bb04621674075831d020202fc54e89f10116274404489c3136e017c30c886f10e228044ff85dd0656223c4ed8caf139518660188007003e05a44f68097137608c42ce80eb063a040405f85a90116274404489c3004626dc02f8619111e272c30e8caf0caa276c2bf831f1939186604b89bb0b5216740b489ed04622b944e38031000e007c075831d020202fc54e89f10116274404489c3004626dc02f85d50bba220c32c8a01139615fc6e48133037a27fc4648337134e275445882ed02be11fc21ec10b13c103ae04b89bb0b3a16a40b489ed04622a744f88031000e022c4e88e1b0112270c4db805f01d6337c21e882110e2217443489ff140a280c3e08caf13b609d439082a911be23844c6897b12ee263c39d86fd0c311f060b489ed012e26ec1188031000e02244e1801f0042272c0f18bf5138d10f604b89bb0b3a05a44f68031000e02244e185a901d6337c1188a9d13e2022c4e88e1b003e26dc02f8ae5138e078c4e5861d195e220c32a89db0b861714305857f04ea280c15488df11c226344bd88f5131e18641b681010eaa1d4405f871b0d460c1439984951032076428b843d0fad186604b89bb153a27c401880070112270c50085dd0116274470d8023004a27fc37c88370f7a1d5c3ac897e81d7025c4dd859d02d227b41188a9d13e200c4003808b13a2386c04489c3004600944db805f01d62084437887110ba21a450089ff0df2281450185dd059e272c65789db04ea1c8415488df11c226344bd8977131e1cec3de86fd13bd03ae04b89bb0b3a16a40b489ed04622a744f88031000e022c4e88e1b0112270c4db805f15ca271c30c82cf13961874657888313b6171413a82a911c6255445c816502ce04dc08589e513c20fe4262851901d6077230cc097137616a42ce816913da08c457289c7153a27c401880070116274470d8089138626dc02f85d50bba220c65c8a011396172c2e48133034a06f446489a71162236c0af82a9021609c413c827513c227944ed841117c106960b489ed012e26ec0188007003e26dc05f80c702020d544ed4169812e26ec54e89f10062001c04589d11c3602244e18023003e00944db805f07e205a44fc82070bb2240c18e833306820c9c4ea89ff13b61c4417682e70b3e161416589e90f821fcc41086190c6606944ab81011246033c45d89cb026605923e0c7550ea22b743518729140227f4502849d108e1f02481c031000e025c4dd808913862a744f8816913f21764103808b13a20fc470d8023004a26dc02f84d90b1227fc2c38c070c6620d44238841140a28045018add0e1e29b433087630d11197637e870f1406210423487e919e233aa167c133059d13663bb81c394aa18c20b4c1690062001c04b89bb0116274404489c307e22a744f88023003e00944db859d0cba136418e898106660d041938a0113aa27fc4ed85dd10b21c44502858505ce183432282c50596271c08089e903f2033c24e89cb086204cc0e1868b9336243226cc65d012e26ec2ce85a902d2208401880070116274404489c307e22a744f88e1b003e009401089b700be13640f081f903da271c4e5860d1c3e18742c286510fe21bf42ea8abd140628043f48999133a266c4c688dd17722d4c15444d98cba16a40b488210062001c04b89bb0116274404489c307e22a744f88e1b136e017c27a891d123e25ec4aa88e111a20aa413c8275007a01044f289db037a272c30e821b019e13640a781dc8cbb) (q (ReplayFast.packedGroup 6 0x27e42ec85db13e228045c68bf50ae2165c2b589ff0b9a14f41a288490f920e6c330423381d627442ea85a9006208cc4f8859509572e345fa423381d627442ea89bb02aa16a44f68dd30bba28045bd8e4312a6105420489e113ca22443ce89c704662aec210846102161874305857f026204dc0cd8a03136e22fc00284ab1b9e266c4d9883f13fa227c48c8967013a27fc27580e90e960eec1dc854d0aa234823cec5a916f6254c20489e5082a27843068211125a193c4e58a490f3a1fdc4ff88c916c2269c1af891713aa117c27548918ae615d42cd89ff0f3a272c10889c7084211840858131026e066c4db88bf095629946d4479d88521284419883f0fee281450188c91bca2242075c5d5137616a44f680311af20cfc3ce89ff193a27e42cd80eb10d628042ee8c70993b17542d480310bb2176c4f88a0106122b0e5b38bf481d71e744ff80eb137627b419f8d790baa05542d480310c3a08442cd8abb0b02182c2bf857914062b0c638c9f118bf2c7c5fa4ac3938e11a42ea81550b5200c42ee8e1b14022b743a58c5509ea20a450287250f1a198456187c9000e3166343876b025600ba62ac031123a247c4bd895511c223141558dd1033608f44d98bb9820e00ba3cec0eb137627b419f8d790baa16a40188d6f16a627e430e82110f3a271c410864d0c8a2ee44f88c4709ea247448f897b12aa238446282ab1ba2066c0ce823d1366041c04d8527005d311e01885a917ea2d9c500846908ca280c4ea884f0e2e281427e89e50c32001c29380b90b092fd62b7856d0a4e14fc0034bb9904235e46b78b5313f20cfc2ee858d14022d6e4d4886108d2280a5a9c33f0b1e158e42485629607295431a479d9ade03ac4dd89ed067e35e42ea81550b5200c410889c70f3a27c42ca8abb0c1615e4501856708d220fc29f853d09ea26dc4fe891d04fa340a3cec9c70b5218746b789bb13da0cfc6bc85d502aa17742c68a0105ea2aec3058a0308d220fc4d442f5938e35bc19f8d7902aa16a42b985750f3a26a44198a050f1a2b0c4db8007160622fc4cd889f11ba0bd2581c03103360674083810b014235744f0826113a92b0e002814d02522efc2e949a99ada2b0c27a479d889e11a42308a0315ce2782075c9bb13da0cfc2ea81550b5200c44e58239046603ac4ff859b0f3a208442c886b140a280425485dd09b61cb426989f113661e0429389fd0a7a159a3cec59b0c1a17542d480310c9e171c2e4861b149228144d489f10ada2ca43ce49a9867e35e42ea85a90bba386c5008add110e1f24481882914061c3c57487630e9627844fd8661048e1c9c15589db11be03144c688cd0381240e56e84290f0e0e6c4f2871b07fe23de3a5870f0ef903ae30689ed067e17542d4803101ea03ac410864d0852279407b89f10c32001c29380b70ace15bc2c2853d0cf6198230cc1510a7e174c2b682dd965205a6352866081530cfc410842913ca35bc6bc85a91ada25ec48e84f309ea1254254849b140a27a4427879b1406118c4f080a906f226dc6d18151079903de4108d6f067e35e42ee858d140235b442a897b140a247468e40eb8baa03ac32740f59ade27b419f8d7902aa16a42e585c70c3629245028833085213cc3c389e5123a247c38e872112f625544fe89db1ada234414a858d038227c405f80c105ba26da075c33f1af217542c385750b2a18f44f885dd14022a9c04bcd6f067e35e42d489b7000a26cc222887713ca25ec0a88795123a368c6e78da909e613d43308495089e0e6c1e587ff07fe280c23189e0806300c40038097137602244e18a9d13e203ac4fc85d902d227b404589d1003e00842d48619079e0fac1fb83df13c228044f2879501ea240c4ff80f703de07ec4e589c7098a053c4a08481078e0f2c50185150a220de4138897f10ae0c741aa836113d2254450289db13aa0b1c258897b0e4223da481c36d0b3e21b408085190986339a07bc5a90062001c04b89bb0112270c04589d10c320fdc50083df13ca1e541e78a9d13e203ac4fc85d902d227b470d89b700be1624318895112ae25ec49188e11276234c2ad855d0a7200fc022804313fa06f432f89cb13f613140a7867707960a9414a832b13b503d62d48031000e025c4dd80891386022c4e8861907ee28041ef89e50f2a0f3c54e89f101d627e42ec816913da386c00f89b700be078410c80f701ea08944e5818902661fcc2c489ff10da2b743aa8d590f961bf4387857f0e221c2c38d875714062754330845b0e4e1c943f589db140a266425d8449133626a440447f38c6225444ab897b124624ec469855b007e06f230cc0eb13f205a44f68031000e025c4dd808b13a202244e18023003e18640f081ef13961fcc65789db16060c744814b038062001c010801f02d227b430c81e1012e26ec04489c301d627e40fd89c71282280c4db808b13a207bc4e587f3195e276c13a8a9d13e2176470d805f0552237c470898d12f6253c4c7897f13fe2c0c410886d10b6280450287bb0f7a1e043ac8c609607025c4dd8a9d13e203ac4fc8031000e02244e185d90042007c0b489ed0c3207840fd89c71282280c04589d11c36017c4db81ef13961fcc65789db04ea0aa446f898d129e25fc4ff88e312aa24f42d48b030c5a20e4413855b1402281429c878d0c42133440e872513f92c0e0188007003e) (ReplayFast.packedGroup 6 0x2b7c5338a0517ea19844f88259182e0af414389e483b71914326863f0c96208466285a90062076c4f88bf50d722e344e8892d000a26dc6168443139613d41088c47138d24b666285a9006226cc0038b170c32271c4f282d31a99076e31f864b104233140ed89d1125a27fc432885910d6280c5028a0119ba00144db8c2d139608444e38b1988d22c6462c4cdd982e279466285a91366001c58b8d2902a2271c2e982110a86272c4fe84a90f02134a496c1db13a22084662858d125a26cc00289b7185a272c10889c719ba13d4279846908c2119450189e113aa213c5128a05068e129c4ed4cdd923a247c4bd8955114622e4073803b197d24b62c6863f0c96331458b89c70422272c4968a011bae0bd44aa8d84925b20846628855125a28120edc821198a386c66e89ff10ca21644358a03140a28040ed89b3000a26dc1678443139613d41088469138d076e6628b170e5a076a66ece1b104233142c68d6d12f622dc65f8167149626dc00289b30212271c054821113953316030806d1aed31c61a289ff0b2e240a5ebc44d13e21f144e88b8d0b5200c45e985870b1e2fd44ff85c1154a2b6c2b48a010cc215ec4238d5b0e96276c38d8725140a129c3c34bd38c6225444ab897b1246228c45d80e701d232fc0b3803b04651f162d480311af20cfc184879d17ea170455285691402149c29284db108e26cc4fd86330492255c5eb8a928f3b35e435c8b530c872c7c4ff444d8062374c408895112ae25ec49188a31176059c08381df13a20e4c1968339068a276c4ea89ff12062b7c6ad866104b235745d880068727162c6e9844701d208ce4db80111b75077e4a8897b1ba60cfc70d8c071c2e35da04bc9bb02aa16a44f68031012e27c42ca85e517ea1ae45c68b6713a228046bc833f0f39025e07589bb0b5227b46e98097046627fc1c98a0112061f142e185bf0b8a1704321844d13a22b7c5e98211138e2c5c4d981df18b2255448f84f509d620bc6cc8495140a0d4c70489db093227a262ccb17136600144db80311172231465f8167033a04dc08580a113ca27844ea83fb18ab0d7c6cd4bd3937600c44e58c2d136e1fec4ed80d7094a017466e828d13c91fee56f83531762356c3aa86858d0a1982226c9bb012e08cc4ff89031bae374c5d489cb0422271c58b89b3000a26dc22181df09ea13ac4178495140a382440e89e90e5212644ed41df88d2077c3878a028887247448f897b12aa238445c82a9008232fa0efc005089e11a4230846508aa280c4f089d513d228943fd834d01720984175844301aa11340ef4ba99bae374c0188c2d136e00144d984451c2e27944bd88b702ce004400b8a9311be263445080df017e031402e829313b5240e18e8339067e27544e8871116c11f161c98a011bae27b44dd80eb046627fc04b8dd302aa16a448189d115be1f144e38abb162e182c2bf89b314062d84002846910760d4c1af89b709ea276c4ea891d018602845e947c58b52183410887c50c9e272c4db85c70b92186c5248a0519ba20bc4c389e50f0e259e3c0828d1be9240e1c98a011bae27b44dd80eb012e374c0aa85a90f3b1e744e38abb0b02182c2bc8a0308d220ec3f1479d8b52183410887c50c9e272c4db861b000a28144d9882f0e590e4e4f689bb01d608cc4ff80971ba605542d48031157a2b747218953072627443ce8415138e2aec0958b170b0215fc2bc89b316c20abc017439393da26ec075823313fe2b7455e80971ba605542d480310726240c4e38abb162e1604305857f0af226cc501874b10522814392878d0cc231643e449039c3616a455e8e43046627fc56e8953012e374c30682110c9e272c5248c2d19ba26dc4f2800507fe26cc4f08e17021a38d21c9ce1b137627b47218abd01d608cc4ff80971ba605542d48393138e2aec448c5810c1615e450184690fc7315427a43938b522af456e89530c1a084432789cb0b92186c52487c912062812119cdd3068a16341c98345012e374c2d48abd0c9208cc4e8879d16f6271c4a98b17082a10244d989e113ca00142108137136d19262d4883f106618f65018a050c162ea2119ce1b0b1a0d146e985a91ada25ec45b891d197e059c2798a4b149226dc32780050c1a365c4d940979ba6161c2cd89ff068a025c4e88233072728046eb82f512aa22e46c28cbf1366292c4ec42f5908a247c4be899109ea1d043a187e30f7908ce2cd89ff068a19242d48b7b12a6105420489e11122279204bc59b13fe0d1431e86490ae215d42b985871ba6152c2d4829f1c36025c50086f9108a26a46b6844f12f622dc48e898f197e13cc3dd87bd0262292c24a877f07761d5c6ec89b71b46174c4f289e1079a150c1e5839316bd025e2cd89ff0c7a19242ba85730b0e025c4e5821105e9025e616809681d726ec2d489ed0062175407589d1046620844b389f90bb2176c4f88a01171a2fd42ba85710b2e15ac4ff853f0a7a0d1457ac0070cc20e6c532c25f0d11259e2ea85a9006219344b384ab13e1259e322864d0c7e20842ea8dd30bba28044b4886b10aa218472189ff140a280c49689cb0422271c23484f5123a247c48c897b12aa266c45188c5133203a46e887e70fd2026c4d9866d0dfa161429889fa925b16a421484a915ea27943c389b70e3a05446e789fc846703ac4e885d5137616a44f680310466)))) (q (q (ReplayFast.packedGroup 6 0x14d44c0831d012e27b407989f90956055401881b31c1e08d44f280b315de00144db8133111e059405f8b1311692bbe07989f9095614d460189d1063a16a401889b3000e05441468aef07320b0450083fb108e27843198c3f821a255c660816695df00c435c8b7b15be28044ff8847065e16246f18aef13b5300e18e803106660d0419389d513fe276c05a859f194603fc4db80bf019e223c4e54981812e27b407989f9095616a4018898113e216645be8a01108e18cc4ab8923124213cc5eb87bf13a22e345fa85c50b8215a42938525000e1984148805d019a032c4ed84a513952f5e24a894f131a262c4ab8923117600c42d48b7d140205940b38131177e27445c68bf50b8617042b485270a4a26cc00389fb0cc2043467f829113c20eec4f283fb07952efe4ab89231176059c4a8897b11c2136c1558017180e35da5becb67154a2fd2561c8471ad22d3a4c0c09713da03cc4fc84ab0a6a26044e88ac3139608344e3864d1366001405789b716fa18c44a8895712f6248c49d88bb02ca059c0218107021615545d2c9e10a3a2a5a5bec4ab0a6a19344d98005136e2c6c2c3858913fe0dac32e8755104218cc4ab8923124213d42278465142e275258dc5350d722b7c3e0858913fd2b0e4c089d10a6a025c4f680f313f212ac0aa8031036608d40598ac3000a26dc4478133017e031c0b289db116a0d44589c98d01fe253c2c38630958703cc4fc84ab0a6a383c4f285a9006226cc003815115860e645008dd716250e66146815108120e6416085c101da110a589c5351c1e279401888470c6625444ab897b124624ec45d892102ce2d3c00c89db0ab22bbe29b8b5c87331e5420482c1057e0f243e7835d0d0e0e641374ac38d72001c4d984ab0b5200c45bd8adf140227fc42385890c6610a46f1895713ca14dc491815116ba24845a789da930314d404b89ed01e627e42558e1b1302272c10689c7039a27dc4d98005136e301c3e086330b12208441a8847108227fc5028a0114062b7432e8a6d0eaa27f4330836504fa1d8c29889d505521a2423288df04ce26344f088c10216066a4fbce1b0a6a38da0e6c5870b3e18c44ff8951109207324c0ce1b0a6a025c4f680f313f212ac0aa81b3059e08d44db80051366385c4bd88b712a2059c319810d10422124423884113c227fc5898a008fc71c3c3ff44ab8b5200c42ea85d90bb627c45008599158503ce2d480310b3a089c10d89c7139603cc4c087e30a6a1efc4f889d10bca12aa3f1c31d00621f8c4e88333064e27544ed80b5194603fc4db80bf111d26062ce85a9006224b44f885e517ea1ae45c689d10f7e0b3c4ec863a925b14d43f189d11c3619123f1c0310c9a26cc00280af136e223c05f80c701fe0d444ed464d8212059c45a898d118237440cc844f08d21184232809b140627844ea82550e2e0d7417646458a6a0b3c4db80051c6e26ca079c59d0b5200c42ea80f313e22fd45c689d10c8a190e1a086428c8b03cc4f880310b5217542ce8bf5171a27443df86b90436272c11389c70c76193429380af104218fc3228c470fc51efe03380731aed193601885a90b3a2fd431d80050a4e02bc4db85670266171c29e864f0cc2182c3408a03005e11a408383be8c7700c42d4859d17ea2d9c5008b8d13a21ae44d98007088a14fc4f28b290c320544330861b14922d7436e8a0513b627fc41781cb8e421e1a079c5d50436272c11389c70b3a16a401885dd140214d4079831d130227445bd81cb13ca1e5420487cf05860b04343828f0cc103ce10d89cb044e271c079882110aa21844358a05140627fc254878708d213cc38e891913fa266c32f899913f61bfc3f4453580ea01a46bb41cb826a2dec0948421021227844d9825b1b7904ee2048d3a8253128409a87f716fa057a079c21b1396089c4e385a901e627445bd8953081210544f289e10942118458d87f681e7152c10d89cb044e271c2d484271c3603cc00289b7027604cc4f2842113c20ffc4fb8c3f110d03ce10d89cb044e271c2ce81550b5226cc0038129088a27943ca815103961efc18d85d3140a1924414863b13fe280c56e870f0f9237243b180f30a6a16120e5c5a90b8e2efc32784691215025e0aa85a913da00c44dd8097079e0fc41ed83e707ea27444f289e114021e545bd80eb13f208e40a781c704761f2c3e788210b822a944f8864b155a072c221464b8b1600c44db800714b2096c5d289da88870a3402e423b8ed619845b583991a95071e5bd85a9006217542ec8aaf13e219845fa853d183103ae5bd85a90f2a2af47218aaf0fa223ec330864d15de27c204bc9bb198a05544f6803101d6025c4fc82390476076c410863312ae248c45d8167020e077c4f887c513a2071c19c844313aa149c226c0b904ae00ba0e3c1df13e21f144e88b8d198a076c410863312ae248c45d8167020e32fc09889210b5200c45e984f50b0e163c2278bf513fe17042b48adb0afa149c2bc8661000e06bc14881c700b9077e66281db104218cc4ab89231176059c083895112f6228c01881df0726274418e832d06720d144ed89d513fe1c4405d8adf0886095c6ae8c030579110e01889b3000e04346ca89e083b733142268bd718e227c204bc0eb137616a44f68031012e192c32681db063a0cb419c8345067e390c4ed89d513fe2744500871110b2) (q (ReplayFast.packedGroup 6 0x328c4fe827713b5158e00389b30062230c48e8dd109e6119425289d51946276a267c95112ae25ec49188e1118e0ebe1558013075d05de2c485628007270c2d480311376000c18e832d06720d1419f89db13aa27fc4e88adf1b36107c203841302ee28044f289e1099e27e4423854713e2375c2eb858b182e3774502875b0e52280c4268d588a8f165c5fa44cf867e274419c89d5063a00c41a289ff1b36104c4f0840713ca107c500871115be085c1118d990b36272c4e389030e9e128423088590e3613bc3b08a04800726ec4e185a90062000c2a389f10bda133c4e88b8d17ea161c2ba85710b2a165c2b589f913fe14fc29e86311092001c4fe8661129e097c344898d0eae0e6c4c58a010d762de2267c5a90a8e27c42f680311af21f144fc82170446165426789cb138e2df45fa800514021ae44db80c117a1151e2d480311ba6151c4e885e113f2162c408895112f6228c49d80e701d202fc2f18005136e0304061803f1396276c50c855504161ae46eb8669138e28044fd80a1083e097c4ea83470585178e01889b3000e00540a3855d0aaa14dc3488d8c8bc327442d485e90c7a178a2a3cdd31c36151c4fc858b102213644a889b712f6001470b89b28a8f386c6e985a90bd2085c11188d91396271c4d98e17120225ec2c688c313fe3744589844f08d211845008a0313c225a4305870f15cd000e4dd89c30b5200c42ea854713e2000c4e88b8d17ea161c2bb85710b2a15ac4fc85cd0a7e14f43fe80070cc218d412f8957005e248c08981191242271c43f89e0800727c42ea85a9006235e400189f906121e745fa40039af227c42ea89c30b5200c43138217044616542f089cb138e2df45fa894514021ae44ca8879099e00245e880c10005133e01885a90b2a2fd435c8b7d1402088c4e38217139635e44d98007099e2c4c0a3853f13ca27fc4a388450e5a28122a3c5d51376270c2d480311ba6151c4e8863f000a26dc31e89f90bae162c5008b7b083e23f431a895112ae25ec49188a31242039c27a80c11396050c1058181138e046423089e08c7b00144db85a9042e088c4e589c701821a0c500884b13fe166c31e85a9006225644f28149174a101c0c089e1020e29362308ccf118b2bf40cd484b800a26dc0608dd30b5200c42c6884501ce256445189e512f605245d2891d199e2782341cdd316f6107c4a988fd10aa25a450280e709522f5231fc9d11ba617542d480311366001c0a385e313f2175c2c58a0116f6107c4a9818111fa2cbc31a895112ae25ec49188a3124203a427a809d138e082c08a89cb13c212a42318a051096280a2f1c00713a2374c10b82231396271c341863f140223146eb85e2918b088c4e38217139616a40038147118a293441d882f1b4d23162cd89b3013a001c018891d123e25ec4aa88a3118a037c6e880c508d2276c50188650ff529362cd8217139600c427a84f3094a29343fd89da8bc716a400381471366274401889ff0b1a21146c7897b123a178a31fc217139616a40a3841f12a623f431f885510d6373c50289ff13fa12a438e87868d07088c4e38217139626cc4e886b916f62b7c50089ff0b1a21146c28955123e178e6358ccf13ca101c18345479376374c2a585d5138616a470d85e3136600144db88d913f2175c2c58b53140227fc56e86671396050c69e897b12a218d441a884111fa281450186210f1a1c3c2e98de70d06151a333c0c10cce039a46cc005136e386c6e982170446272c4e380c10cce039c06f85870b1a02844ff89d50e222f445008add10d637243a5834d0e36276c13a84a511b12f462d4863d000a26dc2d4803112b227940a48ba513c2347c6678041180a247a5d2c3fd023206024acc4a1183e31aa333c89d1142269c4c688c911be06f402082a88bc7386c6e985d5138616a42f185d70b162d4c5008877120227fc56e897b138e24744a8820b0c6a272c4108835108223f45028a030816105c30b870f13ca27842508de509d5178e70d8dd30baa270c2d489f9042e088c4e589c7120216344ff8b131402178c56e8969128a254c4ca840b082e25644f289e10cce11844718b9f1ba12c4e48085870b522c4c31ec821107620bc31e4b139202161c2d4872d140a216430d88910c9d133e11189c71202161c2d484fd099e2814410883b0c36242c3274901813a03ce43b80e912f62284461898d0332237c48040978b5227b4018809701e60f3c1f883db07ce0fd44e889e513c228043ca8b7b0cba17542e28abd154a08ec4fc89f10f962084319895112f625e44c0825b16d636f44fe866106d614c44ff86890b121af437e8cf893030e64003465d96f61e5455787cf0cc208ec5b5815104b6001a079c0970b5227b401880f313f212ac4c0831d0cba27c42cc8b7d1402211c31989571246234c5778b1313a22e345fa8b1b8b8215a2589c7bf18052bbe2cc80310afa149c07f8007017e033406589db139612940e0465d9302025c4f680f313f212ac29a8c0313a22bbc4e5820d138e19344d98005015e26dc32e8a01108e375c319895112ae25ec491893b117605940b38043020e042c5d285588cbb12ac29a8c0313a219344d98005136e2c6c057831d00622c4c07f80cf13b60cbc19089ff13aa19745ce874f04ae214c15e86af0e652c4e00289b70a6a161c2cf87c113fe1af45e889fc95df) (ReplayFast.packedGroup 6 0x270c66285a913da00c404b89f116fa165418489f8812f26ec4e18cc5000616a44f68e1b0c8a27e455e84e7031e03ac4ff858d0732272c04b80a90cce32e44db861b1492001450282f385e626ca273c9ed1376270c32289f9157a331400185a9138e139c4e584f10c8627fa322ccc50bb2162c5e946438c3a21ac65c44f19c3616a42c6817713f2187465c882116b5139e4e38e1b1376270c66280030b5227b43228c9d13f20ea42c3858d12d22aec272c9ff0c16071450143a99202199c6bb43999c3616a42c6817713f2183430e87070ca2208443085771352280c227845701ef36440d64097998a000c4f68c9d13f2183404b89ff01d721ac6204097800627b407b80f51971000e2d489ed012e270c00183cf01d608dc4dd821f07322744273839687330f3c11b89bb0b5200c41998341064e0f641f283f313aa27fc4ed89e513c228042cf81490bde328c5d28006846f00c419c8dea81db31544e840eb93da025c00189c30b5200c4075823713a20fcc0768a0113e216645be4237879e16a41cb85ef046d0e5e1e78a01139e0f74003839713ca0a3456f8094846f087c4e3816f0426272c2d4803116f623f411b8005136e0e640c081070056066c16188bf06a2266c4ed88cb094a031c0e043998b5205244f284a11aca2ae4278423796f605bc2d480311366001c1cc8dd113ca22fc250899b123213c20b7c4650d060d744ea40ed842608b41e785a900620f641f283f313ca278450081490f2a17bc5d2800701da27fc56e88870f9e214c3b586231b9e1982076c0310b5205242f78ba5000e26cc0c08e1b045a27e410f858910920ea431a89fd02de25445ae897b13b625e45d740eb93da025c00183cf138616a401889bb01da274407589f10bda2e345fa85710ad6173c29f853d0302001c4e78113023205bc4f083d113c903ae4f680971386000c4dd80ed13a20f3c2d48dd301d6272c10b8143041627e44e3858b046e17542f78e19139e25444d9897b013a228c07442378b16374c2d48031030206cc31886350bae28045bd88fc8367041c4a8895712f6248c45188c701d2066c04e8461136605c608c89e081d727b404b89c3000626ec07689d1079e16a401881b302e2271c11b85e909ca02fc06080c5136e276c0028147051203ac0c0805d140204bc2a183970cc22b7c12e8bb089cb374c1e7803109ca037c07380a10b1a275462a89fe89cb0f3c44e889f134e266c46488bf038206f427281311116066a075c5a90bd2271c6e980311366001c04e81470302041c097819901d622fc4f2899b0942227c46581c101d203142c38d9d12d2276c3fd89fe82e326ec07689d1079e16a401881711402273c1cb83dd07d2001c56f89e513c20a346008da082e3088c4fc858b1ba616a401885ef16f623f431a895112f6228c07380bf018203144db89db028e0a240b8830f8b9a0172076c3cf0b5200c46bc83d907ca0fcc4f289e1140205243ca85ef03022e9408381151366271c04e8199117e266c44f80e90b0e2df44f8858d12d238344ff4003938616a40188003045a084c10f89f9139603b418789f10b3217b45fa8b8d0c862742187c31d138e16a418789d10cd2139c50088471bae18cc4ab894f12462634490898b1a4a1dfc34184ef092a128425289e513b60524203828707951a0e227846908ca118450189d513c21c5c05a8a7089cf0c7401885ef09cd19a618e80310baa175c50084e796f6107c16082c309ce095c12f89d50cc20c842b1c28b13b5139e003814705220604330825d025d0c3e18e803106660d0419384271c3627544ff89db016a1c442cf8c9501fe26dc00380bf061e1d3c3a88add104228042eb863312a2255c4bd892311c224ec46988c7038206f4273804314fa066c2ac823d020e1474017430f8e4e0c3c330826505cd03b610f89c70426272c11689f90b5200c4076866913a2158c4f885990bda2df45fa8a010d72211c3198957129e248c4c68921131613d42798ccf18d6349422a849513c227943bf89e907fa052459d46698b5219a4424884713fe280456f85ef083e23f2334c63312ae248c49084f5199e113c234846513c2280c4ea863d8e2e02d41ae8a708ac7109c70d85631402211c31984cf0cd235da2b1c5a90bde18f2076c21f138e084c4e5822d13f216a401885d50d0627c42cc8b7d17ea280442380ed0a4e02bc2b3853d0cc21a040178107023229344f040ed8d0627c401885a90baa16645fa8b8d13a208b44fc8b7d1402211c35c821f138e084c4e589b3000e158c0a3853f14b625ec59488e10cc21784354800d001601740cc80ed117e2f3457746838baa087c4e38213139608b44fc85a90062175c500863d13a22dec20f88fd0d06001405787fd13fe167c1b58095058628bc1458bfa8ffb16a401885890c6a255c4918921163a333c4f2865d13c11a0e20f8b7b045a27e410f85a90062001c4c0814713ca0604520812f0f9e2abc1d1866105220afa31ec5a9084e386c0bb89ff0b3e2b7431e8005136e18fc341879d906a21045028a030f1a381231fc91d123e25ec4aa88e111a218fa341c4f5199e11a423289e1140629444ea466992a2255c4bd892311c2234c31fc2a9007a01040de463d8b5226cc2f088df11c226344bd88c10ac6374447e8461082e27822f0c007136600c415482ab049209044fd89d50cbe))) (q (ReplayFast.packedGroup 6 0x134c214871b0d2a19dc4f242338b3a00c465c865110aa21ac2c08a0513fe04141a889db0397129c0e540f58a6a16a470d823314021774273897b123a03d418dc5a9036613cc5248650846708cc410864909ca1962119c5a9036619442e585c70c3a29244e584f3063618fc6bb41b38c1a22444e34097800616a44f680311376025c1e781bb0baa07144fc823313862c042f685ef13e228046e98e190b160fa40d983b0846707144fc85a90b8217142e185d5079e00c41f883db07ce0fd44e889e513c2280411d8b7b154a1f2c4f888211c32162c3258951000a110c4bd89b3017e228c63641c58b5217a455e89c307ea28020ddc3cf006206ec4e18b010306051c0a4800713ca04641e889e083770f3c01883f107b60f9c1fa89d113ca278432e8a00812f26ec00185a913da00c404b81bb13e217b417989ff038a27e42c78849165e18d424a895112ae25ec491892109ea076c4e8864513ca128c2508497140a272c4f481430c4207640c18187082636ba0edcd791ade35b20e2c0310b5217b417989ff0b2a063c09d8b7d0d722e3450089d11af2071427889c6838b00c42d4818f171a27442ca8b7d14021ae42f682f313fe04ec169860d139619442e5861b02fa08cc50241bb937616a46e981bb13f2162c0e285d50bde386450089511bae25ec451893b09ce039c0748a1913a202fc01f89d90bc507164dd8dd3037627e42c581db0b5200c40be8183038a2744322841f0826279450089e109fa375c42385d7140a2cbc31a8ddd092e06cc3ab875d0eb627a44e389fb14061c4c23e87d518d107164dd89f90b16374c70d81c51402211c2eb863514aa139a0e2c9bb13f2374c70d8b5313fe162c2d4840b082e2b744f289e11482179c59784a3140a214c0e287c88bcf26ec4fc8dd31c362d4c4ff8add0b1620d44208de7140a280c4fd86610e1e091c53682ab0e8e238c5838e18838b16a45208b2f0736125425184a1092e1df450289cb13d21f543108818837716a401885e9038a27440dd89ff0bce280432289e509fa281442c8bf88c8b052420381828c8716a42e385c90c3629243418a048bcf2b7c2f4841f10d6254a0ddc5a90bd207144e881bb138e374c018858d0276076c0be8183020e104c2c8c9e10733118446284f483b716a409881470292050c4db89e50f5e272a0e2c5a90bd2374c70d81c51402076c4ff839901eb208441780f48733166c2d485e900620e644e388910ca219642e58a4910ca05f42798a03020e247c2348b9f03350e662cd85a90bd200c43068c410ca221642e5861d140a05f44e5823382260e620edce1b0b5217a46e980310b1a04ec6b689a912f624742798a4903b6271c48083a908c226cc4e589e1028604640be41db9972113c30686510aee06c40d6811513c2118c2288a0313d2213c0c38910838b16a42f481db13fe21ac2cd81c51565076e70d85a90bd2374c018858d027635b44bd891d09e6292465c885510c2281450184a90b2202a64e581430305025e4dd85a913da00c44e18cc5012e274405489f1171a063c4fc82330baa076c5e988210b0e18cc4ab8bd7166d08ce01885a9171a063c4fc8cc505e62fd44ff85870aea15c44248bd30ad6176c29f853d15ea28020c7c5e50b2a2fd2054c09713a226ec4e18cc5000616a44f6864513f2179c4e380a9140217741198b1713fe26cc2cd8005136e30b44e5861d031e19543058a0310762c620c7ccc51042219458c8a02815327b400189bb1386025c4e885e70c8a27e42d48abd015227fc435859b038a242c55d40a98c8a27e455e85a90b1a04ec05489cb0c3a063c65c45e78c8a27e42d4860d0bce28042ee823313fe2b7c2cd86430b8616fc2e285c10caa208442c8a050cd2272c3418495093a364a341c4fd13ca1e1c269871b0f0219de6a389fc8cd313f44f28cc5185a12a44db878712ce134a321c59b0c1a33142d48c410ca2208442c861d149228144e5878709a610bc616871b0f0227944db82f59a8227f2119c5dd1bae19144fc8cc50b1a0bd44aa88a5117203a465f8167149608ca2f3c64513f218342d48abd01d627fc2c6813b0152272c383818f90aa21845028a030c861e1c0c7871d0bcd190e24a84a70946276c4f282870f2a10240a783ca831f13cc3c3891d0e3a25ec4fe89790cbe1d0c37f89fa8277208441980f59ae632e2054c64513f22af45bd85a9085227943ca840911f604ec3e7886107361df204bc9bb1386331400185a913da00c404b8a0109b602a44f8818f05e627fc5a9884501ea27e44e3859509e3224432885c70c3618742b38a051396149c1ccc72d13650bce58f8546831f16a42ea85e50f8a27e207accc5000616a44f6803116a627e42f282d30b2a18344e586510b8e186c52480f50ace281429382f28153136c66280310bba139c4bd88b7197e059c08380a9138e27dc08589b313c200144db8041008600ec15488df11c626344aa88a1127a037c2ac809b014214745e489d48153331426d85dd09ce25ec0c7864513f2183405489ff0b36195441088650732280a273c8e11276385c15482ab136600144db827d008a15644fe86771b710e6645b891d02ce13d468b8107089e2754184c0bb0361063e32289f90bba16a42e585c70c3a2ea44e540a98c1a17742c6884505ea26a44aa844f114a22e407481670136041c0d840979376) (q (ReplayFast.packedGroup 6 0x234c17381c10596126c4f441df815e02d400389d5019a0c844ed4177863a16a4018832d06720d1419f823713b627544ff89d10e220bcc56f89f101e2161c2cd89f901ea270c2038413083e27944f08a011bae211c2eb8c171bba28143ad8729140621343a640f59ba600c42ec8e1903be255c4e38923162e22ec4d9816704ae041c6ae40f195be1c44533874f0cc2096415e8bb1061a2e9c0034097800616a44f68031012e03d41e781bb0baa170c2e281c513f205dc4e8830713860f6c1f383f513ca2784500823b154a2dec3e589f1104218cc2d481bb060e270c1f389e102ee27441e785c30b8a17041ed89e512ae248c4698387000e096c05789b7124225444bd893b038a27e42ea80310a96180c29a80f1020a2dac1b589fd13fe0e5e35e85390b12156a1c3c031155a110c24a80bf019607044e540f1860e07142d485750ae2167c07889fe860f16a40bb89d10bde0e5a078c17713a217042e283cf0062270c30183db07ce2dec4f289e1047603c4003825b16d62d7a078c0311b4a110c07882c082ef0fc41f989c30bde280207ac097000616a44f680f50b8605dc41081cb13f221244238835108227fc5008a051406167c56e870f14da1d545ce866106b227443b189db0f960c1c55289f0860f1d8c2d485ef1386175429a813b12f622dc0b38307136602bc29885850d12185c133843d138d0c1e2ea85ef138614d409d897b116e059c67d810d093e27841ff89e4839720842d485bf0b3a2af432a8a010c1622aa0bbc5d50b5200c40e589c30bd217b42f789f913e228043198dd712a2255c4a7897b124626344bc8921131613d45bc8d25039a0c6c4e8816f138e02cc082817706d60d744f289d5080e117c48983068637109c09d41cd8b0e167c4ff88f30e8219b434a8c60839716a42e085d500620c6c0e589f10bca2df44fc8a010c66255c491892111a613cc5eb87bf13a22e342b4857d0a4e2bbc07e800706a2032c4ed8ac31395072e2ea8535039627e40e68632839714d418d85a90b8217142df85d500622af4500838713a20fa432a83ab015e04141ae89d50852072c502884f1406119c1e843ab806226cc003864d138e02cc07e80bf019603344e589db0733129459041cb806213f44f281cb13b60d445ae8d1302090e1e6eb8535027625ec45b891d131e05940b384f309ea1ef43dd8107089e1d5c1c383bb1c3e27844f289c713ee119422a89b313aa27a4130837907550c6e2ea85a90b3e16742cc89ff13f227c46d68535039b25440e6897b13a204ee70d84e681eb025c00185a913da00c407a89c3027627c42cc82f316fa2fd44ff8a01108a0c6c4fc8399140a0ff427280070a7e0b7461d8621017e03344e589db169e13c62528c1e89cb00c40be81071b6e04642c889c685bb14fc16e8cfc87fb173c0a385670a4e001a1ccc0310b5204ec4f882f313fe16645be8a01108a03d44e1880109fa27940a4817d0306041c1fe89e10732271c0598db701fa001c06586230c310c6e01885a913da000c04b813b13e20bcc4ff859916fa280442280f513860c6c502861b1972194442785790c1a280c2b389c70b9e11a40be84f5020e231218dc0310b5227b40018097027627c417989ff0b322df45008845100206cc2e38a490ace1e1c2be85270e4203f400380cd13b506ce65c86510c1621ca09dc0f5138616a401881b313f204ec4e8864513ca0e6c0bb884913fe167c1b5810482ef00c40bb831b020a10a61b589fe873702bc0598007028e05f40c18413025d0c6e2d485890c6a255c491892109e62c7424a84a3093e272c50289db0286188427241778062161c2bb859f0c6a27fc4ab8923124213cc58e849f1396342c4ed413b836627e42d484271c3604ec0bb85d713fe28042cf8add0f3a167c07a89c30b5200c41cd8a05063613c442f85cb1406060c214840b094627921cdcadd0b52214c3c688870f92105c1cd877d0bc72e8433044f18b3e03d44e185a90636217c5018429092a128c25484a713ca272c4ed814909cb033c0ee442989e61e1c269891d12321a544bd899b13fa23844cc865f055627ec33a86710fc90c6e56e85a9110e102c20b89e51482128c3e4878707361c6c47b41b381ea270c2d480310b3a08cc0d989d10c8a0fa44f286510b96186c57c8a0509fa28020d9c59d0466109c70d81b2846716a44108cb90cb2186c3058a051052280a0d9c59d0b520c6c0d9891d0ca225ec30e88e11396178431f89d881eb16a401880f513f212ac11989f10b320bcc5be8bf513fe28045c6884913a218cc3df8bbe846703d44fc84ab0a6a04ec4e881cd1042212442089ff14062b7c3878b9c839b12ac018863312ae248c45d892102ce13d4083844f02de271c05981b10ae6185c0828a0306ba119c4ea413b8b52386c0e6817709ce27fc4bd89510c6620d44238841140a2804501878d15ba381207ac5a90062167407a89f1031e0bcc35c8b8d13fe274409d87bf036619442e3861d0ace272c293863a81eb167407a89d104662084324865913fe15fc56f8b9c8467167407a89d10b5200c41198a010bba0fa4328861b0c3a29243218a0513961e1c56f892d13fe271c39080b313b60d4408243e98b3a00c42c0860b0c1a041450189c706d60d740b789ff13aa0f4627a8703199508ce2d48b7b0466171c2e4861b0c3a292450289cb0f0e) (ReplayFast.packedGroup 6 0x271c186c0071366331401885a9162e08ee2ea85d90bb608ea16ecb6718322df2119c1e1046627e416e89ff000e331400180310b520c342c3858b13e20bcc58f853f16fa17542e185c50ad22b6c500857b0cc20e4c3198bd7177e10bc4e889e5052210046b04393904220b43a583878e4a2812186c5a903c208cc4fc82dd13fe001c4d9800300620c344e8836915be0dbc4f885970a7e15a456d857b0cc21d541488bea86df33142ec863112a2255c4bd8923114622ec1c98166861b16a46628031038627c417985d5154a18c4500895109b60c1e4bd8876838717640e1831a85bb163c00389b3198a000c2d482ad12a2255c4bd8923114622ec0748cb30022276c0af8167026204d42ed89e51402130c14984050f2a0f2a156c5a9006218d431888430baa176411dca0113e22d9c5be853f183108ce11989ff046f26cc0018229138e02740f08007198a00c42d48b171b0613842ea88bf026a0bcc4cd89e513e2227c5cc86b113a108ce0018229138e078400389b3198a00c42d48b171b062cfc2ea88bf0b0e16344cd89f111ba2fd429f8b2916d21ae44fd87ab13a1077e4c7897b063507362b1866083970b04161828904ae001a0e2c885003906ee14c8793079506ce42f877c82ef35bc641416f806202fc06380ff06b2276a0b6c7250cc103de3948a04812f2b1427a400393da00c400181e101ee025c18e816d13f2082410081f51376271c4e58bb70166033c08289db0b3e0cbc4ff416d863a00c40b689bb176e16740ef810482db0c74018832d06720d1419f89db13aa27fc4e8859b01e103de0f085a9037607144fc82070412270c18389ba812f000c0f085a913da00c404b89bb02de17542e280f713f2081c10081f51386271c4e585ed0bde02cc4f88a011bae211c09d810501fa02fc06580cf136e001c4ed811302f605b44e8836b08260abc4ff89e1005e16242988ddd0eba27ea0b6c5c50b7e175418d8275084e25ec154891d12a2237c6d6898d13fe23d41b289d5159e27a40c381d9034e125422784ec827727c46eb89f90b0e37743178951129e25ec4c68979131607343dd40f78b5205bc2e285bf0baa27b4001809713760784018859d0bd22af42f281cb138628044f881f903da05b429a8dd7138e272c32080b3020a03f406580cf000e276c09d89d106d60d744ff89d502ee278407b81b313d2061c0d681d908fa135c43941b389320b1c27684310d1624620bbc0b30062096c08f802f1c3e14c4227848f13f6280c3ac84c0827700c42ce80b301fa033c4ed80cb000e26dc05f8dd7027609d44bd82a9123a263c46f87bd131a23d40d989e1023e05dc70f89d508f62b3c4f441b381ee1d6c2768a03094e35d20bbc48b023e387a0b7c9ed0006025c4dd81e10b5200c40b789f9040e08040fa89c3138e272c05981431b6e001c06580fd0b3e16644ff8db513e105be4f68003012e26ec0f085a9006216741198ad3138605dc322839b13ca041407e836b06ba0d444ff89d513b6127c0d9800501b2050c30e893f03062be432889c708262804305816f13c2280c276875b193106ce018864513ca127c0038147030605f420989e1025e117c30684ed0ca2245c30d89a7140a26940d2417793da16a400180971376167456989c303c208cc01889d102ee27c41798b7d07fa060c0be8237000a02bc2938db7023203f42b389c7084617342e3853d03ce06cc4e584dd019e0764397829b0316207c22583cc846f000c0f0803113da16a42ce8ad313860ff40be8bf516fa0bcc0038ca518ee296c07a853f05ba15f42bd867f139630ec30d810503ce033443989c706de124408a8c2282ef167456989c303c200c42138e1b046e001c2f08177028e03d446f89ff02fa272c4c681e71236271c3068c41022a194443289e114922bec50142378b3a2b4c4e181e1046e19442e5861d1b6e272c0f389c6846f0784018859d015e03f400289b71c36109c56989c30c16183450189c708d2079c4e58143019e060c0be89db023209d44f082a911be263448d899d09da1f9c24f875b13ca102c50041779c36109c2ce81e10062001c2f088df131a26ac07a89cb03ce271c059860d01fa1944066861b1492276c0d28a0481eb167430e80cb0ca2160407e409783c216a40188203041207f40f88d71138627e44e389cb0bd232e4306814305a624fc0c1817d104227c42c385770b36045408989ff13c226cc003809713a2191420f89e51402375c07b80f502ee13b448e891912f6266c4bc890d0e821c6c11b89db0f521c7c50289fd0f2e350a11bc0d1051234c418a84d5058a10c44f44177893e36ac06889da81eb0ad415680f513b6127c276891d12f625e43a087a90e361c7c50289fd0f2e150c35b40f7889e114407b40f5806203441a3805d1b5607744ea854309be117c4fe8a0509da1c743b040978002374c4108e1b1ada09144bd82ab123a267c46f898d12ee1d044018a0510aa1dc45008a0308c61d6c3f3400393da000c04b823b137608dc1e7834513fe00c418e832d13b60ce44ea833f13a203c42cd89f90b2e27c411b85a902ee175407a88111386253c2f784070826263450089e513c2262c6eb8b791a4a0b9e3ae878518c108ee18e8031176e02fc0ef81050b0e15d42cf859d13fe27e4197833b068221244ed89d513a218d406680cf12ae001c4e5892304ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331400180310b1e0dbc18e833106860cf44ed89d113aa0e4450085db120e18c44e5895112ae083c4bd8923138e228c45d88c702ce0594083810b007627846c3818c86df270c0ed89f903c200144db8cc500060dbc4f88aa71396083c1c68283850618c21c6c5271386076c4fc81e10b52331400180310baa176c5008b6716fa15ac2e6853d0cc208cc12f868713a2157c3e442338aea3574344876b0255076e0f085a9000a26dc66280030062087411489cb138e241c09980c10baa06f446489a7113a22c445e815f020e042c4f08d87031a27fc43882f313e217745008add082237fa0c6c031031a0c741a1833d13a2275412d80b9005e15ec176418d8062039c06f858d013602844f889d50a4e2f22096c233000e26ec4e180030b52063410281eb03ee27e44e589c70c3a05343068d2b13b606ac4ff8331025906ae438859b0ca904b64e1820513f216a40fb89c703d6272c16989f11152163430681db000e053430e89b3198a000c0d585c30b822af450083a1017e03444ed812d1042217450287a912fa2554452893d071a038a096c9c3198a26cc2c688a9085227444ed87350c1a000c32a85750aee04b44ea809f01c6227445089a7131a23c449c8a190aba147c4fd865f13fa1cbc34b869b0d3e1d141828a05092a2072096c48506b606c41768255025910a61c980e31142263446f89390556006c2ae43a183d6272c10289f90006389c70a89e50e4628121c9c013002a0aac53d855c86e3000c083810d036212044f041ab91521634001845315a220844378869140a280450181ab061b1d143dd89fd1316197c4c689fb12ee1bfc3a141ab8efe1e042e9854313f906362d48233000e26cc4dd89c3000600c40c689f9061a271c0d5831d06e227fc1f484290b0e162c4f8853f163e0bcc5be856915b61714500857d0af615e44fd86610eaa1d3c1c988670e4e1abc3198a0300ba25343ac80d713360e8470044298b520fa46628003006218c44a8895712f6248c451893b1176059c0b2810700320044086813101c2278405f8481075627c429f8b1f0b2e15a42be857903610eae018855d0aaa386c29b86911b1a27421b8c31d198a000c1a183310b1e0cf415689d113b627544ab83ab0176121449188bb02ce041c08681b113c215fc53841ab861a271c2d48007136633140018031035627fc1f482dd0b0e162c4f8853f163e2df42b48adb140215f42bd85790cc20e4c3198957177e248c4e888bb06d22d84148816715b2041c28181b085bb18c44a8895712f6248c45188bb14be03a20d5c5a9000e26cc66280310b1e0ab41b7895112ae27c44bd89230a7e228c45d80e90022059c2ea85db05ba28020c6c5a90466001c4d989c313763314001818d0356161c21189ff10e20dc400188710b5233142ea83d11882220c1ab89c71396276c04e8109018a066451f80de8847161c2d48003006216344f885e5031e14fc5be856716d21ae45948a010a3a15e44e889fb0cb209244348a030dfe1d6463d418d8b5226cc4e18cc500060c740c689ff10e2166c1e88371962e271c306837087a3166c00188710b5200c42ea82f30cb227c42bf85dd1b9228020c6c31d0b52001c4d989c3198a000c018834306620cf44e889db13aa0e4450083a3162e271c30680bb090a063430e814d1a5506360d68ab5025a063420684bf0a210e8e2d485d50bba2da44f8439188362dec0e541ab8b5208cc4d989c31376331400182eb138e18340d589ff10e2166c1b8cb65188106ae4e189bb198a26cc17589c70c1a16a40d582d313e222a40ed82370722059a11bc019002227d20edc0030baa1774383886f140106ae4e189bb198a26cc17589c70c1a16a4119800706e208dc4f885e50b2a310c5b48651104227442e585c903b6287c0d54237938626ec66289b305d6271c1b8860d0b5208cc45482370b8617140d58391916a22dc4c6897b114237ea1c6c0150ab906ae4e5800302ce05940d5810d026a06344f089e5097a0de41fc83c6846f270c4dd8cc513660bac4e3837113961cd430685a90466001c0018ad1046e28145008d07105627940a8838d13a20a34545438d91520004662880306361d044bd897d116e25540b388a5002203a21b8c9cb0e6a18342d48233000e270c4dd8cc5000600c42ea8ad1140a08dc50085dd105627c42ef8595031e14fc5b489e50ca22ca435c89d102a2172433086a9071908de2d4886f1c6608da175c09d02121e6211bc86f0c1a19642ba8577156a04b420884810a361f443e68515035a2dec1d1818d088212fc17583708467270c4dd8233063a07840038003006216a411b89f9061a271c10783910b0e163c2c589ff13e20bcc58f853f0b8a15a456d857b0cc21d3c39386af01ae01721c8c00303c208dc4fc830d138e083c4e585a9000e26cc662803107a227fc1f4863112a2255c4bd8923114622ec469816702ca00440868131026a03844f089e5017e03141fc89db052601742e6839087d300c42ea85d905e627c21e8c23713f208cc0f0800713663314001803106860cc419e82ad13a2276c4ea8957124622ec1d58167021a27841ddc40d04aa30221d5c003006217642ed89f114022e3420d8c24846f08cc0f0800713663314001821d045213844e589c7026a08dc58b89e513fe17545cc834313a108ce0f080030466272c10e820f13f2) (q (ReplayFast.packedGroup 6 0x11720c7c5a903c233140018031043a272c55385870b1a27c40c78b7d171a076a187c3f713a10c361f583f707be0cd419489e1140227944ea838513b50a0e18e83cf000600c418641df938604b400383cf1376000c01885a903be27e406b89ff05060c74186c33106860cf44ed89d113aa0a2415c839104aa28041f789e081af0f3c001830b13a20fdc1ef82951402279402880530f2a052c5f080d686170f3c001803115be0da41618ad905220a3433089e504ba0f544f04295879e000c01883eb07ee0f7c4f08a0113ca21b456e879502a21f443e585c10ed6017414c86608507001c11d85a91366078466280030062163c17582ad138e25444ab820f12f6248c4e588a3127622ec63680e9196602fc008801513b605840988135075627944f882930a7e017211dc5a9006208ea0efc007136607841e78cc5000600c410e82291b06272c4e388bf0212266c45981df05060584098813513ca0a544ff88710b360c2c4ed832913a22b7c1468ad8861716a41e780030062130c14987fb079627443ca8c50852b0c74001803106620d0c19e89db13a227542618293184a2ab415c86a518190a0e2d483cf0006175414189d107ee0f7c1a18a0113ca27fc4378add1a750a0e2d48003076a0e8c50041df9366000c6c188bf133622cc44f8229138e042404e821d139616a400381e1079e33140188b3f01be02fc06289db03be0584098813513ca130c149830f0795077e2c385a9079e331400185d503be27c42ee858d0aa2153450089ff1b862b743e883570eaa17242bf864e83bf16a40188b6916fa076e62889d0831b0c74001803106860cf44e889d5050e100412b82b8825b04b400289b71376270c01885a9031a076c18e81df13f20a0c18589ff052a331410289071396000c2c58e190f82255c6eb8e1b124628044e888bb10da106c0b28519026e13144f2430b840a00144db8cc500620d0c19e858f13a2275431880b904ae25444ab897b124624ec45d816702ca041c021802f0a3a149c2aa89f085070c74001803107d2176c4ff8a0106620d0c19e89db13a20e444ea41df863a06342d489c3000600c40ef89cb0c3a0a0c4ff88710b3606ac44c85810afe15e43aa875116c21a8c4e88661066a1a044ea802f16e60bb2141c5a903be272c30e830b063a000c018833106860cf44ed89d113aa13241c880b904ae28041c682830d72375c0c789f0850727a42d4861d00060a0c2e281d90316121428885170802208442e89e5140a1e0c2568986850716a430e8cc5000632e4410885d140a0c344e381f703160a0c0ec438d88ea0b2c17242838262173c0b2828317210c3649f84850aea0bb2185c31d0b52000c01885d507a232e44ff886f068628044e885dd05a727c45c6818e83bf0c7400289b7198a000c01881eb120e04cc06083d1037a27fc464833106860cf44d389db13a2275445883910172095c0af8a01020e1774017852713e1076e2d48005136e26ec662803103b627fc0ef89f9088e0a564f88b1f05e6165c1c641df937600144db81db13fe0a544e585a900061874438859b035632e444c860b0afe15e42ea85c30b8a2af42f289c71406077450089f103be28142668e15103a1ca406a41df9bae331441182d30eae1d643ad89fb13c2197c13389fd0d121e0456f87bb03be2742169c1f70f7a262c4c8898d12aa22844ce88b901be1f9c0cb8166852b16a4662800303d6241c09980c10baa0fa40de89f9119221c41e889a718820d8c44e8a3b138d076e2d480051376331400181db040a07ac0fb89f91396271c30e860d05a610c44f8843d0b8617142e08abd0742280406a84c903b2061c185882110ba21a45028a0308860c344fe878313ca0a546bf8ad686171634454860d000619542ba830b140a20ac22189fd0cbe11044fd898b131e26344bd897712761d0c337855c8617207440c830b0fae122428b44438f021d12220c65f13f61104502872b10391106400882b0fb21ef43ab87590fea280a21ec61d0006114c568882110de21a45028a0114060c343bf87810f060a0c4fe89e50b9e1ad426283cd03b22b5c0c38d7c861b1634454830c85071dfc3c185d3029e27920edc5a9000a26dc66281db139610f44fc84470b1e27c429382830b1e331401885d50bb628045b3856b0b9a171c2e7853d0cc2077407388a312f6254431a8821107a314c3e441dd800602fc06181dd0992276a21ec1db139616a400289b7198a1874218836f13e2163421e436f8b5200144db8003006217942ca818f0a4e2df42b38cb90d722e3450085370a7a21744e889fd06de281221eccc51152124a218c005136e000c01885d5197221bc42e8a01140a17744f88595031e149c2b386b9171a14dc29e89d113fa0dbe13e871d0f0231320edc5a9000a26dc6628031120e04cc0608aa70baa06f42c3858f0b1a233c4fc89f112f6063c293856711262e3429b853d13a2011c13e89fc831b16a400289b713863314001803103c2076c4fc818d13fe0fa448389cb041e271c1b7831d0862161c2c5842f885e27c2218c5a907d200144db8cc5000618c44a8895712f6248c45188bb118e059c0b2810b007627840708d87013602844ea871114390dbe0c689ff1386076c4fc85a9000a26dc6628031088e0dbc4f88587085f2c7c179838d8a4e2c6a0c6c9c303b627e40f08005136e) (ReplayFast.packedGroup 6 0x272c4e380cb029a02cc70a80fd140a16644188c8513e1065e6b789c30f7e04b406a80030062001c0c68b0f13b616a44d9859d19be178450088df11c626344aa8977135624f40cb81cd0b7e17944f8855d0a3e27ec32f89fd0e3e1d044108837170d04b606a80030062001c0c68b0f13b616a44d989c3025a27441b38bb7017e014406580531396071c46489a7117a070c2c38105013602cc4e381090331070e4e185a901aa000c0188007031a2c3c4ed812d13a20d9c5db80bf00a2014c06589cb038e23244d3894b03860ab44fc41c7800606f40e08135092a12ec4f28a0508021e6c1e541c38006035409689d106ce16a400389b3031a270c01882330b3a27c408285351152026c05989c70212066445f899b116625d40cb8166825b16a40c680d5138600c43df8d6f0386161c2f088df11c623844c6895512f6253c4d588b9038e27e42558589025a18ca0e3c5a9000e26cc06a89c3000607342ea81c6839b000c0188b0f13b603d44e581db104221740e68a0483b732e432c861b0c1628145018825039b12ec0d241c39ade270c3df800701aa07344fc82ad038625444f8897b0b3223842f041cd9ade270c3df85a9000e26cc0c680d5000616742f088df11c623844c6895512f625dc45c8197038f38a40b38a050212217457289c6832f03540018031161e276c2ce8197140216a44e185d50bba27c463b8ca515a220843bd8a04832f16a4001886f157a32e432c861b0c16281450188250ef5063e2068cda831b063400289b70006035411889f90432272c0f089c3006216a425580331246255c0a5c14b0c6100ce09988bb11a6059401981bc831b001c4d9800301aa08c44fc8225138e07844e180310b5212ac06b892312ae0ab40a5c6330b0e1624096c84313e22df450040d7821222ec46381670016066206ac9c3000600c44dd812d079e035418e80d7031a001a06bc28313fe065c18589d081ab063c09683cf1376270c001803101aa27fc06b81db000a26dc1e7800307ee0f7c50089e510da2b7466285a90f2a1f442ea85bf0b8a2af455289f913e208142c58e19154e25444e5897b03ba228c07340d7800e035c2d440d5831e04b44e1814b000a26dc1e789bb198a000c01881cd13f208142c7838513a2035450085db07de0f8c31889e113ca254412d897b03be228c67789da81ab26ec662814b000a26dc0e689f9040a163c55389cb070a27442d483cf0006071c3ca814f15ae0a1c4ed80d5018638540738a05114620c4581423b92a218d20e3cb7b040a00144db83cf198a000c01889e507aa278412d82c3057e0d3c14e89db0d66030c0e380e714ae18c20e6c5a9029600144db83cf137633140018031039a27441da8a0107de0f8c4f089e504b6077c06a823b139607ac553858d05a508ee30e8be883bf0d3c5cb41cd8b520f3c662800307ee0f7c50089e510de2af43ca8cb90fa218745b389cb13e207ac2c68aa6829726ec00389b3079e331400180310b5207344e8814b13f2081411d858f055a25444ab897b1246228c49d88bb18da03a405f8011013e00540b089d502620d6c1d589f10a7e2e3402e82c3052230320a5c1cd13a216a400389b30e6a0f3c00183b514020fbc1f189e113ca0544146823313e2163445481df03d607dc71389cb138e02fc30e8d2b098a052c24081d913b6144428a83c30f36061c1ad882110d20dcc50289e913aa280c39084b1058e1c0c1818432846717945b441df80060ed450083e313ca0fbc4f083cf198a00c417589c70902077c28d82c10572208443486b9171a08f412a8681140627c44ea89fb0eb21c1428f8c7883bf0f3c001834f06b6276c4ea809f01d2338444e88a5140a269c4aa882b0e4226944be87a90f5a20120e6c5a9000e26cc1e78cc500060fac1fb83df1ade278450089e50f2a07344fc82050476163c15685eb12a227c44bd8e06839b35bc2d4800310de2af43e68cb90fa21d5c33e87670c362d9c4fd8a03140a27c428f82490dfe20942c68c78831f04b41e789bb1386000c01881df031e0c740c6c18d13fe065c4e88adf15b2315416189d504be0c8c0e64197863a0f3c1868002831b0c74001803106620d0c19e89db13a227540c6839113ca0f8c500418f83be00144db812d079e26ec4e180030062063c4ff819703b7274456f836915b20b0c12f825b0cc227841478926832f16a40ed89f907d207841e78cc500060fac1fb83df13c228044f2886d15ba1e543e887cb0b7e2a943ab87670ed627c450186610b16386470d8a4b1a6e2a9c4a88957129a28144e5897b1246266c413820f114622ec4cc87e7138e03a40cb816083b707841e78cc5000600c410e82290b36272c4e38133018206f446489a7113a037c05089d506c61c4462a8dc903b5063e0ef8005136e078409683cf138626ec66280030062063c4fc858f154e272c10789c7070a27441198a010bb60fbc1f1863113c227944a8825b12f6228c07480e70142030c4ea89db06922e5a119c9c3137604b40f081df000a26dc0c789f9070a27440018cc50b1e2a9c4e5820f138e0f3c0188b7b046618c44a8897b114603a407380a1018627544ed8349072108ce2d489c3006217542ec89f10a4e2df42b585cd0a7a1f3c330868704650e162c785a9079e331400183eb07ee0f7c6b789e1140227942f589f10bb238644a8897b1146))) (q (ReplayFast.packedGroup 6 0x11c07b85a901aa270c0018031000e03d44f8859916fa28041fb89d106ce2e3461540f5808e001c0c789ff01aa000c01880f7161e276c4d985a9079e270c29a88a901ea065c1b3836113a227541f583f707be09044f08a0113ca13dc0a8879503760f1c1e589fd06f209c4029871f13d20a9416388df131a23d418082ff036e12c44e58e151409063e07b80d51386000c018836d0b3e0c2c61789d10b060fdc500886d1b8d03d64e185351366011c07b83cf01aa000c45480f513f212ac2c4814b12a225ec470893b12f21574007851f003600644fd81890cbe271c4fe869f0d2e0a943a089d1104220f41b381598a36122450140f581aa000c018804701ee001c58789db136616a44e1859d01ea27441b38cd7020a333405f80cb00a6026c05989cb038e271c4648109134e22f40cc40f5808e001c0ac80d50b3a000c01880f7161e276c4d985a9079e270c1fb83df140227944378abd0f2a195c07a861b1396281425d888882b303542ce80f70b52270c00180310baa05642ee80f5039a28044e589af10de255432c88d10b0206f405f80fc81ef16a406a89c3000600c40d280f713e216645be8a0107ee0fbc4e889e106ce2e340c740f79386000c06a82191396069400289b7026602bc11889f9095608944e381e1006214d40eb89ff06da167c0b780ff037a036446489a71162252c0b086330216278407b8a0107ee274456f818e81ef2084001836d15ba112407b8d5883af162445487f2834b270c06a8003046227e42558225138e08644e581e10b5200c44d98007021206944ff814b12ae248c45d88d3118e066404d800b014606240b089d513e204c41b0859916fa03fc6518a01017e014c4ed83f7038e27420d2c9c301aa000c11889f9095607842d483cf06da167c18589d107ee0f7c14a8a0113ca0144029886d15ba1e546f887530796281438d8495146e28e20c4c14b0b1222a44a8895712f6248c49d88c70aba00540cc414d90e2168c32a4047829a000c06a804713fe0db44e180310b52167c5db8c2f017e026c0578583016626cc00389c70212065c6668b0f0196014c0cc89db139622fc4cd88cb11ba07040e384bb13a228143df85e110b61ae43aa414d8006035411889f90432272c0f0804713fe270c01885a90956167c0a68005015e26dc0b7888f0a6a10ba0a6c0d5008e27fc2cf89c3000608c44fc84ab043208940c489c703c20db401889b3000e042406b892312ae18cc410812d13e214d44fb816713a222d45b0898d0b061c3c2bf87111182280c4ea845b1ba104b62cf8b1f19c9011e0968005136e063406a89c3000600c405781a5029a27e425581ef03f6272c4e3804713a20d9c08285870b3227c429a88a903b2041c0ed895112ae25ec491893b1176075a0edc0030c5e25fc41088311406281424484cd0a2d07662b98003006235744a081b104ae280c22789d5032720f44bf870302af33c43f44047938606940a689f903f6271c0f789cb01aa12ac09680af000a26dc0c680310f7e35bc0238bb7020a033c0c989db04ea0aa2023cd6f13861efc0d2814d13f207ec4e381ef13960354255812d015e16a400289b7031a000c018835506c2276c4ea82750552237c47188e1131a25544bd88f5129e22e444a893d131e064c07e80bf03b6162431689f10a4e2df450087bd0f761dfc0238163026204dc4f284c502ae16fc2e3856682af000c0ec818713d20b1c17e830109621c6c502881f103a21443eb40478a4e00144db80030062041c0ab802f1282011c50185370eb215a434089fa83b735bc3df85a9000600c4317883d1086280c500894116fa041c4f881d782c6010c2ad419391c6255449e88b911be26344a78d6f13861efc06a80030b0e166431789f1107a156c5018043197a25020a6c1a501aa04b405785a9000a26dc0c689c3000600c45c5859d13a2337c08280fd0f7e35bc500835506c2276c06c89d504ea1874154843106de237c47189f1131a2554475899d117222540c98163026204dc4f2814d138e070c50188690c1619520e1c83708e206d638187e8829b187426281d90b3a02bc572893f030e053428585c3023e0dec1e3419380060354018859d020a0d544ed827506c2275407e80bf13861efc0838157029a011c4e385390322064c4fe865f13f61c0412182da834b035409680af000a26dc0c689c3000600c40d289f90956052c0da89d106ce04142c3859913e214d445487c0836b1efc6b78c06829716a4018814a834b035409680af0b5200144db818d1386000c0188b8b0b3a274408280fd0f7e35bc1aa89db01b209d430e82a908620dbc47189f112aa22e449e816702ca041c0988043026e15644f2851d098a00bc0ec814d138e062c08589e104ce0fe41bc8661078e1acc1e1414d8b3a18345728507036104b600389b3031a03544e18003006204b40cb836706c227444ea87bf1ade053412085870556237c471898d12aa26ac45c81a513f207bc0fd89cb182a271a0d2c9c300060354003819706ce27443df8031161e276c2d489b3039a17542df85c5034a272c06581d701f9069606a89c30006078c4e3860d01662b941b8882110ba058c50281b50349065e06a89c300622edc06589cb03de078c4fc89c70b3a02cc082414d825a03540018031000e063458789db0b5226cc4e187bf032e27e425581ef03f6) (q (ReplayFast.packedGroup 6 0x272c07b8005136e03644ab892311a6078411589bb018206f409c89e5008603944a8897b127603542d4804113fe08bc4fc8e1b0ab617542eb8a010f2a38f207bc0e501b2255c49188c712a225ec49d88a301aa16a40018047045626ec11089c703c200c44d98007013a051c0708199017e041c087801913c2103c0c085d50bda0eac4f840e58b5201044ff8003008e08ac4dd80311af2374c4e889f115be17b42a340d981aa16a402089ff0006011c11789f903c200c431886350baa18a41798a010bae27c206ac5a9008227fc0018047045e27e411589bb0062161c2c589f10bda317a020c003008e08ac4dd804106620d0c19e89db13a203944ea4041808203dc00289b70006011c11589bb045e27e42c78215139608844e381e1006203544e8841901b202844ea825705861ae45c68b7b13e228046e985d714961fca06cc003008e03544e88419042a272c11589bb01ee00144db80c1045e27e42c781e101b1039600180470832010407b8005136e08ac4dd822f13f2163c10a89cb03c200c41c881cb04ae280435c8b8d03be27c44f28dd30bae04e43f940d58082011c0018215139608ac4dd80f7000a26dc060822f13f2163c11089c703c235e406a80e7079e227445189a712f623244a881c1037a18d424a8131104220f40a885131406028424389d48083011c0018215139608ac4dd80f7000a26dc060822f13f2163c11089c703c20c74284804113a20d6c4ea80a101b3039406c889d02622c9a020c0030a120c740238215139608ac4dd80f7000a26dc060822f13f2163c11089c703c200c46bc8d6f01aa039c44e889f1142228c4d3899b131a25ec46488bf11be25440e081bd02960ecc09880410baa27941528181174a041c4f08381033503de07b80071366000c023822f13f208ac4dd8221138e0784018818d06620d0c19e89db13a2275420c8391039630245008b8d04aa27c44f08dd30bae043c0c4418d800e011c2d4814701ee000c11589bb0442271c4d9809d045e27e42c781e1006205444e8841901b203a46cf8dd305822e344f841518006011c11589bb045e27e42c781e11af2035407483cf01b103de0018509063a011c11589bb0442271c4d9809d000e08bc4fc858f03c200c42d4814701b231b40748d9f017e374c02e853f13e103660018047045e27e411089c703c200c444f88a3133625ec45f89510332052c08385d5030103560018047045626ec11789f90b1e08544e58221138e07846bc8d6f0751011e06c80d5000600c402389ff02de0542023c151031a274407b80d9008e0c7406a89c3000600c45db8b8b015e27e408281ef03f615d44e589c7019e276c19289d5090a285a0c6c0f701b2011c18e80d5138600c4195833713b6275405680fb019e272c0f7814f13f1054607b80d9008e0c740cb800681ef036406a80030062054407b89ff02df02bc61740f782a200144db80f713f20364023831d01aa270c01884ab02962edc057895112ae02fc082897b1246161c2cc893b1176234c4f885351152156c02181bd02c2272c08380cf1aba276c195832513a2095c4ea415d863e27520a8c00713660364023831d01aa270c00180310b522edc58780bf00a2032c02989db139605444ff8c2f013602d405989d5138e0c7c08489d103322f3c0e3415181aa0364023831d00622edc05f89c301ee27e425585a902960cac4ab89d11246234c0e340f781b2011c18e80d5006203dc0a7c59d015e041207bc00701b2011c18e80d5000600c4587859d13b604142c180b513aa0c7c19289d113fe03d64388b6081b3000c06a823113f208944e38219139607844e180f7095603643198957124600cc06b8d7681b303644e880f7031a27fc56f80d50b3e000c11889f9008e0c744108b9d0ea61c3c3858a030cc2209c1c340d981b200144db89c30f7e000c06a823113f208644e581e101ee12ac057818d111e27fc2cf816e81b3270c06a8003044a271c4d98109000e1efc11889f90432272c0f08047063a00c407b84ab031a059c06b89ff116a22dc491859f131a25ec4ab88c1119a238431981991042026c009812d01fe27c405f80cd1c3607044ed82f1054d011e02380d51386000c01885a901ee03d405780d913e216645be810514020d9c18740d9808e03dc001803101aa03d40578c2f13fe0f3c4e1815102ba0364082859d034a27e44f081fb07d60fbc4e389d1140207645bd8bf681b3011c4e1815102ba03dc001803101aa03d40578c2f13fe22a400285a9079e0d9c1aa836113a227541f583f707be278450089e50f2a069466f80fd13f203640fd8589098a053c4e383c70902047c4a08379034e280c3eb81d312fe1c0c5b78814834b035405789c3000615cc2ce89f903f6271c240818f823e06c20a8c04701ee000c01880d501ea02bc61789ff1152270c29a854b000a26dc1e78151176e04142c3859d13f212ac0a5895112f624ec4bc855d0ab6010c29c81d713fa272c32f80cf13f6276c3378bc711e628144108c3482a3035407a80af000a011c07b85a91386000c018836706aa27441fb8a0102a227e42ce8abd10de03f444180d882a3011c4e1800301aa0d9c4e883df13ca0fdc50083eb13c20d844ea835513b603dc01880f5015e30bc4ff88a9079e12ac5e3814b140a25342638857133614544cc844f0906280c41e81b481eb) (ReplayFast.packedGroup 6 0x9e41f082a882ef09e44f2414b8b52053c2ce85e917be050c441850b030503964ff89bb01ca27e40a589f1068635e46b780d90082011c01885a90bda05c40bb8b010306044c08c81490286271c4f089e513960f4c1d4417781b216a40a589f1008e17b40b883431af235bc00289b700060f3c20e8d3d140225ec421823a82e30104023803103fe07cc4e389cb0226050c0be414b868603640208047006216a40a585d50bde2804421862f12a225ec18d83cf07da05c4580414b8b52010402380030062052c4f28149168d052e6b785a9068635e406c8005136e0104023803104f205d45808183022604640a189c713c2272c0ff814a82eb35bc0238003079e10741548a0111be210c2eb8d5681cb27fc4dd83431af20364072815d808e17f402080310b52149c2ca83fd0ace060c2e383cf06dd03964ff89bb008e000c01889f10b522e6c2f48a0501ca27940a48b4c81cb0d0c6bc8d6f01b200144db8041008e00c40728b010306044c08c8143138e27844e581e502970f4c33340e581b200144db8279068635e46b7804700060f3c20e82a91402237c470882b0f0610944c6897b13fa25dc4c7865f0e861ed433689fa81b3011c01885a901ca27e40a589ff02a227c406c89bb0b1605d206cc14b13fe03640038041000600c45878c2f13b602d40ae41758b5205d42e085bf0082000c0188047000e051c5648a0101ca27e40a589ff02a227c42eb842709b603644d9832913b634b44e581f30c6225444bd88a311c224ec2ae8a190a3e005400d89fb01c2197c05f89fd00ba1a7c14982a707c227920bac14b13fe001c02385a9028e01040018031030605f4207812f02ee05d44dd41779366000c02380410062001c2d481470306103c4f0824502fa04bc20189e5079e2b2450080e513f2052c4ff815113e2175c21384db01b20c7414f8335065227544ed80bb0e22121417482ed058a0b2c13689e90cbe0dd44fe827b054e237c4c6890f129e10cc31784951042145a0a5c0d9000e0104001803106860cac4dd8b0f13b5039600380470b52051c06c8041000600c42f480ed030605f44dd840f0686039206cc0d91376001c4d98041008e000c01885a9161e051c4ed8ac91402136c07689f9029605dc2ea85ed13e22d8c2c489cb13fe0db46178bb7013602cc05f89c703d206245808107033222fc4cd88cb129a07043198495104214620c4c427008e000c1e784031c2e27944bd84b5119e07020bbc14b0b0e00c40018047008203644dd85a9000e051c07689f91592280426d8b0f13b626cc0c1817d16a20f3c20789e513c204bc139824501660a8c617810501fa237c46e89ff0a1613fc05f80cb00aa26344cd8589139623d44ad89f1096a31dc52d8b29060a14742bd89fb0e6e376433c414b8062000c023804101b226ec2d48007028e03b44fc8b0f13b6052c2ea85ed02ee2c04083818906da30bc5db809b0166032c4e389cb03d218c45348198831327c402080030062011c0a38ac91402136c14f89ff0df2210c317895112f625e418d874107c21c6c38f82f513c905de2d48047029617b44f884270b7e17540188003008203644dd8007028e03b44fc8ac91402136c4d983cf0806385c4f2897b034225444e586310c5e07a442189c713fe05d60598c2e829700c40018047008203644dd85a9000e051c07689f91592280426d8b0f13b626cc0c1817d16a20f3c20789e513c204bc139824501660a8c61788df13fe2634421894f12ee18bc3a187410bae1c7c4f889fd0b32197c08289fb06c231f2076c59d0bd2060c0be840f025e02cc572850b020903666bc80d9008e00c42d480ed13f2163c2c589ff02a227c2076c007008e16a40a389b30082000c01885e9030605f41e7840f0846039609789ff10e2310206ccd79136600040038041008e000c01885a9028e2b2450084db01b203944fc81ff03e6271c4e580ed0296060c69985ed13c227c41f68e1712f6254431788210fb5052e02080030062011c5648a0109b635e41e7840f13c2091415588df131a253c3178843105a27fc50281511c2a27c405f842881db01040018031008e001c0a38ac91402136c4d985d50c56175c0be818313e204541e782f30a7e27844ff82450556237c4c689770e8203b44ed871f0e4227f450286210f2e33f207bc50b09f22072076c047028e010400180311a5a0344310805d140a0a5c0bb89fc81cb01040018031008e2b2450084db1af22e6c2f48b4d140a060c4f28783079e34bc6398b5710e221a44ff8175140503662d48041000600c40238007028e2b2450084db1af226cc07280d913f218c44a8897b114621dc07483cf07da02741d8817a81b316a402385e901b103962d48041000600c40238007028e2b2450084db1af226cc2ea8183079e21dc4bd895101b227e42eb863513e2210c17989fe81b301040188047000e16a40a38183079e35e40018ac91402136c4d9840f13c2091415588df131a25dc20189e500022e6c4058a0513e216541798b5713fe200c3a040d58cbe1c3420e8e3d10da1f4c6e086870ed61e8c1c681450526130c1bd83c2808301044ff8003008e08ac4dd8215139608844e381e1006216a406a80d912a2255c4bd89231146234c07280f7000a26dc06081bd01c204e44f2840302a202844f889d5029603b20a8c5ed05e5052e0238003042a)))) (q (q (ReplayFast.packedGroup 6 0x30a20dac081185506961908a1a8343085c563402d86b600b20a6c231029906362cd8cb682ef10341de41758dbe356a0b9c219195d05c63748ada82bb01fc5d9415981162e2a0a8c4111545052e2918a9a829314ac54c4147899207520a1cd230c7104ee5c781668273198456f8291058104be43687d281db1c2c32f859f161e346206cc35b04b20b0a056c2b90d020b02054c43506f5011e4bd893b1acd010624280bb05d900e61b382c1006333b45db402d84aa11fc17640038062000c02380410152274420c80390b0e02b44fc80ed13fe03644f88b8d0bfa2b540c2856d0ade016401640ed86d22b7c56c887105861d4c3aa86af0d09036605689f9007202a44e88041008e000c018858d13762e2c00385a9028e03b2056c047006202b44f880d9027227fa06cc0a913a202b44f88b8d0072161c0208047000600c42c789bb19360d9c08285a90b820e6a056c0390006011c05489d108320104018858b0b1226ec4ff816f06da2edc56f8ced15b102964af8678807302a44e88041008e000c01885a900722e342f68ad517ea173c60c40398082000c02380a913a2106401885a9160227c401c89ff06d22b7c56c82c30056001c0a38291051a2b240c189fd0cc2279450085d50bd209746eb89f913c204bc052882110720562052c149168a18ba01cc9f10082000c02380a913a2106401885a91602041c454803900120014089802b023226dc4e389e1015a27e40bb898d1272262c06c8a010bae210c317895112ae25ec49188a312f2231c0a189bb06ce0b0c15c86a913fa196c29c85530a4224944c1889712de04ec0a489e5050e276c38f83250e720294384846f033d05261eb8b0c827700c405489d10006011c20c80410b522c044f88039005622a400289b70226271c05689f902ee263449c80d91402175c421862f12a225ec451814313760d9c16182b90d5227f4013810512f204644f0874102761c7c1eb89db03be27920a1c003008e02a44e884190062374c0ff855b007e14e44fe80e7063a03965f182c281b310645808119005600142f78ac916f619142e882c3057e1f3c3e8834f053a218c5ec40ad800a26dc2d480a913a20104023800300622e2c5cd85e91376281456a86451b16172c0a189e511a232e44e584b912aa208443789af14021e0c40340399152010400180470152274420c80310b522c044d980070002051c5648183140217542f489f91086378c3178951129e25ec4c6893b12f2262c05689bb06ce2c3c5db89db00a60b0415c868113f6196c29d893112e2261406c832513aa02d41778a9113c204bc3ae84850f7a00e428d40d98cb6000c02380a913a210643a187410e0219b439089d50f661ef43c482ef07ae2782056c8a90006011c05489d1083200c46e9855d0a3e27ec32f89fd0d2e1d04198833d13b6275412c8c08815302b44ff80a901b2010402380030062039409c816f13f227c42c589ba815b35bc054858701b201040238003006216a405689f116fa149c2f68a010ace0ff429e818313fa100c4f28785029226ec6bc83430b1e05744fc4149808e000c02080310bda02a42c383fd0306100c4f280d90a4e159c29e8661000a26dc4828bde815b02a406c8041008e000c018858d0b1226ec0a589f88153011c01880ad015204e60a885a8815327c405680d90082011c00180310b5205bc4dd80e513f204e45808107022600ac08c8027138e27840ff814901520c7419a89d50e220bb4227819b117e266c4a68e190c6a17542eb862914010526023800307da28042f784b2815300c400180d9008202b40b789bb01ca27e402385a902722c0408989c703fe109c70d8005136e136433385d5015104e605680e513f200c400180d9008205bc4dd85a9000a26dc02383cf0806107420789e51402278413c85d702720cd44ea80b9029225ec4a88e190c5e07fc0b88839138e05cc4a08a028293109c70d80d9000a26dc470893b054e156c123853918c104e605680e513f2000c023841d1402175c1e7803101b201040b789bb0b52109c70d8005136e13643bb81ff02e225ec4e3817312a202dc4a0862f1072280a072c03100060364020816f137616a400289b7008e21c42cd8b9b0bd232e44418c73140a172c4e58ac9169a060c0608a0113ca0f3c3c18279027213ea056c0d9008200c44ff80e5029205d418e833713aa02b42cc810482eb05240c689f901ca27fc6b780d9000a26dc0208047000600c42d480af0a4e16642f6810516fa0ff42b3835514022d4429b853d13b6210c4f289fd04ea1e144d8414993e206344fc80e513fe35bc06c8041008e000c01885a9015e052418e832b066e2edc08289db13aa15d406789cb02ea2c0408381130056271c17681e9089e121c0cd8a03117e20f44cd894d0c6905d60238003079e100c20e840f13ca28044f088430bae18dc1738ddc829316a4213818d13f227fc6b780d9000a26dc0208047000600c40ba8b01022604644e389e102ee263446f8939032e27940a48ac9030628042ea83ed0d25065e13c83d3055105de2d48041008e000c018894f02ee2b240c18a010baa210c3174177929e233446080410b5200c40238b01020e000c0a189cb03d218d40cd8d651042113c5e24175884e06344fc89ff01b200144db80470006100c0bb8174831b039406c8041008e000c018814a8313) (q (ReplayFast.packedGroup 6 0x82400185a7136a00044dc865b0a3e282c14880a9138a020c17485d50bae283c5bd841f05820afc18e823d0a1e2a1c04f809d13ae272425981cb022e318c50689dd139a21246a28cb28a1f00044dc8107002206040748131027e051444e89cd13ce2afc25081be85d3000c2d389b5000226e405489c50106147c2c582091c3215344a886c90d9a29ac5068a0f0966275c04f833901d102a628f858b041217642a38e190d721b24366866b12a2253c5068a0f14d62d2c05481c502ce026c04f809d07ce275c4e489e30e220ba2054c0011372004408680e913c60c7419c841508ba09544eb40878006169c50389bd136a00044dc80a91b7e021c50485290de2154c4e28419097617e44eb856b0ade016c02c85970ae615d405682bf18722834282c50f0a0a1a1c0f082210ffe2724508883d1785154e00185a7010e28244da800113721bc42948dbf040a154c2ea85db0ad615bc507805b0b0e106c3b480d9015a1f4c4eb831d1042027c2afcd4501d1154e00185a7136a021c50483a3040a00044dc86f10a5236fc2a985870b1e15a4506805b0e162b6426b83cf104228cc0b34553840a00044dc863112a2253c5358b4b02ce0f3c61280d913ba275c04f832301d10e8e2d38107021204344e489e30902103456640878006169c4da8001137236fc32d8a0b05221b942a08523010e15ac52e8a0f0baa17e42c385971ac6283410288430c6225444a78a6b1696154c008810d0286278c18e83a28aa7059c0b083cf02620b0402e831d017e039a2a8c109021a27244f180e1890206c2054c0030b4e281c4de89b5000226e44f9858b0aa2197c50580a9138a106404180e11872078411089c9013a0a042ea85d70302283c08385bb0dde06643e988c7104229da140c63112a225346638a3d05fa00640cc40e1800226e404184190cbe282c09f814500ae27344f380ad03e60c741b4834f141a277438f80c5096a0a045bf40a98006169c4de8a0713e615444da80011372197c505852d0b1608142ec863112a2253c4a68a6b198e2d2c51e82fd003200540b3816101c203a40cc83cf026202fc18e89c90c26155456f855308ba083c12e89cd13c604d406283ef13ce2774507828d098621b41e183110152144a2aac9bd141a169419e89d70e2a02ec2c24553863a0f3c00185a7136a00044dc8adf08ba096412e89d713c60c8c1f783d513ba283c4f384c310da14622a8c58b0006169c4da80011372282432d851f14160a442a18547138a1064041855103c215342ea85d7141e2dec15f82c106b6143c137876d0fa5154600185a7136a00044dc8a090a3e196c50585430a8e271404184190522162c61c813f139a07cc2a685d50bae0614507811d16f60afc160835b04dd153651686308a8f162c10285d9145a38622a1c5a70cb6282c35c86c90d9a2834507853f90da0da420d8d590d5614f63e885358b5e1f2a0aec33b065e275c0ae89dc80ff0f3c1f383db13c6279c1fa807e8a370c844ee450b83f2059a283c3cf058602b45bd828d141e0f8c4f34503880e321a27fc3cf07b60afc27dc28d13cd13e643587d289ef15742ac85930a760a744a144e790fa2462272c4870ffd03d62cd80f489c302fc02e40f586d21c2c07a44df8e821a543dd44dd8b1a1d0226dc70b06be2d8226cca6109d9135e1b48b6089ab07dc0cc8a3f01c112fe0418ad4897b1d0c346873e8977106437880d889730964344407f80fe283a249c493055512ce20f8c54886b0cb419f833913ba274c21a89d6896321241a28142895709744f14493965a239223ac5991a111176161804d0575116e23387e888a7087c1b8410380fa08ac081444b8dce1e9a119c3f1068208ca224c07d04562c3a223c341055101fe03f8b7b04ba2ed20aec25902b90b9e1ef82e6887b122421e40ed86da1c2c32f8adf00fe2e743a7885b0e6603b42868c2488830db43d3443d8c2e1ffa21ac259176110ce12e8e1c886312243ff442f9a1a1cea213c8370fc910965c087b4839321f40e444238e220d8c51344218e02093c143440384620ff6437865887d3087c68a43d78f7a0f4654682aa878f21c4118836d070e160c5134385957a0e121dec6db05222e7403f836b02721c4415e841504dd0e36112838c876b01cc0b343b380ea0fd451043b1817e31b21d5ca2d0c5d0ea62cb8b1f17410e8e20682c087430aac33887428737034461b43918b3203f21c6c0b3070f167c1b68a90870b106c43787d086e702ec5ff437181660c6a1b7c8690b360d1e1b4870f16c10c6e2cf836b15210c3e37f8c78861b1e043dd430b803a2302182cc5d0fd90c0e53580e8810f021c1774301866a0a92149c29311de0b6a17fc8450f790bf62ae86910aa90bd6104833f01d10bce1e782aa85e30fc41a0820715e10bbe55286f70ad50ba62458a7285cf09ec15442d3922a235a167c915115d0b2e4a48928858f25c444d42ad92e2239a14ec983125d0a4e4918292852f25ec14b41c592f60712141c98d050500764c6801c852f25ac350429592da1a82149c9630cf10a1e4b086788507257433c401d91020072078c35301e109b603382ce847720fc64b41cb868e072a119c067180d00d601a8a4a83bf01a43e041dd8b1629620edc3eb194d07660f58aa683af018c6c441cd83f210820e3c57318ed06ee0fa8b1c836f0cfc54940818102) (ReplayFast.packedGroup 6 0x104054c9f31b7e17c45c685950add010600185a7003a28244da865f141603d4506858d01521a0433e867b16f6283c2ee804102ee07840f581f7139a272407b81cb069e0ad44ee872f057a284c42e82868397283c2ee8a0b03960f3c20084430f42284c42e861f087a145c40c84770fad072e2ee85110a32120442e89e314260fbc22140f7899213344ee82bd1425010600185a7141e26d400089b90cbe0e8c18e833d0662275c4ee80410512272404e81f709aa2c5c05f83cf07de0f8c28389e313ce012c23f84c317c2144c18c880d0f3d02a62d38a0d0cbe282c00089b90152072c0bb81e103d607dc4e689c9035a283c12c834f13ba1cbc15e8a1310ba187c14380f708021e8215ec71f0d7a16343c0882b0f520ade6408804850f133430f881b050e145212cca0f0cbe282c12c83cf0802110c3d08a1310ba133430f851710320a1e23b84890fad096632f8a0b08ba09744f183ef0886284c42e8c34835b2af40d641778b1a169c17589c9008205dc4eb41cb8b4e17542ee8a0f035b21bc20d87690fa5010638a835b04b201020bbc5a70cbe282c35e858d013e03a462288a70d2e2cac3a0873d10421bf43818a110ede10f2054c5a70cbe282c35e800113721814296831d067a0cc44eb89dd0e2a0964144845d0d1205dc1e7841b08021d5c2dd876f13c6283c4f38a110bba1e1441b87b91322262465d8c5d01a21f9c0fb844f1986272200ec0030b4e26d400089b90cb6282c00e89f31b7e17c4174401d8006169c4da80011372196c50586050522147c2a1801d0d4a1a8c36f8b7b141a283c2c685dd0aba24dc49a8a29198e23a455f88a112ee22dc4c780a9039607ac0fb89cd139206b44eb80bb090a2a7c2d8812313c60fbc3ae87bd104220ac5718a12835b00044dc865b14160a440d641cb8b4e03a406882eb0136027c4f189c913ae11fc0918a9e815300044dc831d067a0cc44eb89dd015207ac4e684c91a6102a600089b9015203441dd89e281a3043425540a98092012c15b831917c21254264855313cd007600185a7136a150c28f8605070a0af40f081eb03ee27344e4801d015217542ee8a0f10de106c0758ae3061e1f4a054c0030b4e26d400089b90cb6282c302851f070a0af400e81f7139207842a182910aba24dc5148cc714f223a44508977131e034450680a913ae06b6380824f013e0b6439e80e3058a1c6c17b89dd017e0d3c18a40a98b4e02a450780011372196c50585430a3e18141488177017612144f18a9f04a20fbc3ae85bb050e1ef437e86ff1042037621e8a108153169c00089b90a86147c55e886f083602a43e9835b0eae10844eb40d1926e317453c80030b4e26d400089b90cb6282c2a1851f0b3621c41b4836f16c2356462080a91422160c39285b1141e284c41189de803b07dc4e481eb139a078400089b90cb6282c148831d01ba072c506833d0662275c4ee81770176121406884c913c606b428883190622145c128810d030e100439582c510d200744f589e71426284448784ad08b20dd421643858006169c4da865b1416150c28f85870b1a2834438836906de2d846ac842314221bf4355872513ae0e14509824f141e208c3ac87e505070a0c4ce42bd8a3e169c00089b90cb6282c1488579063a072c2b18a0d00920cf415e82c113ae095420d89e3141e04342ee84b88af3169c32d8a0b0a86147c17589c9045215e42ea85dd141e21bc20d838501d61f4c3c5830f941a1d5c3b687651426278c508882504a20c3a2bcc5a7000226e432d8a0b0a86147c148855d046e28a445080e9013e275c1ad81770972278a2b1c5a7000226e432d8a0b0a86147c148831d0396283419e833113ae27740bb89e3021a12e42ee8a0f070a02a43c986ab177a279c18c84950992154e3fb89cc8973169c2a1855d198e29e445b80a9141e12ae1f781668397166c43881750846277419189d68153169c32d8a0b157a21bc20d83850fa6117435587570eca08f46ac828714221bfc50640878006169c4de89b5000226e4503808713de082405489f31b7e072c4e285f905d2282c32d8a090a521bc42b5856f086a016c2c38597141a212431a8951160e29ac48f80e9013e02744eb89c904b2045c63182bf05df27341e784070376279a174c6e50a82148c2b541cb8006169c4da8001137202a44f98dbf0412072c50485290de210d417482ef0baa176c2b78a0f0b0e165c2b985750ed20bac50685bd0d122724424812304b218d44f189d7160e117c48f84f485df169c00089b90de20ba421a852904120b742c3858f0ade283455285af0e16283c344884704ba18cc61f89e285d30f9c25584fe8397000c2d389b5000226e405489f31b7e082432d8a0b0dca150429182ef0ad6297450785d50b0e165c1fa8a0d068a0b72054c2090006169c4da80011372162c0548a090a5a072c4e2808305d217542eb8a0f0dde107c3b487d3104218d44a88a6b086a03a404f89d70e2a12e221ac345086a2832258c0011372020c083850f03020c7402b82c085d3000c2d389b5000226e40e589c5010602a4504865f1416162c1048e1912a229ac66382fd002a12c40748a0d15be10d20e5c0030b4e02a450489b5000226e432f8a0b0b1608242ec8e1912a2253c5358cc716960bf400c801502ce12c407483cf07ce283418e89e315be097422e40a98b16))) (q (ReplayFast.packedGroup 6 0x279c036c76d0f261f3a02bc5a70c260cfc104806f1a9e279c1ec82ab11c62e1458382f50c6a027c42089d714221c443b2804189221ffa00ec0030b4e26f44da800b13a601bc28f80011372196c50586d10a8e2714124858b003a15342ae81e103e607fc5148a79139a27244a788e3027e184c08b862f1042015c15582a7063a0ca4020827113ba1a8c1cd40578b4e0f3c0bf85fb0b5e283c41c83ed1422278c3878a6280830c741948d590e4e277200ec0030b4e26f44da800b13a601bc28f865b14161b442a389c5049217542eb8a0f083a2b7471e886d0f261aac3e989e71ab21d5c3b68765063a0d8c4f18a1113ae0f4c006c70518f5002e00185a7137a26d400089b9003a017c005800d00e201b44f989c50bf20ba4505865b141214a4378856f0ad6161c2cb85950ae615d402d8059141a281c02089ef041210d44248635129a2c1c51e891f0332272408b8c6305de0602020c6f1083212ec56a82c1057e14144eb401d8006169c4de8087008214b405480030b4e26f40438041136a00044dc865f14161814296801d13de015c50683450b1a1af405e89c50106096411d841f080e283c4f388450252041c08b824e825317d42d381a10b7a27343ab8c6b14fe324a05ec5a70cbe282c35e858d068a1814296820305d627240788a0f0dde02f2078c20307ea177411b8167076622dc00a8302817b169c32f8a0b157a1da42de81070246278c1f380bd1042218442a8a111426118c38e8b7709e902f63e487d30812279c3d18ae30252273202bc003010e169c4da8001137226f402086050a5a197c385859b15be161402b89c50106072c05e835f01e2136c5dd874e839717d42cd86050b4e088c08b8c410ca2068442c862480af000c2d38041136a14b4385859b0396283c302858501362b7c00e89ef0406015c1fa85dd162e27241b989d704a21d5c3ba876f13c62844068845f1076382c459425187ea1a2411e825d13c60434068845f116e22cc5a588ed1562246c16a838f071213ac27a875b0856208450889eb08fa1ffa0e5cadf157a21ac3b48dc90fa60abc34440578406000c2d389b50b360c7419c8dc913ae283c05d83f50bba2c5c4e440418006169c504865b141601044f98dbf0be21b942ca85230add010600185a7003a27bc504865b141626d400089b90082181428f8057138a020c12c81cb0d721b7c5bd8a0d141e1634422823b0826278c128875d050e31e44e487010dfe088c08b89d7142202ec0d08aca847717d42d3850f0476093e4b989c8847717d411181170309072e00185a7136a00044dc801d13de282402b89c504b2147c32d8a0b00821814148823b141a163436481cb141e211412783cf0826101c4f189e704a21d7427e8c7914261c0437f89d714220a1c427826f13910a1e04e810f150d09be2fa86050446045c57180bb1595093e2d380011372096404185f505820afc258823d150e026c04f809d13ae272416f8223022e06c20e5c5a7000226e412c80830bea196c50580410522107c0e582bf0962272411e809d150d08ee00185a7136a00044dc801d13de282402b89c504b2020c32d8a0b052208ec1278a0e84b3169c0f881fd139a272408b81a0849f1b3400185a7136a00044dc8057138a020c2fa851f003a27bc32d8a0b00821814127885910ca284c508875904b20f3c20384fd13cd096600185a7136a00044dc865b14160a4415f8c55047a275c04f84670e0a0a4a127c59b008205d432c89dd042e088c4e689c9094a031404e8ac0847717d420f886b09661f4c15f876d04dd015e00185a7136a147c00e89ef0cb6282c020820300ae1ae436f8b7b141a283c2c6823a80af000c2d3801d13de080c4da851f0cb6282c0208057141a163436482eb1392072c507823b8bba08dc1d941cb8b4e196c5058abd015a05dc410886114221bfc3a1897518ba116c3f287e913ae1d7c22789e3082a048c12a83ac82ef1f243e9877f0f161e4c1e78a1313ce20cc25184d2815b169c3ab876d0eca278c50886ff0475015e00185a7003a27bc10189b50a3e196c5058041015a17542ee8a0f10d6015c0ba835f13ba275c0bb824f013e0f3c204841513ce278c24f810d08be139c27540ad8006169c4da80011372196c505859b003a27bc101851f00820a44056835f06a6275c4ee824f0396283c36683f504b2284c392828310b21d2a141c6fd0e1e284441d87590506116a12cc82f094e13cc2698787123a1dfc38d8cc70d6e14dc2ac41cb8b4e166c10180410c0a2af4435865902ee0f3c2048b1713ce27247078211139905de2d387d10fa61dfc3c587930eca284c4f38a111052129c1ed84d2815b000c2d389b50002196c505859b0a3e015c50786cd07ea02b4410885910ca284c50884fd0eb21ef44c78991160a331c65d891b0ab20594279853b095224cc167813c815b1d546ac81750e1e1c6c39289dd1422284c253883b0f0d015e00185a70b362af44358dc91ab205d4387871b0d561c944ee8a110fa2284c25383cf10521e1a020c345065a0ce450689dd13ae166c3888a66803b000c2d389b5000226e400e89c5045e10642fa808318720614098813f00ae041c08e8117139a278c4e4809d03ca010450480ad063a0d3c4ee80c51555010600185a7136a00044dc865b04a2282c17489f30a3e0c2c0cc401d8006169c00e8a090a5a) (q (ReplayFast.packedGroup 6 0x44dc80a90452181403786d9050e0ad44e281170106021c1e789d7013e090415ecc6501d10ad636c806f07ee177411b8393148d0a1e2c3858d0cb221c450641518006169c4da89bd0016274c00e8285000226e405482290c0a01bc43780eb017a19643988a0d138a161c2b8857513e61b5c0a8865f0ed2282c2de843d020e048c50889e3048a0fac15588e311ba23945c28a7915622cac07480150aae1a5c39e87410fc21f741c741518006169c00e89b5000226e44de800b13a60a14437873113e608a40758a0d0dae181432c8587017a02644e280a900de282433082490a3e0a1c35386a90d4a05444f183eb03b60aac09888e300ba2e141d842878b4e00044dc80bd138a0a1c1e783eb0fa60a4e3b689e2850f169c00089b9017a271403782ab11c62e1465d8a7901d231b42ab8011013e02fc29b815f13ae04c4043805d0b761acc3e442858b4e02a4114860500de17542f885f5157a16c42d789f3138a283c04383f70db2275c04f82410556238c46e88e5170a32ec53c88e9175a03a40b380d10b1a00642a889e3141a15642c18a6314220034504865f14161a6c3dd87b90fba1f7c16d400d8eb20032054c2290c0a169c1a18335141a275c2cd887106e616b4620401d8006169c4de89b5000226e4503800f13e6007410281f303fe27144e689c90bf2021408b8c62803b000c2d389b5000226e400789f30a46281c4de800b13a601bc00e8a0f0152272404e826904de28342c783431086157a137c597163e050a134c06f0b4e17542fc8259938a0fdc58b40a98006169c00e8a0f136a00044dc800f13e6148c50389bd0016274c0378613015209bc32f8a0b0d8609644e283f70bb6093c2c3858f141a2c7c38583730286275c2d782410d120aac13488e314c62c1c140ca11107218ca12cc5230bf2021408b822101aa05f433e805904b109be00185a7136a00044dc89bd0016274c00789f30a46184c054801d141e281c0378a090cc20924367854104de2c7c506858f1086093c31a89c512a217e40418c8d05e509be2d380011372148c30980a900de09644e283f70bb6093c15585870b1e238c2b28a0d19762c1c2d780d10c66278c410883909021f8c50842598bf202142b5424f80de0fdc2ed82dc81530d0c19a8a0d13ae165c1b9401d8006169c00789f3154a26d44de800b13a601bc00089b90a4600745b380a9028627242c3809d05d603a44e2889f010a107451e856b0332016444540a98006169c4da8001137202f44e28613001e27cc00e8523154a281c4de800b13a601bc054865f0dda1da450585bd0246278c12283eb0286161c2cb8575141a1afc15588e3160e18d406ec821107a03720a1c56f009e1592054c0030b4e26d400089b9017a2714309800f13e600742918aa5140e26f400589d300de282433082490a821b842b2856b0b0e165c2ba804d141a1b2c0548821107a28443b28430815318d44a88c8d16da0aac3a083df0e362f6c4f3401d8006169c00589d3137a0c741a18335141a275c2cb8b1f10da1c443aa400f8006169c50389b5137a002c4e9806f0b160074504865f14161b1400789ef04120cfc05489c5049e27241288a0f0bae211c1f983930285094629687690bf60352127c33f041201bc04e82f5113e22844538a3d148629d40cc819d0c6a005c27482aa81ab184c08b85bc801f000c2d38a07003a28244da80011372197c505800b13a626f400781e1040a07fc4e289c9022e184c05e8a0f0bae021c4eb80d51042210c41c8a0d14221c2c3b7843081ab0904362858b00de18bc6f189510d3e32341804087890a0c22007c0030b4e281c00e8a09136a00044dc865f1416002c4e986c5137a162c037800f141e1da404386810dce28341a180a9138a107405e89c9013a03a444f8a3d03320674083810f089e0eb44f1400f8b4e14b432f8a0b0d8a26f4503858b0a9601bc2eb854d1c32005400d8951050229ac6468cc7139203a40078613063a0cd434f855513ae0a9c385848501760fb4176826313c5021e00185a7003a28244da80011372197c505800b13a61b144de858b00de1da404380a9138a17ec20e80bd0fa62724410809d0abd02a62c585470bb200546918e18810f000c2d3801d14121da44da8001137214b400589d3137a0c741a18335065228344eb89dd0e1621b43aa86890aee098c4f18087138a17ec06a408780de176408683eb02ce28c470c401d8006169c4de858b136a002c4e9806f0002196c12486d10a3e282c2a389c5003a28341a181a1141e02a4352808713de0824424863512a229ac6468cc716da039c15582a50aae1d041ec853b05f608ee499887b0509021e2fd85a7000226e420e80bd139202740ff828701d2278c453876d14ea021c3e640a98b4e01bc2a389c50b16068450785fb068602a44f78209109201c431a8d7b055502a62d38547138a00044dc80a9017a072e0ff89c88343175c42183aa825328ac31740bd883a17ec04140a98b4e151c4e2858b000226e42a685d50bae283c20e80831392027414380e913c6229c3b68a750fa6021e41086348107045c110805782fe012c0c2401d8006169c4de89b50016274c037851f0cb6282c3688547138a09242c5801d13de082419f854d0baa175c5078add00e20aac4718b85160e0bd431a809d1042015c4e440718b4e0f3c1f283d913c6) (ReplayFast.packedGroup 6 0x238c4728b8514f22cac0748015013e155c4eb86970e8220fc0208a10818b0554005854b0132000c2d389bd0b1a274c024800d13de0fc400e89b5000226e40078605067e01bc5048661049202b40bb82ab0b7a1a9c35488e3020e2e1465d815f015331b409884e08107007400185a7136a00044dc800f0c0a00344f7800b13a626f42cd80eb15ba21ac108864f139a189404189f30a4609ba041c3f1067e01bc2d38057088a279c3c787c90b6e1da43b683731412278c4eb82490a3e043404f81c880af1b4436280bc803b000c2d389b5001e18144de800b13a600344f7833f00de17c42fa8abd0b5a27cc4e28a0f0db2080c1f880f104b2161c2c689c9141a0dcc4eb8241036e290c48d801d1042219468b8a10803b003c00185f5001617c404c85a7136a00044dc89d3001a27bc4e283f1137a01bc2ea8203157a283c4f986d9067e03c42c38259139218142d6858d141a0dcc4eb8241036e238c65d81650262027c5c280df017e29e41da80190ab214dc02e80d113c623945d685af003a197c3858a0b0d361eec41d8a11091e1ffa00ec0030b4e282433082830d5e1aa43a5400f8006169c4de800b13a600344f7833f136a01bc00089b9140e003c10489f30a4600741378a0d0b1e212431a895114d632345b682f5002601240db82ab0e820a94507869916ce01c450540498d7e1b2c05e401d8b4e148c104833f0baa17e42d58aa5138a283c127884704d2161c2c78633139228344a88373191a275c12081b70d9e1b0c05e400d8006169c4da89bd0016274c037800113720074302805703c200341388a0d0686012450786d50106272404e81f703ca27144e6813f018a02a4410886910ba284450982d9056e28242c382870cbe14b44f98a0b010a159c3c0871d169a14dc4f3827b189902a62d38001137204fc062860504e2283432c86530b0e15c42ca85750c3e02a44f940c58b4e0f3c1f6817f023a278a054c5a7142620ac36a82b7142202a42dd87ff0fea11e43ec40a98b4e05fc2de840f0ede278c5048245021e147c0e440838b4e00044dc860503c200341388a0d0092283c36a834300de02a44e281170106021c1e7840f13ae278c04f8241055623744748c5d018a19644348a1108da1c0c16d40c5822e169c2b8857701aa06c44a08757089e284441b87e68153169c00089b90c0a07840068271141a012450786d5068601bc1fb80a9104221a442e8a1114260b6415b8a090b0e0a1c29689f305ba050a054c5a703d627340248a0f07ee18140f08271141a0d0c32c873115c6161c2ba89f31426177422180a9017b282c32f8a08809307842d38001137218144378653017a27240fb81e5138a273420e813f0c3e05fc0c185bb009201343e987cd0d4a1e8c26281d50a2a0f0c21b818a817b169c00089b903c2181443786590b2a27cc2ba85710b0e194c1388a0d017a27140f589cd0c3e284c06283eb13c61db409185bc818b169c00089b9017a271436b834300de02a4504865f0ed2282c2de843d0e3a048c50889e3104a0914686874081531b5c1a181e100de169c124851f0556238c53c855d02b6072404f89d7010e16ec21e8a11104a0b12006c1e10b4e181403785d50be217d455e85b10b5e27cc4e28a0f0db20fdc0f581f7139a2724054808713ae027c12082ab11c632ec53c800d141a1634214855d017e006428f8163141204c432f8a0b088603dc7088a12801b1b641fb808713ae090415588e5175a21c40d5861f14260314504851f039200342a88a110b0610c2062c65f0e16282c21e87811422208c3dd40578006169c4da80011372007430289bd0016274c037815113920afc12c8057141e03144e2822f04e2283411b86590ca22084434885d1422284c312813f05ce0a1c4f98523010a050c0be856703062d3408e86a7079e279c4f18a0b0eb63242173c6d5013a01bc07482b7113e0f3c51e817f020e066211bc6d5013a169c302806f0b0e15c42ca80e913e6227c45088a7147a290c5958199020e005c11b810f0b7a0aac3d889e30ee61d0c3ba8a110dfe2822138c59b18fd03162d38a0f04b20274037800113720fdc1758109162e161c0cc85dd118623044f98c8d1696148c0af814302621ae415482ab04e2092412082451412275c4f1865f08fe282c173827713ce27741fc84c307960d243cf885d0a25015e00185a7136a26f400589d3003a05444e48259057e027400089b90c0a01bc43780c5138a08bc20e86590b0e03a444f8a3d0332041c02b40c5803a21bc00185a7136a26f400589d302a2272412c82bf013a00044dc860500de0bac08485870332196432788c3043a29ac4e6862501be03144ee82e9141a16344f9852305db2d9c0a142e995ba0d5c5c942598b4e2af412c8a0e857f000c2d38151139226d400e86050016274c4de831d06860cd41948a0d13ae27742cd88710e221d446e48729141e096432c82858c9e0874312425980de169c2ea85f504b1054600e80030b4e26d44de800b13a601bc00089b9045202a41428151141e0afc4f985230b2a310c1378143104221a442e8a0d1422284c16e83cf07ee020c4e242dd8d72169c16c8a090cbe19f4505814b0f021c74091880513c626b41228cac85b3092437f875905561f94167c9a311c90ade1628a090cbe282c3c0871d056e1d02162c2490dfe124a15fc2850b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1754059800d13de003c01c8a0d0b1218c44a8894f160e331c5a5891f008201fc00e40418b4e2af45038849154a27cc2c485fb138a01d42d885d502ce13d400c810d089e15744f186c9082a2b3450440398b3e0dac2c2870b0cc204e43e383bc801f00044dc800f141a16240ae801d94121b2428f854c801f0c74059859f06e603fc4eb80cd0a35003620d82250071002e00185a7136a00044dc89bd0016274c00689ef067e003c302801d0082078410181f103fa27144e689c9027e045c054817f02fa283c1e7804d009e02144f986d900de15f42b8852d035206c432886591412061c227861f104209244f58a13036e127426c406f8b4e274c00089b90152283c4f986d90c0a0cfc05d80d5036e1d5c46e88e518ba2cac5d6806f141a1be442287b509ba01c63bf871b0d2a1adc505406f8b360dcc62089d71042219450884670fcd010600e80030b4e26d40078605137a002c4e9800d13de0cfc02089c500e2283c1f9806f0a4615f42b8857b0a5a16e42db89f314121b6412481b711c6290c5cf891b027a272404e80ad033a16342278469141a284443287fe827b088c32c81b11042020e22784f480df0fcc2d380011372181419f806f0106272404e80bb01ee230c5358c8d01d20aac2c386b90db2050c4f940f78b4e06740cc846908c2041c50889e301e71dcc2de40bb8b4e09241228a091622278a056c09d00de03ca041c5a7000226e430281170446020c4f98595010a31ba041c3f3067e01bc36c8083141a21142c680ad123a13d422781b1013602ec07489d71142090452181b6815b01bc183408387e6166c1b98c4113ae20844328241142206dc5308d1680e3000c2d38041138a007400789bd0016274c00689ef067e26d40378001137202a44e4809d0106148c29685b713e6198405683cf07ca0f6403880c513c6279c35486a5141a05141e487cd0b1a0de443080e913d6284444f845701e328f46e840ad8006169c4da800b13a600044dc80830a5a2824124852313e6015c2db851d137a00344f7800f003a01044e280a91392027419f806f05560724471810f170a278c07484170b1a031450640838006169c4da89bd000226e400589d3001a27bc007801d0082271405489c9013a181419f806f015a06644618a6b191a03a404183e513c61db4064c11d0b79031656e84f8815b169c083810f052616f2054c5a70c0a0cfc08b822304a203ac5048a0d0d9602a4291857d0ae227cc0d8860f0cb216342278a1110421bfc3a18bcb0fd102a62d3822301d628341288a090c0a035405685870b1a19644f987c30285010600e80030b4e26f400589d3001a27bc19f89b500de00044dc83f10082272404e810905d62c5c0cc85871186230451e8a6b191a2d2c48c80df02be027c0418a0f0bba27cc1378143141a1ae442282a909e606e41dc82f9027a032416388ac813f169c28e852d038a092450440838b0e007400185a7136a00044dc808305da27ca041c0030b4e26f400589d3001a27bc19f89b500de015c2c682ab141a08f41248add14121da4025c70b0d11010600185a70016274c00689ef07e200744da80011372003c30289bd067e0104507808313e6148c2ca826f0286283435c8845009619f433d814b0b0a048c05d89e313ae091422f8a8f036d012e00185a70016274c00689ef07e20104507808313e6027c4da800113720074291826f141a2114007859502861ae40aa89bd067e01bc504866104920b642a086a90d4a06dc50885671486213c025891b142613cc27e8495093a279c1e583cd17ce27aa04fc0030b4e26d400089b9003a148c1378a0d001e16540a186050cb2193c10889cd0c4a027c33e867b0296068c2c2409f8006169c00689ef108a1ae44de800b13a60cfc4da806f1412198412482d90d4a1a8c0db8a111486246c27984950936205c04cc7d513d5020e00185a70082283c00589d3001a27bc1f88155003a26d400089b9001e18144de833f00de152c36c85dd056a02642c3858d141a020c28e857b0a5a28243308249195206dc09888e3170a32ec53c83b50ab2004429b80df017e017414c86af0d52279c3a584fd10b2284a041c5a7067e0ad42c68a0d0b0e177436c83f100de0dcc4eb8241036e238c4728cbb175a0ed4068810713c616f43ab87730f7a20ec5084041803a003c00185a7136a00044dc804113e6148c2ca82ec8083000c2d3800b13a6020c5068049001a27bc1f8801d136a003c30289bd067e01bc2c680411042218442a8a1114260b14504865f0ed214b404f404180820554005854b0132000c2d38083141a26f42c689d3009200344f783f1003a26d400089b9001e181419f806f0cb2193c10889cd0c4a11144f3878f018a14b42db8a090cc21f243e6824905321a9c1ff82ab13c6238c0ed8b850151031600185a7001e007402089b50c0a193c32c82110c4a002c4e9800d13de26f419f806f07e2020c5068049139a11144f3878f018a1da42de87c9034619ec2c240418006169c0418a0d137a163400589d3009200344f783f1003a26d40078605067e01bc2b880411042218442a8a1114260b14504865f0ed2027e50585bd0e3a048c3a089e312ee091454140418006169c4da85750ae2020c50689bd0b1a002c4e98049001a27bc1f8801d001e181419f806f018a197c3b48a0b0b7a048c4f182450556) (q (ReplayFast.packedGroup 6 0x3f4548858513d601340278cab063a1bf417189d313ae015c12082ab11ba23944748b2b175a06944ee8359141a1be4422873b00e21eea020c0110006169c02089c9010227cc2f885f9140e07ec4e240818016000c2d389b5000226e40088041139202044e680cb03c216c405489c500fa04fc0bd8bb7079e103c20c831d06c2278c4e989d7021e092c235807700ae028c0cf80d999160aaa054c54b0016000c2d389b5000226e40088041139202044e680cb03c2003450785af0b56055403a81090c02167461389d7014602a44e9805707ee090406c8a0d066e0aac0e488e311ba147c5cf8c5d1412067c0e1844f142221a463340d98b3a032c0a683c710e20e1c1b6861f0b062edc6668751009a1ccc0a384c90316145c21d8310815332ac66a40818b4e078c0f48049938a17d450340418022078400185ab0b62002c2d389b5000226e40598041156a27cc06584748023000c2d3800d141e16ac2d685d5001626d400089b9002227cc2cc85f10bf2281c4e280a913de211c1fa863312a2253c53a8c8d1696035c4e480b30b0a02044e98073076a005c06c8a0d0682012415540d9952a316a040c0030b4e26d400089b9001600444f985990b5616b42ea800d141e17e44e280a913de0fd42f88a07108e18cc53a80d7139202cc2c286fd12a22db45c68a5d0102150418e836b06a2282c50689dd0d761c7c39d40a98006169c00889f30bf227142f88a07001626d400089b9153a16640068a0f0baa02a44e983f701b2272406b8a750c6620844218a0d06da04b206cc5ab0b6202cc1128d01156902a600185a7002227cc2fc89c5001626d400089b9153a16640068a0f0b5e16ac2d685d5171a0d9c52e81b50102016c02a8541044a0b04607866113920f3c280850d13ae03b406b87ff141a268c041c1c31421004600185a7001a283c2d585b10b5a175400589b5000226e42a580a913de03644e9807700ae0fcc00889c500fa17d450388470c662c1c48f80831392133c1a08333064e28344eb8def13b9020e0598039043e28340d883410105004650783f30baa0554300859d02a2167400089b90166089c70f85851522113c37e82e3063a275c12082ab11c6237465d88e9076a004416d40d98006169c05489ef001a283c2d585b10b5a175400589b5000226e465580d9138a17d450388470c6625345838a3d123e04f44e481639ba2113c234846508c228444eb863d13c504f60598453043e28340d8844f02ba13d41e783dd0279057618e832f176e056e06689dc81b3152c50785d5000226e40aa807507ea18042ce80d902a327240848167116628f46e8819908d2119404d8a1102f2275a06cc59d0166089c70f8a91063603f4227831d06a2283405f80cb13ba21144e684f109e902a62a580030b4e003450785b10baa002c4da8001137201044e480a913a601dc06c89c500fa08ac2fa8a0702060f3c1f0813d82f605144f34103800226e422489dd00ae01dc0818a0d065616242678630820700044dc844913ba08ac03e859f18620db408189d7199a02fc0658241063e2d544e682ab13ce238c25a8c1c81b3283c2ea8001137205541fb81090c02059c2ce82311166309c51e89d701460662054c0030b62002c2d389b5000226e4655836701522714115841902f602b60288bb68153002c1b380030b4e26d400089b9195601044e4854b001a283c2ea815500ea0424300859d04622e2466b8031199a026c05f80cb0332273446088bd16962afc0b380d103820f3c1f189e3092a0ae44f38511072a0f0a020c0030b4e003450785ab0b62175400589b5000226e4059838d044a06c44a08a0d010e2ad4227848114221b4c4eb89e30eb613041e783ed07de274c4e28cab19c5003600185ab0b62175400585a7136a00044dc8abd154a17ec50389f3138a00340f0820703f627bc4e4838d010e02cc50689d70362250422781931421003600185a7154a27cc4da85fb138a01d455e8a070b5e16ac2d885ad0baa002c00689d300ae01044e48109013a162450680a913de0fc406b816714ea22cc3198a3d104221046e88a11089e1f8a054c0030b4e2a944f98abd140e26d42ea85fb138a01d400689d300ae002c2d685b10b5601044e48109013a162450685af00de0f3c042409d8c6215344a68015087d02162cf836d15ba21b42208d590f961c2c6f0406f8006169c4da810900ea002c06b816714ea22cc3188a3d0b0e16240cc8a0d01462b74220871113ad010602b8075000226e400e89ef07e200e450685890a9a006400d82f0807302cc2cf83730b0a275c37e870f0666090450882ab10820b3c22d401d8166015c1c68225141a021c4a0858913ae28443188337107a1c0c5b8400d8006169c55289f3136a17ec4e28075157a281c2d785d5001600044dc8cab16f600344e48109001e27bc00e83cf00fe0f6c1f384ff141219844f389e3047a147c3c982550f96275c41080a3150a18ca00ec0030b4e26d42fd89c5001a2724084800b000226e46558aa513e601d455e8a070b5616b42ea80d702ce29d44598631147a16240cc8a0d013600e2007c0030b4e26d40848b7b001600044dc8cab06ce106c16082c305220a34018866113ce086406c825d139a275c4f1813508d60f541df400d8006169c5bd800b136a00044dc8cab154a27cc2fd89c500ea2af450385ab0b5a) (ReplayFast.packedGroup 6 0x2c006800f13de00044dc8cab002201d40aa8a070bb20064506859f06d600744e482350212032c0b380ff1166026c21f401d80160dac00185a7136a00044dc859f1956003c4f780b3041a03fc4e680531c1e010400e89e68033176403a88490b1218cc4a8894f198e2d2c0b380190a9a0bf436480bc80832b7c605401d88120fec50789e3108e28cc068401180ea169c00089b90022281c302859d0cb2208400d809b016602d44e489d70212066423288c1147a2d2c48c816709ea177419d8a0f10d6283200dca9101fa0c741a880bf019627741cc89cc802301d42d380011372176400d89c90c26004200dc0011372010406b836b14ea28344248632802302cc1b88a0d02ba2124319894f160e2d2c48f816709ea041c4cb400f801a002c00185a7136a00044dc800f03c200444e2807d089201244ee89d3010a006c4f985990a4609bc0a181c70ace02ec50686b916ce14dc35380590656283c5058b510e3e09dc4f382a30f0a312a00dc5a7000226e400d89c900fa078402489d3010a11244ee807700ae007450386050b3a100c32c8271184e0274507401d8b4e00044dc804913a601dc00d89c900fa078404281e9139a032c09f8bb7030605f41b6841d0b6a16e45068a0f017616242eb884301d9006e05986130039004600781e1001a002c00185a7136a00044dc81550022274c00d807313e6166454e852304de050c0e38c27161e159c50686b916ce275c4ee85370d4e016c02c8055141e0cdc1208a0b0cc203f41fb82ab0e3e09dc33e80b311b625942de89c90efe1e1409381e313ce27341fc8ad6803707842d38001137201d402b801b140e18142ce84030cb209c46138a0f104221a442e8a0d13ae0fdc2ee8a1114260cdc12082d905562824472865f175a0c34505401b80ea07842d381fb0bb2272405986130102006c1f589e30902048c0d8401b8b4e00044dc838d141a162430980b300ae03740568a0f1086068400d80ec81bb162402b80011372309c54889d7063a09041c981c901da147428f883d0b0a28243898a10815b16242d380570ae215d405685bb0246278c12280dd01db015c6f1862f12a2323466382a70aba1a7c28f80bc815b169c3098087128216f44eb8a110ed20cdc41e82c51411020608385508023003c0f0800b0006169c4da8001137232ac1b38bb7019627340f181ef1392281c059859d1711003e006800b0006169c4da8001137200444e4800f13e6166454e852304de050c2b38a0d0d722d9c5c685370d4e016402a8a0f13a6282c330867b01022714224822b02fa2d444ee80fd020e279c38f827701361e1414a80a9973e0662040c5a7000226e408483f700de281c30282310cb21614587885d0136277450981990e3e09dc3c08b9f052901be42185db0c6629d406b400f8006169c00889c9001a002c4da80011372003c4e2807d089208ac4ee804913a601dc02b808500de02045078a070c0a167432c8271184e02764348a0d13ae2844195824103860b3c15540858b4e0f3c0c28183023a05144f183d313cd02062d38001137201244e9805700ee11244ee822b00fa01bc50785d70206041c2dc809d0b0e309c4eb80a3063e06644618c8d0b6a02ec155406f8b4e00044dc841d15e632240c189e313ce04c409f824504e6273415384b511c62ef40df4049845601f41b380ad097d003e00185a700222724006800b136a00044dc8109001e281c302859d0462100c32c8271184e283c4348a0d13ae284405181c319a60662007c0030b4e26d403a8011139204242ec800f13a6015c04e8589141a020403780d70092283c53a86110501020600580030b4e0f3c1f583f713c6283c3b680848093000c2d389b50bb201d400889c90212003c4e98057013a1624506858700de035c0b38a0f14ea22cc3198a3d104220e46e881991422113c04d870f0b0a16dc3ff400f8bb2000c2d389b500ea00444e4800b000226e46558367001e283c024808114ea035c1e783e309f60b02040c0030b4e18cc3188821108620e42c38a0d068e2842024c5d90006169c4da807502121ae456f809d0b122832020c10901ae059c53a88b30c6228f42c38e2d03310046006800b0006169c4da8001137202cc3098225003a271400889f30b322a742918c74803b089403e811718c62ad2008c0030b4e26d400089b900160e3450682250c2602cc00680750022281c2ce840317de309c5488a0f104221a442e89d7063a0d541b386d31422284c4ee89d30e061c841fb8241085d004600185a7136a01d400089b900160e3450686130b121764318894f12962d2c55f801113a60074083812302ce0fac4f140118016089400185a7136a00044dc8613016632ac1b38b0f176e277405f80cb139a2ad40e08107092a12bc0b389eb079e11dc288400d8006169c008804113de02044f9800d139207e410080488103169c2f885f9140e081c4e2400d8022078400185ab0b62002c2d389b5000226e405981b1089e06a402089ef001a283c2ea8081138a01f42fa8a07108e07d44e680cb030e04fc07d80fd13d605ec18e85870b3e0f3c3178a0d12a22c1c3698b6d123e378c3a084ed0a6e1a5c24b805d14160a644f340818a9600440f080030b5616c400585a7136a00044dc80b3036206a402089ef001a283c2d685d502aa01d40f683f50c0227342ce80cb030e))) (q (ReplayFast.packedGroup 6 0xf941ec89e313ce04740a28180802f01dc2d38057000226e403e8017140e167411680311392006c07e80190196012402689cc806308b42ce807d0166045c59a80fc802f01dc2d38057000226e403e8017043e084c4e489cd0036013c50688490b120d04018404f800226e42cf80190092013407f836506b2016a026c0bf019a070425289dc8093233c4658c8d147a0eba00cc31d064e056c07f401780ee169c02b8001137201f400b89c900360064506815d10921624018c4cf0c6900662cf80188037169c04d857d0b0202d405d80f713ae230c1998cac803300044dc807d01fa2a4402880cb019a0c741b2817d139a27744eb8107094a11940518aff0331005e03e85a70166184c08b817d0362318c5658131028a113c4e68a1113ce128442084ef157206fa00ac0030b4e26d400089b9001600444e2807d001e27bc0068015140e18142ce822d0cb2140c00b882113ce006c04d857d016602d44e489d701ee119451e891909ea13bc18e84a1176e032c4e640158006169c4da80011372002c00889c500fa003c4f7800d002a005c10f89c900620f3c00185a7136a00044dc800b0022271403e800f13de2b7c1b58041058604e4146825d1aa5005e1e785a70a0606144f3811d1aa100562a580030b4e00444e2800f13de003400589b5000226e400a89c9002e0064018ca0d1092162431a894d147a058a00cc0030b4e002c00889c5042627344da8001137201f400789ef001a167c56f836b0032303c07f89d7013615f42c0858308ca03dc5ce8a3d123200c4410851b09e900c603e8a670512151404a816b00b9006600089b9017e014c066809513ba104c25289e30382118407888ca802f000c2d389b5000226e4005800d001e27bc00889c5002a272403e850313ce005c00c8a0d1092162400d8635013615f42c0894d147a03da00cc0030b4e26d400089b9001600444e2807d001e27bc56f836b06362edc01882c1016a032c066841f13ae27344ee8a0f0642175c56140178b0e15dc2cf8a0d02ba212431a8b07123e13cc0dd849f139a342c4ee401580fa169c10f8453022e140c5068c6313ce05744248589139a06ec58486348023000c2d3800f13de003400589b5000226e400881e1040e07b40fc8a07139a2724302859d0cb21944065861f0166208450980fd0202017c026804f153a32ac18e89f313a60fc402b8081055623744728c5d1656005c2ee8a0f01d6183c5068a11002a1bf437f80130a5a282200ac31d08b61cec4eb87210029005e2d389d307e227cc02b8001140e18142ce8081055623945d68b2b11c629e432c882101b6005c50787bb0f7a1e04505865f1412147c33684f70e761cd437c8070802f0fc42d380570c0a167404082ab11ca2cac46e8c5d0cb220844e480db01d6183c5068a11002e0064504865f0a5a282c009871d0561006615588dd18ba238c53c80010cb6147c37f81c90ab2116c053853b053a225a00bc107021a387c4f1844f09161fa438189d68023000c2d3800f13de003400589b5000226e400889f30b322a74291826f0286159c50686b916ce2e343538a0f13a619841fb8073068219ec00989c9021201bc503860501021614155809b0152238a009c0b30c261612008c0030b4e003c4f7800d001626d403a801113a60fc402b8019140e18142ce80130bba283c00b89c902120124550864f043627343128059141a0d0404082ab11c601fc5cf883f1ba2284422784550eca02643fc40818b4e09241208a0913ae14b438a8c1280ff169c4718a43173e246c0cc8dd1199e028c227846913c6275c508877300db1c5c3ff40598006169c00689b500161674302800f13de005c4e480490c9e2a8410d862500aa0c741b289d708ca090406c8dd080ab2b746e48d590e1605b2024c82110c221ac5088a0d08d237e200ecbf11ba1005e2d380011372167430280b3044e2fbc548860f1042215418e8a111426005c024801d1239012618e84f31a2e129c4eb801586962772009c5a7140e015c1f8807501b6000402489c90212035c0b3888d116e22cc6468a3d03320054009855905560a9c34f834109ed01262d380011372167430283f10166089c5f78a9110420c7400b8167116e007664682ab0492004c1208a09013e275c38a8584802f041c00b8e1f14a60aaa00cc3f100ea169c2ec8019141a00744e4810901ae059c53a88b30c6628f44108847108237445078a11089e184438780398eca1ffa00ec5a700020fc400c8a0d0b3e176402b80750166184c01c851d0af614b42dc8a090cb6092400e820d139a383c02488b712a2059c319810d1042211c42089e3141e2ba45084049991a331c15582a70ab20c9c11d853a803b0fc400089b9152206c418e8359089e0aac4ee88e3148632ec48d816709d6043424c89e308f627aa008c0030b4e003c4f7800d001626d400089b900220f3c1fa807f07b60f9c507866113ce278c5bd806c8023000c00585a7136a00044dc8cab00ea055400789ef001a004400e86050b3a089c10d89c9139a01242ee8a0f00aa016418e835d06a2016e4eb89dd08ca129457f8dd080b32dec65582c10586014c14880ff0cc215f43b4825d024e16f202ac409082a279c4f181350399012608480011372383c0b389e711660a3451e81991ba2028c23089d713c60d7412a83fb0571007600185a7136a) (q (ReplayFast.packedGroup 6 0x44e1108113016e2502125c25f19ea092a16ec76d08e50b6e3c58e3c85b3184c24080f8836f1e2c0db424b8dd6092a0b4cb31012205a42b386811ab905160a286af00990b5e21c837a85ab1dcc5314143824a050a068c59f01a1051656f81448287120c0a1407f8ed214b432f807e8593024c5d1814f0b623572029c59700a50a8e29185970bee1bcc2b2425d96ce16642fb825c82e31c2c0b8802305450b1e2ee828281db03b4154422d8b4608b2162c78f10a61f2a10fc22b011205ba09fc481027d01fe552807f043e2a945b3814e843f00842b985bc804b19f401241b18166087c0d840f9816e06c205ac52f024a02d4130802f0c221c5c51280f90b0907be04581ee81bb02e41b280dc858717542de42c18c222fb215fc48b03610aee302859d04590386385853101c1046604481188573341427a42b784be32ac07b42b596162f02158c5230bf216f2156c59f015e1612151cb1f0a521a2214ec70f0a5a1dbc3758a65000d0a6656f85e2852f029c2978027051108b61168b0b0cb10a5620b87d28527048c0d7429196da12f2143c089050d0a36431876500350a2655e86050b790a1e20e8bab023608ac0c2426984be09a208cc11904ce03da142c1250a5e02bc54b428399a2059a095c5310e2a099413986890b7604aa140c487144503762cf80dc84f702dc053427786d6022c08240cd8b3a0332139c0b90a6237b2138c595049d02a641d80a884df2af4087c125021d032e2cd80ca84d3046c047802e84c72b1406f425d811a15ba12cc527011a159a127c5f11645092e20c836905850926145834f16f6106c15d424586460b5a120c0af011a0e4211dc759047503c610380f080ab21ac02a41ab87da06aa040c6cb010104262c4810880ff14a403f400f8442003a065c0b90195006e38b801a83b301840ec418b83fa062a0c1c08b0305028e3c080a28293023c0a4423f8dde10ca02cc21d00b100562fa801481af024406b423b8d9a1c145a142378f020a5a11ac069034501762cd805c82db05b43de42118cca19b45bc420d8b3a02b2043c28f010d079e2ed83e303cd07be09080ab005d079e41687830f6d076e104863483ab08240c741cd869a1d3a029c65f00a507265bd841f0585064e3478192838f08c430680b31569014e2928052838b0c7c11f82a08387118c41f84f483771c3434441b980f60aa20dbc8530fa1043635f810c836b081431841ad86ce2eda0d5ccf7048e0f420d3c4250e8505fe20e822f0bfe05fa0d2cc8f0f75068e29c855a83431bec318419f84ea0cac15441938d3a0a9a0c7c8430b1e18d20c5c0a108ca06720c1c35d1a21043613e8446818b1634032855a81471c74415880480bb197c4388add157a031408687d10822060c2d3877d0c16017428480a283072af443885a90c0a00443278509043a0154312410d957a21c4355878b0f221d2c2d4857f050a0042062cabd15ba21c43e480c50d5604343c88509002216a20b4cb31012215aa086c10d02d21d4a0c0c3f505fd05ee4e085a7137d05de100884918ad05b634787b682d71af42ad8cc71452263c4bb84de82c721ac55040f1909208cc0784115822a082c0bf40258aca00942b6415d88fe09841d64095841e0252096c2210259056e30a8b9482ab181c0a8c11b0bea16f20a7c52b0ad5052620c80c9845e03220a3c41b0a79039612b835b0832023c072408788023554043414595b2008c60d41438ee60eb206cc20b01b1050630581190bea14bc079413f8c1a02dc54f413d84ba357a09cc6ef0d1102a60fe80a8826b18242de412f8b363042096c4850361049e41b875b0f7904766bd82a4822f0864685410f8eda16f2086c7510cf61d4a084c6d31665040e3ba804e81f721041f882071a2d038637380e081ef02bc57b40f1840e18e2076cb8311c903861338e1c81bb022408240d9880e346a06bc1490bf214ac353856681a30db402e40cd8a6230ca065c711014d03262fa811b030902f630580a28177290c15240ad8c0a14b42c240a988d213d2053c52f0c0a1612051cabd10c2196204fc6a70add0276247818e813318142ca85f10cb1025623b8187016e069a043c4011501021610d814e810332345b683a0802f17ec00b407f8b4e1bb4552805280fb184c07040778fa61a943e640758d960cdc039c243149d01c6118886f154101be2cf836d0e16112a02ec70f10ce289a02dc4cb0e560c6202cc85d15c1015e18288dc80a7050c6504051828205fa027c263164901361b48adf1ab101263b987fe80632c1c31a401d855219ac150401b8c22139200ccb7b0359005e3b486e7083a04ba00ac22f00231814138400f822e021a006c20f0c26021a005c0030b4e26d400089b90016003400789ef0022271403e801503c2005c4e4820103ce281c4e686050b3a196432880cb027e187c41080fd176e060c0be8a13013602d418e8107023a275c4f184650496067c46188c1147a23b46a4891905aa0f3c1c484ed0856128c253837705920ab447c401780fa169c08b803118c6281c0fa89cc802b000c2d389b5000226e40058011138a01f400789ef001a00544f985990a4609bc0a18567141a2d9c5c686a7141e274c330884507e60d0433e80d51392007423484611422278c30880c8802b000c2d389b5000226e40058011138a01f400789ef001a00544e98017079e) (ReplayFast.packedGroup 6 0x4d40838a0d13c603344e2858d068609f436289c907d607dc0dc88e319762e140af402d8cbe282c0028be5004a27cc29c80010b521b0402989d30292056407a89c5137a28342ee80c5126e317401683cf07de278c092813f020609944e4808313ad00b632f8a0b004a27cc360800100a6274c0ac89bd000a2f9429c80f5141a16a40a489c50bba0314663898f04be00d418e833d13ae02e438a8281005a284409389e2806b1b040028be50a7217740628935146a028c5098cc7116e1634034860503b200d40b589cd03c207dc41b8059139228442d880b702b5014e32f8a0b004a27cc36080010b5200145f2806b01f6283438580150196166c02980ad138a275c13d89bd013617741fb833503ae272447181f719762e140b2803b01bd03ee0028be50cbe282c13e802513e61b0429c80fb137a04344e285dd07ee0bb2086c02513e603ec4de858d0002197c505800517ca09f429c86c1046e284c42e85a90c0a14c408d822f02a217d43ba80590cb2278c4e6857707da0bc455a81e5139103ee000865f141600145f2827d004a27cc29c86c1046e284c42e85a90c0a014c2ce823105761c5432c8655138a275c2ea85b10c3e0fdc19b89cd038e09b40f189c881ef001432f85490b5216640468d3504b21a042d880f68153215c0a34053815e0832004c0050cbe152402985a8800f001432f85490b5214c408d81688003197c50589ef000a2f942d4865f0a9202a403f8007000227cc29c8531023606ec2c082690bf60b0412887690012198c4e98a071392284413e806b0d8a0804420810d141a038407d89e313ae0ccc68f410d908208042c4834102ee18d468f870312a2323466382a504a6155a003c65f141616a405480050cbe152403f80e30a621da4144802b004217cc09a860504de05444f9810d16f604e40958713000a2f944f789c9138a28344f189d7142201a40fc83e708c20cec41f8006821b16a4002865f0a9202a403f89f301c614c43b48289020e17cc09a860504de05445f280cd13de274c4e489c5141a278c0fc810d08c20466645819a81c71da4385859b052d0336034806b02f502a632f8a0b0a6216a400280a90002197c2a4811b02d2283c06682b717ca27cc36089ef140e26f442385d705dd033632f8a0b0152001400089ef000a197c2a485310b52046c0b489f30d822f944e98a0704fa01ac42385d7038a04a450685870b161c2c4de80890326046400989d713c6272419982011a3d02a6507865f1416038c4f785a90c0a001429889cf019a283438580cb0b360ab414e89d704f626f4508833913920a4405440cd800a2f942d4802513e61b0429c86050a62211406689bd068a01942c682631ac6046c0aa815119ea09cc508875704ce275a066c00517ca16a412f8531015e0adc0f780cd04d2041c4e489a11ac632ec2ee80690a1503b6057826881c7283c32f8a0b0b520094302800517ca14c4071870b0196166c156827b13de27cc4e789d313ae26f44e486c103ae322c0c540e38b520094302800517ca14c44f789f3139e274c50685390d8209f40358341108a0aa447188dd11ca29e462e8bad019a26f4062858d0bba03b46b1869502a21d5c11f40cd8b5202bc10680cd0dfa1c54508845b13ad012e0fe804a804b001432f85490b5214c4012802104e101ee1a1858d00f6038a17acc5d0fc908d603582f51142039c01f803d04690bd60358a2914861a4a025c4650142012a165cb410fc9094e129852105962352179c58b040a077a178c06b068606e40608a44838b162442181c4846f028c38e823713590bbe032858b02510bb61a1858d04690bae45b803580ca00d40b24263868a098a174c8390f790b9e38d873c834b1aec13e834300c60692088c1f1022103be077837c834b069434a80ec821b0fc408642e3818204cc55b41c58bae04a20d1c0c3038a04dc62441298252068a169c58f040a18d2148cafd0315057e073803b02bd001e00384f50baa247c2de8b9f020e066a003c4f5123e32ec5cf8167000e0672133c703101d03fe046859901fd0996133814282db0484112816c84c71774422816a847f0fcc3da41558a661dbc0aa423580d6349a0ddc7690bf616f20c9c265169104d6090813482e31b140d1416d8156056a07dcadd04ca06ea025c26309e90006000865f0a922f9402585a90a62197c50789ef140e282c4e2807f07ce0fc410389f313c6274c03485d901c20a1411f80fb141a26f437e863110920d1414889508097000432f854900962f9209cc25f0271012e2d485310cbe283c4f78a07141627143b4807f040e27cc03480fb03be1ae436286bd13a6283412f804a81f716a43b4865f141614c42c3858b0b1226f450680e115ba1c2c4f18689055a004c132825f0c2227244eb89d314220ccc362827d1082347a029c1710b5e014a003c09b1771000600387a50cbe198c5f280010a6216a46b189ef140e282c2ed820707ea211c7108951129e29d46468cc716962c14490816d0eae0b8c30089f30a721b0403482351a4a15640b3858b0a42041c4de892b0b7a0adc16986130c22274c4e48a110326042c07d825285c7197c50585a90a922f94164817113a62834361823280a72c7c02942c98a62197c12f86f1059103ae11180ea825f02dc097422d8c0a0ab41168749199108861f282aa804b052c2ca8b390049)))) (q (q (ReplayFast.packedGroup 6 0x169c5058a11140e27cc4e4884101ae07bc2348587141a18d437f81568083003c00185a7008208544f74041800617ec08d85a713e627bc0488bf2801f05f4001811b01c2169c29785fb058200145f280011422003c4de8089050e02bc1098af3005e27bc0a789e3047a09ac4e980dd0da201ac506858906821bfc0df400f81c2000c2d3811b0a5e17ec1608a1102fa162c0078215041627bc4e4884103b611a44a68c5d003b1f9c33687e8801f05f42c5800517ca0194070865b0006169c505811b0a5e17ec1608a1100a2053c50a89d30da2010433886ff0e0a28344eb8185003a238c583863503b607fc4f7800f1391007632d85a714160074027833f13c604fc4f7404184f217ec32d85a7141602ec5068add030a02cc00e833f065227bc02089dc830b209c4208a1305b627ba00ec2790b4e00741528197079e0f6411e89e305ba27ba059c5a711c623745838c5d03b61f944f78757016502ee41e83430e86203c4bb8675017505f6001811b01c2169c29785fb058200145f28a11140e1814077821704de06cc4de8051029e278c5068065142a274c12383d30d9216341a186ff092606fc41289ef00b2284a070c0e10005053e04781aa81df1674077411f82fa047c0c240ef8a5e046c04480af01de332401780a705c206ea054cb7b0151008e2cb852b01721c441b1807f0b0a1d3c59e85ab0d5a008c0a740c380c60ca40618c4e834b14ac002808d0349067e36a8067033d074643681ac82d31e2c42b853c810f0da404340e18b4e0004504409f811a03842cc809e822b181429781511616166c08d85a7000202dc11180f903520ad40c6865110b21de431281d1073e0452014c1690b2e2c7c3a585850d5a00a20f7c1690b2e035a0d0c53d055e0acc01781a10b621f220d6c793080a14f2049c005012606b2054c78b0151025e1a1883f08c60f940f880970221075e03485d902c9072606180610662163c07340098012273208fc40b02a50106436812880570dac56f808f02d20004002841f03920104015825b051e047c0a985a90bf62ff20e6c209067e0fc42ec8234838f095c12441c58b2e15bc2b48aa50d5a35643a7870f10e907063658247037f0f9441f8492837714bc05780010576167430280a702a21fbc38c40ab824202ac55a407983d601e40b241b998ba232a0dbc40b05890436085810c80eb0fac03a41b580d232c20d9c59b10d619620d6c5230b2a03da0d5c41f0309032620e80c8834b168407b41a18b6e16ec017414384b6050a0cfc3f7033d065624880f883271c8439d4181904a38aa0bdcbcf033105de09985d9034206f20b8c13700c20f8c0b240298052007c2b4416b867e13d2027c279009d05a60008660808f070401d81be808b18bc6ee89510ce6011a01bc5d700d618cc4a8894f191a331c58287bd0cea19cc1538045006e15620b3c6c710561ef20afc7590031055637f8759084d01de2c782d3036a20842ea8076828f348c169413f8eda02ce43680b2827b1db456e85fb052904e63b682dd0b621f4a09ac70f0c220b52095c70f05a901b6246806c82531c9c1ab8d5882471e2c429853501d9047e3c885a70bde34e40d987ce821b11ac14141058dbe14fa081c75d0301012e19c804a81f71b3c0d540f78b4e093a07ac12305b103be297822c81db1b6c0db40eb8a460972071c5ff01d503862cc8258801f184c00740cd832a0e3a028c40b00a103163ad82e8816710742fd8076816308ac61c40ad8682088203ec40d04aa11fc1ad82e500fa03bc28840a386921442041c83d0c6901fe39381cc80fb0e9c2dd83a480df048c304822701620afa029c0b3044a048c03e404f87a60a9a01ac08b035900b61208bdd004b02bc2cc808d0209006616587bc802f047c09f4001800200262d38002800f2bac39d4001800a2f94298865f0b5215240008a0b0032281c0038a0f0ed201fc4f98009138a005c506870b00de038409c89bd13c6274c2c5820507d61b140ef40178032281c2d480050cbe15240038a0f00fe27cc00489c50bb22f9403487691416000435e8589072e04a46638821107a254450886310e2610f40fd89c8801316a4002865f0a92001c507807f13e61da400c8a07141600045f285310236005c14385fb083a09440dd8a0d137a0b044e485810d7a16240328a1103fe09a441e86351786274c4a8894d13ae09f41a18c8d18ba013c15281b913c60e0c1c087e6800f0064503865f141600042d48531000a001c506870b001227cc36085d7004a271401689d304be2b7c14e813d0d1228444f187570b6620e41f78ddd055a162c4de402d800a2f9403485d714161b041fb802d05e626f2016c3f7053e282c0028be50b3e0ab40098611139228440fd88390c66253c53a8b4b160a00cc0b381650f7627340858131026e1dfc3c0817313c6279c509829b16b1009600c8a07000e283400489f30bae197c50586c10e1600042d4800517ca092c10f89d3137a01ac2c5812902e2208441c8cc7142225443b7843d039618c2003c019140e197c50585a9000a2f9429886bb000e27cc0e2806900d601946b189d301da26f2003c019140e210c32f8a0b000a15242d48be50592001c07b89d3138a26f42ed83f70b1e069200cc65f141600042d4800517ca14c4302802513e600b4507876900e200642f9828901c609bc0a889bd13a6) (q (ReplayFast.packedGroup 6 0x5b400689e304d628444eb83671712342c37f883d0ebe00942c389dd13e60c94364880e802b048429780af005e184c0d480f90002167404280a701fa0b7c38c81d30fe22262007c00301c2169c297800517ca046c0078a0f005627cc366801513de273c01a8a07108e175c02389bd011202bc017803703c207d410080091392184c0d881a900c628342c4804480c702bc04480010b3e09dc06e80fd04d60e740e783e8806f169c0028be5008e26f42eb88470d9a18cc01b894f13a62c141428b790eba278a023c5d7108e1b34032858b04123774339854c806b003c070865b0006169c505801513de273c507802b13e61b340028be5000203bc4de80351042211441d882f141a284450981150b36032c38782991392289c4eb89d30087062c18e8c8b00e500d62d380ef137a273c01589f3141e00d45068115019627244eb81fd0316119419c8bf0806b00145f285a701de26f4032852f0c0a05443ab86cd02360d142c6803513a6023c22689d70e021d0c40781a712fa25dc5088b9f170a35240a0818b0222278c4e48009049a117c06c8b7507160edc50a40358b4e03bc4de858d068a00145f280650c0a1b3408d8081133e0554508814113c6091c056849311c619bc3808a79170a275c2ab8111007e0024073821703fa06544e4401581c2003c00185a7141e00ac4f986cd0a5e00145f28035140e2c2c30280ef02a200540a489bd0eae28344e980650b1a0d0c021804710262842023c5a701de26f400a8a0d0292274c1a1858d000a2f94032852f0c0a05443ab86cd022605044e489e307da091c04082ab092623fc471866f14f22e142ab803f01ce01ec0c880cc8087169c07789bd002a28340a489d3068608bc0028be5104220dc4158cb91422284c30f8113028200244e489e3018207941f6824714dd00d6070800f0006169c507865b141600ac4f986cd000a2f942eb8035141a087c4de80650b16010c4108839105a28445098113026a1c944e489e3009a07fc4e9863107da091c4a88c8d198e0f0415340438bae1b3432d85a7141600145f2862f12a225346638c5d1ace19bc3398ddd0fca0f3c508813510ce278c0a283ed13a500d62eb86cd0b4e00145f288430b1218bc4a8894f129a252c6638b6d160a317455f8d6702aa19bc3398a1102123774089831d079e272402189d7067a0cdc19289bd13a6277404480af045602c401a8117026202fc00481e90379010e32d8a0b01ca2894020c9d319ee278a015c5a7141e046c297865b141600145f280d703de02442fc802b0b0e16642b985771aba28342de8a07137a08f44218757008227bc02189d7089a04b413089d31392278c031834303fe18d44a883ed0101010e42186c70e020cf43a1880f12fa284458381130396063a020ca0f10861b1c0028be5139e0d140ea8951191a2db4527874313a61c0422689d68057165406b400f8082003c00480030236038432d85a7141614bc2fd82c1000a2f94508804300d626f40448287015e03bc08f802f13de281c0f0823d0b12283456e802b13a61b4402386fd0e0a01fc4eb40478b4e16245068841012e267c4d08b07177a18cc023854f094212a405289e714261d5c0db406b8086000c2d3811b01c2196c505852f0bf60b0450880410b1a162c5068a070c0a0a24137805d0196038c3ab89e313de275c4e4846303161c1426840438006169c08d80e10cb6282c29785fb05822844020800f001200145f2806b0dfa199433786ff0e0a28344eb8add0196281c0c280b312a2252c6638abf00fe26f40f9804280ff02e400280890b3e0d9403f8a2e808701940608557008606f2035c0030b4e046c070865b141614bc2fd82c1142201040028be500d602ec4108185027a281c4f1860501de017406580e3036626f44f789d71392078403284630142093454440bb80d6000c2d3811b01c2196c505852f0bf60b045088041001e00240028be5012e267c4d08a6b160e02cc503860501de017406581b3137a27bc4eb81e100ca030419c80e681670024002863503c207cc08f80891379025e2fd865b0b4e282c3f287e90eae1d7c06a89e3139204fc23489ee80d7000c2d3811b01c2196c505852f0bf60b0450880410a96003c0048005141a1b2404b80b30176047c03581e10eae1d7c14485bd13c6281c2c08635005e254412d826116da274c67989d68177169c08d852f0bf60b04508800517ca017c044808f137a274c0608343101e1d0c3ab897d05122e1450381f301cd02ce2d38821107e20f44f78a07045e181432c40978b4e283408d852f0bf60b045088009000a2f942b985bd021e1d5c4f1806b00be022404789bd0b4a274c1a18097101e27bc4108825045e10740bf8a1302d2054c3c586a90d46131c1e2881705ae1452035c5a7023614bc2fd82c11422001408f81e100d620fc41e89ef045e281a035c5a7023614bc2fd82c11422203c3f289a1160e18d450380ef019226f41a289ee8083003c001811b01c2196c2d38a0b0a5e17ec1608005142227cc06b81ef0122161c2ca8573141a047c50382b1107a1bfc0f086350eae0bd44a6400f8006003c02080518b4e27cc07589bc8083000c08d85fb01c2196c2d38a0b0a5e0b04007804100a2053c0028be5142227cc4e980d703de024419f80630b0e283457986ff0382278a028c00301c2078410b820b0cb6) (ReplayFast.packedGroup 6 0x278c5088a130ebe1bfc412880f06860cc44e981c713b900d62d38035141e0a340178a110063268441e8030806b00145f285db1086063c4a8894f129a29ac5a58b0518ba07240b8815513ba279c50884c90692121c2888a2508020102010ccf713a5004e07080030b4e001c05c852f0042004c503802f141e0554508861102f100be2d3828d14221bfc41e87e90fca113c3ab875f13c6049413084110759008600185a7137a001c008800f138a26844ce8b07160a008450382d3031e20f4507828d1421008607080030b4e003c4e28007137a0044016802101721814053803500921bf438b8a0f14221b1c022834313a601f404989e313e60fbc2ee8126804300145f28061017214bc2d380010b1e163450389f30c0a004c05380f70be2024c024899f0e2e00844e98a0f191a16f436583430312067c3bc89e713ba11fc1fc84c5014500b62d389bd017214bc0028be50012034c17188cb18ba00b42c3858f0026281a016c00517ca0b8c4658c5d119e29ac03080b90cb6169c50581d919660c741a189dd13a60a2c12b807d00b6092414089e31426283c508875d0301004e30285a700921614507871702aa2842003c01101c2000c2d3800517ca003c4e289d7000e00240098a070c0a00e401689bd05c6076446585870b1a317402489f3141e02640aa8869142100b62d3800517ca05640d2807113a627cc50786cb07ee17741364013800e002400185a713ae0044070865b141600145f2800f138a14bc00a89bd002615cc01780ab139100562c7833d03b1004e004800517ca02bc00980150b1200b44f94015800a2f9409981bd11a629d40bb89f3013e17543184013817e031c080835513b9001e00185a713ae0044070865b141600145f2800f138a004c4e4802f000e281c0298843107a00545078a1113a61d94365806704860cdc02b89bd00a205cc2ec858913ba18c413a811c80af0cdc2c780a101d20af445383cf14ea01da029c5a7000a2f9402989bd0b1e018419e80a1028d014e38085a701b602bc0b989dd064a014c50780510d92162462b4053800a2f9436385db18ae18cc2c4895113e63234046819f1712274a003c0030b4e275c070800f138a00145f280110026272401787010a5e181401a80390092283c363804500a621a404c865513e6187c2c68a13137a05640b989d313ba067c390800680a7275c39a800114221c645e18585015e26f2024c5f307f9011630285a70d8e1d0c4ba8c5d02aa284443480990cb227cc2ea803680730cf419b89bd02b2274a01bc6c9000a2f9403485a70e862bb44bb89750ce62c1462e87e50f7a28441e783ef07ee278c0a189d2806b208432c8655157a187c507882b142500be07087010022000c2d3800517ca003c4e285870ae615d40178a070b3a16544de89f300c20cf405086c901d2227c4538a3d165606743a1844f08d611c441089e300922842017c0e10006169c2ba85730b0e1c04008800f0a5e189c017844f08d611c44f18a11024a1dcc2de87ff1042218c50786010d8e166462b833d137900be070865b0006169c50585750ae6161c3808011000a2f9400789c5005e274c365833718ae2084421883d141e284401c848313c6042c08c8074805f169c00a8635129a28f40ce819b0142042c4de802b850a278a00ac5a7108620c450780a91425004e2d389d70e021cd4297800517ca00043098121016e03e407a809502b6113c4f189eb059a284438c824d0ebe16143f58587133e26845358c8d11da2db4583807513a6004c0418a068027161c380859d0b2a26f44f98061067a091436480e713ba1cf405f84c9069e1c6c18b401181c2196c00185a7141600145f2800f138a00040f08011137a081410181f703d6281c4f789c90012181407a8121016e03e40d4818713c600340ad844f13d60b344eb8a11049a1c143af87eb133e32344768b6d048a27742648013141a1c6419e807504f6274c2c38595069e0a2c4f983130d920b9a009c4c90b3633641ab872703a60c5a008c1e101c2000c2d3800f138a14bc0578015141a167c00889c90c2604841b9801313ae1c3c508802f13de00ac55a402f8b4e02bc0f0859f04ee274c121800517ca019c1f882070666281c0b181a5141e27cc36685dd10761d641eb402b8b4e14bc2cf80130e1e2844057827713a6184c1b989d704861bf409080f9089e00145f2806702de014c0b9808d13c627744f983eb0ebe0c7c36882ab059e1faa008c5a7015e07842cf827713a6196c50581f903f6078c4f78a07001201c40688605002206940a680cb141e28442ea89f30c3e275c1fb84711426208c11d401581c2000c2d380af03c200145f2800f138a00544e481f903f6078c4f78a07001201c4302859d02b2029c507817313a61bf436389dd033e0cac46e88e518ba2cac0aa8a1110d2195430f8a131056064a00ac1e1001e000c2d389c50c26005400480ab03da27ba00ac0030242078407085a70c2603e422780af001e2714000801500be023404589f313a61b240158a070b3a029c017816d017a02744f78a0f13c60d042ee884501f500be37e87350b4e284438c800d00de27bc4f1883f0ebe091c02b80ac80571b2409085a7040e16244f7805302da00344f18a1113ae0fac12386ff107a0cdc249401582421cd405781e10a5e169c000802f002a281c10389ef00a6))) (q (ReplayFast.packedGroup 6 0x1c941d4812317421d344f983cf0b0e15dc0ef81a10da2274a009c8210006169c0038a0d01c2196c505800517ca14bc000859b0196275c00985f30be2283c4e789f30d9a20ec4178a11142606343878299016e02bc51389d31392010c4de40138006169c070865b1416001c50680cb13ae166c3028821002200145f2800f138a14bc327800d142220ec41484670e0a283c5098add04de03b43c580550e4a187c4f183cf063a1d2c004875f049a160c09987eb0342267c4d089d3191a2ef403382a1007a06f2006c0030b4e03840038a0d0196275c3028011001e2714297800517ca06343878027016e02bc0148025058216f44e489bd13e6278c50789cf0eae11840858061049a0b1a003c0030b4e14bc00389ef00322844308800d108a21245078a0704de2af400d89e2801b000c07085a700322844308800d137a001c4f787350022003c4e2852f002a278c0928773004a004c37e870113ae02e4130806d0b0a357432385610b49004e00180e10b4e14bc0028be5001e2714008800713de00344de801513c600645088125004a1dcc010834500c200ac50789cf0d8e00b4503814b13e6163400982ea805b163c62b402b8b4e00ba00cc0210006169c00389ef001a26f41a2801101c2003c4e286ff107e00ac00a89e3003200b4017c5f3154a281c4f9858f0d92315a016c83f0dfe283c4e786c702bd0066092883f0dfe14bc2d3810f0b7a283c4e787570d8e0062010c0030b4e001c4f7800d137a0d1400880e1000a2f9400789c50a5e175400d89e3024a00840128a110dfe00ac08785bd141e273c3ab86c70bb617740aa8c9f101e281c4f989a1089e11a422b858701ee2ef44e489eb003e0b8c1498187001100ae2d386050c26281c4e482d308d2055a012c61101e500862d38845107e283c1608a108037003c00185a7138a00145f2800d137a018400389ef0022038432d8a0b0a5e00544108845107e20cc5078a1114260b043b2878b020e04843e489c90d722dec230819b13a6230c1238c8d015900561f383450a5e169c0028be5002a13d40e1844f08be11442308a1113ae27ac4e4861101721c5c09081af0b0a061c2c381d9001100560028be500c2169c48e891f191a2c1c1698a07002627cc04989d30d9632d2009cb6d198e29ac364858d01ce1d0c01f866f0aad003600185a7000e27bc39a801101c2196c505800517ca003c4e2852f000202bc0068a070c0a16740d2858513e61bf403480130baa1774507826f13c60f9c00a882110c2284438c84630ebe327c18e832f0682277437189d2802b0f9c2ce865917de086c4e4800908c2042c09983be8027003c00185a7138a00145f280e10022001c4f7800d140e06944f980690b3a181429780130be609bc4f18015104219645f7821b13920024230810b0266066c58a8160802b000c2d3800713de003c4e280e1000a2f94008800d140e1814297801304de278c1f381a513e601a4057859d0b0a1bf400a89d70e2e2844231875f0fd6327c4d1832f068200cc4ee89d30012033c0c1401587ce167439a800105a20cec22f8719057202f4099821b0011004e2d3800d140e06944f986c9000a2f940348a0f139e211400989d7067600544f1828513a6090c03983d711c619cc65d8a791842156200ac33b108a117c4c98102801b036c297865b0b4e282c0028be5001a27cc028809f141e17543638e21129e08cc58289d3020600aa006c5a7000a2f9436485d90b12077c07883e70059001e00880e10006169c0028be5001e2714003800d137a08c410c8a070012005450780510bb216240bb8631007e254466381b4802b169c0028be50bb6210c3198a75006a00ca006c0e10006169c00689d70e02001c008800517ca003c4e2833d002a283c363801b140e163c4218c568037018410e82290012272417180c101422aa200ac52f0b4e00145f28015140e1814137821d0452278c00489c902160b8c050817a802b0cf403085a7002a163c004820f13920284074889f114e28f453a8199010618c40838a110baa0b02006c0070022038400185a7001e271400689bd0036283c1468a110dfe0084503858f006200ba010c0e10006169c0028be5001e2714297860504de087411489e3001227243af846f05c606e43f5401b817214bc2d3800517ca00845038605043a002409982e3119a232c5a58c5d02aa284438b88690b0a006c2ca877313e6278c2ee83ef00f1008605c800517ca063c2ed884312a2253c4a68a6b160a31740e4815513ba28441a48a250502278c12b8020801b169c05c800517ca036c11883610432281c0048133001a283c00985db108627cc31980ff129602fc593400d8b4e0a34028802f1422162401840078022038400185a7001e2714003800d06c200944f98013141e01c41468a07142217644bf8cf1005d004e36485a70bba004c50886ff106e1d6400c803587de0fdc016c9e3050a274a009c0b90a5e169c0028be50c221c5c05a858513c6161c2ce83ef03be281a006c0e10006169c00380b9002200145f2800f138a26f4030802d0026161c2b98035140e16544f986c90072283c2ee8037142221a400d87570b5e16ec3b98059001a278c50989c907de042c09d8166806f177436485a70dfe20dc3ac803700320d0c1f789d300fa278a01cc0e10cb6000c2d38a0b0a5e17cc137828d00b2) (q (ReplayFast.packedGroup 5 0x1dfc5098137096e08f461e40098b4e00145f28759002a281c2cd80cb002e275c4e4824308e21c143f5899f134232345de807314fa33a40de8335063e00244de817313b900562ed8839002900664108871140e176c00acddb0c65000600185a70026284400689ef000e2834008800f138a03841f58001140e00644368a0f0d9e005200cc00f0006169c4e283eb000a2f94033800d13de001c50680e10cb6282c00c86b90da21b3c09489f3141e27741518023035a014413a853713ae068c50a40198006169c0008a0701c2091c00789c507d600145f280670026284400689ef000e2834008865b141600545078add025206b44ee8a1504ea04dc02788e31976075c4f98051054614dc06140158bb620e43198b45018900060708247001e000c2d389c507d6004c508875f06fe00145f28067001a27bc0038a0d0022196c505852f0002181402e80cb141e1de44eb86cf08da1c143f5899f134226746468cbb1a9229f41c78165020e0b0a009c0030b4e00344f78007141a004400789c501c2196c505800517ca14bc30880d102561c3c43389bd13c600a403089f3002600544e986d1048e0064503805d019604bc50789d713921d742ee810c8033162c0ef401590ce1c3c32d85a7141604141b784d7141e281c2c386cd03bd004e1e783eb028a274a006c0030b4e001c5068011001e2714070865b141614bc0028be5002600542cd80cb13ae0064508818d10ca1c3c00680b7015e289c2ea85f3139226f418e89cf08ca018415c803b0095006600185a701c2196c5058007141a005406589d70026004400789c508ce00744d189210032283c4e78d1713a6024c4f985dd047500662d380cb13ae119c302852f10d609bc4f183e709ea345c19089d302ea277200ac0130006169c0038a0d0022003c4e280e10a5e281c00a8a110032006c00e89a113462c1c49086330c6a17542ec858713e6014437a89d307e205aa00dc4e30a5e169c227846908ce006c4e489d70c26048407c8711055a08e200dc5a7089e11a422b8463139227ac4f18613016e061c1494019941e273c2ed87591c42253c4a68b0518ba08443f240158006169c50384e3000e2834008800f138a038432d8a0b000a2f9429786110e1e0ab44de8061002a217c4268a0f139e176c710804712a2253c4f98a6b16961b742cb81650b0a00ec04d801f01be0c740e240158006169c070865b141618440038a0d0a5e1c3c15689bd002600145f2800f138a00a44f985d90b1607744ee817513a61b440e640138006169c0038a0d0022003c4e280e10cb6282c0028be50a5e20840098a07108e210441a8a0f1422284c56e870f0f16) (ReplayFast.packedGroup 3 0x5800f01c2196c00185a7141600145f289c50022001c506800d13de004c508800113a6041456f8087141e28543ac813707c60024410887110b600645038a130cca0b2c0f34009809a05d438d872513ba284c13f8823096e1e0c48488088003000c2d3800d13de001c506800f138a038432d8a0b00020fdc1ef8a0f13ce2b740e840018006169c00089e30026284400689ef000e2834008800f138a038400a8a0f0d9e002200ac0030b4e00044f18125000a2f9400789c500ce00344f78007141a038432d8a0b15ba21b420881ad0eda04a40ae87cb0246285409c89dd13ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47539 : (runProg 6 (evenMask 217) (s47539,get4 s47539 0) p47539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1842 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1912 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3931 := (m.shareC 16 0 44 0 (by decide))
  have Z3943 := (m.shareC 44 0 52 0 (by decide))
  have Z3947 := (m.shareC 44 0 56 0 (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4670 := (m.outerC [7, 38, 41] (by decide))
  have Z4671 := (m.outerC [7, 38, 42] (by decide))
  have Z4763 := (m.outerC [11, 19, 41] (by decide))
  have Z4764 := (m.outerC [11, 19, 42] (by decide))
  have Z4880 := (m.outerC [11, 38, 41] (by decide))
  have Z4881 := (m.outerC [11, 38, 42] (by decide))
  have Z5070 := (m.outerC [13, 38, 41] (by decide))
  have Z5071 := (m.outerC [13, 38, 42] (by decide))
  have Z5241 := (m.outerC [14, 38, 41] (by decide))
  have Z5242 := (m.outerC [14, 38, 42] (by decide))
  have Z5324 := (m.outerC [19, 25, 38] (by decide))
  have Z5394 := (m.outerC [19, 38, 41] (by decide))
  have Z5395 := (m.outerC [19, 38, 42] (by decide))
  have Z5530 := (m.outerC [21, 38, 41] (by decide))
  have Z5531 := (m.outerC [21, 38, 42] (by decide))
  have Z5535 := (m.outerC [21, 38, 55] (by decide))
  have Z5650 := (m.outerC [22, 38, 41] (by decide))
  have Z5651 := (m.outerC [22, 38, 42] (by decide))
  have Z5655 := (m.outerC [22, 38, 55] (by decide))
  have Z5755 := (m.outerC [25, 38, 41] (by decide))
  have Z5756 := (m.outerC [25, 38, 42] (by decide))
  have Z5846 := (m.outerC [26, 38, 41] (by decide))
  have Z5847 := (m.outerC [26, 38, 42] (by decide))
  have Z5924 := (m.outerC [28, 38, 41] (by decide))
  have Z5925 := (m.outerC [28, 38, 42] (by decide))
  have Z5990 := (m.outerC [31, 38, 41] (by decide))
  have Z5991 := (m.outerC [31, 38, 42] (by decide))
  have Z6045 := (m.outerC [35, 38, 41] (by decide))
  have Z6046 := (m.outerC [35, 38, 42] (by decide))
  have Z6050 := (m.outerC [35, 38, 55] (by decide))
  have Z6135 := (m.outerC [38, 41, 42] (by decide))
  have Z6136 := (m.outerC [38, 41, 47] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6139 := (m.outerC [38, 41, 55] (by decide))
  have Z6140 := (m.outerC [38, 41, 59] (by decide))
  have Z6141 := (m.outerC [38, 41, 61] (by decide))
  have Z6142 := (m.outerC [38, 41, 62] (by decide))
  have Z6143 := (m.outerC [38, 42, 47] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  have Z6147 := (m.outerC [38, 42, 59] (by decide))
  have Z6148 := (m.outerC [38, 42, 61] (by decide))
  have Z6149 := (m.outerC [38, 42, 62] (by decide))
  have Z6152 := (m.outerC [38, 47, 55] (by decide))
  intro h9 h45 h73 h81 h102 h109 h117 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u38 := (R u45 (R u37 Z1894 37) 45)
  have u39 := (R u45 (R u37 Z1898 37) 45)
  have u103 := (R u102 (R u101 Z1908 101) 102)
  have u69 := (R u102 (R u101 Z1912 101) 102)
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
  have u17 := (R u45 Z3931 45)
  have u53 := (R u45 Z3943 45)
  have u57 := (R u45 Z3947 45)
  have good : Claims4 f s47539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,(R (R (R Z6140 u39 39) u42 42) u103 103),Z793,Z793⟩,Z1444,Z2274⟩,⟨⟨Z174,Z3332,Z174,Z174⟩,Z954,Z1557,(R u113 Z2552 113)⟩,⟨⟨Z403,Z3572,Z403,Z403⟩,Z1171,Z1663,Z2747⟩,⟨⟨Z615,Z3842,Z615,Z615⟩,Z1318,(R u102 (R u101 Z1959 101) 102),Z3004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,(R u65 Z63 65),(R u65 Z63 65)⟩,Z815,Z1460,Z2427⟩,⟨⟨Z261,Z3394,Z261,Z261⟩,Z1010,Z1578,Z2600⟩,⟨⟨Z503,Z3619,Z503,Z503⟩,Z1203,(R (R (R Z1756 u33 33) u38 38) u42 42),Z2796⟩,⟨⟨Z704,Z3878,Z704,Z704⟩,Z1347,Z2074,(R Z3049 u121 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3280,(R u1 Z102 1),(R u1 Z102 1)⟩,Z895,Z1506,Z2473⟩,⟨⟨Z305,Z3454,Z305,Z305⟩,Z1040,Z1601,Z2636⟩,⟨⟨Z544,Z3689,Z544,Z544⟩,Z1219,Z1820,Z2865⟩,⟨⟨(R (R Z748 u13 13) u47 47),(R Z4764 u43 43),(R (R Z748 u13 13) u47 47),(R (R Z748 u13 13) u47 47)⟩,Z1385,(R u105 Z2198 105),Z3087⟩⟩,⟨⟨⟨Z146,Z3302,Z146,Z146⟩,Z926,Z1531,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨⟨Z375,Z3512,Z375,Z375⟩,Z1134,Z1622,Z2662⟩,⟨⟨Z587,Z3782,Z587,Z587⟩,Z1241,Z1881,(R (R Z2967 u42 42) u57 57)⟩,⟨⟨Z777,(R (R (R Z5755 u39 39) u42 42) u103 103),Z777,Z777⟩,Z1422,(R (R Z2245 u42 42) u43 43),Z3173⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3235 u47 47) u61 61),Z35,Z35⟩,⟨Z797,(R (R (R Z6144 u39 39) u43 43) u103 103),Z797,Z797⟩,Z1448,Z2368⟩,⟨⟨Z178,Z3336,Z178,Z178⟩,Z968,Z1561,Z2574⟩,⟨⟨Z470,Z3579,Z470,Z470⟩,Z1183,Z1668,(R (R Z2759 u38 38) u53 53)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3859,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1328,Z2047,(R (R Z3025 u43 43) u57 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3268,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1465,Z2452⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3417,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1014,Z1582,(R u113 Z2605 113)⟩,⟨⟨(R Z507 u73 73),Z3639,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1207,Z1771,Z2822⟩,⟨⟨Z719,Z3882,Z719,Z719⟩,Z1357,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3056⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3284,(R u65 Z115 65),(R u65 Z115 65)⟩,Z899,Z1510,Z2479⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3460,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R (R (R Z1068 u5 5) u17 17) u53 53),Z1606,Z2640⟩,⟨⟨Z548,Z3756,Z548,Z548⟩,Z1229,(R (R Z1836 u97 97) u103 103),Z2881⟩,⟨⟨Z754,(R (R (R Z5071 u39 39) u43 43) u103 103),Z754,Z754⟩,Z1410,(R u105 Z2208 105),Z3099⟩⟩,⟨⟨⟨Z150,Z3306,Z150,Z150⟩,(R Z930 u81 81),Z1535,(R u49 Z2525 49)⟩,⟨⟨Z379,Z3528,Z379,Z379⟩,Z1145,Z1638,Z2666⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,Z1245,Z1886,Z2986⟩,⟨⟨Z781,(R (R (R Z5924 u39 39) u42 42) u103 103),Z781,Z781⟩,Z1426,Z2256,(R (R Z3182 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z807,(R (R (R Z6148 u39 39) u43 43) u103 103),Z807,Z807⟩,Z1452,(R u102 Z2372 102)⟩,⟨⟨Z182,Z3341,Z182,Z182⟩,Z972,Z1565,(R u49 Z2578 49)⟩,⟨⟨(R (R Z484 u9 9) u42 42),Z3595,(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,Z1195,Z1672,(R u102 Z2776 102)⟩,⟨⟨Z682,Z3863,Z682,Z682⟩,Z1334,(R (R Z2051 u38 38) u39 39),Z3033⟩⟩,⟨⟨⟨Z88,Z3272,Z88,Z88⟩,Z823,(R (R Z1490 u13 13) u61 61),(R (R Z2457 u46 46) u47 47)⟩,⟨⟨Z287,Z3432,Z287,Z287⟩,Z1029,Z1587,(R u113 Z2615 113)⟩,⟨⟨Z512,Z3647,Z512,Z512⟩,Z1211,(R u102 Z1776 102),(R (R Z2837 u103 103) u117 117)⟩,⟨⟨Z723,Z3886,Z723,Z723⟩,Z1365,(R u105 Z2147 105),Z3071⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3294,(R u65 Z125 65),(R u65 Z125 65)⟩,Z903,Z1520,Z2483⟩,⟨⟨Z343,Z3465,Z343,Z343⟩,Z1095,Z1610,Z2644⟩,⟨⟨Z558,Z3761,Z558,Z558⟩,Z1233,Z1854,Z2890⟩,⟨⟨Z763,(R (R (R Z5394 u39 39) u42 42) u103 103),Z763,Z763⟩,Z1414,(R u105 Z2212 105),Z3103⟩⟩,⟨⟨⟨Z154,Z3310,Z154,Z154⟩,Z936,Z1539,(R u49 Z2529 49)⟩,⟨⟨Z389,Z3536,Z389,Z389⟩,Z1153,Z1649,Z2670⟩,⟨⟨Z603,Z3823,Z603,Z603⟩,Z1250,(R u102 (R u101 Z1951 101) 102),Z2990⟩,⟨⟨Z785,(R (R (R Z6045 u39 39) u42 42) u103 103),Z785,Z785⟩,Z1430,Z2260,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3260,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1456,(R Z2378 u109 109)⟩,⟨⟨Z193,Z3376,Z193,Z193⟩,Z982,Z1574,(R u49 Z2588 49)⟩,⟨⟨Z499,Z3615,Z499,Z499⟩,Z1199,Z1676,(R Z2782 u117 117)⟩,⟨⟨(R (R Z693 u13 13) u46 46),Z3874,(R (R Z693 u13 13) u46 46),(R (R Z693 u13 13) u46 46)⟩,Z1342,(R u102 Z2069 102),Z3043⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3276,(R u1 Z92 1),(R u1 Z92 1)⟩,Z828,Z1499,(R Z2461 u46 46)⟩,⟨⟨(R u102 Z292 102),Z3437,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1036,Z1591,Z2628⟩,⟨⟨Z529,Z3654,Z529,Z529⟩,Z1215,Z1794,Z2861⟩,⟨⟨Z741,(R (R (R Z4440 u39 39) u43 43) u103 103),Z741,Z741⟩,Z1377,(R u105 Z2152 105),Z3076⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3298,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,Z1526,Z2487⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3506,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1118,Z1615,Z2648⟩,⟨⟨Z575,Z3765,Z575,Z575⟩,Z1237,Z1861,Z2957⟩,⟨⟨Z773,(R (R Z5535 u39 39) u103 103),Z773,Z773⟩,Z1418,Z2241,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z159,Z3317,Z159,Z159⟩,Z944,Z1549,Z2548⟩,⟨⟨Z398,Z3559,Z398,Z398⟩,Z1165,Z1656,Z2679⟩,⟨⟨Z611,Z3829,Z611,Z611⟩,Z1281,(R u102 (R u101 Z1955 101) 102),(R Z2994 u121 121)⟩,⟨⟨Z789,(R (R (R Z6136 u39 39) u42 42) u103 103),Z789,Z789⟩,Z1440,Z2264,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3229,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z794,(R (R (R Z6141 u39 39) u42 42) u103 103),Z794,Z794⟩,Z1445,Z2275⟩,⟨⟨Z175,Z3333,Z175,Z175⟩,Z956,Z1558,(R u113 Z2553 113)⟩,⟨⟨Z404,Z3575,Z404,Z404⟩,Z1172,Z1664,Z2749⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,Z1322,(R u102 (R u101 Z1960 101) 102),Z3006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3265,(R u65 Z64 65),(R u65 Z64 65)⟩,Z816,Z1461,(R (R Z2432 u103 103) u109 109)⟩,⟨⟨Z264,Z3395,Z264,Z264⟩,Z1011,Z1579,(R u113 Z2602 113)⟩,⟨⟨Z504,Z3620,Z504,Z504⟩,Z1204,(R u102 Z1768 102),Z2805⟩,⟨⟨Z708,Z3879,Z708,Z708⟩,Z1353,Z2076,(R Z3051 u121 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3281,(R u1 Z103 1),(R u1 Z103 1)⟩,Z896,Z1507,Z2474⟩,⟨⟨Z306,Z3455,Z306,Z306⟩,Z1041,Z1603,Z2637⟩,⟨⟨Z545,Z3691,Z545,Z545⟩,Z1220,Z1830,Z2866⟩,⟨⟨(R Z749 u47 47),(R (R (R Z4880 u39 39) u42 42) u103 103),(R Z749 u47 47),(R Z749 u47 47)⟩,Z1407,(R u105 Z2199 105),Z3089⟩⟩,⟨⟨⟨Z147,Z3303,Z147,Z147⟩,Z927,Z1532,Z2522⟩,⟨⟨Z376,Z3514,Z376,Z376⟩,Z1136,Z1625,Z2663⟩,⟨⟨Z589,Z3783,Z589,Z589⟩,Z1242,Z1882,Z2983⟩,⟨⟨Z778,(R (R (R Z5756 u39 39) u43 43) u103 103),Z778,Z778⟩,Z1423,(R (R Z2246 u42 42) u43 43),Z3176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3237 u47 47) u61 61),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z804,(R (R (R Z6145 u39 39) u43 43) u103 103),Z804,Z804⟩,Z1449,(R u102 Z2369 102)⟩,⟨⟨Z179,Z3337,Z179,Z179⟩,Z969,Z1562,Z2575⟩,⟨⟨Z471,Z3589,Z471,Z471⟩,Z1184,Z1669,(R u102 Z2772 102)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3860,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1329,Z2048,Z3030⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3269,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,Z1477,Z2454⟩,⟨⟨Z284,Z3422,Z284,Z284⟩,Z1015,Z1584,(R u113 Z2612 113)⟩,⟨⟨(R Z508 u73 73),Z3641,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1208,Z1772,Z2831⟩,⟨⟨Z720,Z3883,Z720,Z720⟩,Z1358,(R u105 Z2144 105),Z3060⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3291,(R u65 Z116 65),(R u65 Z116 65)⟩,Z900,Z1511,Z2480⟩,⟨⟨Z331,Z3462,Z331,Z331⟩,Z1070,Z1607,Z2641⟩,⟨⟨Z555,Z3758,Z555,Z555⟩,Z1230,Z1837,Z2887⟩,⟨⟨Z758,(R (R (R Z5241 u39 39) u42 42) u103 103),Z758,Z758⟩,Z1411,(R u105 Z2209 105),Z3100⟩⟩,⟨⟨⟨Z151,Z3307,Z151,Z151⟩,(R Z931 u81 81),Z1536,(R u49 Z2526 49)⟩,⟨⟨Z385,Z3530,Z385,Z385⟩,Z1146,Z1646,Z2667⟩,⟨⟨Z597,Z3789,Z597,Z597⟩,Z1246,Z1887,Z2987⟩,⟨⟨Z782,(R (R (R Z5925 u39 39) u43 43) u103 103),Z782,Z782⟩,Z1427,Z2257,(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,(R (R (R Z6149 u39 39) u43 43) u103 103),Z808,Z808⟩,Z1453,(R u102 Z2373 102)⟩,⟨⟨Z183,Z3345,Z183,Z183⟩,Z979,Z1568,(R u49 Z2579 49)⟩,⟨⟨Z496,Z3596,Z496,Z496⟩,Z1196,Z1673,(R u102 Z2777 102)⟩,⟨⟨Z683,Z3864,Z683,Z683⟩,Z1335,(R (R Z2054 u38 38) u39 39),Z3034⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3273,(R u1 Z89 1),(R u1 Z89 1)⟩,Z824,(R (R Z1492 u13 13) u61 61),(R (R Z2458 u46 46) u47 47)⟩,⟨⟨(R u102 Z288 102),Z3433,(R u102 Z288 102),(R u102 Z288 102)⟩,Z1032,Z1588,(R u113 Z2616 113)⟩,⟨⟨Z517,Z3651,Z517,Z517⟩,Z1212,Z1777,(R (R Z2839 u103 103) u117 117)⟩,⟨⟨Z724,(R (R (R Z4186 u39 39) u42 42) u103 103),Z724,Z724⟩,Z1366,(R u105 Z2149 105),Z3073⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3295,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z908 u17 17),Z1521,Z2484⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3467,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,Z1112,Z1611,Z2645⟩,⟨⟨(R Z564 u73 73),Z3762,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1234,Z1858,Z2891⟩,⟨⟨Z765,(R (R (R Z5395 u39 39) u43 43) u103 103),Z765,Z765⟩,Z1415,Z2221,Z3104⟩⟩,⟨⟨⟨Z155,Z3312,Z155,Z155⟩,Z941,Z1546,(R u49 Z2530 49)⟩,⟨⟨Z393,Z3538,Z393,Z393⟩,Z1154,Z1650,Z2671⟩,⟨⟨Z607,Z3826,Z607,Z607⟩,Z1254,(R u102 (R u101 Z1952 101) 102),Z2991⟩,⟨⟨Z786,(R (R (R Z6046 u39 39) u43 43) u103 103),Z786,Z786⟩,Z1431,Z2261,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3261,(R u1 Z45 1),(R u1 Z45 1)⟩,Z812,Z1457,Z2414⟩,⟨⟨Z247,Z3386,Z247,Z247⟩,(R Z985 u81 81),Z1575,(R u49 Z2589 49)⟩,⟨⟨Z500,Z3616,Z500,Z500⟩,Z1200,Z1677,Z2787⟩,⟨⟨(R (R Z694 u13 13) u46 46),Z3875,(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,Z1343,(R u102 Z2070 102),Z3044⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3277,(R u1 Z99 1),(R u1 Z99 1)⟩,Z829,Z1500,Z2465⟩,⟨⟨(R u102 Z293 102),Z3439,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1037,Z1592,Z2633⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z3656,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,Z1216,(R (R (R Z1810 u33 33) u39 39) u43 43),Z2862⟩,⟨⟨(R Z745 u13 13),(R (R (R Z4670 u39 39) u42 42) u103 103),(R Z745 u13 13),(R Z745 u13 13)⟩,Z1379,(R u105 Z2153 105),Z3077⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3299,(R u65 Z130 65),(R u65 Z130 65)⟩,Z923,Z1528,(R u49 Z2490 49)⟩,⟨⟨Z353,Z3508,Z353,Z353⟩,Z1121,Z1616,Z2659⟩,⟨⟨Z578,Z3776,Z578,Z578⟩,Z1238,Z1862,Z2959⟩,⟨⟨Z774,(R (R (R Z5650 u39 39) u42 42) u103 103),Z774,Z774⟩,Z1419,Z2242,Z3158⟩⟩,⟨⟨⟨Z160,Z3328,Z160,Z160⟩,Z945,Z1551,(R u113 Z2549 113)⟩,⟨⟨Z400,Z3564,Z400,Z400⟩,Z1167,Z1660,Z2680⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u102 (R u101 Z1956 101) 102),(R Z2996 u121 121)⟩,⟨⟨Z790,(R (R (R Z6137 u39 39) u42 42) u103 103),Z790,Z790⟩,Z1441,Z2265,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3232 u47 47) u61 61),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,(R (R (R Z6142 u39 39) u42 42) u103 103),Z795,Z795⟩,Z1446,(R u102 Z2366 102)⟩,⟨⟨Z176,Z3334,Z176,Z176⟩,(R Z962 u17 17),Z1559,(R u113 Z2555 113)⟩,⟨⟨Z405,Z3577,Z405,Z405⟩,Z1173,Z1665,Z2752⟩,⟨⟨Z617,Z3855,Z617,Z617⟩,Z1324,(R u102 Z1976 102),Z3008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3266,(R u65 Z65 65),(R u65 Z65 65)⟩,Z817,Z1463,(R (R Z2434 u103 103) u109 109)⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z3397,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1012,Z1580,(R u113 Z2603 113)⟩,⟨⟨Z505,Z3635,Z505,Z505⟩,Z1205,(R u102 Z1769 102),Z2818⟩,⟨⟨Z713,Z3880,Z713,Z713⟩,Z1354,(R Z2081 u103 103),Z3052⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3282,(R u1 Z104 1),(R u1 Z104 1)⟩,Z897,Z1508,Z2477⟩,⟨⟨Z308,Z3456,Z308,Z308⟩,Z1042,Z1604,Z2638⟩,⟨⟨Z546,Z3725,Z546,Z546⟩,Z1221,(R (R Z1831 u97 97) u103 103),Z2871⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R (R Z4881 u39 39) u43 43) u103 103),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z1408,(R u105 Z2200 105),Z3091⟩⟩,⟨⟨⟨Z148,Z3304,Z148,Z148⟩,Z928,Z1533,(R u49 Z2523 49)⟩,⟨⟨Z377,Z3515,Z377,Z377⟩,Z1142,Z1626,Z2664⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,Z1243,Z1884,Z2984⟩,⟨⟨Z779,(R (R (R Z5846 u39 39) u42 42) u103 103),Z779,Z779⟩,Z1424,Z2254,(R (R Z3179 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3242,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z805,(R (R (R Z6146 u39 39) u43 43) u103 103),Z805,Z805⟩,Z1450,(R u102 Z2370 102)⟩,⟨⟨Z180,Z3339,Z180,Z180⟩,Z970,Z1563,(R u49 Z2576 49)⟩,⟨⟨Z473,Z3591,Z473,Z473⟩,Z1187,Z1670,Z2773⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3861,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1331,Z2049,Z3031⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3270,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,(R Z1487 u13 13),Z2455⟩,⟨⟨Z285,Z3427,Z285,Z285⟩,Z1020,Z1585,(R u113 Z2613 113)⟩,⟨⟨(R Z509 u73 73),Z3642,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1209,(R u102 Z1774 102),(R (R Z2834 u103 103) u117 117)⟩,⟨⟨Z721,Z3884,Z721,Z721⟩,Z1359,(R u105 Z2145 105),Z3061⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3292,(R u65 Z117 65),(R u65 Z117 65)⟩,Z901,Z1512,Z2481⟩,⟨⟨Z332,Z3463,Z332,Z332⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1608,Z2642⟩,⟨⟨Z556,Z3759,Z556,Z556⟩,Z1231,Z1842,Z2888⟩,⟨⟨Z760,(R (R (R Z5242 u39 39) u43 43) u103 103),Z760,Z760⟩,Z1412,(R u105 Z2210 105),Z3101⟩⟩,⟨⟨⟨Z152,Z3308,Z152,Z152⟩,(R Z933 u81 81),Z1537,(R u49 Z2527 49)⟩,⟨⟨Z387,Z3531,Z387,Z387⟩,Z1147,Z1647,Z2668⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,Z1247,Z1888,Z2988⟩,⟨⟨Z783,(R (R (R Z5990 u39 39) u42 42) u103 103),Z783,Z783⟩,Z1428,Z2258,(R Z3184 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3258,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,(R (R Z6152 u39 39) u103 103),Z809,Z809⟩,Z1454,Z2374⟩,⟨⟨Z184,Z3347,Z184,Z184⟩,Z980,Z1572,(R u49 Z2586 49)⟩,⟨⟨Z497,Z3613,Z497,Z497⟩,Z1197,Z1674,(R u102 Z2779 102)⟩,⟨⟨Z685,Z3866,Z685,Z685⟩,Z1338,(R u102 Z2067 102),Z3035⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3274,(R u1 Z90 1),(R u1 Z90 1)⟩,Z826,Z1497,(R (R Z2459 u46 46) u47 47)⟩,⟨⟨(R u102 Z289 102),Z3434,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1033,Z1589,(R u113 Z2617 113)⟩,⟨⟨Z518,Z3652,Z518,Z518⟩,Z1213,(R Z1781 u97 97),Z2840⟩,⟨⟨Z730,(R (R (R Z4187 u39 39) u43 43) u103 103),Z730,Z730⟩,Z1368,(R u105 Z2150 105),Z3074⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3296,(R u65 Z127 65),(R u65 Z127 65)⟩,Z920,Z1522,Z2485⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3495,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1116,Z1612,Z2646⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,Z1235,Z1859,Z2892⟩,⟨⟨Z771,(R (R (R Z5530 u39 39) u42 42) u103 103),Z771,Z771⟩,Z1416,Z2223,Z3135⟩⟩,⟨⟨⟨Z156,Z3313,Z156,Z156⟩,Z942,Z1547,(R u49 Z2531 49)⟩,⟨⟨Z396,Z3539,Z396,Z396⟩,Z1160,Z1651,Z2673⟩,⟨⟨Z608,Z3827,Z608,Z608⟩,Z1255,(R u102 (R u101 Z1953 101) 102),Z2992⟩,⟨⟨Z787,(R (R Z6050 u39 39) u103 103),Z787,Z787⟩,Z1432,Z2262,Z3205⟩⟩⟩,⟨⟨⟨⟨Z61,Z3262,Z61,Z61⟩,Z813,Z1458,Z2415⟩,⟨⟨Z258,Z3392,Z258,Z258⟩,(R Z988 u81 81),Z1576,(R u49 Z2590 49)⟩,⟨⟨Z501,Z3617,Z501,Z501⟩,Z1201,Z1731,Z2792⟩,⟨⟨(R (R Z695 u13 13) u46 46),Z3876,(R (R Z695 u13 13) u46 46),(R (R Z695 u13 13) u46 46)⟩,Z1344,(R u102 Z2071 102),Z3045⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3278,(R u1 Z100 1),(R u1 Z100 1)⟩,Z883,Z1502,Z2470⟩,⟨⟨(R Z294 u69 69),Z3451,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1038,Z1599,Z2634⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z3658,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,Z1217,Z1818,Z2863⟩,⟨⟨(R (R Z746 u13 13) u47 47),(R (R (R Z4671 u39 39) u43 43) u103 103),(R (R Z746 u13 13) u47 47),(R (R Z746 u13 13) u47 47)⟩,Z1380,Z2169,Z3078⟩⟩,⟨⟨⟨Z139,Z3300,Z139,Z139⟩,Z924,Z1529,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57)⟩,⟨⟨Z367,Z3509,Z367,Z367⟩,Z1124,Z1617,Z2660⟩,⟨⟨Z584,Z3778,Z584,Z584⟩,Z1239,Z1863,Z2961⟩,⟨⟨Z775,(R (R (R Z5651 u39 39) u43 43) u103 103),Z775,Z775⟩,Z1420,Z2243,Z3169⟩⟩,⟨⟨⟨Z172,Z3330,Z172,Z172⟩,Z946,Z1555,(R u113 Z2550 113)⟩,⟨⟨Z401,Z3566,Z401,Z401⟩,Z1169,Z1661,Z2734⟩,⟨⟨Z613,Z3831,Z613,Z613⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u102 (R u101 Z1957 101) 102),(R Z2997 u121 121)⟩,⟨⟨Z791,(R (R (R Z6138 u39 39) u42 42) u103 103),Z791,Z791⟩,Z1442,Z2267,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R Z3234 u47 47) u61 61),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z796,(R (R (R Z6143 u39 39) u43 43) u103 103),Z796,Z796⟩,Z1447,Z2367⟩,⟨⟨Z177,Z3335,Z177,Z177⟩,Z967,Z1560,(R u113 Z2557 113)⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,Z1182,Z1666,(R (R Z2757 u38 38) u53 53)⟩,⟨⟨Z647,Z3858,Z647,Z647⟩,Z1326,Z2030,Z3017⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3267,(R u65 Z66 65),(R u65 Z66 65)⟩,Z818,Z1464,Z2435⟩,⟨⟨(R (R Z271 u5 5) u38 38),Z3399,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,Z1013,Z1581,(R u113 Z2604 113)⟩,⟨⟨(R Z506 u73 73),Z3637,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1206,(R u102 Z1770 102),Z2820⟩,⟨⟨Z718,Z3881,Z718,Z718⟩,Z1355,(R u105 Z2101 105),Z3055⟩⟩,⟨⟨⟨Z113,Z3283,Z113,Z113⟩,Z898,Z1509,Z2478⟩,⟨⟨Z317,Z3458,Z317,Z317⟩,Z1044,Z1605,Z2639⟩,⟨⟨Z547,Z3727,Z547,Z547⟩,Z1228,(R (R Z1833 u97 97) u103 103),Z2876⟩,⟨⟨Z752,(R (R (R Z5070 u39 39) u42 42) u103 103),Z752,Z752⟩,Z1409,(R u105 Z2207 105),Z3097⟩⟩,⟨⟨⟨Z149,Z3305,Z149,Z149⟩,Z929,Z1534,(R u49 Z2524 49)⟩,⟨⟨Z378,Z3522,Z378,Z378⟩,Z1144,Z1627,Z2665⟩,⟨⟨Z591,Z3786,Z591,Z591⟩,Z1244,Z1885,Z2985⟩,⟨⟨Z780,(R (R (R Z5847 u39 39) u43 43) u103 103),Z780,Z780⟩,Z1425,Z2255,(R (R Z3181 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3244,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z806,(R (R (R Z6147 u39 39) u43 43) u103 103),Z806,Z806⟩,Z1451,Z2371⟩,⟨⟨Z181,Z3340,Z181,Z181⟩,Z971,Z1564,(R u49 Z2577 49)⟩,⟨⟨Z476,Z3593,Z476,Z476⟩,Z1190,Z1671,(R u102 Z2774 102)⟩,⟨⟨Z671,Z3862,Z671,Z671⟩,Z1333,Z2050,Z3032⟩⟩,⟨⟨⟨Z87,Z3271,Z87,Z87⟩,Z822,(R (R Z1489 u13 13) u61 61),(R (R Z2456 u46 46) u47 47)⟩,⟨⟨(R u102 Z286 102),Z3430,(R u102 Z286 102),(R u102 Z286 102)⟩,Z1026,Z1586,(R u113 Z2614 113)⟩,⟨⟨(R Z510 u73 73),Z3645,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1210,(R u102 Z1775 102),(R (R Z2836 u103 103) u117 117)⟩,⟨⟨Z722,Z3885,Z722,Z722⟩,Z1360,(R u105 Z2146 105),Z3062⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3293,(R u65 Z118 65),(R u65 Z118 65)⟩,Z902,Z1519,Z2482⟩,⟨⟨Z334,Z3464,Z334,Z334⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1609,Z2643⟩,⟨⟨Z557,Z3760,Z557,Z557⟩,Z1232,Z1848,Z2889⟩,⟨⟨Z761,(R (R Z5324 u39 39) u103 103),Z761,Z761⟩,Z1413,(R u105 Z2211 105),Z3102⟩⟩,⟨⟨⟨Z153,Z3309,Z153,Z153⟩,(R Z934 u81 81),Z1538,(R u49 Z2528 49)⟩,⟨⟨Z388,Z3534,Z388,Z388⟩,Z1148,Z1648,Z2669⟩,⟨⟨Z602,Z3813,Z602,Z602⟩,Z1249,Z1889,Z2989⟩,⟨⟨Z784,(R (R (R Z5991 u39 39) u43 43) u103 103),Z784,Z784⟩,Z1429,Z2259,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3259,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,Z1455,(R u102 Z2375 102)⟩,⟨⟨Z192,Z3375,Z192,Z192⟩,Z981,Z1573,(R u49 Z2587 49)⟩,⟨⟨Z498,Z3614,Z498,Z498⟩,Z1198,Z1675,(R u102 Z2780 102)⟩,⟨⟨Z688,Z3873,Z688,Z688⟩,Z1341,(R u102 Z2068 102),Z3042⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3275,(R u1 Z91 1),(R u1 Z91 1)⟩,Z827,Z1498,(R Z2460 u47 47)⟩,⟨⟨(R u102 Z291 102),Z3436,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1035,Z1590,Z2626⟩,⟨⟨Z520,Z3653,Z520,Z520⟩,Z1214,Z1784,Z2843⟩,⟨⟨Z732,(R (R (R Z4439 u39 39) u42 42) u103 103),Z732,Z732⟩,Z1373,(R u105 Z2151 105),Z3075⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3297,(R u65 Z128 65),(R u65 Z128 65)⟩,Z921,Z1523,Z2486⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3496,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1117,Z1614,Z2647⟩,⟨⟨Z566,Z3764,Z566,Z566⟩,Z1236,Z1860,Z2946⟩,⟨⟨Z772,(R (R (R Z5531 u39 39) u43 43) u103 103),Z772,Z772⟩,Z1417,Z2240,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z157,Z3314,Z157,Z157⟩,Z943,Z1548,(R u49 Z2532 49)⟩,⟨⟨Z397,Z3540,Z397,Z397⟩,Z1164,Z1653,Z2674⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),(R u102 (R u101 Z1954 101) 102),(R Z2993 u121 121)⟩,⟨⟨Z788,(R (R (R (R Z6135 u39 39) u42 42) u43 43) u103 103),Z788,Z788⟩,Z1433,Z2263,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3263,(R u65 Z62 65),(R u65 Z62 65)⟩,Z814,Z1459,Z2418⟩,⟨⟨Z259,Z3393,Z259,Z259⟩,Z989,Z1577,(R u49 Z2591 49)⟩,⟨⟨Z502,Z3618,Z502,Z502⟩,Z1202,Z1747,Z2794⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z3877,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,Z1346,(R u102 Z2072 102),(R Z3046 u121 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3279,(R u1 Z101 1),(R u1 Z101 1)⟩,Z894,Z1503,Z2471⟩,⟨⟨Z300,Z3452,Z300,Z300⟩,Z1039,Z1600,Z2635⟩,⟨⟨Z543,Z3660,Z543,Z543⟩,Z1218,Z1819,Z2864⟩,⟨⟨(R (R Z747 u13 13) u47 47),(R Z4763 u42 42),(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,Z1382,(R u105 Z2197 105),Z3085⟩⟩,⟨⟨⟨Z141,Z3301,Z141,Z141⟩,Z925,Z1530,(R u113 Z2506 113)⟩,⟨⟨Z374,Z3510,Z374,Z374⟩,Z1132,Z1618,Z2661⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,Z1240,Z1870,Z2964⟩,⟨⟨Z776,(R (R Z5655 u39 39) u103 103),Z776,Z776⟩,Z1421,(R (R Z2244 u42 42) u43 43),Z3171⟩⟩,⟨⟨⟨Z173,Z3331,Z173,Z173⟩,Z953,Z1556,(R u113 Z2551 113)⟩,⟨⟨Z402,Z3568,Z402,Z402⟩,Z1170,Z1662,Z2745⟩,⟨⟨Z614,Z3832,Z614,Z614⟩,Z1307,(R u102 (R u101 Z1958 101) 102),Z2999⟩,⟨⟨Z792,(R (R (R Z6139 u39 39) u42 42) u103 103),Z792,Z792⟩,Z1443,Z2268,Z3210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47539 ok47539)
