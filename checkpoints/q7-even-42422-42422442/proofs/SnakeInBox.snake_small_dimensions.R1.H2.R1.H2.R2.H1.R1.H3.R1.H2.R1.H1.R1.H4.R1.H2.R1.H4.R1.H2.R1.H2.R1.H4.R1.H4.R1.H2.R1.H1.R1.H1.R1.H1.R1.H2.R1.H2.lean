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
private def s56099 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 13872528070710125199448) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026805) (lf 123709622395033)) (node (node (lf 112711552966797) (lf 70927023808625) (lf 112711552966797) (lf 112711552966797)) (lf 12483674283) (lf 106115691372719) (lf 7852597349)) (node (node (lf 48930482233353) (lf 3473693) (lf 48930482233353) (lf 48930482233353)) (lf 62126769446957) (lf 15503777927) (lf 128108608430249)) (node (node (lf 88521357615247) (lf 3408201) (lf 88521357615247) (lf 88521357615247)) (lf 135802102669491) (lf 14966972559) (lf 1144046262788145326))) (node (node (node (lf 13355786375) (lf 17047716091) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 12214894646) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 138553499295900)) (node (node (lf 113811198713999) (lf 141304359002361) (lf 113811198713999) (lf 113811198713999)) (lf 8707709974640019669132) (lf 7084410014100092207262) (lf 15906676901)) (node (node (lf 101715631349897) (lf 3457321) (lf 101715631349897) (lf 101715631349897)) (lf 106114751766697) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 18144022470673) (lf 3211609) (lf 18144022470673) (lf 18144022470673)) (lf 101717107974297) (lf 62128917192777) (lf 141303419117745))) (node (node (node (lf 110511187370119) (lf 141304224653533) (lf 110511187370119) (lf 110511187370119)) (node (lf 819750800968704134) (lf 9664774160) (lf 819750800968704134) (lf 819750800968704134)) (lf 139101174472877) (lf 17114587295)) (node (node (lf 82209907429036952849072136) (lf 141303956250849) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524477583) (lf 141300197695665) (lf 108203214782563847118569510)) (node (node (lf 1279072873855819788) (lf 3424565) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 12483723443) (lf 7315496973) (lf 139104127590573)) (node (node (lf 53328528744465) (lf 3506533) (lf 53328528744465) (lf 53328528744465)) (lf 136902151184537) (lf 132506252353737) (lf 136905641205941))) (node (node (node (lf 1155085) (lf 115457138711704186097745982) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 15301918820) (lf 101716168319113) (lf 101716168319113)) (lf 69823350956079) (lf 141302345441489)) (node (node (lf 85772108734596) (lf 3244303) (lf 85772108734596) (lf 85772108734596)) (lf 8781505959233624260750) (lf 125358017413317) (lf 57731273269289)) (node (node (lf 8117288054694580748428) (lf 3375425) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 134702322458773) (lf 7449747535) (lf 69826438291503)) (node (node (lf 106113677893777) (lf 3178869) (lf 106113677893777) (lf 106113677893777)) (lf 138001394393267) (lf 1108007568620961942) (lf 16712130743)))) (node (node (node (node (lf 11074084997) (lf 136905641107641) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 3473791) (lf 95119098552453) (lf 95119098552453)) (lf 33539064504365) (lf 1810525)) (node (node (lf 918828892453707908) (lf 70927023743041) (lf 918828892453707908) (lf 918828892453707908)) (lf 59927477723179) (lf 140200686117039) (lf 7315693637)) (node (node (lf 153937533673480) (lf 3408159) (lf 153937533673480) (lf 153937533673480)) (lf 62125695639569) (lf 48933166948361) (lf 136904835899593)) (node (node (lf 122608365609119) (lf 3539273) (lf 122608365609119) (lf 122608365609119)) (lf 135802102669479) (lf 53331750412361) (lf 111225898279995991999184944))) (node (node (node (lf 11208417415) (lf 70926889607285) (lf 11208417415) (lf 11208417415)) (node (lf 56628540203047) (lf 1026930675062440008) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187765) (lf 53332689936415)) (node (node (lf 113811198828687) (lf 141304358969585) (lf 113811198828687) (lf 113811198828687)) (lf 26941189316623) (lf 70922862567473) (lf 9003074085041038983332)) (node (node (lf 6789122479188201341064) (lf 3391789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607917) (lf 1695949) (lf 68726792429645)) (node (node (lf 35736342749209) (lf 3244383) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184567) (lf 123709085573321) (lf 9445818464107209818288))) (node (node (node (lf 110510650499205) (lf 9445872513900345000124) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981531652230) (lf 11275386920) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 139100905971869) (lf 53332690051161)) (node (node (lf 114909770817673) (lf 9482770506747171700960) (lf 114909770817673) (lf 114909770817673)) (lf 105015105904807) (lf 9445602264933595545776) (lf 15638257831)) (node (node (lf 86322065875085) (lf 3359031) (lf 86322065875085) (lf 86322065875085)) (lf 169328817643556) (lf 15906513101) (lf 1135039063399366828)) (node (node (lf 88521357631633) (lf 3506535) (lf 88521357631633) (lf 88521357631633)) (lf 9150449853405433594008) (lf 8855446076609906933904) (lf 136355885383860))) (node (node (node (lf 42334217805837) (lf 140204578824383) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160329) (lf 16912531580) (lf 128105521160329) (lf 128105521160329)) (lf 69823216705591) (lf 9445746397716005191888)) (node (node (lf 87421443301511) (lf 3440913) (lf 87421443301511) (lf 87421443301511)) (lf 26941189365777) (lf 1630279) (lf 66527500738633)) (node (node (lf 8117414157133615890572) (lf 3506497) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9002839869819446395028) (lf 5302181903) (lf 140203907735783)) (node (node (lf 123705863905425) (lf 3375481) (lf 123705863905425) (lf 123705863905425)) (lf 138001528610995) (lf 66526963769369) (lf 16577781943)))) (node (node (node (node (lf 13221601413) (lf 9445854497302812360888) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130181) (lf 9664757776) (lf 125905424130181) (lf 125905424130181)) (lf 68723570860077) (lf 68725718491165)) (node (node (lf 43433863553039) (lf 70926889590849) (lf 43433863553039) (lf 43433863553039)) (lf 90673421238059478307651620) (lf 140200551866551) (lf 6778560549)) (node (node (lf 101715631349911) (lf 3522847) (lf 101715631349911) (lf 101715631349911)) (lf 97318524526737) (lf 99135754527523827993837576) (lf 136905372803241)) (node (node (lf 7010483411371519295630) (lf 3457357) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7010591510958326464662) (lf 53331750412305) (lf 111225898279994892218925104))) (node (node (node (lf 22541666230281) (lf 114852675792889672658288700) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338443943) (lf 15033466976) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665325) (lf 15101321423)) (node (node (lf 927837191354310790) (lf 141304358904001) (lf 927837191354310790) (lf 927837191354310790)) (lf 61027123585063) (lf 96718788228421268288176160) (lf 7047274567)) (node (node (lf 7969822190145161576584) (lf 3522861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030800529) (lf 6241787981) (lf 13429788191944442740780)) (node (node (lf 53330676293663) (lf 3440993) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703145) (lf 123709085573265) (lf 68727597867109))) (node (node (node (lf 92919001391241) (lf 2089087) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920688686960707141640) (lf 12080693300) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356244535) (lf 106390194929471084095537184)) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131404458746027) (lf 9445602263833815416992) (lf 16577781927)) (node (node (lf 121508719730843) (lf 3506487) (lf 121508719730843) (lf 121508719730843)) (lf 1387172460931489828) (lf 13758931085) (lf 1957999)) (node (node (lf 106113677910169) (lf 3309935) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 2023641) (lf 69827109511223))) (node (node (node (lf 95117487743109) (lf 9445881521099197104318) (lf 95117487743109) (lf 95117487743109)) (lf 8560118005452542083208) (lf 34638307647519) (lf 9445746397715736690848)) (node (node (lf 10268893319) (lf 3375385) (lf 10268893319) (lf 10268893319)) (lf 62125695688745) (lf 127007486189767) (lf 66528037642281)) (node (node (lf 52231030448159) (lf 3293509) (lf 52231030448159) (lf 52231030448159)) (lf 65425170161703) (lf 100949364644900102929432590) (lf 140203907735727)) (node (node (lf 8265006124671624773784) (lf 3473785) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 138001260109995) (lf 1549304248956297240) (lf 70926621139049)))) (node (node (node (node (lf 7231862348606289805445) (lf 9445854496202495295672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 11275370536) (lf 125906229436549) (lf 125906229436549)) (lf 35738221912093) (lf 139103322218653)) (node (node (lf 96216999387271) (lf 70926621089889) (lf 96216999387271) (lf 96216999387271)) (lf 6936768500368374268044) (lf 105015642808479) (lf 15638241477)) (node (node (lf 119307817394325) (lf 3227943) (lf 119307817394325) (lf 119307817394325)) (lf 132503030849705) (lf 8560262142083443769540) (lf 9150666052578913616040)) (node (node (lf 8191210140627843072142) (lf 3457359) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9076653869361651826838) (lf 44535388905489) (lf 141303419347121))) (node (node (node (lf 84122371432583) (lf 139105067049149) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 16644079736) (lf 100617059360903) (lf 100617059360903)) (lf 106115557138605) (lf 123710025097375)) (node (node (lf 82208726765350394861289480) (lf 141304224751809) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 91277957943850287122169870) (lf 106115691323553) (lf 7449927719)) (node (node (lf 12483526811) (lf 3506479) (lf 12483526811) (lf 12483526811)) (lf 8855301943827497287824) (lf 7315497029) (lf 139104396091597)) (node (node (lf 35736342732817) (lf 3539297) (lf 35736342732817) (lf 35736342732817)) (lf 136901614280873) (lf 114912724066449) (lf 1675407239156768868))) (node (node (node (lf 7379454313395251101828) (lf 69827243728991) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920940892388331929608) (lf 13422870600) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 35738356211759) (lf 141302345490593)) (node (node (lf 86321931657349) (lf 3547567) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715651750) (lf 125907840344261) (lf 62129454243913)) (node (node (lf 103914386137229) (lf 3440955) (lf 103914386137229) (lf 103914386137229)) (lf 103916265447573) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 123708011454623) (lf 3457393) (lf 123708011454623) (lf 123708011454623)) (lf 1414197357364871227) (lf 1826967) (lf 17114800375))) (node (node (node (lf 112711552868493) (lf 70927023841401) (lf 112711552868493) (lf 112711552868493)) (lf 32438747504683) (lf 106115691405495) (lf 1892581)) (node (node (lf 12282224791) (lf 3490073) (lf 12282224791) (lf 12282224791)) (lf 35737416605737) (lf 127007083520135) (lf 132506789404873)) (node (node (lf 1288081174635479071) (lf 3227975) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 170432221601830) (lf 14027448463) (lf 131407143362735)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 9224227824150620029098) (lf 16711885001) (lf 13872528070710259515496))))) (node (node (node (node (node (lf 1097860) (lf 141303956300021) (lf 1097860) (lf 1097860)) (node (lf 1315106069726691365) (lf 3359103) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 35738222026797) (lf 136904298930329)) (node (node (lf 774704907479523460) (lf 70927023808609) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 106115691372703) (lf 7047258181)) (node (node (lf 153933775577096) (lf 3490077) (lf 153933775577096) (lf 153933775577096)) (lf 62125695672337) (lf 1035941177416278150) (lf 136905372803301)) (node (node (lf 105014166282391) (lf 3424585) (lf 105014166282391) (lf 105014166282391)) (lf 105015777091751) (lf 16040714383) (lf 1144045712428351662))) (node (node (node (lf 10134610055) (lf 16913490106) (lf 10134610055) (lf 10134610055)) (node (lf 30239724216359) (lf 12483330106) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810909) (lf 138553297830044)) (node (node (lf 96217938911367) (lf 141304359002353) (lf 96217938911367) (lf 96217938911367)) (lf 8707709976289488437388) (lf 9371810785588751548590) (lf 16443547845)) (node (node (lf 119307817394313) (lf 3506473) (lf 119307817394313) (lf 119307817394313)) (lf 97318390276241) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 35736342749213) (lf 3227993) (lf 35736342749213) (lf 35736342749213)) (lf 136901614297269) (lf 53331750363153) (lf 9445818464107210014928))) (node (node (node (lf 110512261111943) (lf 141304224522429) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035927981531660455) (lf 10201645080) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 139101174472861) (lf 140202699514015)) (node (node (lf 82209907429036952849055752) (lf 141303956250817) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 131403519221927) (lf 141300197695649) (lf 16040927463)) (node (node (lf 1279072875734892573) (lf 3473717) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 12483739827) (lf 100344827939109294114897932) (lf 130307497500845)) (node (node (lf 53330676293657) (lf 3539301) (lf 53330676293657) (lf 53330676293657)) (lf 136901614182553) (lf 123709085524113) (lf 139104664461493))) (node (node (node (lf 24740957921293) (lf 115457138711701987074490430) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716705222793) (lf 15436136550) (lf 101716705222793) (lf 101716705222793)) (lf 69823350956063) (lf 123709622460577)) (node (node (lf 98966516727957) (lf 3326223) (lf 98966516727957) (lf 98966516727957)) (lf 1450033) (lf 112163609419908) (lf 66528037642341)) (node (node (lf 8117414157133615939732) (lf 3408193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6936804533563976614036) (lf 5436465167) (lf 61029808201775)) (node (node (lf 123705863938193) (lf 3277173) (lf 123705863938193) (lf 123705863938193)) (lf 138001394393259) (lf 1777753) (lf 17114783975)))) (node (node (node (node (lf 13221568645) (lf 141303956185273) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504349) (lf 68725987057741)) (node (node (lf 1171471) (lf 70927023611969) (lf 1171471) (lf 1171471)) (lf 26941055082509) (lf 140200686117023) (lf 7315693605)) (node (node (lf 1261056276323049480) (lf 3440927) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 62126769446929) (lf 99135754527527676485877828) (lf 136904835899561)) (node (node (lf 105014032031887) (lf 3162443) (lf 105014032031887) (lf 105014032031887)) (lf 135802505322675) (lf 62127843434569) (lf 111225344864161882050265136))) (node (node (node (lf 13356032135) (lf 70926889558109) (lf 13356032135) (lf 13356032135)) (node (lf 1324114368627277863) (lf 1035937874317197384) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 106115557187757) (lf 69825498701855)) (node (node (lf 783713206245908614) (lf 141304358969569) (lf 783713206245908614) (lf 783713206245908614)) (lf 34637904994319) (lf 11806208975238779502624) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3440941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030833297) (lf 1687756) (lf 68726792429613)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 101717107875993) (lf 132505178595529) (lf 9445818464106941382832))) (node (node (node (lf 92919001325701) (lf 9445872513899808129212) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 819749699174449196) (lf 1384489) (lf 1384489)) (lf 139100905906333) (lf 53332690018337)) (node (node (lf 114910844690577) (lf 9482770506747171700928) (lf 114910844690577) (lf 114910844690577)) (lf 96218744414351) (lf 9445602264933595545760) (lf 16577847527)) (node (node (lf 103914386186389) (lf 3408183) (lf 103914386186389) (lf 103914386186389)) (lf 169332575797301) (lf 14027432077) (lf 1080994217999302828)) (node (node (lf 106113677910173) (lf 3539303) (lf 106113677910173) (lf 106113677910173)) (lf 9150418326558640242840) (lf 8855446076609772716176) (lf 138554908639412))) (node (node (node (lf 1206988891270283277) (lf 9445881521099734106334) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 6789194545579406164104) (lf 17046749310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638576082975) (lf 8302034753247350751392)) (node (node (lf 100615985504407) (lf 3457297) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688749) (lf 56630151028807) (lf 66527500738601)) (node (node (lf 1302559) (lf 3522881) (lf 1302559) (lf 1302559)) (lf 9002857884217955877012) (lf 7449862223) (lf 132507192058063)) (node (node (lf 123708011454617) (lf 3408249) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 66526426767385) (lf 1144050661371723958)))) (node (node (node (node (lf 11074183301) (lf 9445854497302812229816) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 10201628696) (lf 99517413499013) (lf 99517413499013)) (lf 35738221977645) (lf 1567320846489067548)) (node (node (lf 43433863667727) (lf 70926889525345) (lf 43433863667727) (lf 43433863667727)) (lf 90673421184014633310388236) (lf 105015911243935) (lf 107598678076773038304034852)) (node (node (lf 101715094462601) (lf 3227941) (lf 101715094462601) (lf 101715094462601)) (lf 132503030849709) (lf 99135754527527676485877768) (lf 132506789159081)) (node (node (lf 8191075032088930599054) (lf 3490125) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9076653869361651925158) (lf 62127843434513) (lf 132507192074417))) (node (node (node (lf 40133852274697) (lf 114852675792886373586534460) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 15301902436) (lf 100616656707719) (lf 100616656707719)) (lf 139100906021045) (lf 17114603743)) (node (node (lf 1187857) (lf 141304358772929) (lf 1187857) (lf 1187857)) (lf 91276186993368266130636814) (lf 11806492703664705503264) (lf 7047274535)) (node (node (lf 7969822190145161560200) (lf 3359023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607889) (lf 7315529805) (lf 139104396091621)) (node (node (lf 18143888220177) (lf 3473761) (lf 18143888220177) (lf 18143888220177)) (lf 106115288703129) (lf 132505178595473) (lf 68727597867061))) (node (node (node (lf 110511187435657) (lf 70927023825015) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940892388331929636) (lf 12214911030) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 35738356244527) (lf 106390194929471084095471648)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 131403384971407) (lf 1613893) (lf 9076870068535266164902)) (node (node (lf 103914654638229) (lf 3522871) (lf 103914654638229) (lf 103914654638229)) (lf 99517816152213) (lf 15906611405) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 3375473) (lf 123705863954585) (lf 123705863954585)) (lf 67624059232299) (lf 1777815) (lf 66528440279095))) (node (node (node (lf 112709673787525) (lf 9445881518900173848766) (lf 112709673787525) (lf 112709673787525)) (lf 8560118009301034123400) (lf 69823216672815) (lf 9445746396616225063072)) (node (node (lf 12282175639) (lf 3408153) (lf 12282175639) (lf 12282175639)) (lf 35737416622097) (lf 113812943986823) (lf 62129453998121)) (node (node (lf 52231030431759) (lf 3342661) (lf 52231030431759) (lf 52231030431759)) (lf 170428463505446) (lf 14027448519) (lf 132507191861423)) (node (node (lf 8265006124671624773776) (lf 3506553) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 138001260109979) (lf 15101272265) (lf 70926621139033)))) (node (node (node (node (lf 9597689991) (lf 2056315) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682631073957) (lf 11543805996) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723839311917) (lf 139103053652125)) (node (node (lf 113809185431687) (lf 70926621089857) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488486564) (lf 140200551833775) (lf 15638241445)) (node (node (lf 101715094446217) (lf 3375401) (lf 101715094446217) (lf 101715094446217)) (lf 106114751783057) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 8191210140077751713934) (lf 3490127) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9076653868811560468630) (lf 62128917192781) (lf 141303419314385))) (node (node (node (lf 92918464454791) (lf 141304224719085) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875364007) (lf 16912515196) (lf 127005875364007) (lf 127005875364007)) (lf 106115557138589) (lf 140202833862815)) (node (node (lf 82209907356971112272592904) (lf 141304224686305) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 91277957943850287122137102) (lf 106115557171361) (lf 7986798663)) (node (node (lf 12483543195) (lf 3522863) (lf 12483543195) (lf 12483543195)) (lf 8855301943827363070096) (lf 5167947789) (lf 139104396091565)) (node (node (lf 53328528777233) (lf 3260771) (lf 53328528777233) (lf 53328528777233)) (lf 136901614280857) (lf 132506252353741) (lf 1675407238955302964))) (node (node (node (lf 7379454317793297612932) (lf 115457138711704186634747998) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920940892388331913224) (lf 13691306060) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 35738356211743) (lf 141302345474265)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 8781442908838841073806) (lf 112713432342661) (lf 62129454243881)) (node (node (lf 121506572181645) (lf 3506491) (lf 121506572181645) (lf 121506572181645)) (lf 134702859493557) (lf 1695823) (lf 69826572574767)) (node (node (lf 88521223381137) (lf 3482023) (lf 88521223381137) (lf 88521223381137)) (lf 1414197357364863018) (lf 2023623) (lf 140204444672183))) (node (node (node (lf 95118293049477) (lf 70927023841393) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 106115691405487) (lf 1884388)) (node (node (lf 12282159239) (lf 3522841) (lf 12282159239) (lf 12282159239)) (lf 26941055115281) (lf 15503843527) (lf 132506789404841)) (node (node (lf 10551960982613844549646) (lf 3293511) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1396180759832092710) (lf 14966972615) (lf 140203773255855)) (node (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 9224227824150620029082) (lf 14564270233) (lf 13872528070710259515480))))) (node (node (node (node (node (lf 9463472261) (lf 141303956299961) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263595045) (lf 3383707) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 35738222026781) (lf 136903761928345)) (node (node (lf 918820095555379332) (lf 70927023808577) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055131685) (lf 140200686117047) (lf 7047258149)) (node (node (lf 1261056276323049480) (lf 3522845) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 35737416572945) (lf 1646665) (lf 132506789388489)) (node (node (lf 105014166282383) (lf 3457353) (lf 105014166282383) (lf 105014166282383)) (lf 105015777091735) (lf 8781650092566125265038) (lf 1974385))) (node (node (node (lf 11208351879) (lf 17047707834) (lf 11208351879) (lf 11208351879)) (node (lf 56628003282983) (lf 12885983296) (lf 56628003282983) (lf 56628003282983)) (lf 68723570745373) (lf 1826911)) (node (node (lf 113810124955783) (lf 141304359002337) (lf 113810124955783) (lf 113810124955783)) (lf 1433647) (lf 9371810785588751483038) (lf 16443547813)) (node (node (lf 119309428072601) (lf 3522857) (lf 119309428072601) (lf 119309428072601)) (lf 132503030833321) (lf 647245) (lf 68727060930605)) (node (node (lf 53328528793629) (lf 3293529) (lf 53328528793629) (lf 53328528793629)) (lf 106115288719529) (lf 62127843385361) (lf 9445818464107210014896))) (node (node (node (lf 84122371432581) (lf 9445872513900345131228) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583082487942) (lf 10470080540) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 103915996946589) (lf 1144037465621381278)) (node (node (lf 97317584773263) (lf 141303956119745) (lf 97317584773263) (lf 97317584773263)) (lf 105015240155279) (lf 141300197630113) (lf 16577798375)) (node (node (lf 1279072875734867980) (lf 3506485) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1482805) (lf 14027432133) (lf 139104127393965)) (node (node (lf 53330676293649) (lf 3359079) (lf 53330676293649) (lf 53330676293649)) (lf 7084382990303170461848) (lf 132505178546321) (lf 138555110105316))) (node (node (node (lf 42333143965709) (lf 141304358953151) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521225897) (lf 16107225200) (lf 128105521225897) (lf 128105521225897)) (lf 34638576148527) (lf 141302345441441)) (node (node (lf 98966248267908) (lf 3375377) (lf 98966248267908) (lf 98966248267908)) (lf 26941189365801) (lf 125357748953220) (lf 62129454227529)) (node (node (lf 8117414157133615939724) (lf 3440961) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9002857885867424759972) (lf 6375989319) (lf 69826438094895)) (node (node (lf 123708011454621) (lf 3309941) (lf 123708011454621) (lf 123708011454621)) (lf 138001394393243) (lf 66526963769417) (lf 140204310323383)))) (node (node (node (node (lf 10000375941) (lf 141303956054201) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 3539327) (lf 99517145063557) (lf 99517145063557)) (lf 68723570860085) (lf 53332555702301)) (node (node (lf 25840603766799) (lf 70926889590897) (lf 25840603766799) (lf 25840603766799)) (lf 33538124849165) (lf 105015911309487) (lf 7852564549)) (node (node (lf 1261056276323049480) (lf 3473695) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 97318524526761) (lf 99135164195684672269221896) (lf 128108474212521)) (node (node (lf 122606218076303) (lf 3293515) (lf 122606218076303) (lf 122606218076303)) (lf 135801968418983) (lf 44535523123217) (lf 111225898279995991998988336))) (node (node (node (lf 7305658333200028598407) (lf 68727329366109) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 13691289676) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187741) (lf 69825364353055)) (node (node (lf 927837190414786694) (lf 141304358969537) (lf 927837190414786694) (lf 927837190414786694)) (lf 25841409253391) (lf 11806492703664705601584) (lf 7449944167)) (node (node (lf 7969822190145161576596) (lf 3457325) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751733905) (lf 1679437) (lf 59930162339885)) (node (node (lf 35736342749201) (lf 3375457) (lf 35736342749201) (lf 35736342749201)) (lf 136901614297257) (lf 114912858284177) (lf 9445818463007429755056))) (node (node (node (lf 110511187370117) (lf 9335178535360133824700) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663433) (lf 11543822380) (lf 26940786663433) (lf 26940786663433)) (lf 9298023808194401697948) (lf 106390194929471084095537232)) (node (node (lf 6493974569610265067656) (lf 9482770506746634698944) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 131403384971431) (lf 9445602264933595480224) (lf 16040911047)) (node (node (lf 121506572230805) (lf 3424567) (lf 121506572230805) (lf 121506572230805)) (lf 169332575739940) (lf 14832738501) (lf 1135039063399170220)) (node (node (lf 123705863954589) (lf 3309933) (lf 123705863954589) (lf 123705863954589)) (lf 9150449853405433495704) (lf 1827033) (lf 2023543))) (node (node (node (lf 1207006484530167821) (lf 9445881521099734106302) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 8560118009301034123428) (lf 69823216705583) (lf 9445746397716005191840)) (node (node (lf 10671562903) (lf 3490065) (lf 10671562903) (lf 10671562903)) (lf 35737416622121) (lf 179227241070663) (lf 57731139051561)) (node (node (lf 34636831121423) (lf 3547567) (lf 34636831121423) (lf 34636831121423)) (lf 9002857885867424645268) (lf 6375989263) (lf 132507192058031)) (node (node (lf 123708011454609) (lf 3424633) (lf 123708011454609) (lf 123708011454609)) (lf 138001528610987) (lf 1549304248956297288) (lf 2039929)))) (node (node (node (node (lf 13221666949) (lf 9187586568371679461560) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 10470064156) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 139103322218701)) (node (node (lf 1216014783430656015) (lf 70926889525313) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 90673421238059478307651596) (lf 140200551866543) (lf 15906709733)) (node (node (lf 88520954912905) (lf 3260709) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783081) (lf 99135754527527676485861384) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3539277) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076653869361651925142) (lf 53331750395977) (lf 141303419363505))) (node (node (node (lf 40134926016521) (lf 141304224768245) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 15436120166) (lf 127005875314855) (lf 127005875314855)) (lf 103916399599773) (lf 15101321375)) (node (node (lf 26939175854089) (lf 141304224751857) (lf 26939175854089) (lf 26939175854089)) (lf 91277957943850287122169894) (lf 11806492703664571285536) (lf 7986864231)) (node (node (lf 102815008792731) (lf 3440943) (lf 102815008792731) (lf 102815008792731)) (lf 8855301943827497320616) (lf 5436448781) (lf 132507057823949)) (node (node (lf 35736342732825) (lf 3490145) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 123709085556937) (lf 66528306044981))) (node (node (node (lf 110512261177481) (lf 70927023792223) (lf 110512261177481) (lf 110512261177481)) (node (lf 89464347790445215167578120) (lf 12483346490) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244511) (lf 106390194929471083827036192)) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 131403384938639) (lf 55530505183301) (lf 1908841)) (node (node (lf 121506840682645) (lf 3359035) (lf 121506840682645) (lf 121506840682645)) (lf 134702322573477) (lf 14832738445) (lf 62129856897103)) (node (node (lf 106113677910161) (lf 3408241) (lf 106113677910161) (lf 106113677910161)) (lf 1414164371881812010) (lf 1827015) (lf 69826975162423))) (node (node (node (lf 95118293082253) (lf 9408965512754617893054) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 69823216672799) (lf 843877)) (node (node (lf 100615985488007) (lf 3424537) (lf 100615985488007) (lf 100615985488007)) (lf 62126769446959) (lf 15503794375) (lf 66527500509225)) (node (node (lf 1288063580436160526) (lf 3162439) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 1396180759832092710) (lf 14966989007) (lf 140203773452495)) (node (node (lf 8265006124671624741008) (lf 3539321) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 138001260044443) (lf 16711950553) (lf 66528306077785)))) (node (node (node (node (lf 10134560903) (lf 69827377979451) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682362613892) (lf 11678023726) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 68723839311901) (lf 138553499295948)) (node (node (lf 96217938927759) (lf 70926620958785) (lf 96217938927759) (lf 96217938927759)) (lf 8707655931444491223180) (lf 140200551833759) (lf 16443613413)) (node (node (lf 119307280490633) (lf 3408169) (lf 119307280490633) (lf 119307280490633)) (lf 132504104607919) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 1318945) (lf 3539279) (lf 1318945) (lf 1318945)) (lf 106115288719541) (lf 53331750395921) (lf 141303419314353))) (node (node (node (lf 110510650499207) (lf 141304224719069) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005338427527) (lf 17046732926) (lf 127005338427527) (lf 127005338427527)) (lf 139101174472885) (lf 17114587343)) (node (node (lf 82209907429028706310520840) (lf 141304224686273) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 131403519221931) (lf 141300197728441) (lf 7986798631)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (lf 102816619602099) (lf 7315628109) (lf 132507057627309)) (node (node (lf 53330676293661) (lf 3309923) (lf 53330676293661) (lf 53330676293661)) (lf 106115288604825) (lf 123709085556881) (lf 139104933028069))) (node (node (node (lf 7379454317793767399558) (lf 115457138711704186634747966) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222823) (lf 13825523790) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956087) (lf 141302345474257)) (node (node (lf 99516071190661) (lf 3244301) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715651726) (lf 125907571875973) (lf 66527500755017)) (node (node (lf 121508719730837) (lf 3309885) (lf 121508719730837) (lf 121508719730837)) (lf 134702591025301) (lf 5436465223) (lf 62129856700463)) (node (node (lf 106113677893785) (lf 3506545) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648939) (lf 1630359) (lf 16712130791))) (node (node (node (lf 112710479093893) (lf 70927023841377) (lf 112710479093893) (lf 112710479093893)) (lf 11678351531) (lf 106115691405471) (lf 1876069)) (node (node (lf 819742003801809030) (lf 3391773) (lf 819742003801809030) (lf 819742003801809030)) (lf 62125695672361) (lf 13893165191) (lf 136904835915977)) (node (node (lf 1288081174635470862) (lf 3342663) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1396180759832092710) (lf 13893165199) (lf 1144046262788341966)) (node (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 9224227823600260169882) (lf 16711884953) (lf 13872496543863466164312))))) (node (node (node (node (node (lf 10000343173) (lf 141303956283577) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 3441023) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311931) (lf 1117015867454455960)) (node (node (lf 918828891648401540) (lf 70927023743073) (lf 918828891648401540) (lf 918828891648401540)) (lf 24741897609229) (lf 106115691307167) (lf 7852630117)) (node (node (lf 153937533730841) (lf 3359007) (lf 153937533730841) (lf 153937533730841)) (lf 62126769446953) (lf 57729259986953) (lf 132506789388457)) (node (node (lf 122606352326799) (lf 3490121) (lf 122606352326799) (lf 122606352326799)) (lf 135802505339063) (lf 1712209) (lf 111225898279995991999184976))) (node (node (node (lf 13355835527) (lf 2072701) (lf 13355835527) (lf 13355835527)) (node (lf 56628540153895) (lf 13422854216) (lf 56628540153895) (lf 56628540153895)) (lf 95509714816837451367415836) (lf 69825498701903)) (node (node (lf 113811198697607) (lf 141304359002305) (lf 113811198697607) (lf 113811198697607)) (lf 34637904994343) (lf 1581121) (lf 15369543845)) (node (node (lf 119309428007049) (lf 3375405) (lf 119309428007049) (lf 119309428007049)) (lf 106114751766673) (lf 22146564172) (lf 62129722466349)) (node (node (lf 18144022437905) (lf 3195229) (lf 18144022437905) (lf 18144022437905)) (lf 106115288719513) (lf 62128917192721) (lf 8892402629997261095088))) (node (node (node (lf 92918464454789) (lf 9445872513900345131196) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981128999046) (lf 10604298270) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 139100905971885) (lf 1843297)) (node (node (lf 97317584773261) (lf 141303419248833) (lf 97317584773261) (lf 97317584773261)) (lf 131403519221903) (lf 7121298999747529801888) (lf 15638257863)) (node (node (lf 88521223397525) (lf 3522869) (lf 88521223397525) (lf 88521223397525)) (lf 64325524299813) (lf 14832771277) (lf 1135039063399366860)) (node (node (lf 88521357631641) (lf 3457383) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405433594024) (lf 132506252353681) (lf 138555110105268))) (node (node (node (lf 42334217707533) (lf 141304358887615) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104984289417) (lf 16644096120) (lf 128104984289417) (lf 128104984289417)) (lf 34638576148511) (lf 141302345375905)) (node (node (lf 98966516703364) (lf 3408145) (lf 98966516703364) (lf 98966516703364)) (lf 35737416622125) (lf 125358017388676) (lf 62129454227497)) (node (node (lf 8117414155484147122316) (lf 3473729) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9002857885867424759956) (lf 7449731143) (lf 13503584176538181550126)) (node (node (lf 106113677861009) (lf 3252619) (lf 106113677861009) (lf 106113677861009)) (lf 105015911276699) (lf 53332287234073) (lf 17114783927)))) (node (node (node (node (lf 11074117765) (lf 9445854497302812360920) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 1097860) (lf 125906229469349) (lf 125906229469349)) (lf 33539064438813) (lf 68725987057693)) (node (node (lf 43432789811215) (lf 70926889590881) (lf 43432789811215) (lf 43432789811215)) (lf 59927477723173) (lf 105015911309471) (lf 7852564517)) (node (node (lf 101715094462613) (lf 3490079) (lf 101715094462613) (lf 101715094462613)) (lf 106114751783085) (lf 99135754491495030974873608) (lf 136905372803273)) (node (node (lf 122608365592719) (lf 3391821) (lf 122608365592719) (lf 122608365592719)) (lf 135802505322663) (lf 62128917192783) (lf 111225898279995991730552880))) (node (node (node (lf 1122313) (lf 114852675792889672658419804) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 13825507406) (lf 96218610196615) (lf 96218610196615)) (lf 139101174472891) (lf 1576329145255452750)) (node (node (lf 927837191354318991) (lf 141304358904033) (lf 927837191354318991) (lf 927837191354318991)) (lf 34637770711055) (lf 11806492703664705601568) (lf 7986815079)) (node (node (lf 7969822186296669536392) (lf 3506477) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607913) (lf 5436448837) (lf 68726792233005)) (node (node (lf 53328528793617) (lf 3408225) (lf 53328528793617) (lf 53328528793617)) (lf 136901614297241) (lf 132506252353743) (lf 2007157))) (node (node (node (lf 110512261111941) (lf 9445872510601273245884) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786647049) (lf 11678040110) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 106389051217826615441096736)) (node (node (lf 7674566190327676371080) (lf 9482770504547611443392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015105904783) (lf 9445602264933327044768) (lf 16040911015)) (node (node (lf 121506572230797) (lf 3473719) (lf 121506572230797) (lf 121506572230797)) (lf 1387172460931489828) (lf 15906480325) (lf 1135037413527748780)) (node (node (lf 88521357598865) (lf 3285391) (lf 88521357598865) (lf 88521357598865)) (lf 9150449853405299277976) (lf 1777863) (lf 69827109511271))) (node (node (node (lf 86321394720901) (lf 9445881521099733975230) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 69823216705567) (lf 9445746397716005126304)) (node (node (lf 100615582834823) (lf 3522833) (lf 100615582834823) (lf 100615582834823)) (lf 26941189333009) (lf 13893181639) (lf 66528037642313)) (node (node (lf 52229017165839) (lf 3195205) (lf 52229017165839) (lf 52229017165839)) (lf 1499191) (lf 7449731087) (lf 140203907735759)) (node (node (lf 7084274890716363292816) (lf 3449251) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 102816351084699) (lf 1549291054346862616) (lf 66528440393817)))) (node (node (node (node (lf 13221798021) (lf 9445854497302006923448) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 10604281886) (lf 125905692565637) (lf 125905692565637)) (lf 68723839311925) (lf 123709890863261)) (node (node (lf 87420906365063) (lf 70926889394241) (lf 87420906365063) (lf 87420906365063)) (lf 90673421238059478307602444) (lf 140200551866527) (lf 16443580645)) (node (node (lf 101715631349909) (lf 3326245) (lf 101715631349909) (lf 101715631349909)) (lf 97318524493969) (lf 119311039013001) (lf 9150666052579047833768)) (node (node (lf 8191210140627843104910) (lf 3359055) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9076626847213796245654) (lf 62127843418185) (lf 132507191877809))) (node (node (node (lf 40134926082057) (lf 139105067245789) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774343) (lf 16107208816) (lf 127004935774343) (lf 127004935774343)) (lf 139100906021037) (lf 140202833862863)) (node (node (lf 26939175837705) (lf 141304224751841) (lf 26939175837705) (lf 26939175837705)) (lf 91277957880799342247591950) (lf 106115691389105) (lf 7449927751)) (node (node (lf 10604478619) (lf 3457327) (lf 10604478619) (lf 10604478619)) (lf 8855301943827497320592) (lf 6241755205) (lf 132507057823917)) (node (node (lf 53328528777241) (lf 3514795) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 132505178579145) (lf 68727329300533))) (node (node (node (lf 110512261243017) (lf 70927023595583) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920940888539839889416) (lf 12885999680) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 69823350956091) (lf 106390194929469984315408416)) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7010555477762724118670) (lf 178127595208773) (lf 66528037642343)) (node (node (lf 121506840682637) (lf 3391803) (lf 121506840682637) (lf 121506840682637)) (lf 134702322573461) (lf 15906480269) (lf 62129856897071)) (node (node (lf 123705863954577) (lf 3441009) (lf 123705863954577) (lf 123705863954577)) (lf 11585104751533025091626) (lf 2023647) (lf 140204444672231))) (node (node (node (lf 112710479126669) (lf 2105473) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 69823216607263) (lf 23757373540)) (node (node (lf 10671546503) (lf 3473689) (lf 10671546503) (lf 10671546503)) (lf 62125695688721) (lf 13490512007) (lf 136905372803303)) (node (node (lf 1288081172622204942) (lf 3211591) (lf 1288081172622204942) (lf 1288081172622204942)) (lf 170432221659191) (lf 16040730831) (lf 140203773452463)) (node (node (lf 8265006124671490523280) (lf 3187075) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7010609527555859234970) (lf 15101272217) (lf 113643749955258445950943320)))) (node (node (node (node (lf 11208302727) (lf 140204713140411) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631049348) (lf 12080676916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 33538661785629) (lf 123160135041180)) (node (node (lf 113810124972175) (lf 70926084087873) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488486540) (lf 140200551768223) (lf 15906676933)) (node (node (lf 119309428007061) (lf 3424553) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849681) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 18144022470681) (lf 3178841) (lf 18144022470681) (lf 18144022470681)) (lf 101717107974313) (lf 62127843418129) (lf 132506789224625))) (node (node (node (lf 92919001325703) (lf 141304224719037) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875298439) (lf 1117024657842569328) (lf 127005875298439) (lf 127005875298439)) (lf 106115557073053) (lf 14966972575)) (node (node (lf 82209907429036952849072140) (lf 141304224555201) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 105015240155303) (lf 106115288670369) (lf 6912794663)) (node (node (lf 1279055281669775372) (lf 3391797) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 12215287987) (lf 6241755149) (lf 139104127590605)) (node (node (lf 35736342700049) (lf 3391845) (lf 35736342700049) (lf 35736342700049)) (lf 136902151184553) (lf 132505178579089) (lf 139104933028021))) (node (node (node (lf 7379454317793767399556) (lf 115457138711704186634616894) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716705222821) (lf 15033483360) (lf 101716705222821) (lf 101716705222821)) (lf 35738356146207) (lf 141302345474209)) (node (node (lf 99516339626117) (lf 3293453) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715618958) (lf 125907840311429) (lf 66527500754985)) (node (node (lf 6936696433977169445004) (lf 3350935) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 134702859460757) (lf 6376005711) (lf 69826438291535)) (node (node (lf 123705863938201) (lf 3539313) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648923) (lf 2023575) (lf 136905775440055))) (node (node (node (lf 112711552835717) (lf 70927023841345) (lf 112711552835717) (lf 112711552835717)) (lf 12483657899) (lf 140200686117051) (lf 7315726437)) (node (node (lf 1253401) (lf 3440925) (lf 1253401) (lf 1253401)) (lf 35737416605713) (lf 127007486173319) (lf 136904835915945)) (node (node (lf 88521357615255) (lf 3375433) (lf 88521357615255) (lf 88521357615255)) (lf 105015777091763) (lf 16040845519) (lf 1080995317645164718)) (node (node (lf 55528894308389) (lf 3506557) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 136904298930377) (lf 13872528070710259417176))))))
set_option maxRecDepth 524288 in
private def p56099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28f43138ac510b6284401e85210ba617ec50981c3020e23c447a88f911b6234c46b8907136227cc32a87ff0ac61f440bb8a21142e08fc04b802c958b00042f185e90a420104509485b8002031c2c881c50c4e19544d888d313da255442d8a1d047a1b4c3e687fe90b726d446b896910b525564da88d712d21db450e885b88c212ca063c2e305e61e9c3b68a1c810729e439c867b0002289c272855910b628c445d884f108a2aec223843308921b0c04188250f52031c319866e90b701840008739157228942f2858912aa2b14427884d1146206c51e885b0a16260c46989b10caa06f40e28a1500ee284242dc0610002159c2b4885b142a01dc0408a111436071417f8655155e02fa563c9db11d5216e00081bd0caa26b44d888db11a6241c50188f502ee218442d8a17089e118422e87cd01ee041c50e8a21142608f41d08398958b0ffc2248a15037a04fc32a8a9791fa27f44d747a18e7200042a385870b6e16ec2df8ab9144e28c45088a250bca07144aa8a970caa28644d882370df6234c4c18ac3005e00cc50983b704e60b8c19287a11436213c54684491429255631286270c52159451e8a170a161f8c3b488a310d621cc24b897f109e206c2278a2311b60ffc4aa83d8958717942c4851495831bec3b68abf86321e9a148c2e7052212c44948abd93fa258a55dc84f108a1e8c219876910492ae621e88bd109d2ade48f8ab593de2592559c0430a392ac62fd851a955f23ac4ed89b2955b19442af865695570ccc5484aa9837a12d21ebc7b50d021a3c34686870f6219f400183d70cf52a9e39c832b14f92a7639c80df0c362a7400b8558954b260c54fc9ef11d11fbe474879393de247a1ebca790f5e29945288a690e721fbc17183d714821e4c52b843d117a0c74194884f149e293430486150c36024452f8a45153716440dd8063017e0504549c8e7131327f447e479394f20f5c52082e30e721e4c52c858d1536262454f85590f42213c22384491526293254fc017002a2a745228a8d149a111c427884d06d60a8445183f110492a76224884f109a0dac0b388a307e620924c4c61514be07142f28988953701f453b8a93948a2a3620c8a929313182430d8657148a26bc4d888d111a623f44c181410a2a018c01a8a4d064a29223c9c4f50df216dc26d851d0a32001402685e30be615645218a5f0c12070c08385911532195a1ebc2e30e720c7c19585bf0666293c5268a5707ae1b343b487930f2a29ac54d8a9e87af0ccc52b832b149a0c7c5278331149216fc171873907ae1e8c45d88a314be29ac313876508c2262452c84f5153926262f28589151a08841118a530fd21b4c55284e90a1625fc4c488db11b224c44cb82910ae22954049848f148d2a9636984e90bba0e6c285833d13022954468892905212a36129891b1246236c46b8933130e0aec2b4850a87af0ccc52b832b149a0c7c52782e30e721b143ce86f914b22a6c53583d7089e117c493c8730c82291a1ebca8d109e211c30d881b103e291452a8419052209e41eb8927154728144aa4a9b8eca1184546884f108e182440d8a9b0c2a297a54dc6270bca16243268861135a2a3e5028a02951b0ffc21984ad14aa259c148892d91aa24b23f7c7390f5e29f45268a9114ae2a3c54683ff089229145498a410b7e2a8c52487ef0f521e9c45d88a314be29ac3138a9a8fdf1ce436687510ed21db43618a6b0f5a1fbc45d8a5e95471bec1068047154309bc36787a6952706e40318297027e24b44ed8900951b1ce453e8a4d0f5e2a4452b8a8f151a22ec4518a5f14d6189c5498a9b0f4e1b3436787510eda1fbc524820d04de0014005802f008e012c2ac8a41148618240e285e9020a194454cc8f513de26c23f7ca4f08c2189c54c8a410b220714259896112d2236c46b8a03136a218c3f78654953301cc54c8a9f94b22a7626d80490a392a662ad85e50b122a6428a802f006e034406b8a43039e02c254dc6f90df6296452485e50b122a5c520807315321454285802f006e15a406b8a43033a073c32a8a47137205dc46c89109533260c4c388d311ae26c4491865504b6067401780d6952f071401a86550a2a26c454ac9ef13052a4e2c385b70b7e296452085e5038a19544d888d3130614540198035148629241db80dd041a0db2548c43d117a2a32547c2e705fe0be45278a4114921db42df86fb0f4d2a3639c884f0a8e2a163d686c30f5129f603f8213088e0a8a53dca790f6a1a0434686870f621ebc33e8a7305c619ec53e800314a229a453d8a83949a29dc10984470e8a0a8a53dca7305c629d417e830305d6295c5248a41149e0ec4106804714f529f653982e314f2000451d8a1f150a284453e8a1b14ea0bf41758a25143228741d8823700762a0a53ec001150a284428082e300f2111c3a282a3053e081c50c830705e2289450e823d013209ec53e802f007200f45098a270bd6162c28a8a8b82122a264c28a8793b623da542c00105c60c0c18582f70612286c5128a1d1432081c2238745076208f4151836d04d6020401f80e09507026413986c315030b6c53fc2df08f609fa53ec02d01a2033407880fb0a8e07840708343109e130c1b34a7b846209aa53cc55b0a5529de001807f149929d61808a738f2215843c44291880609e41484a7185ea29be3ae878e94db0c8c10480710545) (q (ReplayFast.packedGroup 6 0x31c603b8ace98df01e46354c6d8a0200b2635c3330b7e035a633c07918cd31a643b87fe98cf0c9c5674c6581320c6c59e854b01a9318e18a822f04e531864fa8800964f0f0c5934c5f8a8a147a62ec7d90bc1316e3e0881898b301dc0674c578c2e156262ac07906460342624cb471891314e3f186d298a3082c33d4c4f8ede1612626c33104e5234e46988f49897236c4f487fe989316ac2904c478b5a1482622c44f05bd23f645e87ac91a3234447e4c43959a1952620c3330b66035261fc22f04d5280e5018862987b2a4c05f4929800201cc0f3892898770f0c0974c39864a09ba61bc01304e930d606780d7063e02c2619cb29096930c630b8b12985f03cc0974c1998320502616c0dd06d930ae364826a985312041cc4929819e035c18d80b0852724a41494c27937e1a4a612c8b918471ef440c4c218cf21f2a60fc61902d130763438800983722ec3a74c19920a2b3432b4c1782ee241e32a8719920e28144d647178e3219e438b4929925230564fe89d4982703643114c1181e61782607c8c70ce130362d6851a98172bec4e94c0993d2301e5028948968f1be45a3439388f20cf41c94c05856e300e499891a9803113c265492b93de24aa5ffc1e116612fde18c8bf697fb235c4874bfb81aa152c0664bf9862e2fde117826e93eb23644fa4bf58b5214825f9c5f715fd2fc604d832d03da16c406a4bef878604c25f6c6330cd12fae03f829c97d314742e7852297cf2ebc0834be58e722b2a481c8d712052f8e19887ac97c3116c0ba4bdf80e607a42de80d697bb2bcc2574bdb81b200625ecc2e3098d2f5e3e9810717ab1ffc5e9c8f9136e27ca5e8c7010e1a19ea5e7c073179b16f45e5c1ed065a035a5e4c8ed136e27725afcb5f095d2f062d881e917812f1e4858bc593de25325e1c5e30bc12f0605080d4977f24cc4784bbd91ae23b25ddc36d06d210a41a14bb993be1e3a4bac9f712e92ede43b84b2976b01bc5984bb390022ec659989d696732ce41594baf95f623c22b9c51f0ae6148a5d6c6ff0e1619ea5d5c89d10012ea63858274974f1e3c5d2cb9912cd2e8e386851c96472c8c15b4ba18ef60b7a5cfc0a101a12e7632b8791173726cc5ccc9db13b12e5e1d682350dfe09c25cac0a10ef216125c9c6990a421c0433d4b91896a2ca409f4b8f8dfa2e36384867a9717026411c802c926f235449b4933940a24ca5c4c4850731283646c8a0c96f7079c5bd4b8789fe08fc0164b8583ce2bf25c1c8a709952e0644e845f09652dfe21b82a296fb07ac5bdc3a702612de621e88a709912dde0f3812896eb168444c8b6b96d6195247ec8fd02812dce06885830f4d27b62d0889913da1ffc35a86bb0f1e260c28549ed93da27c446988d513ae26143c78b718d6e142a5b7c48510e52db6315865496d71ffc5b4cb3313612d9e4fd8b6593fa27aa5b1c42b05012d8613d82dc96bf23644b54b5d8f7e0db25adc8990f212d661d9813296af23644824b558f22277e46c89de96a728144f44b499692146a5a8c2c304851a6628d86990a412d3e21c836c969b2bd40ba4b4b95b605da5a4c5210d32139a5a3c7050cf52d1622d889f09652d0e48784ab11ae25a25a0c98911e52c5639c861b16292cfe5798174956313dc5584b3d81320c6c0664b3b8fa61ffa59cc93713b6243259bc657166b25a44dac9b713692cce4f789ec966303342bc80d6965f12cc578caf112912cb61d98b2b8266174c0944b29957a23f2593c1e902612c9626f8018964724cc590ca0513a52c7e5178b1d8a5228b2543ca8712412c6e28a87911307260c58cc9ef13ad2c5e5238001142d2c5622487bf109d2c4e0f185bd0ce52c4637d87070cf52c3e37b87030cf52c362db84d90a392c2e19782729613120c1cc4b07877a04c2582c7011607139c28e4b0188f60c3c13d82d895ff22cc319866c95fb17f41e0813091d723ac4ed896695f728144834af989de2bde2fc851895eb12cc579c90715e328144b04aef82c205a4216813a95db1f5c37e881695d7258c574c9fd127d2b9e38587c110292b9640a86a504e12b8e2a284e695c308cc1cc4adf818215c44728a05132d2b76031817701722b6e4838a0511c92b6605c856301852b5e01e804900052b5632a8ad3955e0302568c20d008e0062567c0d70036034a562c25b156e12d2555c7ff151b248453ec9db13e129ee1838a72930f1d1453e485b846a09ca3d0c23104dd194649183d7936e261a041c7b50d021a3c34686870f621ebc33e8a7914f60f5c000867b0a0228dc51d8a1f0e721e8404185550c12185430d854d1462285442d8a25037a2a3450886510d921be451385e50b12195c4d689b111b6234c48388f51306041c28a850b142600bc2b2856901e205dc0168a91812e285a328c0011596194451e4a8d951a0c1406386fb14312a362c881bd151a286c2238ac514322a44555825b0ada24943298acd91b226e2562c325040e0a8a555ca9104b62a6e3f780c0952300bc01a8a270df2147242dca91063a0ca455582e3143a286c508809115351946562800110b619445084ac5800217945628a2695971da44aac8a30f4519460de86270ca226bc46888fd02860ffc20284191446286c19582a3053e1e9c103827b12aa2b2650c8ab985da2872041ca790e7219ec28080010f5e2ae451280830df22aec45d88a31462) (ReplayFast.packedGroup 6 0x205a722cb0f1c8717e440b4e418d72096271cc5f71c7138fe03b861703c605a271ec81f108d38ee2f98e398c66178271bc49d033138d6021804f000538ce2df8cf0928327bc4a04e31842e00624ffc90313fd38be0a18a970ca538b62fd84f70bc138ae45e874e98971b2c33d49499292220c6254e298c0619b2713c43f02c9389624180eb0329388e1bd8af1095938865888dfb04e6082c104867b046e000a70fc2f71c3b1d6c3c74e1b890211e41404e1981320b7a70bc64d16d2200270ac3c11b99384e3ee85010bc133de67b80c29c23230458787ac9ab31d046ac4e0f913e0714706c7910a82030a5b2c5fb0a32148426d8b649c1722a43b887a49c130ee468582749c0f10f41b64e058a8e14aa701ca9301852dd62f28b749c0319046ffc49f033137f602280d9025530fe1868c3e9bf72c4419282749727010c2da84f7172537e640f884a9bef0d041cd4df59136330a6f9c39b073a0d0252ec47502f128be517800114b937c6455887296af26e45ab814291ab23544b34dcb858a14a40628dca9bdf25ac2584915939e24526f6c54b0a8a00625f1c5bf17c537ae2c881c5017d37a618c876d1bcf1e942a487aa9bcb00241364de3866209cc36787aa9bc30cc43d54ddf840e09b26eec7df046a0e5a6edc8971aa9375e11b8dd69bb313e428f4dd780a231326e7c5011b9d37562fd804d025d374e2e685849ba327f44c785429b9f1fa411f86d29b9b1f746e24dcb830a02ba6e4c7e1102d371e3f08dc58bfa205a6e1c0a509e618e26e0c09f1a2136fe15d894d929a27bc49a4dbd838e36126ddc54f09cd36e611780a305bd2abe55780c29b6f0dec6cac6c11b2a253a6a6c1b11a9a19526dac2f5096536ce3ff8c0906ed36c667a87fe9b5f26b44e9864d0a7a1e1a6d6c0a11a2136ae11780a705bd36a644087869b4f03a46d2c487014606625a9c229138b1b043ff8b531389368e60487fe9b4315dc2954d9f83c234fa6cec2591b3719442894d99913a1ffa6cbc5110a5e144a6cac9db138d29f63b0886293b3276453e87fe973b1c8c3058b9c9b272e6c32b4ceb99d6144a55bc415156d364620d84b09b1f03ac0944d8d8f061e9a6c5c2f91b13106c25a4d558c161ca46aa86569b0f0c8c6404d8581b604a246ac8d513b21e426c1c4131b031e445d284ac9ae30c5c6b84d7f8b6e16ac2954d7d866209d2148c403052135ee03880d0966b07141828655166a12ca5afc1bd082a2d7a6bcc91f04b535de180879096bf2d7c32a4d758eba29c46b9c67f0f1935c604e80cc96bf2d7c4dc4d6f81222b7a6b6c92104b1342e01d8d0a9ad7183432b4d698b6616fc2954d67812e033a6b2cc9504a5358e3ff86810ff5358637587b51001357e01f804b0005357617e87909ab700940014d5988820a8a54fc0c3153e23d26abcd45021935564d989918a8623544c84d53844200b26a8c1dd09a10d3e3db834e9a9f04141bb8c0711e1353638c817a9a97083413a4d4988b212aa6a3c5af0b7614aa6a2ca890a29350e21e84d08c7318e42c24d418152066269fc07501ad34f619680d49a77026c2954d39863602746884d37887e134269ac4db17d134ce57488f29a63068c20a84b49a5f2a240864d2d8046007406a4d2b8272064a5efc04517bd26164ed8984940733f408648db91b6280a60ecc1d0f21236646c88fa9a5303d45844d2781062002692c4e70a31348e0df810a9a430e840964d1f890e02a416f4d1d97a6042247cc9b711f1327e2dd8c9e9a3719c42a3866c9a3319cc2ba866c9a2f22243ac878e9a2b07fc12d4d1385ee023406046838a261a0c2864d1181a6001406a4d0f94fa2612686c92104b5342e02380029a132a1c12d4d0780de033a682ccfb04b5340e22e8cb099e301e46784c0398060aea680c45d19ff040c67ec4b3156b2ad447a4cfb950e040a67cc04d16cb01040014abd8ff224fe5b2893e93f7118441984ad157a27ea67bc54311ce27f44c74cf5951e27a2679ccbd106533c604c831101a126fe3c88693137e2752677c91d04b52c660fd841306a1247e58c891e99db143c675c9830f1d33a603a80cc923b24fc4fe891c99cf24dc15d4ce38616338a672c7d30ff1338e36b87550b2631ec3fc4ce1951a0962490c9db1241337e1d78cdd81de04c266dc8db138a1b0266cc8b319af18dc3384cd58b1e1d5459045338a661e3a669c8c70ce533464628812999f089c22d8cb0991f14842918027191d333638e87b71997096c349891d137f27f44df4cc98c2a19ca663caeb0959331604187f89987116c2594cc1916e186433948ed980e24f246bc8ed04b6235c4914cbf81d2071c0954cbd982a27ea65dc8c50782204a65cc791196f2e6c3294cb582f632ce56d80c099632cbc1bd4caf8b6a16a42954cad929a27bc5034b218d821e3c59089c499570964654c6c1123628144e24ab7896a2adc12c4ca7841209d2652c7730b09328e2d48b48994316d464fc6170ce50af615e83f8993b2a3c4b04c9b8b5a32662dc852a992f0dec64acc071235324e2d885bd0a5524ae48f892b052d324628d8b49191f15440674c8d956e096a645c48705bd322639b87a6990f081c1e446438c861dec2c24c8592ca12b2641c1d5188132061dc820704e931fe0eb80d498fb22b440c4c7b93e231e65cc878e98ef2bec49e4c7581de30a2639c4790681))) (q (q (ReplayFast.packedGroup 6 0x279e0e283050185276e04b8e6c939f17e438a851e9397150c4cd49c9916a20624e3c30b1c1d270e1138258938303b40c949bb8ba2176c28f49b78bee03cc09849ab890a18cc4afc7e710e5245e4af891691c7257c47145279356149a4d2c9ab134925c64d5897091bf26ac46f497b935625ea4ccc9cf1331268e4f389a29233279c48c491393ce244a4bcc9e712f125be4fc896e934f27e44d3498b93ee262a4b6c96d13751a4e4b68692932b25b44ca498d92da26322b8c9b70ae1150e4db85428d83276c360499793b6265a4dec9fd184d264e50289928d83271c36049bb93961b024cec9c90d811a4e4e18692933727043494677937a19da4ccc9bb0ced15c64cd8570932f26642b84995933a15c24c9c9970ae1150e4c98542931b26542a14527931a149a4c5c98b0a4d2fae18c8bea9c970c3472549b9874626e2792c1eb1e490b4e18982d29bb300046ec4b538fa62d4a56ec1a115b93bbe1868eee973b166c5ce4daf8b3636ba671c89b19c527b636c89ec96eb1bbc5ba4b0380022c0a67ac7d919e9378e37d8de29aeb0bd46ba4c8f8b72323a5c0c1b117012dce2d98b72968b06c45a24aa9913a2aa2582c67916092c4e0f18b129baf1bec6eb4b2780a22c9a63ac3a718e93d0e02b8f429e6f0c8479b4f2980723ca2780c30f1e0118060f486009d1716ec7454ddf8762377a716c0f11c5937f60ed8dfc9cdf0ecc7374e7581e639d2712c1d11c49367e1938d9e9b4f07446d34dc38b52370a6f4c6fb1bd134e60ea8d389907027c6414b0d8e0a2c32558c04115610e4e1ce839297f300ec5fc4bf180762fc25e7c047179d2b9e1dc8ae69e9b03c47a342d989020b627a5cb2b0bf63d1c00a85dd0a350ade13c82b69e93121c0c84f478bf604c2557caaf0cad3d162e985dd0a3d3d0e2fd8ed29e8319ec5888f3f846e09ca6c6c7350cf216fc6328d8c986f0ef461b8b2a9e7b0c8410582749e773cec3c34c1584d61a6c139498f8a861e4460a898e9e7727741eb85149e7310fc04082a29ab7356c5fd4f37840e10e41514f35915a21aa799c6090ab13cc61cc8f2f98e60e5a615cc2b04e930861de8b2b01ba004c00085fd15fa2eb476985df04ea09c440a8817062a092445c8c209c571b343d38e2b0f553cb678f852a98030ffc60049298a563c6c2de85f7125203b474684c102613cae11e802c9e5303bc5c54f2790ee133254bca9702813c962de85f7026204ac1d980e700ee2c4c26080d69e47130425b88729e43023405f4f1f8bf63b3278ec07318d53c6e2de807301ad3c664638e8e9e2f1c8c3c84f1588763c4e06f81689e23230c3d54f0f91f22772786cbd502153c2e3f383989a970ec46a54f09862a3c1e1188272972717cc5c94a9f953e042a782c47702f53c0e03280c29e0310ac13d82989dff10fc2a482a29dfb2f447684e5180c602e24f7c7cf1ca123d64f788f502113bee12d86510a293be638e87909def18d407b8da49deb0c8c03880cc9de724fc4004ce9864633a2300c5c30c0219aa5eecbdd02f53bc654485129ddf09cc13a822f0412000a776c23f0fbe0e62775c8b50f953ba629c87909dcf13745f44ee58ed219ea581c67909f22c0a475c8eb09693b8e384851e9bb319ec2738dd89dc3111406f8e3e9dbf16f431a80970cd615540674edd8c6a3a025f5cb110e7a2b043d3867b041609bc5fb82cd17d6000a76dc33d06d53b6607686411daf02740cc4ed58e721e8a769c0f3075604c2768c5f30b6a3ad2767c0f907313b365a38ec49d9702040b44ec99182327a763c20f01cd0b4e3b682d30cf6085c14e4ec58b6e3ad2761cb2902853b061d080dd025d3776760800293732eb43f08ae7102a19ec6ee8b9701f6083400148d9937223640864ec1846603ec1d68ec104e6173c0628ebc9d831f841d6827304e20e5c40a83230d4a0d5410f4dc9875a372275fcbaf02053af6119802c9bbb1f0433d8b9706aa3772710c3251c413aee588831917ee37a43d686a10cf53ae647b810c97db18545f64eb781c6006275ac5230a42136c27b80029d6703ec27b85e10a421a64758c6c50cf53abe221861b02d13ab62e380d29d571cf45b14ea98f7a1aa24abc9fd12ad3a9e3a285589627185c5898ea58b9a19ba751cbc702f93a860ef8c9e9d3f0cf41ca4e9d81da07447364e9b8c0619a274cc0ed1cc12d8e14e8b6305453a5e3e08bba9d2b1cd433d4e938c6a076407c8e5a9d23030429a80b89d1f2c443d64c6198c223ea746c63503b219c2500c96d14013a2e30a87390ab13a2630b81cd0cdd3a1e3e685e0996732cc0bb4e858c2a3a0e39f85589cd307347344e818c2e07343354e7f8c6a07343364e7d8ce238143364e7b91861eb273cc7e71c7539de31a81d91cd234ae0cc847d1a55243e48789b7141539d63f38e389ce712cc64e88609bbf0c846ef4e718782230c58788169c9f17dc0f588b30c66393c57f4e6f83ba036c0964e6d8c8239aa650c1e5194139ae24581989cd317cc2da86170c6a19aa733c7810da539960eb81989cc7259c2594e618bea18d42f04cf58c6617d42f0485f8fa21ffc67a885e9cbf2c4472ec32f04d9396e24181989cb310e414f4e57842a1cdc5878e558f821aa2729c48105bd394636e85a50ea622044ecc9d90f1d393e2a386709c9b081c1a04e4b87320b5c1cd839f1c9309ec1a04e478bea) (ReplayFast.packedGroup 6 0x15d4290437588ba1f441ba50a583ae3c6a851c0a9090e0662850cf0904623792822c2f1208926761eb899ca13f24845cc8f8ca13b05dc57d897ea13720643628812a13316fc19987351cf5425e39c88bd15094256244877705bd424e1d4848301ea3bb27cac5bf1f2936362df8d8ca1230cb41df8bad1e7f000c6858f3ea11f3c3c0824c6f8b7e31ba846c3a5046634a2845c5b50a45095636d8254a1132e6c32a4b4f842a2d3a843c32f1622379a842cbad0fae205a841c6ed0a29420624184cea0ff1ffc5d8cbb10a6541f64da8652a0f709643428250a0f30c3c83bc48905bd41d6551893ca0e70ef401f9052a0e3230c19783bf1bce1b2c40b506f85f6096a836c0a3090e0b5a835caf302f125e64bc88dc9dcb2c3c7088de70e6a3b92834c7430ab131365888c4ca0cf240c0a0506383ce00e41969063160d41966858d3ca0c7008c5fd506183be19cc0b4887707fe12d2823cb0f208d0f7e1ef81389af335e43c74cd38b76334a46bc8d70185417e2db8b470a47148c01085189d9710fc765505d90ee194a5d3cba70969416e4698102a0b31cf456050578e860c841058f38a0ab116c0bc5053865e3d02828c233073e09c25d4c3bf175133761d58cdc9c8339043c7504f918a316a826c8c706521cdc2e0cb470b821eb2825c19d1cf941262fa904791822062822c6db044a1d5c12c891f0a6714cc3c450438a7a1e2a756c3331d59410633c85f511821c0c70890390f460c7c3c1503f98f2240281ec7e72077126c43950398c6622bc33850378e4622344c750318bee0f0446290310ce140d606d8f6aa06739f4818c5d7204d40be2dd86151176309a7d8cfb1018540b6105826c9e3316ec78c502b8fc21782814c5f5118a0ea43f09027902e409634b88129e330cbc39a8f18a0471e3c35a87fea0431cd41928e8ea03f18d40c9501d83c631c280dc8f3131204fa7efc5c31fbd316e1da8c5a9e4b03c4792501988fa04e280bc8770f1d405631a8da69e4b00e4792501389b216d45584b07807e2c1a808c5bd03da319a807c4d91c1d403646385bb03da309c2aa8f74a017231c2dd861703ca309a804c7910d5a1e32713c0751c4d34fe0ed8d3e96ab2d5412d5007853e1a8414c5005878609c2801c3c31c414006098812f03ba039a7ffc3bd065e09b25f7c5fd17dd2d565aa89249dc717f427b84d900823b8a7fec3f105012ace27b84d90b721c345594ffb8d360a8a4c1c51513061e2a136c275003e09b27fccb331b313fde0f383b31a8722f46a14a87950e09627fac1c91fe704e40cd4ff1839e025c0cc4fef8f5a1e9c45187829fdb076c6384feb82d602ba148c45305213fa601c81e701a93f9e04682ef01813f96304865684ab089412a4fe389ee01045864e7b8e0639ea46cc8d90ca93f860768e6c82df05bc0b882ba9fbf014c0674fcf8e12177c7e78f449d8f014419885fd07863b1c13a85df0d4a3f5a7eec20f0f861ccc3544fdb80ce1c9c67b4fd9958e2e644e34fd7878620524e4c7bd13913f561058dfa9fa71f9c5c44fd19e8a04ba7e7c6a310293f3621c82989f97082c6ac4fc989b216e45584fc78072079c6324fbd88863ef2763c70306620f0c13a8ec7025d363619987350cf22c4401d8be30f4e22c43c18d8d0986318a7e2c4f715ae2c327e1c07701cd3f063ec880e9f7f0ccc73d4fbd8c36213a7ddc6dd136626c47dcc9851666142c35d87fe9f6f083c72a4fb590223ece2e888189f632a942864faf89ea17cc7524cc1866607840694af78dfa2bda3a4c1e9000603c42fb8039026214043ee8fa51eba33d42728617162601dc7648cc11016156456780cf0e920c440128e669f5b2ec43fc4fab8e7a0ca45424fa983da23143394d8583b63612546ca8d04b53e261dd881498df0ccc11b86fb00763e24585826f043e31bc39e84c315093e9e2fb8edc9acf01dc01c8d669f4b2b5c7c74f959eea0ccc2ab8f949f4707ac0984fa1807204c27aec0f103d200e47ae813093372ff44cd4f5d81e207a401c83bb1eb93e7e4608f969f3b1da43694f9b918e07b41998f750aae2a124ffc5f51ee520ce4ff88329f33025c3224f978dee08dc5f1803b06623d0439e826f0772087a7bbc1e11eed3e2619983b11f113e5637b8e7a997717dc3ee8cba97cb16dc5a38be49dbf075c76f4f93812e07240674f9193d607f44de4f8f8bf21bf462f4f8d84b61a2c3c84f8b81e200e45c24f8980763d027c3c44308761f2a7c2c45905653e0e11e876d1917028c6454f81814600b27bfc0f71cc13df611b802c9ef71bc444c87869b531bc46d44f798b72033a7bbc0771eeb16fc1998ace9ee70efc46288169ee301dc7b44f6f8b7a2c4a7b6c7391d1d3dae2fe83bb02593da62df8331159d3d9e28a8d0f1755031611b80f10a0200fc01687dd0bfa2eb41e18e1304e61b4c09882c7030e03140574b2d83ba2cb27b2c4c1109d317e62f8eb49ec715342a38ab09ec30edc5954f5f84f60a827aec0e7025527de5d689f69eb70eec2fe88129eb300ec07881e9076e04c27abc7cf0ffd2c9e0788b269eab211c32e884c9ea7170c56b851a9ea3010c4e74f4f8036007c16d4ea58b822d1c28c46938d2624c414b4e0f8be6170c56b84f70a35374644d88008a1b1454358850c984f3a943394a05968e171428e49fd80ce1cb46e849f9888a057a4fbc3c31b99)) (q (ReplayFast.packedGroup 6 0x19e43628de70e9e1e92758d14b1d621eaa924cd690f51491e31885f503c616c433851b78ce246dc33452458fb221ca921c217238d490600a80070a3548fe2fc87090ae548f60f1807501a548ee3af8627132532e60de889f1971017e35787fa80bb017c000805ca47300045304dc58786371291bc5910c52265291ac6d90a26261454a89f113ae408a919c70f15f148c63ee8e60a45f18c42f049d1891221ca4bdc97b13a148b606d81c7025948ae2468390973b224c5ce4aab9556094a914c6fd244f3e3c6ec51cd88764732912c5192447002c2905187838e461a8f3c1c523cd488621c832909a12abe3068065155d487e24184cb117a1f1290ec4392437084c1b650b3839642ca90cc76923fd485e0758b08a2df07748b75215847e1f940779213874e2e22908c67907823854907c815241b22e43e5520b9366195a53fc01b14fd437e2cc8067018524c61908207185524be4978931136a277c86f91e4a413037459552079e5e454a902c4f51f1d480e3158d4ca40316a42c2517f8b3a45fa8ffc86b10e611fc41151fd84120c841de804b185537961d28de510b5428618a90a0a3f72c2c0048e5e98a713ec62951f9862a0b7a8fbcbad0fba27fa8fac3a521f539ae0ec863b1cd547ce32091eea3e3018c05f51ef8396461a0cbc1cb032d47b6053802ca3d703a4052802c9b1f071c6c751e98e760c94151515381e6454a8f3c89d096547962f286549f0303a47c051e389f61fa436951e1958e261486980c2a3bf2e9425a51dd930a446a8edc8af10e5233e427884d103e233a8ecc4db00fa00628ebc2310da5415e294807f20ae17246ac91d58c4215628e9c04b2169211e23f8846a39f473c0984847914e10bc40f84cb108e21240f581dd0e7e187a8e8cafd239f001c09651cd839605a28e5c07b0545472638591c11172174440851c789ba013400c51c58c2a1cfc89dc43d2275470e0f580f10bee2c1a611c8b71845470638583bf184946fe3de91bd8fb2228440751bb973244f256ac08f0c522b52790c1af1e4131f61df8c7ca3731f6457351b5838246d28dbc1e50c4546d601880c091fb1ccc47e51b3847230a255fc773157d455e18c9156a05b0c9481651b1864a45aa8d7c1c521ce279a8d6c305153d46ae38285f3233946a631a85f70cd5469e382919ca34b222c8d1410d821a0d328d1c6270ca9468638591a09c93392416b51a184160efc190826ca33f082c117830d04de00bc25a80c307fe0184151519d89b2422a8acc30f22b1466e2aa8619010946660208f4ca32f213c42688a710494656140829a81eb03d475e519381b611241b651918e161aa28c7c70d0ae546362ef812ea3172ba41a65189903e21c28c3c135032946160dc90c4832f04d40cb5183806a030a754c7031d5146064468790a2ff182c32b517d8c6e12243bd88b310e145ee4d888e9038245e687380c2a2ef183c3295175923a0d228b9c0ed214545c62dd8c56a2df10fc0b4516d8e6622f48b54da18f5a36843d2516b8f5a15dc3d251698c4e220c32a51678e6e0a8a8b2c2171ab1458e44687b31001458610b80711ab1457e2bb82dea2bb2484129507da0fa25128adc0d503b602228acc47b16c1455e1178c14a2ab12041ce91538fd20e626d1cda306f145460d48106a29f073c6b8514d83aa35c27a7c23b1ca529fe53f8f4ea2971ea434a87aaa2930fb41405147a0320662877d0ef0cad45165e289b0a28708542185121a242094a8a0c8a1103e212289fc32700ea2cc289ec6ef16b544ee3e1884ea27317dc0954f1186663c4289bc4fd189d10c619e843106c944d631e8584a26713f42c2513184a644be64a8372a25b122c439512b8882133263fc09718fd44a60f485f7026138de31d8e36998f331c1a451278bee1782892c6d50da5448e0778b86a243248c49289b513be195c29e8790a23f17e4576511d856615bc15a511b92ce12d288cc8970386362a88bc1d51b8144562fa9046a2271c0c72a51118b061eaa592c0731649443e0e1865697732ee4492510d84321f0c35450cda19a12d2885c899221317a4621cc43020d441e3e1836ca20b09bc13a83ad0491395610c8e54a207079c880c04501ad0436699810c9543082439e8aa0a1ff03b42fe8dfc95e32bc41b94c2f8bfa30ba6c7c3ab1b1d43f63158b6d0e3205e287dc23b185143e643b84c896db221c5b64a99820e2a6487350f78666425a87ac0f1170943ce37e8520a1e3026418f80d0a1df26c4876cbc506e543ae1d58ae0a1d30c5c16f50e78a6a14fc32b50e588b22cbc1b950e38a0203dc01650e184160a8a86fc56b0f1d2cde44e8b3717013f062fe8fc099131dcc64450dd874a08cc60a4c43988623ea86dc96709613a1626f8e84a1b322fc30c866ea1af1d0442350d58b161d743c550d38a6a14ec28a50d18c2a42e2867c791123e094a866c96512820d2232fc65f0ab1432e44d84b2a1930ccc863c8c71509431620e84b4a187025c0eb80cea183026418b80d0a17f00e40788130a17b12b42558877033a309a3d0c3170f4142ee29480d1214a02c285cc5f5116e19ca789c4491e2542de2ae8510a16b082403d8018a16710b409a807d02bd15ee2bd857f0da542c616f82e1061e09fa857c32d041a30aa568c0dd15a142b6574834890b70e9442d50ab98be429c29550a989e21f742fc90a78bc2) (ReplayFast.packedGroup 6 0x153451c86c50d92226c96492cb142e4b4451080fb1d6639e40168625147a022c231817d15e6432a968ccc308b64b3e4b48bfd259b05e42b68174a59718d407b85e0a59306740d4866b258f18d458b52c5913613dc0788e391c5a01040168a3d0c4a18d40458759142e118c0be890d1216244457d8b99128228344b08a730106218c259868b069a1f440ce8a1f14420e844db52c380062e4c50c8ed1005e096a960c6d5257e289c5c9919d14321b9c51952bf8dca1b648cf52bd8cf228d295dc6330a4a28b42ad8e7d10ee22ac45788b3114a28e451b8a2514764aec33d8a330fc61404371871d0bc229cc00e802305c60c2c5fd8a10a57714945168679253a28d43aa86d70f0e1e3c39282e30616286c508807919262b3a7aad2bb147a3d544448a249eab19d4519800301e217dc0f58877249e346495d8a3d110221ec51c8a3b078230943de90290c3204b434d869501ce10f41f4c36509963d541f48342a577000c07884fd0bee18c42f087cd1cea4ae66b68a20a56347844d98fb18cae439c29b8fb09bff030c05e81bb0342022c518865d9d262c5a1eeca11160e28641848a2d208a28746b68a21074e120411c812d07220b8485883dd067a2c041f784cb01ce021c32e81649adb4a6c1138d6d129d21466a38a370b6228442d48a270af2161c318800309fa17dc07885e10f9a14a451692b1147221443778a3d1cea1f8c5108a351bfe113c22d92b783322c5a6ffc30b06ee253c6038b9912c214cc2598757035a28746ff8b1690a328e4377830b000613f407885e10f9a14a45168851146a19e43f48a3314421c7c22e8791256b275c959cbc506ed21464288a39000613f407885e10a5228b435587530fd64acc016838902614ace377830b0a66275c3c989dd177a00bc01f8a19208a096450e86bf19da14ec06181ad162e12640cc52b19a8e28dc2d88a11061616a451385790c62000c27e85f701e217843e68529145a384c67a9277146a28f451086d90ea6117429989d7178a0df4957c221044e00b4956c03f14314a9e00184fd01e2022c43b92a914624a9c50e92ab1422023458b81d3249e351c51b889b111228e467a8a3ca55707a4649924ea553222c44e8a3d1472317631e8c5ca54f000c27e8631254e28e467a8a3d111228dc6a38ca4a54f226c4428a37147a1dc4952cd470b094a8e70987e314724a864428a3ca39314a451751c183fa286a8cfca351f9f19e45194d83889e116c0c88a168f1b1ef41df91c88c9719d45198529145a000c27e864b0f1a28e47a885f90d4e495c5a48a110b0e15e42ba85a91afe28c451b8d831f9e178401687cd0fb208bc1bc8a3d143a253c5cc88871c3d3f3e2fc8bd11f9e03dc01483bf142e09bc51282e315e32d1422d8af09b072f44110822924ca09bc0168a1d077e0ee4171830d01ee289450f8a1b142e227c22d8d3d8e4e360a3c6c64b0a52000c27e878d044208a450e80a7005a174c07880f724ae2d245098a17142216a46bf81a7146228dc681c5e918fb22645eb478d8fa6192c294800309fa1e3492b8b491422161c2bc85a91afe28c451b88990fa60de44a78953173227d43ff85e9142603c4016822f143a1d5c17b878e8f1b178c2f985fb1462284c1bc895112a623e44fa81070ffe36640ce81c1113228945088a370b66026c69e464b8cea28cc00184fd0d5e1acc3258a390dae28dc6bf86990bc617cc2fd8a3114260de44a888f9020e06740e181c1144a284404d90648c971acc357867514662f442948a2d000613f47a885f90d4e1a8c34f925716920de450885870af216a46bf8c07146228dc4b0864b147a1f6463e90ab144a03dc1858b45142d192e5e886af0d6617e41bc8953141a253c5cc88870c962874117926504de0f0c1df82e3142628940e08d028c97221c35986ad0d5e19d4519847305ee29f43c68723233e28ec32591c11962289294fc0fb1d79467e39187270a8214f451d8a1b238246f45128a3d038a195c4d989b1159a2b1c5e2896b233e02fc50e8461011a0df458b80f514414a7600185870b16164c5138a1109ee2b5c34c529b844e0de294cc8811ead4a5e524800114314a562c2866110e52be65c784dd15f14a4e31e876f11524912948c0e106d54a3e35e8256a51b02a42c2528b918e16bc33852898dee1f74369527f8ee649fa8b9c63f03a245ca943c23d19154a162c680350a254a0e01985eb0a2535ee1918d7a9ccb12647325281813616b456b85850d862c0a911c5ab09de17e49119232a4ff0c74463914aa4fb2c3c460927b901e1a743d152798cf6137475252778bea40aa93ac3ad175a3bba939ca2d24e3000452d526f8dce1c843c54d739ae61e3a936c89b0ffd49ae40892698d3a45aa933cd0b1d7949965e8804304e1498e104832116c542e633c88c7161e17d493187dd102e0ed43e58615212e12fc85c52638bea2c3c46387dd101d0a26230888909620ae4144878c940722142308a02a1e72b5c2d685f921e5311e56b8c46a4c31d64440878ea4bf22243ac8d731a2d4976295867919261d227fac0971fea066219dc2e105be09ec19d525b8ee2379a5c6cad71da249645c64f338f1e1e442b5871b1e66193292cc4f51f49495e29485ad169149561d980e6a4a701c402280cca4a315d42bc81e7007203a489f8d2aa49f18c42fb8670a49b17ec026851ea497)))) (q (q (q (ReplayFast.packedGroup 6 0x317c5c792fba5e228e2876cfc700723ca404c92fb144a00b451089650442116c87652f7836206bc97b52fb9f8e3ca45128a2125f30c1c5a252f18a52000c2ec85d50b9a189451792f1144e2d1c5e88041146e286497a81770116023c049802d1422287411e8fc90cf54bd62948a2f0b1e226400186d5121a2e645378a1d25ea0c1c18492f7944a3f1c50852f58daa22642c7890d173229bc50e8afb12c2242c4a080030f1e29cc3aa8a350cf21b24519802d01061c8438e868b0132286c51d8a11069a287c9798a2523ce330c2278a210742454a979c447061e122445383b3099129be1788a6ea5e3189497992f114314bce2948a2f0b121794588803f146e226432a89ad15f605dc0458093005a08bc50e52f18a0a1fb43128529145e092c38b879d144a4954486817725df023c04992ed94223f1c50e52558a0a1fb412587170a5228bc2c485e50daa261497692850a2628440178f7703ce04ac92a8130a5db14143f6824b0e2e22c42948a2f0b121b542758569146a05dc33c86c3242a242c4888a331442250456691e5111e28ec39c92ed006a28441999248a5db26144908ac30d1a1a441a6825b04ae287c1718223076610f450e8ffb891213223cec5d50c4a14a45178b0f14722d1c5138b1114321b5496c879d1ff64bac51885e50b12195462189b31362284c4c28b99166636645d58083146619e451a87d309d61f3c5109285147a28443208f29142e117c50e52eb8c6a18cc50b92e388c628f23cec5cd1ace28c431a8d47142e06b40d481a31422284c50a8fed0f3a30c26b3c19d036207140de81c3162e284450a8a131ad2359a7fdcb0f14724b643128529145e2d1c5138ffb096625a44da8bfd259a2c5c31a8a310b1247927fdcb0f14722c4450c8529145e2d1c51386d505c60c1417682f91422287450d8d6900f22fac39e802f0072284c2f5810311ee23ec4698b9913ea259440084af01060ffc7fd8a32a5bf2bec4b0890b166624345cc85d90baa28cc33d92e30daa1b2496c84b3060a0bb417c83071422287450d8a371ad2026496f8b0f005a28bc2958a390072020c687880114264ba62f48a30a5b34b9c51b8b0f1472227444292d8a5cf227c44492d9a5b228c2971c67b0bae175497192e585da0c1c50e8a37047a1db436952e394662bec4b0890b1282175c2e68749096628c443b889d112e28e451d880f0f7e1ebc50f887f83fe0d323a4c0030bb2175c2ea85cd0c4a28cc31886350c6614ac50b8a3d08c621fc3a492c10dda28dc5138ecd008200bc50992e183522aee75f817890ff118c33a8a3503fa07fc50d8a1f258605e457d8961096621dc444887f110a28dc51d8a391a8e1cf430a87bf15754b0e0ce81ad0352068c5088a13142a00e406d812a8e93118c5178a330cea28d470b86cf0e92248c5fe92cd02fa06b40d4808b1422284c01c802c8e93118c5178a330cea28d412d8253258600bc513802d006a00dc0458a11142605f42de809922521d24486890b143a28e45cc8941044622140418a21069a44c61d08a1e9c2f14046e786d3144208848984af5946614a4516867b0a021dac2c2863d147a18c4518863f142e17642e6862509ce4b7c50e847725c2148c5138e17144a06c444582ed15ea05e270bc5950dda0ca43d58877117a230c51d8a390c161ec42f28e16a5c328cc33d85010daa2d1c58786c9144e28e401684d50b2a1794441802f0a2a25fc4c28afb13e205e46b081ab0362069450f8a13144a39bc50a52df946614a4516863d147a18c4518863f142e17642eb86250cf61dac280823d062600b416f82db0af64a24017844f04ee09ec36a8b471472288c51385e5110613542ca8515130225fc4c2895715f627c41ed81791ac220740d581af0362287c51d8a1314223fdc5124f69945a149451784fd05c60bcc17682f51422286451b809b1622342c94f8e21144211647b48a350cf608a4325820b0e6e0dcc51384e322d6254c354887713ea1ebc4038a390dba33927b4c4fd046e1dac01685d90b09343e5198675146a000c1718d0f14364b7c50e82f305da0bd45088a19146e01e45c98b110e7a3da4272865f0f594b7e5198675146a000c6878a1b17d6006c96f8a3706160c1c508803b14314b7e5198675146a0b8c39e876d15822a143d38a19168e0c142728a1100f2197c0694beb800633c4508830b060a28dc5f58a189a1f0c0417c82e705fe28dc50c8a1d14222b0401d85572181031e29482e30cf21cd451a8e1114724b7450c8b9316223a3c51387a7115e22ec36e8a3d0f0628ec3e780c717ee2fac0fc820f1436287c20d87b3157a0d22063c679146a0b8c39a8e1114724b7450c8b93144e1b742948a2f09d600fc6858a13142216340638d0f25054b7633c8a350a5228bc171830505da0be436f8a11143a286c807809919e201e451380d3005e00e4275819d03ae284c0818a170bd623dc478898515f6144c2b1855f02ed031e58882e305fe286c39e80c71c223a3c51a8a39115e1b742f58f5714794b6e43b88890cd24b663198a3ca5af113c22f845b08aa118c50e8a21144628f407d87e704720e6c319833d0cd212d450f88a525ab105c51d52d3800614a451788f917fa4b3422d8463144228f407d87e70c661784334810709ee22ac51385eb14712bce2da800309ee17cc2948a2f0a421a6428d8b8f0cf6) (ReplayFast.packedGroup 6 0x28842f1847526472f9c0bc53218c52000c280802d005e4c8451c85e91106041447888fb15f62b340bb85630ca94c860018501005a00bc70985e30bf2041451388f111f6162457d8acd23464b34838888b089e288451283a91dd94c7e00180f70052008c2ec8a17035641c45179319147a11d498ec62b02f14c662948a2d0cf228cc00185010eea16146298587175a2e3c50c8a27006e179c26a918b820a2a2484150718c524b340bb845b08e211d40478a25143a28f498c8a1094bb28c433c8a330006275c4858a5d145e14ac2c49071033a070c0e081ab144a284450b8f952122190451b8a19147a4afc3ac8037110e04243c388f70d12261484150719462242c52e8a2f0b1214ac312867914661f744d8865510ee4c6c50b8641147a221c4458a37144a2c3c8388817101e28641da87af006e040c50f88f303fe462a98dca2f0c4a000c0b592cd02ee191422d84710116023c5128a1d142208f498cc31b21292976312863f0c7a285c51e81ab14b94c5e22786251362242c0e18179142e127431f8a3d145e222c2c48654a62b17ac084417b8a0219e4519907b044203ec01687e90dda096c0ff81fd0d22287c50d817b1426040c084819d0bc6179c2f585e1146228e42c08e610a56285c05781a90b7a319c512417b8cf228cc376850101f600b41d0915302f6178c2fb85110a2a28c42ca855d163d05ee227808b0cf21fa407d85010bc204c4312818f0172067450b8a2525be05ea989c2250dc20962988c46108be28f450b87d9261f19042f0530d8a5228bc0488587018223bc4ef800301e215149868a271afe13dc2fd8041146e147c3ae889b0daa1e3a986c529145e02442c380c111de277c9858a311a8e28dc3ae889b257e1e3a985c09101822b1c4b388ef159a23a454a8003113a17948d1865523ce28f42b2844f08b2144c51086f50fce2b8450c5301a1ea14a4517858d05e6030447288e911de2b1c57d8a95159a259c9808a31242a285c983c45f02e94c062c682f323ce22742f2865508b21594510851307561bd450c52158a52074c31a902f0bee39f451d8e8110ee461450a50f5833a07140d681b91462285c50a8617235135366b48a1d0a5228bc06b81e9039e3cb45188a17144e227422f86290b1217946a6444d85460a7413d844c9d3f0ffc20a8401082e28545118a3b026a020430d81669cb3118c0d68e5914320eac1d68a131472221474f817512162bec4698961020e040c25985e30bd600bc1858a27146e2d1c27b90aa9d3f0eb451c8885073e287c1d58a13035a118c045808f011a28bc50e84fd1d7a00bc134810311e2234c57d896502f212cc257862b06160bfc20b8a31146e286c51d8d470e762afa72cc1ad08c602cc1258ce7259a05e40ba8a2f0c4a18ac045808d09fa28c450e85e1047217cc2fb8e1b80ba00b2673c305035a118c4858afb11a62584259888514720ebc468ca130062040a05cc5d90bae17341d380b920022dec5be81311cde28440ce81d1142a339c4688a2308f23a7a673c5cd074e176405c813103a2285c0ce8b7b1422000c2eb86250c7a484c90a8a2f044208cc11c8a35011e286450e876302ee3a8c1778add99ce2432468ca171462189451e864508de14a40bc8a2d1212019430688d081730e9c00185d90bae1734312802f003e00fc01c9213073231d469483971432284451e844f08f2386c50e8a1705de02340be8341121a39bc5638a1503422b7498080b91d22286c51b8061145a1cf41948e589d47113c235847108be288c5108a25074e484c1ca833d003e40026d7c63d145e1d74178890d126e17642eb82bb044208941118a35144219e490992df144931ce50b85d90b9a189463986330c7a4c145188a2f143a06c40d78093144a284401c8b7b144211c41118ea306e531ce50b85d90bae17542e68625147a36bc2948a2f0c8a1d649608c7321ea4c1c110823d047228d433d8a210faa404c23a8db7261313ac5135307833a4bfc016808b013205f4508890d061206b42c98b99144a498457e8a38a1eb1d64017801f0072010497f8a11144e0c242c9808f02fa24344908b99132e1e2c275825b146a1a2c7e74c73947a1d640ce8785049628743c082f1012611dc0be890d126e0aec1108225044628d451086790da628cc87a80390082284438b81ad03420ebc5128a1522a60e5c7378c72a1eb1e1466f8b7d14721c5c9628a249b5f17642ea85cd0c4a28b429586310aea16045188887036206bc5128a1100723fa45bd925721ea00b418d8a21144e28e41108a1d08ea1bcc2f283730eb6301c6d753058c6618f42ab852aa607285c2ec85d70baa17343128a3d25f64bfc0bc890d17324c040168581013228bc322852b14224b04184859324c228e468b8a2503d62bf2980cac7005e00e40208a11144e0c242d286f30182023c51785290c6228b451888871c194bfe2318475144a31d45104e0d958e2e6470652fb844208f411c8a3514421f5423a837d21db2f1c0bc4557942e28c429492f70c8a43b451b877125f628446b48fc700720c7c8788a250aae1e743d352fb8a5228bc2e686250b22023c0bb890d158e4bec060802f006a4bf67668a26a5f7175c2e682e305f60c1450d8a250e7a39c445892fb0f4943b697b8529145e17642ea85cd0c4a163c8768a110612023c0bb890d158e03040178035144e)) (q (ReplayFast.packedGroup 6 0x208415e84c6a67728c451281c5266d4ce633c8a33004217342eb92cb0c7e28bc5188a11144e286400d801f003a00bc9819337818215a4287869104b54cbe31f852b145e00842e685d7259628c4312801b003e00740178a350cf61df427585130a1e17942698a392606030c32980610c12156434a873f0d3a203c40a83c111994c0e0ce81c50376289450a84871e9204d4858479f8a52289c059801b0042191c3bc879f146e172c2c2863f0c7a46be63993028f3f1de46a78529145a19e451984d50dda168c00d801f004200bc9958a390bca420c4bf8985152a0f5c60389b313e223a449191af147a18f4629858504b61e7c34790951ece28928d7c021003e4cac51c8679146600bc4418d61143e4cbc8d78a24a65f008400f932b1472006c00e831d22aa0b7c5109327889e1f441bb4d4f8036007c1718309060a0b7c51b8a250912353c51e51d58072284c01e803b2642016c51c5097803619e48ea8a11007600f450c82ed05e20b945128a371436425c6b48a3d15ea22c47d5852aa3ab007c28082f305ee0bbc5128a3714322c440219097147a3e763f18f9c9a9f0b8c00d801f005e14043b6932b05be28e422791d514224c9c50c8b11008600fc3698dcf144e284c3e68a210bca07046a75327889e0b8c1828a251916120450b8a210c5606bc3e88179264b2f1c1bb51d58a02007c9958a390eda0b8c00d8679007600f46b480391432284c9908a2f15ea286c53f82f91449425e8a482e30cf21394513801b0c8e4c94508803b1ad228641728a1b15ea14ac84b873d00f23ddc8ea5325803e00bc33c8a330a02168c1778a19007e284c2f381c1020a23dc47d8985159a468c51785290ed628b494484d514721ba428a514985c6007c2808877264a28f4441887d111628e451d8a25161e4cac9448e15143a1dac29590970e72152c2df85471422017417483bf1436110414f884b22921322992c87705c6006c00f85010fc61da494486d314722c4444e888f1432289451d9095143a0b941778d0d9436284439d924891c319e4519802f020623dc5638b9911c2261400d801f1232289c2d092bf0d06145426a86910d121a345168529145e15a42b2856718861e2c686889f110e0b8c50e932514492466490802f0cf228cc01e8043142228642d383090dce427c12d88771132227c44381ff1472289451e8a1f0bf20ed457648e1803e007428086791466178c2f385e9144e28e401e80430fba1bf47098a1114321b4c2bd8751145e21b42c89071142e2874320876d147a28dc44383091ae508ae110932f146e08ac08385e72452289a115c89f04421aac47888d315f6259499384b3142e0bd4183830b259a05d404a822b12322382914c5010cf2178c2f4922914714cd651a867b2666254447c81070206178c2f385e9144e28e427b870918be14ac3258c47143200c4508533386e61af41bb532f8a024cbc46981070bc6179c2f48a2714721bf4998cd7f0a414cbe280890b12ca4c9c50b8179259a05d4312862b145e022c51e876b2632314c2c28a39162235a444e8cc314320c14508532792ca23a428090e30116025c05180a514222874517852b05e616448f380c1147200cc993532d8006022c051932982ee285a98fc003045e2eb40e18317007602645fc827303f20eb41dc81071442287c47888f315f62ba41a484131436082c33d8501263e00b202dca270bce03fc2c4802f1432016c010801f00364ca451a84eb0dc22a2c28953298bce4ca447b8108a6534cac51b867914661bb42928a2d0b1226145cc85150a261a242b3878b26521e1a995c76d25114ca63ee82e326522894972889f161e28da994d095147a21f44438a3b146e35a484b53218036007c51385e70b1200bc990803b14321bd498a88f711f624844c289f50a2a144c2758a350cf228cc348868d04b62eac40082e3144a220c992d09514794c8651385e701fe16240178a1100ba070408288f711f626145669321146a13ac991c6dd25054c862928a2d0b1219e451986830aca479443b88991bd228da686c01f144e179c07f8ac70b1200bc6868a392646284402e81c10182041417b82f305d223cc51b8a2514362ba45889320a647179c5cc89210a4a28b42c4802f0076286498a8f7b04b623ec51b82ed05ca27d46b48a251436200443b8faa9a1b289c2f38ac71a1a03fc00f8a270b1200bc508805d0382030437f810505e60ba44798a2514362ba4990cddf069a287a686c525145a00bc01d8a191a1a0bc417682e5146e289450d8d6911863eaa838c03d0086284450c859105de02448da486d945e191c00185010c524c84992932920e200b4017886d020a28e447888fb15f62b349668177089e158c049808f0caa287450888990eee0b7c18f8a36a0e3000c11f823d14422874238932290db1f8c3148003005e007c08288f111f62bec56692cd02ee41c422785630126288432a8a1d07320e6c1d188770eee0b841a083f110d94ca63f18a2f0c5214ac00185010bce17a45138a390dfa3e3c92c802f003e010c50886d314321644047877702ee28744868ac71fcd4c9651786290a56000c280808b003605dc48588d3020e179c2f49328a64328c4517862902d6000c51e8645264a4c8499585e30bd2384c51c532b945e18a40458be797ce05da994ca39264f3e3c513532580061404368823f0bc2) (ReplayFast.packedGroup 6 0x1f8451e8a2108ea4dba42bcc0726be215c045808d143a4d8c9b2936f14714d960d3936326d628642eb85df0bb6000c9a38a210fce08e451e936500594dae9b78a3926d628f43f187e726d94dbe3ee87e126db28d49998a20a6d714a451680030bbe176c117802d0086289c2cc802f0bae1f349ad810511ee26145cc93670b0a351c51b92bf26d322045ea53678a5228b43a886cb0ee628d451b86dd0a1a220429c8786a6c714a451681a70bae177c2ed8003089e4d8c51087e10fd21f9c11c8a39146a28f4016846f08c600bc5118a2526ca2864021935b062a289c0828dab05ae1b742cc88f70ee609ec8f08a370606286a9b2c02f0a5228b405980ff0496017408185a911ee16145cc87510ee628dc18488810b3e4ce29b1c00326c24d1c50c4857a6be069c6038afb02ee05d442b8a390fb21f8451e84751441215e2948a2d034e215c50c8031268e040c51088f70fce2b1c51e8e9108ee118c1718309143a289451b8d47118e1dcc7584857889e177c2ed87cd00064d8451082330fd21f9c51a8a3d08ee118c42b8a1d144a029c18a802d05be00bc021935b0ee6289c51b86d917a94d86227847508b611c451e8a25143a1dec18a8daaa6bf069c6038afb0bbe176c3e68003145e14ac04781770c5a15942af8a3d19ea1f8c3f38a39146a28849a3837914321acc5c98a2700664a0c5448102a11718943188177011e28ba6e1c6eb0dbe467a680c003007a284400d801d0042284c01792cb0f9a4a445108d010fc64d7c36f8a349a03288400187ed147a1fac36286cb1b8614ac73b908b0b6a28942a692c9060a2214680535f8f9a1f8c7358a35144a0c146b6535b808600fc51385eb14254a4650985d70ba2000c00d801d005e1fa43f087e7146a28e451e86df26b628449ae8bd50bd228c47498a25060a06fc08188f711f6234c49089f512ca096c3fc84b3096a07e43d7844f08ae0ffc1a381991446287c0e6833d25212f565ea8108a6bb22144418a251d2628c29adc6df000600f49a48a2711f617ac4fa92990ffe28dc43b8885110635a45128e8d14614d46177830526a228729acc5d70ba2000c00d801d06ee4a6c2278a3503324a8c0e88a24a6a719e451980030036007c01093572382253c4f8837706f2358c227822310ee28743b682df0da60c7451292d9110a21cc51e51c18cf228cc37a80030036007c0178921126e4d4c9ac87fd13d2301c1bb8379089e088c50e82df05c60c4c8e0825aa6b326144908a330006006c017868f0d1a096c28a82fb0b0e163450d8af5145d4d5e00185e30bca4b2c51853538ea21dac3b68769145e287451e809105de088c23982baa69f19e451980030082289c37a80b30fda007c010802f049628dc38b83090b4a4d3c369875126a6253c4908b9904b64d56345878aa6a7000c1bb8379044628743bb8a3d057a11749a8cda714494d3e33c8a330006010451386f50036007401785d70fc628f4440909f129e27c41bb87ff089e11742f28199144a07ac518534d8006175c2ef85d10f9a00bc0ce9347129e254449088f9269228440d781ad034e06845188a251426285460780411cde28dc5138a1f06124afc6b6934b84b628d40ff8fcea693000c017803d0072289c98a8a12a68f1f341bb929b08ea28d43f18a3ca68b066450b534383422852607cd47181d4d060ce80b301fe07040df805d146228946bf8c0ea64f0074010824b016617849938a1300ba07042f98a30a64f008400e85e1033a006c00f85f7024e17f45188a39038a06bc5128a17242e39b40cc8a21264e28f299fc94f016617342eb933f038a07040d78a251426285c73880b919c228e45108a350fa24a6a99fc5d70b9a189400f801d1366259c47b933d1426010451391e5147239c451283050966113c22e8a21075e0e6299ec02f020541c62eb801f005e284451e82bd0b4e221c50981c120e24cee47b8102a0e30c245cc93390eb21d4c5178a350a5215ec51686d51c192b7e51b8309147a00bc50e875b20e228c42d3888715be2e6499ccd730f1e449651986db25792b7e0178a3d146e28748388a3111ee24344a78a092606285c31f8a2f0f022b7c23984611442289405c8a130382040a56fc02f20e228c444385a70eb6175c312801f0042218c56f81c50382289450980b91442088c1b94adf81220c240608adf11de1aec4ef8a35224a29ba981c08d08ee06bc0ba50718c4a18d43188a17145e023423b859302fa24345638fe7034e31cc5094ce1804217342eb92cb1462284431f8a2f0b2214ac125801b003e007467086d325121b545a3879d1472289c02e8a250bca220c05c8a210fa21ffc4f989e9136a301c8d18377260611cc50e4ce18cf228cc01085cd0bae4b2c5188a110c7e28bc2c8852b005e1db450e909701223384512888b1ace11840608ac71cc5338631f8a2f004217342eb92cb146228440178ce10082284c0e09071265f416c4744ce18bae1734125802f144e01743768e71017228e451085e511061f44111835f99c21ffa15ec5d70b9a01045138a11147a092c00d801f003a008401787850b4a0c2495f91af259618fc5188a2f0b92221c3ac878f13ba275c1eb89b5177a1e4c599932f0cf24ce4519933b18ea121c0e88f4914420af451c85e506af1f443ff42bd8d86175c2e69211078238547b58e6f102a22e41ab835f0272))) (q (q (ReplayFast.packedGroup 6 0x28542948a2f03d628c40e88a170c524bbc0bb89091312496c2828911159a24345cc8ac70b2202cc0788a370b924afc9b88a1b0e8a3fec06080bf005e00d40308a191e6e3f2c1de900109ca178c2fe8f33113228e27fdc30905ee286450e83bd1ff54dc618191f0a4b70ffc220813f24ab018c50d48698a5228bc0f58a3103a2285c31492ef02ee2444566890d158e164405980f110d23ffc1de83c1143228e49b7925524b628727ffc0f10992122450e936f143200fc8398b112002083c7ff536f806a3f9a434c73903a214a407885e30b9e0494091864f09921824244884b015e21a401690871bce1b24121530185c60cbc060803514314bbe29492ef145d2ade2fe8a390bee28c42fd8a270bc606c444e845b156e28b42948a2f0c52162448392cc956f116c2fe8a390bee28c444e81b10bf6289c2e985cf0bc616549808ab7005a08841b9894f12a2301c4c289b512c2195c661860d0a6e0b8c50a936b016a28440ed80d5019a35a403a8a3726db0c0450d536b8a1a145451a86e91f9d2ade0178039007e284450c8dc3060a2adc66153018fda141432380030ba6173c30385e503624c04510845b02ea24344858911158e2f14566837321ce0884016802f007202ec50853018fda141432380030b9e181c9808a19007e4a7a980c7ed0a0a191c00185d30b9e174430385e50362370c961802d224200bc01c844f142205d418291e112194b0e6e185e5036208e411f92c2a2430e64093802ca2371f9c7168a2701de022c01280270732484c73a85e1075e289451885e3147206c444e8dc30f2e28bc294809b014e28b45088a1d0b3a0c145c08035156f47844b347978c52162460b47958fce28640778641093a38b47f88a27142200d49a89121144a1e543cb808b004a009c052839b073239d42f08a2f07420ebc51881250b1a287c1a08a39038a065409a889d01822854563841522351e5e3f3864122422894077849d1fe228449a88e2d144e00d40cd8199033a071c0e98a15027228c43cb839b07320fcc19e83ef02420ebc4378a1f05ae438c51c8877143a28d46e18225156d1e5e0ce8e2d144e03bc98047958fce19048908a25143203bc24e8ff114224d447168a27006a1e5c0cd8199033a071c0e98a15027228c43ca9301844200ac11f85e1146a17f409286e114720e5444e833d156e287a3cac64101de12747f88a110fce38b4513819903a628c42d1819b038e04e41cd839907e604841d7886f10ea438c0168a3910ee1e5451a84e90bca48d451b47978fce19048908a251c5a289c50c80ef093a3fc450880350116009401380a3014a0e6c1cc85e1143a0ce429583a1075e04941a08a39032a0fcc980879710e9448624e80ef03a2484c877c0250331433e2fb81d31a8e40e2674c45904520aea3fac679146a14a45178969136a259c5cc865523ca1fd45138fe3146e1d543c74cdf92d22ff44da8967158e0494088819d02d6118c22d845f147a288450e87e70756286498285e11c5a13f45138a2f19be05dc2b1808f142207a4518889d23c9337e0ce856d0c52157c51881e9142200d40604c6d833a12cc255889d082a28c40ef8a14970f03c422d8af106e64ccc1108c6d14692bc64a88c0717fa25840ba92cd09664a9c5174383813603c401c84fd005a04c41c18a1715e228c4649936b0c6203542c285e104ba1b2c5a84383825604c431f8199032617841c186d1170e0524598825d057e090a663c40109552e1e1c180e702720edc249824295e314a4516803909fa495c513859501e204c4095809b005a08848679121144a4aa45788a1501ce18341dd83a1147228842f2845b21dd2bc627e80f10072026c92b8a27005a0884098812b0a5228b42ca90cf2242289495480db143e2e1c50c8af1146e35a406780d500ea0b8c18f8a1b143a07ec209845f198d2e1e01c80f1013613f4016822119ba2fbc674822f046e288451c8a1b143a28d49b082e70fa632c2578c03909fa495c51392bf01e2026c0168221026204ac2948a2d0b2a433c8908a2514320c1c5c38a3919be2bc45104b87943228942948a2d013613f407880390fda17941e38f29170e4b0e50e8fb9146944862948a2d0b2a2bf41de8c41076628e450c8a37143e039c2f28dc3113244fc50d82fd03f64482867c1310a5228b40d281b1142a2894737913f15fa0ef46208a1f143628e450c8a3705fa1c9c0fd8dc31132433a85ec039033a1fb4517852b1ee228c497b8629034a06c450e8a15144a024c03b8c6b20c605f451b8a19121a22642c786f1173229ba7b8c52b145e3fb40ce80f1007204c46498f25144a068c9618a15078e01dc30b8b1317263dc486080cf0cd621dc5138a37143a022c31292bf0b1605f46058a709fdb06740788039026204ac0b583ab16f60e8450c8a25143e039c0d88a3119264dac29580770c2e3fb4067866b05c6022c3128c7302fa28dc57d902f12c228ec20b90bca6d713f404d8631005a0e242f04fb98b2a22741768b81166e259c4b285371f714d9631284fd1e52287404d80f124ce28642948a2d03ce07a40ed8a251462285444e82ed170218ac3068969147a240c4da87e7028217842f190e6a6c728bc295862d259a05f40ce8093143a31c450980391f8e4bdc5128a310346324c62c8a1498e306740d581a9033e28c45128a1519260c6c638535f8fb2) (ReplayFast.packedGroup 6 0x1e3c326871b05c60bac3048a1b1c4e10fc09d84c707d60a7a207c3611472079c32485f7146222642fd8a27257e000c2e980391cf617441ee840f145a14a45178fc7143a1d746ff808b004a025c50b8629155640dc0be890d12162e64599878714de1fdc3438a19182a28ca81bc44f08e20e645104dffa57e2fec555c2e313b114b62758b20881f0d8451c81e70c9217dc5188899000617ec5138e7b0ba617341ee852d0a56026c5558a150c1a37fc1718327143601a4207872723762402207c141028a06942078a1714463fee23e81989bff285404d803903ce2cc47f480610112494450b81a518312aae001803903ce19242e985cf013600b41108361147217dc51888990bf6289c95f812907ba036c89f8a1f14362aac50c832d1bfe05645984aab85fa07ec5554f55a57e26145cc85150a261e1c26a86b7233d37fe1969267046e131c5108a35089e4ccc6048b3a8c9342fc00143dd8bc6192451881eb000603c409883dd007228421eec3611472192451885e303d6000c8e18a191b8603c40988041144e006c00f8021005e04b47fd8cd3145a14ac27185990c62455c2f08a370f9a0c249ab80e71bfe28ec45f866d249e18242bb903707ba3d544408a3518a628f281bc71b0e3e1c9c5198a1b0f86085435443dd8a5615dc51680f1238628642cc863103d6455c51b830926ae285403280b306c228e46e1898f09aa28cc33c83dd146937fe5168a1500ca166451c8827111a184439190370c461e4426a8aff13ba28cc5de86791bfe1faa9abc3611472370c0f58e6f143e4c0451d87230f6622347d6cfad0f214c0645f92fb8c3219b2669c0b306c228e48e18a191b860104513802101e207ac2948e4f147a334c737900b143e28dc15e88811f06178473e89f10f9a22fc79bc7f91a571ecc51d4cd39c9e006c07881eb142a334c50b86351a55334e51e8041144e14a4517858d016607ac1b08a3925de18b40d081771e6e243473e8ac7057a4c046a38cd30aa61eb27fdc5e30c9228c40f5800301e204c40208a270042470c1b08a390e2e455c607852b0c4a175c9ab8a1720164d0c7fd51578c624a2a7fdc529145e023c3248a3103d6178c1b08a3902ee000c4868e4f01e2470c563812d02622864073802f0082289c38b8f370b1a488406082fb143519262f1836114721794513800301e2010427b8131033a07440ee81e7142e2854508869f0daa2f445a38a19146e0c242d388990c922a5c5168529145e4bbc0bb890d25ea2e64751d26114792a5e3068065152e194a324c0030bca289c5e88a1909ee178c31286290c5619242f08a2f147a1f3436285290fce28d45168a2100ca050494d8847978a23fa34fc00301e2010409881e71422077450a81d1142e067480084f70c8e0d8451c8c5f0a3e1484516861f1bb2134c34f85871afe183403286a3146e050444c8901120a264456687230ca628ec315843d232e211c51e4e7b8b2a162458f4daf8a261a0c370919e95bf0f040f5860302590d862fe800301e23e2c5088361004200fc50c8e7b1ce2178451b82bd1ff6190450e8a1718e602347518daf02e90af651b803f1432284415e8ade9cf7000c1b08041144e00fc50c802f1f1628443e687e10fba288451a867b0dc239ec3818a37061235b273dc00306c200fc50c8041144e1f7451a86e10fb228f433d87e11442175c3e6802f1f16284494d8d6d129e0b8c17d830926a2286c51b8a170e6e230c8b58e7b0f4a28bc2c38751011e18b4275899686c3000c7c58a1101e217f41e08131200204bc0ce81d1142e455c50c89b9175a28846318a1d011a11c40ba890b178a0d843e687dd06fa08a451a436187823f5c40b8361098a09b28abc3c10bfa000c078813103ba28540e88a1703d606748008f8b1422455c45687d91ff639c44098a1d146e1f040468ea30cf605d46d78e12a2af28c450b800301e217f451e862b22ae287497d91ed145e14ac322808f0b22384c0bb8a350cf624343af8ee32612265a8f6c4fd23d9455e51e8a31142e0bbc0469303121a2b1c49b9157145a16740328f20a2af28f450b8477000614a451786450eca384c838c2bb044a28d27fdc3c10bfa03c445687d9102e204c34b867b1c2619049824f8386122e644c28529145e162c95f9261147a393c51885e511324a142b393389e6f163451e8ffb146e231c51886271e6e17944d989ad158e261457d9015143200d46e192850ad213ac0bb80c1260228d450b82ef1f06287280ac03f077a41cc197867921ba30548ab8a351442088450e86dd09d61d8c3e986c09ff728f42c680f110ee4afc7fd8a19007e2c1c8e185cf1462189c79b89b3135a2e6457d8e1f143a4cb4117802c9ff728f43ac858d10ee00d4184933913ba26d45de8f37018228c4048808f143a405450b4f37947a189c2c680f110ee02cc32a91e50bc628e45838afd11862864017801b146e0c243ac933913ba2ef40608091011e287450b848720e20662434c529145e07ac51881d1142e18a4977817712222b342c8886910ee22b48f28a3890d314a451781eb1462074450b862925de05dc4888acd121226244868ac70b22077450a88691476183c0a186530c9e0ffc211888f1126178c50f8a39146e0eec7ff48698a5228bc0f58a3103a2285c31492ef02ee24244c481dd142a496c79b8869074e12142644f3783ba)) (q (ReplayFast.packedGroup 6 0x17dc3318a3714264dec28b81a7037e285c5128199090639b45108a3d0fa24da228bc3571a8e28dc9bd85f714261fb484e8a110a2e289c2f18587005e041447b8ac70b96287417b91e10cc3030451680912391172e1ab85f7142600bc2f1810511a625946a38a370cc61fb484e8a110b9a006c00e85cb142e06646d2844f144a0c2c86545cb805e145c51385870bc60d5c2fb8a13020a23dc4c2936b11f627d44788afb1a8e28dc9bd87ed213a01743308a110b9a174400f801d0f3628f42e58a350cf21ddc51988730d1a12246e88a248f3726149b588810f364b345178529145a14e47aa479b88c611d45128a21074a30a21abc7ed213a284428b8a270ba2161c00f802f1462181c01f8a190f3628f44418357142e06bc31591e5136626b45638afb1fce05e497f8a1c86af28c43cd8a3d1106145c3f68607007e28646e18123213a28442e685d10bc6006c00e819926a22b4c55281c5264e28944a9848313ea0d5c5104ad3889e4d446e18da70932289451091e70fa23fe44b24aa594621e6c51e88830fda427450885e30b0e00bc50e8aa50a5228bc8d1809115a52a96518879b147a220c28b87ed0c0e00fc50c8dc3213a284451385cd0bc6161c00e802f145a4df49588a348f37145c3f68607007e286409181271462427450885cd0b0e006c00e802f0f36285c0cc8e6d26a2127c5128a1d038a4c349c2479b8a2e1fb4303909d0b9228c45088a270b9a17442f18587003e008401781af1f7228d43b486d30f3621cc227879f145e023c9668797121a452456380c08f3f19e451981af007e2864513802f0a521e7c5168a1d09aa4dbc552936aa13b145c01c8c930c0d172e51b8517144e17342e885e30b0e006c010801d005e02cc2e48e391426069c08288f711e22b1c4c28c071a26144c50e84eb0d761afc5178577252a113c24d837d144117262e585290b913ee628b8a270dba178c3f68d471ad228c43038a11035e00fc50c8fb90a5228bc2758629011e42749424fb98a2e1fb46a38607007e28646b48a11146206bc51386dd0ba2178c00d801f00420074516852b0aee4e1c51092132242289424d8fb914394e1e01f8a190b9a174400d802f0fa62adc6b68a2505de22c44e88a1ca70b145c513802f01661fb49c28a350dba4e1c51b8d470c0e00fc50c879505de28849c4c7d31ad94e1e28b8a270dba17442f18a2d0a4a28bc2ba8577003a00bc27e87850b9638e473592951426289424e889b14421f4c5ea53858a2e289c2f18a2d0a4a28bc2bb801f003a00bc059867918a628cc36a84d526d62a541eb89d712464e1451b85cb05ee1c7c7358791113628929c2c6d50a2e00bc3f68d47162228c43038a190f2a425c5109383844609629bec02f0cf228cc2958a2d143a4df451b8d470b5628c45138883212e13549b5897f130a2a5457d8c07136623a48bd93031426285c01f8a19270217449939178a70314ac27f85e10f9a1fa464a8a20a6fb00bc5168a1d26f622043ad871f1c3e4df42d48a2709aa3cea9bec9dd17fa28743c280b31462172c981851726fa285a64ac02f143a11cc33c8a3327024d6c50c82ef04460ddc64a907aa70328749c08a3726f622049be8e1ea70300bc2958a2d08e619e451985ab144e13549b5897f180e0dda9bec9d7166628b42928a2f09fa03dc31f85e10f9a4df4519867b0fba358c51c537d93ae2ccc5e28a2d0a4a28bc27e80f70c7e178450e8679146a4dfc9be8a38a6ff1f343f087d9144228f4114847306f94df65168525145e13f407b863f0bc21f343ff937b8dae1b8c8cf5379838222642cd803106122a6454f53779b86000c6bf852909ee4ddc508809b250200f42c28a350ede28f43e787ff13e623e4083819d0386310451253778a5228b40e080310b3a041454c88f7153e2b1c17780bb143a022c65252f580864a7a815c7cd0fd21f8451a8a3911321b5c3ff464b8bc617a451c800325ea040c47b88f1180e192c51080fb2055192e49080030bc6192c00e89190086178451a8a190f9a4a6a325c003245228d43258a1926eb1b6c9b9c30913854bd6001802f006248a450c90bf946a419e94f864b1441389e090812501e2067427b8d7f193228dc508830b217e28b429585a90af215d47138a31005a178450b82210f9a0e240e38a21142a0de4032860d20ce254285fcd7f146e049409084f719322844185858701e206742948a2f18be16d436a8b8f17a228c451c8a19113242fc50b81c7142a46ec5109251147a19042f087cd0d8a28d43aa929b26724ad64ef8952a4a349843e8845d256946ee1d08795143e28f420a91df24c142fe27b8c9914220c2c44d80f11c4e28bc295808f0c524b4462f817714422f4450c8ce725ea28f2713c0f10af215d40168b870bc20e245104c99a4ae32626ffc7f7145a30660328c178c1a30623fbc529145e4bbc3148c168cef079c32485f7146217ec5138e7b0ba600e42e7802d07ba0d8451c82e3065a0ccc1938a19146e286c6e18899081e19dc4ee89d707ae26d43c9864d155628d435a86bb0fee142c29b8a2c9557370c1108679146607f412947f78a5228bc1b08a390f9e13ac51e85711cda4bbc50b46778f1e1e4453786b50e4e1c84293c5270ced0fae95f8e7b0006022c01280970136285c517852b0c521e5c81b875d034a05f450a890d122201dc5cc8acd0f0e) (ReplayFast.packedGroup 6 0x8f43f186d30daa19e451981a72292289c5e88b47143228dc01883092312040c47b909f10ee226c7c15149834e00cc2f5810511ee23c44c28afb1a9e28bc2948585145a161c26a85149a9f069c047858d02ee159494142678eee000c280823d0fc61b4c36a879f145e353c5098267005a02640518a11142e069c4368a311c76289c01985eb0b1a041447b88f1130a2bec94185652659099e6a78a130eee000c3f18501047a1e7c2958a2f0da61fb400d9149146238ec31991c100762c441338a11146e0b7c84a849f0936289450b8a2111360c2c0df92d0a3831ddc38b805d115e0c7c439924910d6125439c8822a293353c509877700061f8c280823d0f3e28bc36991d5264228445a381c11f1b238451b4d4f8eee000c3f18501047a1e7c2958a2f0da638e45188f8d005e475401f8a111432353c2c88663142e4bdc314808f19653e3671c8a310f3e28bc0168f810116285c97b92f11c5a178451385e30f2e21dc44e8f8390e61224512479f8c7a029c8f6858506ae178219dd1890612370c4908b9926721d5451a86791f1a28ca02cd1890612370c017805922922b1c5cc8e0d01824ce4516856f239101668c483090166370c125802f00b201743318a171ff2243419d8529145e023c060817711de15ac4ef9338867700bc6e19189061202cc125805900ba198c50b8ff913e2259c47b801b003e289c3c2852b0f3e2894259844f08c6115422f8a3d144628743bd833a8f3f008400e91890612370c3cf85e30bca3e0c9178a308f3f008400e802f0f3e1ffc51887cd192a48ba8c4c5930b3e2c7a8a4c8f7213b00bc00180412033040c5094ff9958e38340608a2d011e47227c1c003007228443318a1706120104513802f07ba0e9c5109347269a3e0c4a74fcf8bd22f523cfc02f0082198c5138a17035e1fdc516852b25621e7c51a4fb980420074059824b005e284c02e85f30206178442b88f099a7092c010801d034e06840d78a13142a28c402085f7118e289c38b85e1146e334c3e683090b4a4d5c5164f839b863e0c2d28e0d14593d5618281ad08c612cc4b3896117322bec9668175145e02342948585143a28b43a887730a6628da6d9c7cd0006198c9484c958bc617dc0848a1290e3006c00e8a8d10e228c464a8a3d110221e44428a37147628946a381d90332064c86c9018992b21c45188a8d10ee198c50980b30036007c010801d005e39ac51281bf113622440818a37147623c46038ad314422a943e687d31c7628d402e8c298ed22c443694ad38fce127471b839b10de066c0e683f302712a961bb844f08b2114450e8a230ee24622438ca8d10ee198c509801b003a00bc0e08899111e220c44e85e9020a28dc51d8a3d144a23c4736848b180e072c0cd8139103e21bc43887cd0fc61f9c3b88a35144228743cdc22906f1198e331879b151b18d43208a31110628f23cdc01b007e198c3cd8a21003a28646e188770082289c010802f26a22a946b68a8d146a253c9a791c10bc6179451881d31a8e19c2552c7cd0fa2178451e85f7024639b4518889d14492a3694d9359146a4d4c9a7479b8f2a4d7451e4663803a006c01f8a191b8601045138021005e198c51885f703a618d4965819903264d443e6844f0f361fe4546891b1242301c4b3837714423a4c2478387144a288c09c84ad245a100450f4a8d84b61a3c5198679146a4c4c6b68a1d093228823cdc44f0f9a27c44f48921180e0ddc51087e9093228d49898a1c8cc700fc50c8dc30082289c059802f0bca39ec331863f0c8228bc51e82bd267e33844c28a3509d6144a331c041144e179400e801b007e28646e18663033a07140cc8a25089e39b42418a3d14421f446d94663807e28649a88041144e39ec2f2801d0036370c010802f0cc628d433c8a330f361ffc4f88921130a096c432c69126d51e6e6e1802f0f9a178409381230332113c3cd8a210fa228f4736849f144a2874259822312ce248483d479b889e39ec2f284830932289450e84b32616259c51791e11639198e73d8a190cc61f3c3e98a3d0f2a2882331c5e51b861ffc4f889f3124226144da851323ca1afc312935104b1145e1ab858700360074017819d0a2e28dc6a38d7f1ad228c45138a110bca07140dd81af0382289450a8a1714262c1c7368e6f143228f450f8dc31106198c51a87cf0ffe27c44f48921130a301c289929b0d7e288412c80b926a1198e6e18a11005e19e46708a3326a235840ff8a8c8a2f06742c3801b003a00bc9bd8517142200e4649803d142628c451385e90356070c44c9349142e289447b88fb1cda26144fa8a3d26d64a644008a350b971a347e745178f0a06741ab8587004200743f680b30a2e284c01f804114321c5c2e483090b96285c63981a1035a178450a8a250f9a4d5c6698a2c8b9700fc50c83090f0a02cc02085c90fda1c5c9bd83570b0e006c010801d005e18d496581990b96289444d8851145e39f44328a3d1a2e49444eb8a210f261fa424c8259146a089450e45cb803a006c31a819906ae008496585870fda369c2418e6d19a61fac9c08a3c8a2f02cc9bd819d06ae161c00d8021003a00bc3f680ff0382069c0d981bf1462285c50a8a250c6a4b2c0cc9301090639b46d287cd147628843f58a3d111a32542da8bd526b601721abc01b003a00bc3f685e30b9a427450883571a8e))))) (q (q (q (ReplayFast.packedGroup 6 0xc27e877b0f3d17be00182391b8606b44428ce708c639640bc92cd02ea176c2eb862b145e022c51891ed1eaa3ee4090885081d7178c1828dc301d6262c259896712d2258449088f917fa2a3c12c825b04421a3c5198679146a089435c8a1d10c6283c31280fb122a0e441cc8103142e176c509862d0c5605d45178a31011617bc7aa866710a1262e2308463143a285c07c89158006028c11c83990bb636cc01640eb833a06fc0d68a13142e03ac0018663026117be32383050166178c00180f101fe262c1a2833d1446115c42e881d0f76278c48a8205080612b44b38963158e255c2f789e1833a06e409689a581b628524c5c1f90f5e287c1a087b303f628ec50d84370e8209ec427919b054117be1a2833d1446115c42e881d0f7627844f189e5122a269410285ef0806437c1ea898b050e2b6280ccbd51b32221444d8a31147a28dc3f386330ee240ea7cbca2f0a4a28b47cf8a3903d240bc7cb8a3a9f3f07a43018ec91eba000a7cbc7ed145e157c2b18525145a324c0f485f7000640e48068039159e430c51e8a250656285c4428a1b08c63dc420d8bdc9e7f1ba436e919e9dcb073c0c94ebb9ad21c1c33c809917f2031c3508abe9b6b226c6da4c4b805e00fc80c483581f21f845708499143a127451e8bad0f7e204440a88b50bc6173c2fc8a3701ea289c2d3875b005e4afc847878e82ff076451281d3039a038450a81d7142221dc0ce844f08c2117422b8a1d1442288c75d88bb146e0c2c77284b507fe106420a8a1b143e09ec19e83f707f205fc0c0883500060dac11c821505c2312c1cd4ee5889e07645128461143a1174510845714463aec45d8a3726f6075c508830b23121964333887712ce2e643c78d170ea21d4c5178a3509f64a3275dc1d9144a074c50981cd142a075c50886650cb2199c43b819d1476000c11c80a31bce46144b488f9020600bc0198eb3144d379e17182ff05ae09ec50d4c558a02000a5bfcc5516fe28c262ac529000600ec5178c93172631fc5138a170352407450a8c55147217ac08388f111e62bec4c492cd08be2874678930d218131560018c93203a285401d8c7f142e06a407f8bad18aa28d433c8f3f1a1e0ee41d68ebb143e28844a0841508b625942554c55800617d46498de7146e4b045c98a2718aa2eb401d8c7f142e14a451784eb0eaa3b9400192c10352324c03c855514364b6c969830113ba1e3a772c5f5000600ec63f8a17159e43040688ddd143a022c0118027144208a422f8d8d0f9a36da75dc003175a00ec11b8f3f04de0ee40fc8a1f01ca0d241ff84151c7e28526f3cbad007614a44608e111bce3b9475d87351f2e1e0a62ac0030a5228bc423858b0cf23e7c51b4b7f800600ec5bf85e30bd2179c51c8a27175a13dc62f4b7fa5fe070c2948a2f020e23dc47888f311f626145cc8afb13122b345568b7f1886161c2b18c5526512dfe97f8003007614a451786250abe18a42b586270aca285c51e80f7012e2fec0e48a150c1e28ec7b68a3718aa152c2a485b9144e4afc2858a710f1e1e1c50e83010d12127c50d8a331fea082c5bf4c55800600ec04b8bfb039228540688c55261b018450d930b883204fa7b6cd6911463db297fc877113e225c51b8a3b1ad20cc47b652f183aa0cb45fd4c598006041c4788afb0a5228bc43686290cf6310c0bb808b0126031c50e8a37062e08bc44f8899182a28941df8a388c9f1494516802f0bbe177407b802301f6174c2ec8a1714423164314910b144e179c3278107144a23c457d9054a21714945168ecd18be28dc5c7858f221628e2327c6290a4a28b40178c590bce00dc0198e7b020e310c50c8a1111e223ec43b832d15f62b345fd92cd0c9e0784227847508ce285451e8a230c1e21bc40f8a3aa4ab283c53c801d004603c450980f7142e316492a8102a52b289c2f38a30a4ab283c53c801d004603c450980f7142e316407d8a210ba600a447b88f1158e2e6457d92cd089e116c23a847108ce289451e8a1d14464a54508808f02ee157c31480bb018228c417192bb05ae079413d925514294a5650780fb144203dc50b8a79003a008c0788a1318b223c457d92cd08e2287423a8a3d08b6289422788f7130a174c01485dd0636319484a82df03da19ec3b88a31146e163c31481770ad24a4451385b909b2146a948d2bf0bce144a62cc19d034e067c0d58a11142a28c46498c58a1eb178c2fa85f71b5e28e4509898511ee4c526c6ca0f2596178450b86250c66265c51e890d08ee05f20f8d0f5037e284a063c0030a5619ec39a8b11145e342c6c68d6906622f8c7e280d5144a31540688877144e067450d806100ee15544238a15083204fc47f89051312234c5668963018e28c40f88a17039e284c763c5e7020d07c6518819d02d618a40f891e51d8e28e2063c19d10ee000c6b48c7f0cca031c50b92d70961211e001867b146a161c73d8a31108e28bc295858b0b1a157c2b08a3714222c4439a83311e32342c74787a71c22289463f8877115e28e450b8a3d0f061f3c231809926c6243e4878862908f39ec5188587000614a427e8a2d0b32165c2988535142228dc6858bf101360cc494f80d518fe2894510819d03c6285c22d8a150282211c999522f943a0b8c1728a1b00f23aaa8a4cbd100aa14727c1c00304ce03c450980f7142e176401187770a02) (q (ReplayFast.packedGroup 6 0x28f45128a2306820bcc44181c51b7a468c50a8acd080a37ba057c003007e08cc0788c55005a022c1d59153089e19e451983531462156c0b5862902fa24345cc8dcb146e3d046eb8319015d372e01f8beb0af50d4e53c83ab000608cc01f80f1172617dc8e189b72252074c0ef8a27025e28940ce8a11142e2854073858d137228e479f906318aa454c3f4802d072e372c1a98c2aa0c7023c51a867b182a083c17182710e0e28dc3aa889b0f1e27745de8bfd26e24b3450d845f061a287266ec00301e20eac81b8a3d09d648ec31389ad0ae2282c66e8399211a113c512888b10c53376001803f0ba21f8466e8a39033a17948b450378fce12741cc5015946a1f4c94d894f173219ec6e1800301e20bbc6b6802f006a289c2fd8e2d09ee42ac0168699168e16042c38a37145e14ac6d98a6e84ab0a9451a83a714420ef450c836114721f4c94d894b15d2253c49082270cf6370c1d98a1f00060d3412983490f5e1ecc17182e505de0bc41ff8a3b1436284451b87331ad2079c7f482551a75343600180f1143e370c12586750cfa1ed40ff8a35043a0d3462a8943128e24844fa8d610ffa21dc3e69015074e28843e88a3d04ce38e450e8a310446223c44c8253147628dc17182e505de1da468650158f9a000c0788dc3202a287481b825305c60bbc1788a11146e35a49178d3b1fd140de00180f10442088c9038a20a02b1f3487d826714421f4451e4fef8766287c43fc7b510fd3dfe0e081a714623dfc50b4e598b1e166c58f4beb9132227c51c836114492e0e5178525145a4dec001803f17062874117857b146619e451a87550f1e0b8c60a83bd07562894510830b06021f4c5088a1b01323f245f5807917f6289c649914f033a28c450b8b758c522dd25c1c00301e200fc2928a2d0eba29c43c78a2505c60bdc8e183bd142228c41ee906303ce17ec2e88bfb07d6289a58ecb1d14724dec0788c55005a19e45198581145e14ac5c18a1d1b6615ec5378a189b672264440889b146228f47278a24970703c462a802d0b022c7451c8f8104ce396434f8645144a470c50c4b1d81e23154016867914660d842fe8e13144a16049738a2f018a2e0c6ba8a19143a1a7e98291ae8af703c433a8a350d3e28e45d687dd0bfa384c2bd80c48d3f03c433a8a35163a28948e183bd146236cc51387010bf61a7a58ed37b0cea28d472c8a1d05ea35d43c88a2f0e3e2c7272cd37b18aa00b48f68267013228bc51e8a11061649826d9c0f1007e3154016867914664dec2f28e7b1b66285c5c1cb831f0228726d9ce7b011603c46d98a11013602645178a1d0f2e35d40ce8a25160e0ef42e883ea9b6739ec04581af0f2e28bc29480a7145a287438f82f70f2130168e18a3106c228e444c8e7b077a0f7401f80f10f9a1f4c3e88a35147a19e462a823704ce28cc0168a1d01162e0c50b903718092e0e078802d23d6025c5178a110eba0bdc6b949a586c228e479f83bd07ba00fc4d28a37162241cc1978275161619e486e86a1044228d451087d316760de443b894f22d6405451749a5a38628c473d836114723cfc1de83dd007e03c444c87ff0f9a2e0c50b8db3144208cc1cb83992426113c23c8a3d068243f40ce81a5134a04a26d9c36114723cfc8e18a3111322e0c50b83bd07ba1ffc3e688011cf600fc07887d10fa628f451a82670cf2315411b8a1d1466217c01690370d0e287c045893114360bac3c889dd17fa30160ba819d035e0fac5084b8386c228e41de83dd0ffe1f3440081d1211a28843e887d3147a28d424586791466217c3d88a1f147610f45c1485fa38628c451990730f6a28dc353c899100105ee50e89f113e624844c288f904b24c4c1118a3502f628822a3c08b0c4a06740c393288a5b0c9c03c85290a5a465c7028acf000514b61938079053e0a8c2948a2f04f6287412a8a33043a14b42a38c931ad216e4427884d146228dc5138877114e22e440d83ed0dca28f451c84c70c4e17941d28a2108e6217a296cacf01ae034c13080b108fa131a12aca1d064e01e414f8277054607e42948a2f0cf23f2c34d86a7146a28643b182250a5a38147f780d701a628dc017808b05e2301412a452d844a14a45178763109e156443b88bd114e22e42c385b9146e28f451c8a270db20bc43e7852c99cf07847574cc792162f1446981070206331c01785e3000617846738a19006200dc96f8a11144e326434c4ce78bc6178400182a519ce28841b99333044228d4016822b0b0228c429580af0c662dfc19882651ccd339e2f18003075a3af451c85811b6a17ac29592fd146d331e0018c5509ee28d451393330bd600dc5108a39075a286259fc8f917fa041c0bc92cd0bc6189451784fd0bc1234622f82f3011a2cfc66345ef942e06b400183050bde113c1c38e59147a126c2488a1d144602340ba890b15f6234c4b08cc7143e0e8446845ef860a285c0d685ef143a023422f8175121a2bec673893712c228f425991e71b6a1f9c43b8a31146e18cc43987510ed241c22f7ca17000608e42f78a3d0fce0e6c3338a2f1b6621dc44e889b146228dc319903b8ee221ca6d9ca17011e3e0c51a87e7060a370c12581ad0006129c3f6879f08aa288c19e8a1f079e4c147168a27006a163406088e9158e1e4c599896704b2096c25a86bd068e1fe2547d1210bc11e7e96784b28ccf) (ReplayFast.packedGroup 6 0x2872692c96717ba12cc017803708b6289c7598a209a031d448998a2f0eaa1e7c3ac8a3508b628f462a87e3144203ec2f04bb781ee025c0eb81990ce2113c5db4c6f8a5e0c1c0d481b52592285c50a86170c32025c31a852b147613f444a858518d71d4499c4bdd91ee259c08481030bc606740d481bf036a070c50b8a11142a28c407b80970c6a06646498671032619ac2278877026a18642568a2315e7101c51d48478dc21bb48cf4551a2220352297c52f142615442fd85f7144e39ec51845518a5e284c00185870aa228446f79189144e28dc27b8b470abb01042904551800614bc509858700721544517852b0ac6157c2ae8a3103d23c9476f8a25142e211c513858b146e3e7c7cb902f207228e403c8077147628f44428a1b142a106c23181a317b9211e001852b1e4a289401c81e9145e3cb480984f719222d9451b8a330cf6343c01286d50d8a2e3c9628a388abb14bc5098e7b1cb2289c7968a368aa3000c2978a13007214a41c184fd24ae28b40f48dd68a5f000c2c38551146231ac2978a2d0a5614c429a84fd0c621574508809b0b0a15845138597146e1dac7cd80030a5613f42b08a270c62026c2c2876b0ede28d433d8a3d108e28e458788c1248e19c43348a150c4606740eb87bd0282285c40788ff178a4d7a423c6e1006e17ac3e78bd510ee221483886708ac32b5c5a4455d8aa228c4001852f0a5618c427e8c6b01fe161c6f79189144e28dc5a48b471c6a007400d93411a4a28642f08585146a1dcc50e855d147234047dc8a168abb4dfc4a888f9213914be63585511462000c2c38529145e158c2af852f142237bc8c48a27146e13dc7528b93168e469c766854f143219ec00e855d1472384470990b905c61d24512455d81fe340450b81a7213a2ebc0bb452f8a5228bc63585511462000c2c3855d146a19ec807929d144e28dc423900d0e6a286451286e1006e158451c92dd0a5e4c522b0c037208238440ce82e3063e040c50e88f712424c4a2aec529145e154451880030cf2157450c8b930ac248bc513455d98aa19e42948a2f18d6154451880030aba28e492c87dd144e162c01b8a3724aa403458785e1144a4b943a4455d946614a4517855f0ac631ac2a88a310006161c2ae8a271c1e2b5c269854d1d9a28dc4cd8a25060e2bca4cdc0031dbe285c6e181ed15fe31946138c67147a287445f8a1b08ee28ec39081fd02fa1ec44cd455d946614a4517855d0aa228c400185870b16470451b8d0f201a2892635c5511462000c2c385f30bea289c51c8def142231ac2948a2f0aba162c51b900d144a31bc33c8a330ac2343c8e08a1898df154451885f5147231ac2f98a271bde28440018529145e162c51b900d144a3cfc2f18587146a19ec4238a19006e4b74084852f91ee248412c89c30a5e2882635c551146217cc5138def142217d451c8f3f0b9a173c2f180030b0e28b429585310a6a165c04d8a370b0a1dcc3b5876f143a28d44238a3d14321f3c01b822502122f5447888f3110a21e46038989144a28ec1bc81ed21b2288450a935d0282067c50b45518006161c73d8e59144e28dc27b8b470aa228b4295859d14222b5c623809b1606178c2e685f90b0a28d451c876f147a220c9bb90671431154673d8a270006396451b8b4709ee161c2948a2f0b22284456b8fc50a42281433d85e30ba617e42a88a3921e228742b08a1918d628940e18c6f10da288450b823f2033025c8714c6b8a5231ac0ce81d510da285a637c1c305da227422c8cfd020d1586001867b18de0cc45bf8a248a5f000c11080fb0a5e28c473d8e59144e28dc56b84f7005a026c04b852b142e3f140d5886d0cf514be00180fb0b0e08842b08a2d0a5614bc27e809b0c6200b4933858524ee00bc01e8a191472289c6e185eb2692165c47b8a37130a1dac28886bf146915860019019143a158433c900f146a289c1128f9b908e28622b0c529145e15842af8563000603ec2c38a330cf631547cd8a2715ae17cc73c8ed1172649647668edf147a1b5450c8a39146e285c44082f108ee2bcc0be8a25121a07b46338b9914361c843c44f9b800619ec2948a2f0aba161c2c58a371f36289468792cf14320cc45bf52cf800619ec62a8a3301f6470451c8b0f0e9249da8e0c6ed006e4c542f588f71242261412d86910a2140662948a2f000603ec07f85870442026480c867b18aa1fa40169267007a289c2c58a371f360c7c3b6932b144a40746e782df1472343c50a879d2382113c24c81b5147a285c442879ea03314a4517855d0006161c33c900f146a289c35e86b30b16211c51b8a190e6a0c7c01b9019251b384451c4fc381f6026401c85f703d226dc06791ed02560e847e1852aa03337bc5088e7b14624c542f588f711f62f544c289f510ee144480c852f144a28b42948a2f201a48be2c58a36a40f1a0c28991af94661acc95e519b8c2a28ea87ec491144502f606080bd0366018450a816102be185c21f8a2d00ce286a847c6170102058282cc30506160bfc50c8a3720b2286a838c1ed1449418e841850d233d37be2c68599163d375e5188595144d349633c852909e23492057c003007e03c462a87e9015e289c5e885fb215502be00180f1075608cc3f4839722a6113c2ad80c5147200fc62a802d06a628c473d85e5015e285c7c08097206e42342478a1d1422))) (q (q (ReplayFast.packedGroup 6 0xc1a987948a2f21dc44d889110e621bc51b8a3b0ee2207c50e845314450cee0bf8a3d0fce12742948a2f000603dc297833b14322e4c5708a27073e3cfc2f58a1f020e23dc47d898513ea4a0c40084eb0f6a467a19dc635000603dc2978dc3060a00c45ee8ac712420cec0608259146e022c11088af15a505fe2948a2f0fda129c31a800301ee22146f78a110a2e113c23084571ec62874511819d02fe074c0e682390146379c5098a150b962864018891517ba0f3c19d833d146e0e6c6a385d11a49172e00182390a5e2e4c5138f3f0bd600cc5ea8a9f0f9a018c7258a1a8a2f37bc50888850a2e172c7e18a128b972214297800319fe28645c98a271e7e17ac019810717aa23dc47d87cf130a27d451a85150b9620026f7c1d71bdd33fe182803119fd3f0e2948a2f0a5e000c1a98a191b860dd41828a3709662e949304f63889e11840cc80a31439145e00180f70a5e22142948a2f033a37bc50881bf03e206e450985171a8e16d4702854b142a17dc1a98131146e289c50c83a1060e4afc9308a1f1732259c25683ff0802059409a8a229bdf18d400180f70a5e22142948a2f1926025c73281930332287424787650272185c734901d162601dc74091a9144e0b8c86185e314263cfc0178d0b17ba28644c28b992672145451b84d30f3245c2662c635000603dc2948a2f011615a40c981990932123c50e81390122284464980771d02430c0178d0b152737bc50c4a09800614a45178a09259a05f40d6808b26c62842504c52f000622142948a2f121a242c5cc88d3127628646e18a0914260dd451b83071a2d28262948a2f0352041c081879f0bd600bc1838a27146e2d1c768493b800614a45178b9306a6289c50985eb22a11e763e8837712a2254c5fe8a0d02fa15bc43143758bee14a45178d4706ea289480683612016231c72781eb1d1a284451c8a15147a19c450b808f0c4a02e40d081771442242c23a87d125650dd62fb80f10a5228bc6a38a931472370c7e18a1d05da433c7b18a3d08c224ec519867b18aa0dd42f0879d0e910dd66e187cd0fd228841118375129e254c5cc89f5198924ee6e18529145e19e48d38a35144e13ac11287630f9e25b4360893b14120aec2b68862a19f21dc4428891147a2fb451d4f638bee351c81c90cf033a285c22f879e9527230458785f71a8e2a4c2a987350cd2343c3a44a938bee462451d88c10a5228bc6a3852f1c220b8c90a86691cfa18247b18617033a07a40e98a27142a284450b8035083a023c0a18a93018148566a38e1105c6230458787a30bee14a42ea85d70c661d245b288170cf2289c1d78a350f06211c94e8a21044e4b128c4c8c1161e351c30a87390cd238442eb82e3101e1ef43a44fc39f8648bc5088d4703e23a940788529145e4b141109189147622ec81787390f46074c3b892a11e15462618281f10a5228bc4488f0b0c6a4852785c305142e4b443cf8a21089e118c2f78f0b14793f0e9178a11060a351c0f88ea50bee14a4517852f161e1e748c48a39147622449628221242a285c04792d1018228845638fc2a42b07c42fb92151d02074c4b48a152352240c20e860902854b162948a2f0a5e48bc508830503e209644918921177a259c0609215011e285a917c099063e00e4917529d805e00dc01a8a131422026418f922f83d22fea7e1cd47240e14ac8c48a3b162228645a38a2711ee259c98a8a131f862844182921503e2285c25a84b325ae107430b8a14a40f18c48e0c773014e44ca8c4c8bb0c2a1e74334455d8bc6179451384f7168e35fc2ae50f5882e1ecc55ecabd06952736000892104b2089c510825b0a5e0ea41d18a25143e07ec87a8a31139a21dc46090f1146d27360008a1b124209641138a210fc2089450e86b90d7e2e644c286ab0cf614bc4e690f1146e351c58787372311273600085f514361aac33d8675139a203c34e87bd1476225451b8d4723130c4c3d649cd800214bc5c78b0f144e28dc28788950f161cc629c84d70e6225c44e651118f5e1ef496a834aa1eb0004490825b04b2089c51083a3143e07ec50d83af14260ea451287e101f6261456386ab0cf614bc87a81c3144e040c27b85f9171e42ac469803d12ca28444f38061222221dc44b880f0f7a28ea888c92104b2089450e825b03f243c425a8a3707fe0c4c8b350f5908e096435f8227240e28842f383af142543c64908b9904b21ae499c50718f5e1f0450f841720b712d4575caeb06953ee63e687e725713e7e0008a330cf631543b487e31b9e1b4c5108221046e08f450c8a1d006a4b943768459225e09627cdc033144d3e5e4ca89109d4b00bc00080350062289c78f8a129c1f2d1c6bf87a29bdf000429785f321ea289a692c6711a4a074c47f905b1425375e43b888b113a28f451c849f0ee24912692c6691d02182430a8a15147610740a14c6f800223dc5ee8107005e00dc2f48a27147213dc5c78520976f0c1c5db819d035206d49648c6f142e28545cc80f7012e18d40c9814f17ba00bc0674bb7860e2edc318863525ce4bac517879f142d2ede183852f1bae349450b8097176e259c4b48b9911f24ce40818751005e44cc76f852a9baf0c1c96d8889112a28f451d86150a56026c27e91330ac21dd43bd8a27146a287401b931312422f72692c3070a5e34945cc93391a02026c04c8a2f0eba) (ReplayFast.packedGroup 6 0x23e405391ed0f1e00cc08385d30bb2340451385e90b5228c2662c22f0cf631546628c87016a28dc9bd8f83147a28cc29780f7014600b4017866300864d6c5098a2717ba47845cc8a2d24be4722662c1ad037e285c50986631f0102d633d8c55146608bc588876d1b9e1b4c51087cd0ba2177c2eb87e3147a322450880b5198a2894951845d06ee254c60389f512c2358c259935b035a00b46f3c0a3142d331633d8c55162208bc3b686d30bbe322450887e3147a1f346e78a210632322c8398a171426069c23a837712a223e45fe8c4b259a47b451740b58cf63154588822f0eda1b4c2ef8c8914221f8c51e87cd1b9e288418c8c87144a322c8398a171426069c23a837712a223e45fe8103016a05d2644c22f0132342c0164c8785c60c1417982ff0616286450e8a1b146e2c441178af3142603c401f900317ee47b47968a39041628bc2958a270cf641646f48c551a8e21dc7c0802d1462285c045855d1ace1e5a579c22f1622129c07f81bf15e628e4644867b18aa3e0c3b68a3d1b9e1b4c51087cd08ba0ddc4a888f918963bbc6438bf699132c44297867904161cdc51a826f005e010c9ad8c4b144e23dc79f8985250613ac35d8a2f17aa21dc8b54af3845e2c445648a350cf6082c39b826d04de382c1d6802f147a040c510845d11e2301c9994ac998aa4caa48cc6ad14322eb43588a1105e60bfc1858a1d143628dc1178bf726563142358c2e316fe14ac04d8919143a08bc358802d0cf6177c3bc86d292330b9c17a8a1b146e35a47b446b19d762fe451b820b26d91ab6171830505da0be41838a11143a286c51b8099161e35a4678852b19122bd2144c7e101f60a2400f83990746287c3568a1917ba24843588a27108e27349a546b1959228743f080fb0512007c1cc8bdd0746287c3568a190bf22e3c01e85e114223dfc358810325d623cc4698a3115d2259448c8a350cf6273488886db101e28dc43b88b525aa12d248cc01f12324cac51b4ac98fc203ec144801f07322f7449083a3143e1ab450c8a91144e17e401e93110d622842548c84726264d2a144c7e1094e03ec297844f0d62284454882890036007c356803d1432289c423805b17ba24844c2825b159228749898a350cf228cc0ff8691143e418c1d185e7072e28c419e8cf51cc21292564c44f0fc203ec24d8499091a28f450b8a2303522cfc081896911e212cc2558afb10ee222c20293631462491c50a405b943200f400f82e305da0be41838a1d143628dc9958b0f1ad219ec39b8e110f4e28c43b9805b145d0a26548844f0d62284407d818f17160a245644a918fc203ec0178289143220d601b8a270bf22e3c8554289889e1ac450880fb171628742978bad04663af41d68c4d0116025c04d8273146e285c51782e306461d740d481751436243457d89371732258415c828904f243f451e46b18fc203ec358802f006200cc50c8a27175a17e485546b18d62063c18282f305fe286450e927514351ac63f08f7f016603fc3568a1900ba33fc2fc8b8f020621dc4798817101e2ba41d187af143e0d3488881ff14651ab63f0801f01f62eb468583ad14220e641cb86ad05c60bcc17f826d143a286c2468e4c8d5b1f8407d801f075a0e642278d0b14223dfc0218a27175a14bc35685e11b92189443b86b11462398431888c1142e14ac51b817925823fe448646b18bce041446993168d5b1f8407d801f075a0e642278d0b142214bc2f185f5020a28c447b88f111a62b1c57d896501821ab450b8179011a18ac50e849b14791ab63f080fb003e0eb41cc844f072e342c508801b206e123c51e8a230682222c41a8af30961063e57287e101f614bc3568a1904663af41d6808b0732113c0c785e30bea28c40e1810511ee23c45638afb018205d45488a10831f1f8407d818f0bc11ab657280fb0a5e2f7449089850d5a28d433c823f146600b4358825b03fe1a4450f83a31dda063c70985e30bf2420c51346b18cf228cc36a86ed144e17e491346ad97ba248457286ad0442096436a86db0dc228dc51385f926611ab65ee8921158e2b943f080fb0a5e00b40458cc50c4a16040c78a2f0732273435886ad132d33163f080fb0a5e49dc2f08a310bf246d45138a1126262df65c58a1c831f113c0458625031e285c0d48ebf02f92b963f080fb0a5e13a462a84f7004200ac27e85cf146a19ec5138a2f17ba24844c28b99067628644238daf262627342f38a1d07320e5c518849b091a28f41a08d170f82411c51b433b975a0eb4572417f867628f431a800301ee14bc2948a2f02fe28940ec8da51d26331450e801b004e025c50885170bc2303c73e8b7d0fd228dc43b8a13146a0bdc9608e1f13ba0f5c5de8d25018206cc50a8e69144e13ac9414d258006245601880330b9728645c98a268a2f000c74980971422009407b863503b2369450e84830a5e17442fb85f3211a0e641cd8a13144e28641ce803305de0d0498a91ef11ee285456381b301810cee31a800301ee12743f3833b147205fc51281d91cd622cc0ca802510de40dc1cd839d07e60d0219dc63501ee49dc455802700562b4a0bfc00301ee05fc51e833b1422075c04b8e36867714a4517817f147a172c50987e7093a18d40df833b10ee226c448851710de28dc51d881b1a8e207c8678e891446178c50a8107080a23c455183d88b97)) (q (ReplayFast.packedGroup 6 0x47840608a2d0ad24722726c03504b1392e00180f70a5e321c0e284b30f1e113c22c8755033228740538a2e998b000c078838309fa18f450885e10f9a1f643f187e7147228d45108e4b1a8e16ac2bc8a31144e157479f8e7b06f239344a98a1713ea39b46624e7b800603c49574e4d835e3cfc2978379129e254c563892113ea36643ff8a2510ee223c1de83b31476286450f936f006a095c12c8a1d03f60b8c244912b1435392e31e876f000640e48998a310116029c0528a1d142e11c411481af06fa2f1c0ba4e11805e000c707c87709ee32bc51888831132223c51e8a3714762c34399852b0ede383a657c5f3195e1a62652c4f71afe2c345a4852b0b9a029c6524cdd800614bc119803f198e3d0c4db8131147a289c51885cf01ea47ac7c0808b145e28743b280af19ba28d26f7c0e90005359e49982ba998f03dc24e864121de40da662cd99144932ce22d8a209697000c047803516962dfa5bac8a9102d26b600186291cf617948f28797135a024c0478afb143a284482a816d1e522882593cc0b02ed141e0478309006a32ca069c507171e034c5134507998a14a45178b750bc2141c5098361144a4bac966890d158e2c9c5088b7f005e3b44513803514322fbc32c8dc4964f33146498cc7164e289a5bfc52f011e321c06045078a0e2dd62948a2f01e2007492a8a131da234945138a1119262c9a069c529145e2eb450c80d301e2495401b8a1281a733142948a2f16ea17845bf80d314252dfe5d68a19161e28dc36a816b0a5e0d8434f8a25143a4bac96c8a7118164b32593cb27003a00e42838a12964f33142948a2f164e03ec07892551442284c01b8a1913fe289448c8b7f08b60cc43cf8a37112a466c96d4b27998a14a451785e10a0e284c1b08b2703d23d745128a191d92185c97586ad0f3e4b6c51b45078a5228bc5ba80d38a0e034a663cb8f007a3ad2283ccc50bc214a45178b7502d614bc017883514322eb48558a27006628446448a1d012605dc4868afb173225846b38a311ee633d45128a3d25d624645bf8765198e0cc44cb8817146e141c80b4d678a5e179c62c4cc58a5228bc29785e30ba617f42fa85f916ea284c5188a2710da28d42758cc5006600dc5088a19191228743b180931a033e5c0bb4cc58a5228bc51a84eb0a5e041447b88f1130a2bec6d7929102ee286451b808b011e031c5084b758c4a18a42f085f51461034e2948a2f020623c457d92cd11ee261492a852f02ee022c049808f0ad228745088c891432034c6d78a270bf22e3c01e8c991d69034e2948a2f0bc617840698a310bce4754579d10b144d034e9758c93144a3ea40f6831b0aaa034a144ca19108e20d402d8bdd124209640c78a2115e6088c50e418f8512063a02dcc871232016c5084af3908e20d42978221044e28d433c932b146628dc1838bdd1242261484f825b25ce1a442f085e320c520d60178834951f113c8758ff114321e545088a3d1ec604944c548718006113c22f845508c628745118a3d04720e641cd833d10e243ac547911b143121c62538a13079e06a464483531421155e2978003089e18949758a31113a21c450b845f08c606c450e8a3d0472199c29585572212284a2abd0eb0aae2862438d2eb1462000c3f684a7089e18fc3208a2f147a118422b8a1d1446028c11c802d07320e6c43891d5067a284433183ce92771f643f08a3d08ba288225bc4fd0a56173c2ea8021004e03c476f81cf1fe228c45fd8131089e0b8c25b8a25113a24ec51b8d690656359c0678a1b0966018403b8969142a240c985493b98aa28d427e8a2f0baa03c47f8852b004e00840e78bfb0b9e04c425b8a2502da28743b18edf1462227417184f7144e17942278f3f0a5e1e3c4eb8bc516664ccc94c8a21147a0eac3ca416d89ee289c79f84fd0a5628bc2ea8027007203c4297816d142e073c7f88bfb0932127c171831f144228f49288a3682db00e40138c55005613f433d84f7144e14ac49d8a191e7e28bc51a85cf09d214bc57982e306220c7c50d8a3711361d543c789dd1732259c5ba90bd02da05c42b84b7589fa28bc2e7802b0bb6009c0788b870f3e12d4510844f082644c41cc4af39e7e14bc5fd819d03d228c444e85e50f2e18a42b791e5136626c44d68b9916662bec3ff92cd0f9e113c51e82df0ee228dc1839338927728bc51a8317018e30545fd8a37075606740f481cf144228c450b87d316e923b627b8a271e7e13a42978c8711d921c6297802f007e010c9ad8d0b1426289c50881bf02063cfc662887111ee19e45ea8985146a1aec9414353990e28e42978353005e00fc021935b1426289c0828bdd1e7e23c44c291e115f628b46a791c886a7321c51c852f06a6284c49d84e909ee289c79f88ed80664a0c4c28bdc86a7321c117852f01e247b4517808f016a28dc44d8b8325a227745108bfd06a605dc3148a30816b08bc18c8b11016a2fdc139867903f2082c10783ab146a286c50f8a210826116c99988ed069124ee64384a7147208bc29780ff127628dc18c8b11016a2fdc579827303f2083c50d8a1f0792104c07d8ebd069247b404589430a562b1c5868f9b018124ee643822f0a5e4dec44d8d0108b6118c5108a3d01f63e0c8f68a35145e14ac3aa878f13ba23e4083893b25d1340644d937b190e14bc865879f12ce25a45178b991ff2) (ReplayFast.packedGroup 6 0x17dc51a8dc3005208e473a8a1d147a1f3c230828f071203ac894817b006a2842147d2cb0bc2285c3128631141214aa075cdc3005639d451e88850ff21ffc014801f07120e3c8948a11006a03aa143c67b146a370c3f6824b003e0094110889d051e288411c8a1d140e1d243c98b331316289c38b8c990bca28443ff82871ad21f3c50d8a3d06561e540688a1700f24b0c516428f913a19ec51a8dc30a5e00ac014801f004a08843e9899b129e25444a98c0712422e6447c89f512c2094c67287ff03f21ebc2f185e50aba289c51b89490d321e4499c8b4514221c6c3aa8a170a8e479c0e28a2f1c96113c22884b50a52389c0e3819b14460ffc1478085025e039c1b28a1b07de0a82503c89d0cf628d46e1824b0a5e009411082a504861d2454a87931666262c1298a2703f232642f28aab14221ffc5d58967050e1ad435d87af1732286c3c7850b146e134c49ac7370d511d2644e893512ca281c5c08a170f2a28f43b087cf08c2218c15a885d096612b431283d3033a06f44e08a23026a2852345cdc30a5e00ac01482210cf21b4436486cf047e28cc510845906e6385c4a9868b0d1e27d43a48a31113a2eac3c8855d146d1d262fb87490bc12aae2f2889d17021ffc50b87cf0f2a28f2143cdc30fda0a941258003005600a400f82210a5e234c3c98b3312922aac1298a27146a090c0fd8a1f074236148948a15146206f420c85e5113a12d43ff896712d21f3435a87cf126e240c4da8a3d027e47943ca82870c4a285c43882b49cc70ccc7f44c9985de39324c5c003046628646e18239143a00ac014801f04422ccc3c988d30a5e383c4a48a1105de09640188a130bf6151c34c85e11afe1f343f38389071e28dc3ff8a3d1e8e0f7470f819d144a2e644c58e628a8f175c00184f70b9a17648558b47146e0c246e1852f0a8e00b411086c9146a19ec65786991c1e28c42ba8a2f0eaa1e3c4eb8b99178a259c2ec85d71336288405c8eb293371f4c1bc45478bae000c27b85cd0bb242ac5a38a37061218946e1852f011616044cd8a2f0a5616d46d98a31193219e451a87550f1e27744eb8b9917fa15c45e289670a8e1aec7a6929b14420e9c759ca250aae479a64cc5810a56266c2da8a31000600942eb84f70b9a17648558b47146e0c24312852f146619ec58e89dd13ae2e645fe894112ce151c7a68fef144a07148f3932d0aae2874593c4591441266e2eb800309ee17342ec90ab168e28dc2c0852b1b6628bc01283090c4a14bc34c8a330cf62c744ee89d717322ff44a089670a8e3d347f78a2503e23c2c99684b30c8228742308a3c9293000c27b852f2692252431285cd0bae176492b8c99215614ac28d8699168e134c2a68a330cf628dc364802d0116025c50b899b142631cc5938b1c93374d240018b1314622edc4cd8a2492934d246e18c910bc617ec509810712923acc5104c91800613dc92b8c99145e14ac34c85211d9a19ec3628a371c5a178450992550046193c6488a3103da2edc5124949800613dc2f185f30bf6174c5188a131626041c50b819d0386025c512802d033239b4110844f147a0dcc3e889489d67067400180fb1d6617cc51881ab0386285c51280971cb53ace27b8c991d65338601b9314962706ac33bc5e9020d05be18d8a1d064e286c1968a1905c614bc0788beb06c2079c51c937b162628bc29484fd070628b401685e30bf61c9c1108a270f2227744eb89d307ae26d43c98933155628d41218757074e103c33b87cf0d7628f428587950a6e285c0b7865696270d8451c937b03ce2fac078831b143a0cb450c852f14de275c5e28b1314420e9c33b86290c4e285c7368a3c9627088c1b9844f08e24d1252ec5d71efe06a40d5819f142228945188a150c6223146498b130a5523d62e687dd004200bc31a863f146214ac4e68a1319c23dfc0e18a11144a3e948498a271442179c47a8a5c939b27349564ce19dde190451e863f145e18d451885cd005e14bc6708bad1c6a3af4513810511f6234c5668a5d2346288443b8dc899c3338450c4eef8c7e14ac31a8a310b9a1f74010801d005e00e46858fa51426289c14485e7144a041484988d314ba2882670ca2f1dde284c3ee802114223dfc7a18a170c6a19045188a3d19c23e327a1c52b0fba008400e886d01a628c2777c625008200e41b08a27142228944e68a17035a2d2a4e6c0390c8228f467082bc91c300e45088361144a321c0208a27108e00bc51a867b1dde0ebc1dd89cd11c23afc5108a1f1286253c51b929b22221f5440788a914793bbe33d8a35007228441b08a25038a321c0208a27108e00bc4708a371d7e205c40a88b5147621dc8384ebf8f9a1f8495c48e1807228441b08a25038a321c0208a27108e008401780f10a5e1e145f590f112ce12cc988893b143a178434f86410579192e2f1819d0bce17a45138a3900062e3c3258e5911c2221c449867b147a46fc51d4ebd8bd228e42f38a27171e000c27b85e31c6a48a462f8521146a14ac2bc90669cb3179c5138e590c9600bc01e804311c242745088a19146a23dc36d830921e1192e2f38a270bd228e45c784f70bc6317c290852b0b5a15d42bc864b14213aee0ce81e703ba28446ff8a148a8b14ac517852f033a07c40dc81c50a9215142a58a15146245c42fb92bb1d4628da744c985158e4a0c0df80330bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x12240018529014e1dec4c5808707060c6c08f84c6931712241878b61099a0b7451188a704ee28ec20683d48103000c0ac8149022a285c0ad806103ba14bc50e898b00ea0204508852b011a2bac51e8bf3146206bc0ba890d12162b1c5e28f2126660bdc1778a35146e286433c907295d702341b08a390fa20ddc4a7895112422ff4981817d146218942fb91c30cd616a450c8a2705de088c6e18e4c931728741b08a390006286c13e818d14460fdc23f8a3d0fa20ddc4a88bfd03e228bc2948087109300e41c1811f081e026c6208a3683e3024c316817c822b07740788115032227047a4844f08fa18fc50e8a230a5606340408a1a822b0294051852b143a020450d827d022a0634511847d07ed06362048279155625641ea4115889e11941fb8a22815f000c07280f101ce287c0578115031a07c422c845b15d6360a0f8c061000603c42978147142e21240c9808b012e0294508852b190e02042a58a1b03e2104c05f8aab11d121262e686350c7e19041528a310a5628f450880811116321c0e28a1b0966104c5558964828f000c0a38ab7054a28440d68c8715e22e1c9998021146a19e441442a580ee0e0c29541478006022c152814702ea321c4858a11155601d42098a1a822b000c0ce8115038e077c0ed8119142e28c4508845b190e2bc45c3838fa666022c0128a3510922d320c6c00301e2262c6c18b1d142e06344b28bc5266628d433c8c55139906364c58003163a285c55b80f11b061fc40c683ff082e059451d838f0c3214ac51884fd03624aa4259418d831a12b4255838f10ee06b40d8852b14224aac5184b1d800603c44c58d830fe2270431a863f0c8228c42958a3d071e222c0b283ff155632124c5c0031316116422d8aeb9bce28724c5c0030fe20a9450b8097014a2844295838f02ca0ffc5558965095612b40e28877131628c2555c941178a0d241a593330d1e467a1c7c6170c360e3c5188a3b1466105c44b8679095a28d4504c96510bb2f1499942a580060094045814702ea2d34486890b15f62e645e28961266612ac51a841710ba212451d86191461051e0b5801b01e206b40d88a111462026c2fb8c930a563dc4764861717de28dc3358c73143102be50f80e5000603c40738147029605240a680af026a285c22d82a50cf231543f889cd011621744ee89d717fa2f140ba817d06ee06c431287cd224e28c24e6c7f1105206b40d88a11146200e464980ce90bb000c297808b10ba2d340d681b1142228c404d85f724ba3dc242ec025003621dc4248a310bee309c6a3866d163a28da424cc5511162fac44e8a3d146e28e43b492889053116c0788ab7170e2bc401f837714321f342f0862525be41523f8c2e3190e284401c80cd159e02646b48a1d05ea28da152c45b000628d433d9333129e25444a98c07124224dc5fe8a0d12c20a941718c87142200e40668acf0116324c0ba81b114610a9622d818d082e104c51d8a1b0e820a9450e82290fe21ef43528a3905422e0413b83f514620ad442588bb0eae28da3f8c84d109e206c40f8877147a1d843ea885c854b09ec150829f03f2082c1898a19146e089c36d8252831b12b42558877035a06c45088a311926309a057c0e7029a052c1b7833f01ca287c511813b08a202bc51a818d2666252c6038ae912ae258441440af88a2287c20080e50006039c33c8c5514660a941c48a1d0e92286c0578221046e0dcc50c894b03fe42b23a4c27904020f5483a8348871308f47c042a5800603c401c811d139a2844709866314710636171813b0292051c0018a3503164ccc0c68953143a28341528a25190e0e22152c0f11b4a0d8473691730c4a28e451e8a2f0fa62a343af8862831b04ec5118149028e000c33d82a50502063417187490713284401c80cc831b051c51a818d2666301c4b0894b12ae2ba44a78937029a052c001867b01e220a45128e6d147a1d8415a827914361fc41c4482988020f64256834b103621dc3d78829109228ea3f8c2a506de0d847368327064228e43f58a111432090c80a418d800603c435e8229044a288450c83ab19b9062e001867b146a04d451180f10a5e022c0128097014a028c0c58a11145e14ac50e82810ec606345128545144208a43a484651b7e4cca3a4c2e305d20e2450d4545874e0e420c6c40108a6321c51a87630cf606345108ce9129a4cca0c6cc8701e20e6c1c887cd0fce1f841d58a3d147228640bf8dc3110a28c455e84ad038a189c3fa40af800603946f781c7143e19e462a90e3146647ac04b8a2f0a5628440408c87031a288405787950fd228f4230838f0e9205940c581351bed063600180971422321c29580810cf228cc6f781c708b20e3c3a48165031a04d45118401140e28e43da834b128624f44a08b99180e25941bb84ab095a1fc42a24a078bfa384a4c5c5f71cfd1d260018c8707fe112c51d87b7069625044b284ab095a07140f888950d1728c46a38a36871f185c30d8a311476225c3db841715d612b21c4c14b02920e24350829e8713052c143c149053103ae11080eb047e08f45108a1d08b21a2c0bdd2b506e503ae6e1824b0a5e00ac00f8025044228d433d8287146217dc6578a2701d6288412187d3133635b44a78035173228440f48c9301aa0e0c18f8a2f0a5628dc3aa8db3267103ae33d802b003e0a1c5188caf144e) (ReplayFast.packedGroup 6 0x5942fb85fb0ba228c45138397110618ac79f823f146a1f3c6d88a7c82cb020451080e5000605242418a17090a28f422780af143a0e9c07381dd01e2287c58390010c922864017801f008228441cb8a2705de02343f48a91146a246c11287611acd05261d380f10a8a0e5400f85d1200102e60578a1d01ca020451083a70172039c0ee800301e211e48f784c70996285c171887702de28440578a1d011a020451080e5074e02e407381dd06c2000c07881650ba21fa45839001146a2864112814882cb0e9c00180f1073243ac11f8a1902ca28d20b7c3dd000603c401c91290c920ccc7a38a310ba228dc51383eb02dd059611283611472370c43b83a707ba02e400180f10a5e02340a489b71e8e28c451381af006a1fdc9588a2c829328e46e180030a5e00bc6698a9b04b102be072808114420e9c1ee83611472039c0ee800301e208e42408c750a8a454c2e887e7068228d48008649147a10b40208a11098e289c171831d13de28da040c0e701ca287c1b7833f015e28941b081dd147202040ac8165057e2fcc4a58ae902920ffc2218d2b069505260a48a19077a0c54263414986c228e45f9895313ea252c574894f1242000c6e1887f146619e451a87d3081e052408d811f163a2cf42668a11059214ac5758a1b03f6301617d825297e7000c078933306ee28d43e8826784ce28f2575c3611472370c187894f129624845748fef146619e43a18a35054605240fc825704a63a9434fc309146d0b261b08a391b8621dc1b780f109fa45cc8f68221047a0dcc51a89530fa627d43fc87b31476229c45e87eb146e1a7c2f042bf82b20d8451c81dd000603c4244848708f628f450b8a230fa20ddc4a8894b12a62ff457489f513160acc50c8dc3134a286c21f82bf061e47b408d83dd18d2134215fc23d057e0b24803867a934b1024424c1fb06910ace078803f031b08bc8f64165943e039407380af144a05641b7833f01020d8451c81dd000614bc50e81650566286c0c68a2308fa11fc50b8a3d0fa20ddc4a88bfd131631cc575884914624c0c50842b382b2077400180f1087e0acc50c8b07077a00fc71085fb146e289c4d289f113e627a45cc8bfd180e30141bb42b3943a0d8451c80030a5e088c6e18373129e248449b8b99056628bc2958bf314223dd47928a3714620bc45f5875d26712fce04882ef057609643ae8ea5146d0ace50e822306e6253c49b83611472000c66e8a1105de2fcc13b8281056611f41fdc08d142d059650e8a1f01ca039c0578a2502b20dbc19f808106c228e40ee800307f6288c140818d143610fc0b28cdd1422339450c822317e6253c1b94ce5877a0c842634bf384462fca66ec039190b0c9c5984bf39b862e64490800309fa14a429782ef193209641298a27005e07e40ff85fb169216ac1508a33146e1c6c707879095d714a451684fd03ba03c42fb91c322ae18c41c185e1143228dc5758a1082cb287c07280e7015e28940ac836114720774001852f145e14ac0b28a3d0fa21d941bb894f12a2254c5cc8bfd141a07c450b885f146217dc8e18635201639f450c8a3710ee370c537485f9106189c4314165800614ac0578a2501ce287c072815906de0cfc1fd8a23031a286c21f808106c228e40ee80f11c9e28c40b28a170c823f840ca8027031619e43f18a330bc2178c08f8d0d098e0c8450c41658a5628bc511816b012618a409d817d02ca242c30d8aab081a28ea1fdc1590102077400180f10a5e2fcc50b83fb10be28bc29580931c9e28c4314817d121a242c5cc8bc526660dcc51a8221044619e450c8a3320e6372c51b485f86c228e40ee80f109fa18f44248a11011a321451881af02ea242c5e28b3326660ddc1b98a350f9a088411186790eea1b4c2f08a190daa178c42f4c858a5228b431e84fd03ba03c42fb91c322ae38e450c8a3715d71f341779356909300e404d80cf166231046498a3702de28c21fdc361147207740018a3d0fa20ddc4a88bfd13160fec4248a1087f7000c51e836114721f441bb895117fa262c21681dd15d64c0c0a68a3107f618644104c738c4a17340be8383011a28425f9c42d026a47bc1fd81650c7e1904410861b0a5505660ee800301e2113c0ac8a1717e6028c50e847308ca28f48f98a2297e7113c0c88e6d026a28f42348a2282b3113c1b08a3903ba000c078847508ce11c451e8a23143a099c2168a350cf61f4c0ac894f12a624844fa8149081e0ef450c8dc3163a133443b88a71e6d2c76171830f04a607ec50d440f86c228e426383dd09960c7418a8877146e286436d87fe829308841138149143105661b08a390fa64a6c1bc8a19044205261de803f022b0c5460a408186c228e40ee800301e205640a4815b022a285c040844f08ea119c2388a3d144628741338bf307ee0fec51a8a3104f6207c3e98a1b147610843d9888f06962af449e86b3010f301c4cd4081800605640a48115142e056c1b08a3903ba14bc0408087147a1f441bb895117fa262c0538c7302f22c7451881af142200e41c18c41023e103c51b4b1d8a5228b40ee80f10bee470c8ab8631163931ce2948a2d03ba03c4312862b146217dc8e19157163b0a9450c8a3714220c249ab498b945e14ac31692ef02f9021e1b08a39000603c41338bf3146a28c4999895112962ff44ab8087145e14ac97b92cc810f)) (q (ReplayFast.packedGroup 6 0x22741528a170f2a47ac5478097147a28bc508862716690a96438826783622d320c5c16d075628640788cbf025617bc0ed8a1082db0eac50c80f10072284433185ee816b287c04080af141e047c51287ed06de0f1c0b68159146a02d44cd4159941e08dc0ac40b5980e25844a989f5007e03c43e980b5147a062c133812b0bc617dc2fd8a31144e3cfc6cc426783b60a9205ac7d312a628344fa894f01e2117444280b5143a1d8453e86251c5a289c79f86c1167613a45e140b5910a254c506894f173200fc29782b3145e14ac5c1875f146e218c42f80b50c4a28c450b85f71a8e3a020b6ca0f007e08840ac8a3504521f4c35986b9143a0acc517816d147a1174442933312a627d45068b3b10c6178c3168cbf142d05b61148a1d007e03c40c5933312a6301c4b082670b9e05b409582a59422321c6364267845228741598a2f0d721afc110803f01e239ec6448f811c72022c5088a17246e28c20c5c44f08b6114450b8a230c82461a0acca0f01e219e451981590316116422e82671439062e33c8a330f6a3154078852f17e60ddc50e87d1147a38e45188c29146e4dec6e582f513ae2e645998967175631b40ad41598f6a283c01f894f12962e64574834b069a104c0fc8a1b02b228dc5888c3882b300fc297889b0af5047e1d383bd144228640ac811f044e088c51a8a1d0cf22fcc519894b15d221fa08fc3bd1432370c1d38a2102b207741b9894f12a2252c4a9892117fa2ba44fa8fef146619e451a87d3023e28c40ad87ff0ffa21dc447888311321ebc51d8a3d146e1ccc0c58fbd1c2214ac513863d0ede00d479192491421062e6b6825705c607e40fd8a1b087e133423f84892329056e07885e30bca04ac0208a26823f03c42fb812b004217849658e390c62285c4c58a3c823b11641798cb082370b8c18282f9060e284450d8a371ad234fa057c0030f9a020429785d1015e285c08d819d03ba077c0ed8a251462284464385471442116c5788376823702040578a170ba2046c1d382a51449046e07885d1010204ac0728a39007e28640208a27108e00e4508802f015e285c3e68a1f14420f1c9a3934d02b225444a58bfd15d24b347f78a2f146619e451a87eb1ada331434f40e5807e28640208a27108e00e4508802f0f9a0d841d787dd144a288451a8c871ad902be2eb85d101e21f340e38cbf005e006c0208039007e06645138a1114320e1c423866326a2288451c8d6d0fba28d2040ca1f01ca039c00180f1010228840578a25023a0d0415f8a17038e047c2e885db0bae1fa43f08a390172056c08d8387005a062c0ca415b826219243318a10823f0afc50b81c7023a000c078811f06fe28f4412838109322874140838b023a288c22b8401075e0eac51c8a19110a0bb42568965128226941a4834b10fe286c0fc87af0f6628cc51d844b0e8221340ad82a087030e541cd83af017228e21bfc49d21d61e5215fc11d1446100400180f108aa0afc51e87e706fe28c40d8811f071a076c08b8a11072a126c4688a1c823f000c07885fd023e28e405c839686ff17dc0ef838c857f05ac00180f106fe28c42fb81df071a0a942ed85d70fc204c451c801f057d0dfe001852f0362151c445862b02ca05e42f18afb071a25840ed84b1190e284208ec00301e214bc1bf8381142e04741f5819d03be076c08b8a311422321c2a38395089e12442468a3d143a222c2abc08d1699151e3e687e90fce1f8451a8a3d14720a3e231828e87d7000c1c08a1701e20a941c681310c921f9c3f0801f142228f451c8391035a321c4428463091a2d340468a1c823b047c08e438d800603c4152838b8262007c1cb438181e2071c09a848f230e06442eb802507350dfe00180f10a5e0e2c08b83af0756046c08f837f070228e450c82a5142e04d48c38a8d032218942ea8635012e155c5188a11166a151c2f28a26854b0eac50c83af1472000c078816b0bde28441c182a5145e14ac3f8838d07d6117c50e854582da3ca21f5cfed0f3d0e3643b889d186228c21c5c00301e204740b7802b047208fc00f8233071a02e42f08a1d0cf604c450c8a390c4a4c440ce81c703b60bb450b8a1102f202344858b4d128221dc888881282df000c078852f02de28e43f08399089e1244247848d147a285c50e838b0baa0fac51a85450a56191492e80d3035a28422a2c5d501e216042bf802d251200e415e43eb8baa03c435583eb0c621604518802d007200fc15e8a19081f2c3c47043eb8d5619ec51e87610baa285c0788a2f0a5619140499013261236321c5c5e11c2613a427e8a35145e1d840f8862d0593024c7cb416f800603c4297816f0f9a176c2eb87e90fce0e2c51a8a3d230e285c15f8463051e28c215fca17110a000c07881df136e192400d8041007e28445138a19035a3c2c79f8f5510a228ba147c8850c5606c40b281790aba244451b8a0d0ea6218a0b7c0f10732113c248848f091a28f450b8a1d110a05bc518862b036205940bc855d15f628dc4b08db482df03c40ef89b700420a3a0b2c62b0362241c0bc411d800603c429785e30bee173c2fe85d1023a28c451c889d01720e64016844f0922123c0458a3d2406285a05cc2390466287450c82ed01d502be07380af068210b405c40af815e2874072808114420e9c1ee83611472000c0788149089e12142418a3d142e) (ReplayFast.packedGroup 6 0x2e0c51b415b990e0d4c50e845f0aad051e04080af141e03942fd8a270bee28c42f180b5147203c429781491422051c50c803f025206740e88a171d7621dc44c888f110628dc51d8a3d20e60cbc588873310d236820a4c03916ed051e04080af141e03c40a4812903a2285c0ce8146829302bc50780e50bf6289c01a80b51472178c6868a330cf228d479f85f7146217442e780f10a5e007c0a48a210fa64a6c80a894f12a628744c289f51b5e1ffc2758883145e199c51e4149803e006c7979120828f283c05a8a3901ca178c6868a330cf228d42fd8a270bee28c42e885cd0a5e3aec43b888f110628ec51e8147144212140a4886f103e0d020a3c1dd142a00d479f87d31ada4a6c171895110d2240c5168255057d039605a8a39010202bc50780f10a5e04bc096802f003e00840208039007e06745138a111432198c50b80e5144a0f740f581dd1a1a28c450a8a331bfe19e443b8899111e220c51a8a37147628f40a385e124264c1451090151439051e423852f0f9a1f9c51093471ada253c4a882e3158e240c92d8ffe81cb00e45088663142e00fc50c8041144e008400d80f10a5e321c0a385e101ca28d433c87e9105228820a3c625169628bc318863d146228f4093c89d0bca118c0b240e5807228446438663142e00fc50c8041144e211c010801b005e14bc3e685d71f7228f4442828f1eaa016434540b5810202bc50780f106c217f4512812f005e010401c803f144e284450c8847190e039405a87dd1d7e28d2072c361144a02040578a0f01e217f409780391422321c096819d0042006c50b80e51442116c0c5882881cb285c04080af141e03c42fe812f007e286401c8a110082289c096819d0042007c1b08a250fc217841cb862506822d2c0b78a2f0c6207ca05cc59d0b222c7a057c0af000502de43b889d113622145188a37147a351c66b40af815e28540408a1f01e202dc51083af07560e9c51c8a19144a02e40b680e50a5613f48f5802d0bde026c50840e5875e28e41d38a2502da0eac50c80f10a5228bc0728a310bee0dd40bf812b146e285c0ce8307113634c466f879e81cb14a451783af14720e9c512816d082a0eac50c8dc301e214bc0de889d01ca284464385ef096a46ec3ca8969146e28f44da855d2345039644e81bd0a5228bc20a8dc30a5e151450e82ed096a259c4b489651732240c4a08a71027e21fc1a58349146e018451987f503f615b450d832b1a9902de07880af142a02041b780e506c20ef451c8a19024e275c05b819d028e28bc29582bd1462056c0dd81a51a1a284450b8a33007212dc63280970cf2090c01642bd86c228e46e1852f06ea393c7928a37147a28441849260828f02dc0ce80e5077a28641b08a3901e2020427e8147146217dc318812b07061784508934d0cc6285a0a3c4fd016e067407283bd14320d8451c836f015e2854040815b037606946868a11142e28cc01c917323d619e412140b781ca049c48588ff077a28641b08a39015e28540408a1f016e28cc33d8d0d03fe1ed443f8943127a251c4908c0713ea051c516852b057a07ac0f38a3114220dfe30682bf80ca050215ec5e306c228e46e180f102b604ac1c18a31005e28448ab82a58d3e096a0a3c5e318aa0d8451c80f10a52051c152815b0f9a1f445188e391479051e62a80f103d6074450b93472636178205bc0e5024e242c47f83bd14320d8451c80af142a287c33c8a350fa6089c94d894f1296254c4908ae913ea051c1ff840b0846107c5118a3b14361d0405b81410c1209542948a2f057a130c0e8884b142e207c966847514790af650f80af142a107c50d842314760ffc1b08a39077a28646e18081054a1ebc1a3884f0a5a094c45e869f14210a966e187f90ffa36cc0ad8a3706ea28c212ac609145a14ac3068a310bee07ac45f8d18816f107c50d8061016e28b42958065142205660f38cdc816f01841ff836114720ef450c8dc3016e07e41a382a30ff20ca46d98a36816f0d8451c83bd1432370c12b825304aa02dc976414786960d2409f81430f5e1ecc0fc81fb00c2182429f8a3b1436356451684410e863d92093c3bd14320d8451c8941178a3fbc5198679146a0496113899a81cb03c40578a150102287c512841501ca046c50b8125025606740e981cf14622844643812712d225944818941155604fc0a1834b06921174228806500c6182430787af0d1e28f45118a2d143628ec519881f0e7e10dc4264127895612d422c845d17d6287451e8a370c82375a092ca1f015e2854512841506de02042f185f70bfa17ec2e88125146228e41e38a27037a22740ac8f3f146a2cec4f98b331206259409f84b500c21fc208dc4150346116c555890b12ca05d496684af011628bc55b92a681cb287c0578a15144a10541b780f1004200e401f812714220f1c0dc80e50bc2189405a8a1708b64154555890a816b008407885e1007e286401c82a4815f020450f80af141e03c405a8a3906c217f41e183af144a2864510811b0036008401c81210bc228441828147142e0a9632092cb11ea0af42078a30828f116c0a381ad139a062e5788679023f4ccc51a411b81e2046c65f812b142e06740ef845b170e2bc41c78a30816b283c078852f015e020450f87ed023e289405a8a21075602e450c816d0236062c2f185f70b9e1734518802d0116))) (q (q (ReplayFast.packedGroup 6 0x2b24519805b146e07fc373889f069a1a1c3c8417380060bb41128223146a288462a87dd01f6039641a818e816f000c0ce8d0b1d7a4c7c5d68ddd020e287451088f108b2301c99a822b06e502be02c8a1f010202dc0578a11142614bc00180e51ad2324c51b8a310386396408388f711f6234c4c28b99159a27d44b2910f0c12326c513817f1472095425a83ff082a104c0b94255860e0bd450c931f143905fe95f8bab1b32458c3da8a330cf228d435d86b50a161e3c3c383010e610396001852f015e2844509817f147209542f180e51462181c0e18c43007a041c469896501ea035406782e3096a10542098a1500ea286a07ac0970136285c3148a2e81cb174c2f18289000614bc2f98a271e7e039408388f711f626144fa88010ffe1ecc3da8a3b146619e451a8b3b0d761f3c5108513147a00dc4528a19184e499c30a8d3a81cb17cc51385d30b9a178c1448003036a06a450a8a17012e03940c981351446100414782e3095a25a44b288f9178a3254670802f143200b407a822106e62882147c003012e31fc91e802f1a16286c0848a1911e62ba44d2425582fe28e41448003051e23c447988fb15f6262456689f504aa0b8c6968acf00c20af41a981c3036a06a45188a15142e4b240a78097203d0d4e29782bf14620d4c3e685d721ea19ac51d86090c32050450a435380064b2c2f08a170c4a4bac0bc42bf8bd219546cc86251d0d0af600186d51b86286468586b084ab0a240bf8a39051e234c4b280030a5e095425a83ff0802105c20a8413144628ec50a8a1b00ea2b3c0af816906560c4409a86090c3228dc50e8a171462396459b42558006070c0d48a31142e039431a8254851f000c0c581070212070c0da81a91462285450b92c9012e03dc31a8193005e053c7c9418b800617a42f58a31144e15844a48b93143105fe144817f03150a26001802109fa009c06a80cf0a560b8c030807900ee286c50a8413036a2e420c5c00303161f342eb893b0fc228841bb8c0712c2095448c8d0b00b5095625984ad038606d420b8a31142a28ec30c866a8317000c297818b1432016c12a8a31038631bc5cc8289146e396499c8c430ea215ac3128a2f01361612144c00300b6286412a8a31038631bc4908b0f0512289c01e8c8f0ac10a2602d8a19051200dc6968a91063e287212ac00325962edc50b8a370352034c460852b0c6219c20c5c0030a5e342c5d685211232289c0c58a312596285c0d480d3145a14ac04d80d5253e0cc418b8323144228dc50e8a1b08e24afc69e418b8006342c48c852f03863af4083931f1886234c50e862512ca178425980fb164d05fe001852f0bc6173c2e885d30bea17e45188a2703860a240838d0b11f6234c48c8acd12ca12d488783ff082a104c3048173942a286c03a8168816f287c0408059015e28442538a1310ee000c05b8a31113a227c44b888b147228dc51d8a3d1ad22c3c3ec81730b9e174c2fc8a270512342c1988f6d0aa214aa0b9c7d9161e01648de88170f7a19ec62a87690da6373c3d5825d078902de0018877192602dc51c85f50ce217542eb86350c62285c2958a5d01a502de43b8c93184e224444d8885016e28ec51b8a3d0b9a1854295809b226d02be50980af000502de43b8891113602dc51d8a370a56351c664416f882e225425a411b8a422b8c28f40af837e02bc51c81230236040a091c02f006200cc50c8a27175a13dc2fc852118be14ac6ec85790cf242fa08dc8f315d223c460388f7130a2b1c08d8a31015e28e42978c87037e03040618061024621dc44f8897111628dc51d8a3d161e056c2f185cf0b9a17e40c78a2714423e7c5528679146a1abc0b6c6bb0a25056e3ec8b0f101e1ebc3de834d146619ec7cf81ff18aa289c50c81479c6a4cc2091c8d312ca23ec56684b509660ffc2008415144628540b4815f0c1204d43298173142d046e0578a390a5e321c0df85f50246040c5ee88d302362b1c4b280c3096a01841ff8417082a28ec60f8a14824717d401780310066349450c8a270a562eb427b8bf4823721dc2978c87037e23dc4788ac715f603ac3368e7d0ce214a46a38a2d146e16a444a8a27147600cc30c80c300ca2852075c6352116285a057c52f190e06fc057889d113622145188a37147a351c81c85e30be6041c51388f71e7e3a22057c8ed190e06fc0578a31016a285c0728cff096628644b488f91896041c08185e30bd63494513852b17a22fd2072c63501ee113c0cc80a3014a2874295845902fe288205ac8ed0fda06fc0ad8a19006233fc08192eb08b623c4510885701f621c2057c52f190e06fc2f48c43020e23dc47d88d3158e2b344b28657096a479c30483ff080210545118a1502c605a409a8061142e05cc05f40598102287c0578a0f01e202d451c80e50bee173c2fd85cd1462289c79f8147144a227407581290036007c01c803f06ae284450c81c50cc6016450b8f0b146e3d545178c4f147903ae2fb8a31147222742fd8a270ba217342e785e301e214bc0ce812301d628440ed81cf142a285c08d89ad144228bc438936516bd03ae0ce8a39113a3cfc078852f190e05b450c803501d600b404580c111d22b1c3c98b3312ce096c5d58347096905b6643819d14722274297815b142e071c50a8415096a259c4b48b991206050c09f860d00c628b450d85291c42) (ReplayFast.packedGroup 6 0x261415f42e1817206741778fe70182285c04881cb145e2854294837f14590afe00f82211d7a08cc11b8a21146a4cd41bc899b08e61f3435786bb147228f428983bf175a22b440b85f9144d0af605c819d00b2284c01780310066048c50c8a271472062c47b88f111e623ec5cc8c0715d22b344fa821f044208cc11b8a21133628d210fc0591426287c5e88ebd033a016c512821f04e609bc26184bb03f20d343d787b50f6628cc51d8e0f0d423f94427421f80b2284c75e805b144a0b8c19084bf065e499451b821f26f6226433c87ff0f1e1ad451a421d800602bc518819d00b6289402c8a13143e087401780310066048c50c8a27147208bc75e831517a2318c1378107074a07e447988fb14422ba44fa834d0f6a28cc33c8ca51c1e28d451b86d71675087602d8a2508f602bc51880b9033a01645098a1f020623dc47888f311f62b1c4908afb180e262456682bd142e072c0518a1506fe28b415f806100c6286c215827b061e3c0416b829f045e1a8410e42bf88f6030c09f82e307fe108c20f8a3b14361d1413d915905360b5c0fc8221045e1b3c11c8a19146a288412b86af25350af623d80b9033a0a3c51780a702fe286c8ac87730ef628dc51e864b16d905fe0bf822a851f18a4047817684570304061808f00ce2c7a0c7c1fb05f6096c1a4834d04a2370c21086810f721acc4cc89e282ff0b8c17d8303143228dc3b98daa815f067402d8a2500b2284c50f81d903ca285c50a81370a5e000c07280af1436107c031813f12022b1c06180bb06060ba40478a37143a28bc0adcd47240d02be02d8a2500b2284c0ad8a1d04f611ec18780af067e03ec11c82d70116009c0538a2f020623c457d885702ee03ac1cc85650bc20e94549415b816a031a072c003005e00cc6928a270a5613dc2f98ca2818f023405bd32f018102d617182ef05ee286451b8b11118e351c3d687ab0e6e1cf406340af885609ec23d83f680b701640408a1f015e016c0728a39016e104c50d8415142a105c51d840114460ffc508819d1426129c2978003190e02d451881f5113a17a40c580f7026a3a7c62188d30a5618944b280a50336113c8f340b5839a186450b80b510ee226c4428a37147a1cec6fc40e5816e104c50d8415142a105c51d8401144628440ce8a130a5e000c643812302062f744788ac715f6301c060808b02b6073430c88b70bea03ac50b866901ca215c0468d47145a14ac50e8a3709fa16a42bb827b031e17845138a2100524afc22d905506ee0b847068855092a28f20adca11142602dc2008a23082a28542098a1b0006321c091819d0a5e2f7456380c10116040c4698965094e28c40fa80f7026a3a7c295863f0336113c24b84b3111628f2063c52b0ed619ea05bca111426031c50a819d0a5e000c64380b71462062c47b88f311a62614574896506960d2425a817f03f21a3c43b889d113e225c445852b146628e451b8a3b147a19e4091815b0bf21cd47548a350bc6289c269850c8317041c08185e9024628e20bfc4ab096a113c44e889f111628e451b9293147902de0018c87033a073450b80e5145a14ac05b863112ca12ac25a844f08c6117c22d8877147a287451087e70ef621ca072c003190e14a45178d2516fe2b1c5ee40c79422067450984a7027a07bc0fb80c7145a14bc00180f70c6a34946438bdd02062b1c47988d30182262457489650116050c1a58349095612d4304882b0f5e1a3c2278877147628cc0cd873f109e04e41f28844818f067403280b711fe04fa05bc525145e2504469810306960d24001802f00661a3c27e8a27195e28ca02dc0af033a01645098a1f000602dc0eb81e31926285c50a841500b6031c5178529013628b406988ff1312234c4b181070206178c01792570316289c51c803712322864255929f1965034e09f853f0285031e0018c9314f2034c33c8d0f018e288422d8b432599031e33c8a3301f6031c3f48a390f6a0d2c4a28b3f25d621c2069c00314f214bc51a867b02e6403c5108a2701f613ac0638a390bd63cfc08388f711e2261457d8513259a00bc22f8b7c818f1f84069405b8006008427b84fd0056176c62a85cf144e28bc51a867b018e17ac51c817314420cec50c805b01c905ce22d92cd01eb2f1c99940c7800613f45178021020e23dc47888f3130a2bec4c4822b259a04fc50c845f00c2430450e40b7800614bc0ce8a13146202dc51c889d0bd2310c08380f511ee23ec4c28b9913ea05cc27b84fd18aa08ac5138a1902fe031c51b4173942628c451c85e9020e23ec4fa8acd113a310c07a862502e6289c3038f3f17560afc3da80fb01ee00745198a21142e19e422d933482e717a408388d312ca23ec4fa88f315d223dc490889d007a326c0b98a1925ea2f443588a210a4212cc2e98459191228720b9c03d113a370c5d5887f192228cc2e98679005a28d41108b3b144208e450e82ed096a0d1c12940b78006067405b81730bc6192c2f38a37144e35a458784f7007a14820b9ca190006016c0728a21020e23dc490898504560a2412a8a27108e09644e18173146909562fc803d04a90a260178037144e17e412acb8f19361482115c0030a5e13a427b8a27006e36ba02dca1900b6008435640e58fc2000c07d80e509ee2b9401b8a2682e728640b98a1d044223cc57488f71732000c297867918aa)) (q (ReplayFast.packedGroup 6 0x28bc2338779023d05fe130819d020623ec4fa88f315d223c460388f71242288c0bf8a1906a6286c1428a2104720e6c1c883a90f9a1fa43f384c3097628e433d88251b860a941a587fd081617a450a81e514610a963d787b321ae28ea142c2a706e64ccc1108a350cf228cc0ff887f069a28e43408ac9054905fe130819d020623c4603818b144608bc0bf8a21050a0efc51c82a726660ddc51a87d11f0628f2153ca2308ce11a450b8a3d0396028c3208ff2850b040c47d89f511e62ba44c488f1180e08ac51c828509920ffc1a587b31476110c92d8a14850b21dc0c78a311d7a0d1c153837884572eb413681f906920ffc20684c9117228ea0bfc3a5072102e605c8a310382062c2978261020623c447988fb15f62624566817f0456285c09d828f145e14a4516837f142a10fc0b186090c3a0a14266844f091209fc55d428590ee229c329827f8c5628f2115c48701ee028c6d28f490c4a18fc09c852b087e3b2c266860920b905fe0e08261020623cc57488f115462bec47b8ac70316288c50d827f08120d4c1a48a19045e05fc8368a1682ff14bc147822b145e0a140bf844f07a9062e187831514362864018818a8173039477b8a17034e02e41878315143628640c5c353020502e677b8a17034e039451180b9089e12042448a21147a040c55d88f10c5a301c5518a2f06e64ccc1bb80a7044228d442c80eb8ef20f6c13b82da81733bdc50b81a70276039451180b90bc6040c47888f315f62ba40758c0f146e062c0c784cd1cfa346421f84410a52188a0c7c8c5117e28e451d840d0f660d2a0c5c1a701ca14bc50d827f060608ac47288e711d2215c5748793004e063c16b822f143102e677b8a17034e0394297810511ee23c447988fb158e2bec4c489f501d602e46078a3703160ffc1588a15087e0b62158c0d3028628b43048529145e2bfc966846f1479062e26688c5117e28e451d937b22c502e677b8a17034e039408288f3131223c457d88f7130a2b1c29785f50be628e4513936b1e7e353c517852902fe28b450d853721a6050450a843f02c6196c26640af9422016c51280591426287c05780030a5e02e423d8261031628c477b8a17034e040c47b88f1158e26145cc8afb0562178c2fa85f31472289c9b58f3f1a9e28bc29480a702fe28b450d853908560c3c5b084cd0ea21dcc43b8787146d0ac602c8a1300b628940578a1f0172062c5188ef7142e069c130810311e22bec075885711ee2b1c23d852f181e28dc158822f062a009c16b827b05b3286c181822a804f008c01385e08563287c02c8a1300b6289405780b904c2062c5188ef7142e069c08188f7173211ec2978a1906760d4c50d827b061e0ac4266823905b221dc1848c6a86a723dc479892115d2063a19dc3ff085610b450d8a1500c60bec0d98e03027d0ac626384cd118a0f2a0c5ca1f00b2284c02d8a25015e02e4130847b0382062c47b88f312422ba415885e91d7a28e450c818f143610ac13d830f098e13341d4833a8563016450981c1143e016c512818b11f627d456688f315d223c46038afb11ee248405780b904c211ec29782b11432063c50d842b04f60c3c26384cd10ee1954312833b01f608e46d282d7142e029c1478a2e86770cfc1e583f9115a22e441042b188f608bc18a833b14420ac451c83bf175a131c13683ff03f20d22158c34706f20a9c43b888f099a10bc51d42a79ac646bc5ea4261805e00c4019812301ca28645138a39146208bc75e831517a207040c58c6304de23c447988fb074a07e46038ae913ea28841a6834706f21ed451986791c1e28d43598b3a817314bc50e80b9146207040c588f711e223cc5638afb1312098450b828f011a05d40bb9303145e113c2388625147a14a427e8a21145a03ec3f3837f0bc228542f1842d054e00c450c83a515c10a9e0e080c101760b8c7938a9884c3287405c8a310382062c47b8ac70a5e03dc23e82a7033218942e685d50c7e28bc29580910562030405d82e305d20bbc17b80611436286451b842b057e3aac263826100590ac60e0802f00662bca153c1c1031623ec4fa88f1180e23dc5cc852f0036009401380a50a560d4c0188033024628645138a391d7a2f4462f85d1211a28841a3837906ee08a41538473056228d451e8679185228cc51b88991ae50d4e012801b011607040c588fb13ea23c460388f7158e14bc06082ef05ee286451b8ebd06762c445858a21077e0abc1a38a38817302e40d981a7142a285c07b8635043b11f48f740b9816a0394297810311ee23c45638afb01d6031c0608a17011603dc7fd40b585d202d450d40af8006087450e80af146202e40ce805b144a01645098a1f057a040c47b88f111e623ec563898515f6301c4c48ae913ea0b8450c8ebd057e0cec51082af0f9a0d1c51c83bf175a0d5c456835310221abc3d78a35069a19e43428a3286af1f3450e82e1143202e40ce8a3d26061f5450b8a35039619e462a86d3142a0dfc5168529145e1e040489053212e03021a9c7cd00b6289423f88ad1022205c2e685f910de289c40f85130f961aec95e43478f9a1f4c3e88a35147a19e462a8c29146628dc3da937b0d4d0abe1bc8377055e0a9c060433b9d7a03ec23c83a515c21f343f0902b0fce28e451b8a3d065e2c44441827317aa010c79f8a26857f040c4788c0711ee) (ReplayFast.packedGroup 6 0xa0c172808902463ab451b40c782d614bc2948a2f018e28c464981ed201a319c51b8a1b0eba0bac08f832d1432051c50a819f0245051e0f6861700ee2bba091c1fb083e0d244a18945173223e44819339020e050c43b85e30c1219ca08fc1ed1926319c50d900d146e14a4517852f159e40740308555142a309c20f819f118a22cc09f8a39147a24049bd8b9924c1031e2948a2f012614bc0d5862902ee242c48888d30206193c4368a350ec6265427484eb144e09545898a38817b000c057805b144a01645098a1f01320c6c0638a17017a289c27b803d1936095406a80d1147206740f681e100c228c450a8b1311e6262409f8141083e183450d8079145902f602d8a25015e000c0638a1700b2284c18d809901ca02f450c8d0b045e047c2958bf109fa28c494f81ab1442041c9b088f1266a2bec84a827f02f1047e68580c7142e0c6c04c852f0a5228bc6388bfb03da28c462c864f24a9031e18d809903aa03dc77b8da5146218fc517852b23aa2fea05ec84700b2284c02d8a25015e000c18d80e50a5e00dc50f810911ee261428a8daf11e2301c57d8921013202f451684d5146619e451a86bb0d7e4a6c12b8a2103f603ec11c84811436392406340e58bc617ac2f38a391462324c0f688c51f522b3c33885550c6214aa063c847006e0c6c04c852f021223dc478898517322bec6038daf0a2a02f4516852b09aa28cc33c8a350d764a6c510823909020e441cd82df07521f9c51c9367147902f62948a2f18e215942b4817681730f8c41140b58dce4492057c003143e020402c805b144a02bc1a080bd033a02e450e8a11142602d451882bd020623dc4798ac71312031c1708a18818f287c02c8a130102016c51280af068202f40ce8a110172287405a8a31057a040c47d89f5159a23cc574898911e2301c47b8b99158e234c2978ebd057e031c32a862501ca0bdc51b8123145a14a4517862924aa189c50b8a3d039622c40bf848b0272047c013819a824706741bf90e7142a02ec0e583fa81cb45ec33040c7943e0164509805b144a02040578341017a067429780b9143a284405a8a31057a0afc08188f7158e048c51b82f71132221c4498a39147a28ec0608d130f1a022c0488a170cf628bc31f9318816b14bc0ce81d901ca02d40638a1682472c4443b852f143e016450980af0682020402d8a25017a067405c8a1d1446284451882bd1d7a0afc08188f711e223cc47d8ac7130a2e646038ae9159a27d408f81231472223c4418a3b147a05fc0c78a2709ee051a0c7cb11065e14bc79f851309d230a451a867b09d645b4517417f8f9a1f9c1578a2082472c4419783bf0456372440b844f14421f341bb411f94622c4402d8a25065e016450f85d1023e181c1df881104da1ebc0fc834c823f14bc2fc8e35043e28e205ec0b9143a284450980030a5e02f401780310066048c0728a19144e28e45188bd109ee070475e810711ee23ec5cc8acd13ea047c2e8817f146e0cbc6bf851d031e21dc7078dbb0f59063e6bf832f09ee2f442978655031e19ec58688fd145a45fc51d418f9afe13dc5e88237160630a42948a2f0317189c51e417f85ee22649bd878f0cae1e4440087570eba14f43da8526823f13dc297811b0a4219e47078d7f146a28dc3ab82f726f61e3a05eca1d1446284450980bd011602340488a17145e03dc736863f147a066423684831442047c51c87d106ee25444a588f915d204242f185e90bd628c40c58a26823f288450e846d142202445178529145a13f40468a1701ee022c509811f0f9a17443ee83770cf6253c4a8894b125a23e4574810302fe090c0e0802d146201740c5c18f0b523a320bfc3bf175a30948d08a3b1436103439782e904f2019c14a411f88da02445178529145a023450b863f09fa03dc29785e11cc23dfc2f18a31021623c44698c0715460ddc1b982a9055a45ec42983da817b14bc511811f021223dc47888fb158e301c4fa817f144211941bb8373266608841118a35143202f451881c1068e030451c82f7212e0efc5d68b0b146d02f608f810911ee05fc51088f1180e288c2329333146a19e45198c5506ee1f344798ae9130a2b1c29780b5018202f47bf813b14724b2c3da85f3069a2194513417f97322b1c297817f146202d40c580bd0bea04ec28b8a3882ff14bc0e080c105d20bbc17b8a1b143228dc15f83a516222c2c72f909718a1047e2978a230bc6047c510817f158e2e640c58a3103823af406082ef1431062e29780b5017a04ec31a8e93181e009c0528a370fc21f9c517852b25823a8c51c417f91ee250c08181c1034e28c450b8e93031e18d40528e7c823f178c5118465023e23dc4a7810306ee4ccc0e081a70f9a28d45188a1718aa4b2a08fc5e30a5e288c56389371732047c1118229143228d475e8c55146202d405e813b02724b2c31a93010fc61f746078a3b147a28e451b887926f6387208fc46506e625444a588f915d2040c0e081a71462285c05a8635031e03dc15d8e7d181e029451b8e6b0eb628f205cca11142602e400140eb91e62ba41a4868f069502e65118261017206740c5810311e22bec6038aa3023e113c2408489090e288451e8a1706e64ccc1bb8abb259a05d41108a3510b228bc04580ea823f09840ce810311e2301c0c58a2302fe03ec07b8023005249545108a1705be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c9114a8f8bd24de2546c70324d529fe2fe91d094fb13bc8534a5d8b4e3f6252dc04b186d27b62f289ec8bdf1c142f7425588c60952515c2fd24dd28a6365924a943f1b5c94c4a17813a3992507c01f14fd281e2d0913c93c708ec8aa49cd876242ba4d6c1eb206126ae0268f4a934b17dc7ac468b8e0e1a2a1bfc1bb06fd0d5e3818356933303e481b428f835e0a3a0f8c47703e1265603b8ce69317076477b47318d121cc24aac4f725e925260f293009277011c6bd40e981d23fc2498c5bd203903be07790ea925b16ac919491b874e485a48cc3b11261065e23e8196920f1dd462948f583a646a2476c7331d5123863858fb691b301448a748d7875e30ba468c1e521b121c62e390c890db0c847e5486986663fda432c1e91fbd21660238ef490af22cc4d5485581b62cb2429c23918e91a8e35184e090a314a452d484b91aa12ca423c7cf0d811a4e10084130d2520d629480ed03a604ac92791a901b222ec311482b8bf633e409543f389d6089c6ce41378c6604ec09b81df165619ac1e3815106d60fcc1f38874905317ec6bf8b471052000c026922509de3cb2414c5fb1afe010429084f31e5920966b48d1090331f2c40847fb8b7642e23fbc1b502051fd61098fcc8fe3342c135405f80be20023dccb11236119fe33f868717551e566858c4c8e271c1c1a946cd846a3792358c04b07862caa356c52b0c2e077c649925d0cd617646fe46ab81e63482353c22d21d11a864518e3c8d3f0ecc703468b865e45b2339c88f22fd199e39989548cc708d48f1437b8fa211cc1bd86619812358a32dc8830fa21fea328c6fb0f4e1b34367851d002e09ba327c275002e004c7e8464b84620c3413746499ad201c400c811701ad17be2d584ef09ba14722e7c6fb0e0e1c4c5148675145515ee27b84d900862f4428f45618ad24a0a2aec5e71885154605281350335151e3ec84ba84c323bc4ef88e9152a1b641304545838a194a29fc8010ff2178c743452f8bf6046a296c4f7195d149e01f85fb17a2317a28bccef069912ee07b930e87ef0ca41fb44b7a4d2206222bc3a708ad125e280823d265512563de8fc08923010c65744798fc20ea4798446d961e371a22bcb0f1186371a217c5cd003644ca216c76f1162452a207c5f722ad102e4608e9a87f72c3c4618e1487f322c490c43f78e7a3ce21f5c61714890f96344878a87c71a341a643dd865e1eaa1c7c77307010e3644c8a5e87170944359825a870f19e439b8fd504160c9455f83838756092413743818e6e0c4c3d343758db635e21b7c771149d0d86376830511ad0d5e39988b50f590d4e19887a6868f113c15d433b8dca1b6417042bf8446094c17182e5057e035a170ca6105b319e453142bf80f2293215ecb8f0bfe1462158c2e708c212c464e8a7c855b1dbc8a542a9975a0f0c13a42a791821eaa152c63124ed0a560788a06851303c4142c1e92271098628786b70f1d095644581b1096508ae328850e843f1d54183889f0f1d063e04c8f2a82ff13dc12a414791ee23ec49089f50ffe047e357928e81cb1ebc40840c7846e406205ed0b70a2902d649f834c815f0cc474740818386179c44f88d880eb1cd45f1405b8dae340a02cca1f01020164509805b144a02bc00180bd143a02d450b809700ea28bc29580c71432342c97840c7943a02d450b809703aa14bc06384e9004213dc2e78edf17f6289c51882e30bce00dc4238d9b1521031e50e80b5142e03dc0ea80971cda28f43b28147018e28540728a1b083e0b940fd9175023d0396297832700f2319c7ba8c93193628dc5188a270c4e221c0db80e51885031e0a38a1d0a5e01dc7578f77147628dc43d82f12672275c3c9811f03f207ec0ff8a1b14660c9c3a18b6280eb02bc0018a1f01020164509805b144a02f450e80b5142e025c07b81d509fa18fc0c98199089e11f42418a23050204e451080c71432051c1118373129e252c4908ae9134a286c193913f087e01d4017829903f2095a063c09701ee075431f8199090628840c9847d0272113c2948a2d09fa39b451e852f1a162fc48328c83227e00b45188c9b146e286c1108887144e1c9c95f875b06e64ad43c340b5818e28b429584fd013602d451881ab043e2854306817f1432342c94f8ebd144211c4083933511e223ec11b9091180e27d451c834706ed05fe0d5809b09fa051c0c78a1b064e05fc479822b13120bc40a08143146e01841ff84231ad22bd451d91670d3645b20bfc1ab02fd08ae47b88f31242262408f8141028607e40ff806107fe108c1518a330e8228ea10fc1ab03c2087c50d8327227e01d40178d0b007a2b3c0818a19144e35a447b8a3712420bc4548421f8356026c27e852f031e2864685929f20ca3af46208a21193628dc2388a2705d61c9c083933511ee42445cc913d1471063e0d582e503f6051c08f892311f205fe0818b13051228e20a3cdc3108e28e412a8a26823f096c129802f0442088c01680fb144102d6295809b09fa28b42978c9303da2fc4318858514321d4408f8a1521b228ec0918a1b05ca07ec210872f0692250c4968b99052e01846608a37016a1e2a091c3272479047e2958bf1143218c427e809b192616143a881ed145a14bc0cf811f14360c9c06a8acf005e00f40308103144e23dc47980e5108e26144c485150a6e050208fc13d03da) (q (ReplayFast.packedGroup 6 0xdca37ac4ab160e113c22d845d149e2c5c53581cf1db10b5629580b5145e0b5437a491d89be084447646f59486000c52082ff037e247494b86f5020623cc4698ae912ca212425a84ab14a221dc22783a306de294c33d8b0708b611743ee8a4f162e29ac3b6864110e524760018b0f037e0bfc1dc8a51123a297c2fa8ac514b21634019810311ee23cc563898901822bd40478a45162e0734764491d80062c3c0df82ff123a29841008349128a23e458e8103020e296401785e31d89247639a84df042223b43548a690f5e1cae44b905a86df1cd426f911282ab01cc2df8b830e6a137c635855902aa038a16ac5bf1486000c03982d514be23042fa8f6f18de29141b792970dea1fdc47888f315f626245748143109218245288c270cd20e8c0eb862514a64154523436f8b7e0cc45e38c6685ab2c3c2df81c305aa4a5c17c86f5020623cc4698ae912ca212488c84b514a229a443b888b07461ce45358a530f462c1c1b746f5805e00dc52c85f91d990b560e18003161e01cc2df83b9075a0cc46858a5114a6034437a810711e6234c574896506922c1c0fc8201149e09bc53082d50e6a0d4a37ac5e30bce3ad452c40b5816a299a1a8c5f70c2e077c06c866b0bb204aa05acc53016a14ac2dd85f70b4a29641a8929705f21bd448e8a6103fa1cac520803504b6248c490890312ce323a395c0030b7601cc02281e917be2aa461a902f063e29ac47a8a69149e2214304872b0f6227ea48ec6f505f219e45318c89148200d49c48a53074229440fd891d1091322633c8a63000601cc5b68835155229a45288a6b112231ce3e790f486a3000c2fb85bb076e0eac5288a5318e6298410087b506a225144a0890312ca32245208c8f991e06e40d68a451f4e2c5a647c2ff15ea12d452288771d4132262dd807303d22e0a639ca5100062c442dd873509be084463986a910ee22143e38bed97da29aa629c52b016a314c5174c8789b63eba638c72b1379144627586dd0a21314e2dd8a4300062fac94b82f918a6298433d86eb03fa31b452c85f3168e13d49124c53800616ec39a84df18e217ac52c8b471a6a00bc0028ad722e2290452281bf00c6314a638c4df0e6a0be46388a41006206fc69188f711e62b1c4c48ad915ea01848b88a4498e3137c39a807316da45c45348a45112206d425a8ab5956a041a5f5c00316222b1452c85eb0cbe298433d86e917d6290417f8033037e16342b0cd2311ee2b1c4c2856101812fae00185bb00e6011c5c18c6706624294068819d1bd2291c0458107115e23c45358afb08c605d232fc5eb162219e453184eb0dba197c52080330b1a348c58cca892505197e26f87350b7601cc5c1865f17c52b160278ed0955317dc2e381e9207120d60228bea816b14ac6388a2f14ce297c44e80031052296405a929705f21bd46438a6103fa20d45208035038a2b1241aca2f000620a452c80b5252e321c53081fd0dea0be42f2889d0b7e01cc0228835175627c44f58b3312422ba44b28b19096a29440ce83a1019e30d4529809d057e293a41ac89d0f5e1ed404187b114a22e64534883512ce2aa45224c878dea0be42f2889d0cf2298c2758c75148207148ee928498eb19e453184df0e6a0be444e85bf00e601142ac8609190e29145c88c750432017c52889eb15d22122643c1bd1d862aa263ac4df1722186c10c8a690f66294205ac5e5113a0edc1d58b1114a2294c6398a610dd208043da80b5175531ce33c873509be084453186a90dba1f4c3d78abc98e328bc5338a5f148622740e185e90006041c47888d315f6259425a82e305fe0b9c17c8a41149e29242df8d0b00e60344045809d148e18a40bb4c6f833a06d464f8a4498db00dc6848ce0927f24fc6b04c6b8422342c5924c69837e040a633c0030662342c555491d923a0e2a631ca890d0531662df80730ab13156359825098a7406c0814c5186321e0a627c3b92109312e5cc900897b70c9c5ed4c378c2e39a45774c2f961e3efa607c03721052fd62ec91ce97e7224c77c4b5981ba2d62494c04512512fae06e821916492f76039914c97b73bfc6cf440d808e09d21a7c1ff081a0d3a5e3cb110f5a37a474a4bc3927e0d2a5dbc5bf22012e4603e8bda970f00d48414aa1864a2a825c1c33116ff011c06b4b7791561f6c1d6881696db16f47424b63819e0c5c0584b618cf229825afc7451ebd2d2e03f84df1c612d0e03f8743042e0a8a59fc36b07e2213259ec3bb06d92cde4489184966b1dc48ed4b15916a2c52596c4db0092146a593c46326392c7e2b680c0963b179c585c03302092c1e1738d4896070ef4197827495ff0bec8c14af580c604fa579c89d22112bc603980491ef124be2c78f328c930cac3244749874e487a2d2ccf91e590fce37083f2870f1c1c1c3440988121d22283c5a50a0d0d860ff836089f313e494046ef8dde24ba575c1b1166d2b966af9002953b17947b3483580fa2a723cec5f71069193e025864e88db0ebc23645a188ea1e720b2c88b02c902062d08080828f1b7c0a34a978b3a2a5a571c59f1c192b4e07c8ad2955f06ec5574ae18fba484256ac59923c12b262ce917a957f164456a4aa18df62a8255bc6fd21512aae2de90ba954b1b9c84f4aa380023c9254dc5fd1eb92a4e1818fda952333e478f49c78b36271a328c04f0ca1087e2c7821e8e1f) (ReplayFast.packedGroup 6 0x25945cc894114f621fc38d871d14a229a44c386150622156452784db14e2162c52c4c618b7a1bac39e832b190e2a145ef8a5910ee22ec52185eb14d233843d88c6099cf000c91c86eb113a23645218cc514ca0c1c2c78c9f096a1d744b38965149e2e644a0831117e621fc534898714a133160228079065616fc5488bb701a229640e7808b0bca1e5c52348d9913a17a408388f711f62e644fa8083175512be51780b50a56054c25783c311b2000c5a0c32300f20824023867b175a192c5558a5e91b3000c10d8a65113e0824023867b194a2eb43258a43149e0bd43ae8cc4895f054c10d8a650646299c64e84af000648e4023889b14be3bf45ef8a59148617ac08388f711f62e644fa80831ba112be00180792472163c533889b193a113452183b70756294452987b50696250c4a08b9912ca35d42578a4f08b6236458b444d8b1e226c57985e90ad6041c47b88fb173227d433f878682a701e43a182d90006054c2268a650eaa29241838b410db6327c52f8b6d171a29a452c88950b162e9a5a0c2d90eaa000c26f8a67192a226c3288c9f096a161c52f89690ab2185c48186090c93050c522444d8006085c26f8743065616fc2268b0f0f5a201c354444d8006137c10b83590e8601e42df85590c120cac15184a714ce0f3c1ad84450d522d1c21aca49148629645228ce11682050a1acc0450c91054e00182170e8619e403c84a71a160c8c5368c6b053a0d6466b8a65089a297c21a83c3175a038c882826f02a60b2c42c444d842e1d0c03c8b6d15563c6c0f1844c886b0b6464a875500061d0c5368c6b06b2085c03c8323053a327c17a8435022e0eac42c8a53149e027466fc173162d10d62c78a671a16038c21a8153050235c466eca43148e18a45794cd78e8629b463583591a16085c26f864902a9327e44f8c9e99a72ba44ea4cc9860e12d4552896694eb21dc44f889514be29a43a286150f7e29d2644c19d038a06e452f908f14890b8636f86eb05c129d6223884e81d703ac08146f58dca1ed42f58bc31ba1194644d86d7174d152e2db865087d71b742c69282843719ec2df80031a162a8205aca4d016a28bc532852b14ea152c6528cc90602000c5308a490e4207f433d83eb14860eec2fe821b14a221244a189211732096c539802f10ee227c44a888914be29a453586150c6619b437a866887d70c046448b6114be29042fa85bd24b2296401b825b124623e408187f707d64b22664cca507720f0c1808a2f000629845288a430e42080433d8bad19121f7452f83490bea2b144a1894114b22e644b2858b14e61e2c92f88770ea229ac31988731cfa113c0ce84aa923f13d448f4ca580060cec5308a590dce19ec27a9297123f013c7c7454b94ea152c53246f5822e37b22a5c30119820b6464792970a96290c1dd83af14a2294c42481fb044e45744a1454b8006137c18080ff0dea21dc44f88951112297c5348a6b0bea1cfc3de86150c6646f442786690d362e3c2a585bd148201745b0801903f60d6452846f58eaa0c046528a5f0dea294442481fb12862d844908a4104b62e3401b8a588deb0c043aa8ca514be0e8c52986f514b2162c01b878f123e270a37ac00309be2e3c5c68e5514821c6c0df86f4991f330416c875507862eb45218cc5113e22544448a5f14d2323c5354cc5975a000c6528a5f0bea2b1452c858b174e06fc0da81a91482291458b85bd1db9330616c86b30d5e1b6436d86d500064a5c52c83c3075a2b145218a5314be0de444f81c3180e258425a4a7594ca327453a8a6711360c040018a610e4229cc37a89d7173206743c989411666259c256845314862af452883b70742037494b8a5303fa116c129825b162e0dc401780ed1ac6178c0954abd8f6a08041a6445391360c045398b9912ce12b422786f5033a000c64481bf036a06a452f8a41148a2c5c66080730b7a185c31a8a492592011c6b885d3149e0654229813514a929d653282d914ce226c00184df0eaa32741808abd252e33145218a751482164c16a8ba713ae06740d681b9038a250458b8a4514be212431a807d01b2185c73485f714a219ac0b48717043215241ad86a894eb226c1808073106a2944424894317320b5410f8a750b0e297c3928e8514d1331616c8a65060232745338abd252e226c00184df0eaa129c07f8ca5079e297c660871b0e4a29a488686150e2e16d42f98e85259201cc5d385931481330644d830114e61bd44ee81b5035223e45228b1719c239a452c4abd9136000c26f87550422324452183b70756012c5288a5317221f4c5228abd21ea1ebc534873f0d522f441328a590b162e9c0de81b914be2f7c5204c9191361d546608c91148133063aa889b194a297c001807318d6011c77e8b6d14b229a42c585eb05aa2e9c4eb81b5166629148b18cb381be2942652c1c3193f163c5d34c9d992a0b6453386e314c1325636b8a669923164c0df8ba6991f17d48df4c89913e070c37a4c6f8b6a0af2629c4eb19d52f1e2dc914896c306fc0188d048deb0c048ef8a7485ab1d5436b878e816b293405a852b05aa0f0c1dd83af000616962d286f4927b01140ed8dfd01da30d237ad29714a2294c52c82f903f621244a1893d12822484603896513f6293c37a8a41006a0e2c12d8a630dda2d8237ac5bf00e6011437a831f033a035a4fdc22308b2))) (q (q (ReplayFast.packedGroup 6 0x24fe52181110c2e4b2241fc003038606f40d888319486291487f8a4682a703b46fe41139482043c2958003247202d403f867b145e299c075819d0226297c2de815314ca327444d8161149220c40228bdf0bee192c06783110b16293c0588a7101da275c095894101ba21fc5284831833a01fc2de8161094e0f3c770811082c30c8c5bf4153a472086c6308a488227000c0ce81c3037a06c444e8a43148a291c06c80ed105637f452c85e30dd216240898a4902a629940b08213100f29441acc93f10fd05860e18a43037a291406c80450362291c03f819d0e5637b42a680d702c205a41888135088a112c5278a5514a229a45388cd3069d054e03f832b176d044e022807f064608246f69100821f03ac29580b50cf2000c26f821702a6043c52081bf038a06e40d68a5f0bea290c0c88a45148e044c02686170c6a39fc28188050bc1043e0a980b50a56000c10b807f09be28bc16c87430cf203ac0ce872b14be16f45b68b8d0ab24104534850314b2185c53288950b1613ac36c8111148a1d540228bdf075e0f0c0d18b4b05c6294c5248a47021e089c73087cd1641054e05a852b01d606742538153148206fc0e281b9035a297c001821700fe137c3a18679148606445228a470bee001c025804d22e2185c0b48445089639fc28183c71cea232a0a9c0b50a5603ac16c8a6706b2054c532889b193a000c10b807f09be1d0c33c84a70e56297c2de8b6d0ab229a430486170222291441a8bdf03460f1c5288311148e1ecc87a877f0c6a0d2c3e687cf128e29ac500849d1062206c43a472b838606f4521804503210d66001821709be06741918d0b1e36297c0e181bd0323290c5c88a4482a7000c10b84df094e0cac66b835916860f3c2228111948606d452240eb8a5628bc0a981110322000c33d8a41247203ac5248305100e03ac524800314be202452c80350dda10dc47b894302061caa404c4db09ea31ba403c0eb14920c142c88809100e2962404c003171e13d42a58f8f14ca00bc44f8cc8900f1bb421b88f712862c74395ca43077629440ff83488a9717e427a85b7244903ae00183b90786247c5218a5914a200cc07543c58b22290c52c82cd0bce2c74019868d0d0235120c8c11102a614ac05a8a2f14ce06441e28a49000619ec5209239060a1bac2a58a651136164c66484b5005e00d44b3896517322ccc04188010bc6192e52f8a5909b613d42da851a8a971cf437583050006297c64385bb14b200d421b88f71286253c4b3810310fe12d45218a5110ee0e845428a53062627ec52744378b1a00d45638921130a4cda1e2ca2f016a14ac0a981110322299c0018a4124720f145328c9d1136164c1858ba7096a1d744b38965173225040418a730e3a000c5278a69061a261c1a58a50878b19ec169c73d00060c942a58a5f14b216ec7478ac1154222bc527802f009629ac1798a430bd6280a0c8ca67032229240f7c89d000619ec5209239060a1bac25a896712ca2e644a08b3301062eac2f185e50bd22964521887f09b613d40268a510a36084c06e8dec8323299c44e80030cf6290491c82090b2206445328c9d06162e9c25a856b0ade1d744b38969158e26d406091e5149e00bc52c87010c950646001820900fe1cf41928b1105460a742a580030412296437488d91486357c1db864b14a2293c14087b505e610dc1ad411182a614ac05a84a7145e1d0c16c8003042e29040c882d314920c142578a5f0e5629943aa86db0b262e9c25380b50a561cac5328889112a21dc2fa800300fe1d0c33c8a6914ea29ac74287bd0c2a18cc2da884f1cfa140c2258cf502220f1407c81ee8e5717d4001807f09be1d0c33c88c1161e444c2dd91710f5a1e8c1898245015a1e0c81c872b022e04845a5472b8c660f1456981ee8d0f294432488ff12820d2a257c30505b212ac53287550db6327a255c00309be2c3c88988ed0d521ebc1adca690e562942169c003042e137c3a18bad0d521ebc404880705a6297c1ad8a650616323a1adc5bb20410b4e1e183b9175a0b6400182cd009e3b1453287550616330464f42cd94a2290c52c8b1d1a660d2a0c8c2d91482000c03f84df0e86299c1688a650322292418282cd14be16ec74591710ab218245348a450c922ca459b42cd8dbe0c1444e8591096a259c4b4898511f20b345218a9114b200d427585e50a250b3601885e91a45064616c8a4105a22994001821700fe137c0c882cd14bd0b465338c9d11361d542c9830b174d0b363a1832516223a2c8b386a906b61f1a0c8c2d9148206445328c9d0eaa0c2c64f419194ce191c001821700fe137c3a184a7064a2c448b3829d0d520d6c3e3844b086e20fc09c828120421e942c382d3059a0b44137804b079207dc66e80f90321054e29580b5145e054c2578a4919ce000c0a9867b24b248e452c84ab14be16f42fa868714ca33bc43b889511122fb45344cef8b160c1c3768cc9174e00dc3ae8a43149e0c445ef46878b7a1cf419588c1150912ae0a992390cf6496452c86ed0b1212ac5328307113e332425a803712ce25945218b9912820eec53d8a510d0e0d2a255c5890e7a0cac2df8a85161e1e9c43b88a90eda29ac527846105da12ac4b48965136a2f148d189fb0bce294c1d78a4299cf2924533800319ce48e433d86eb00f2297c2de8c6114ca0c1c44d84b512ce) (ReplayFast.packedGroup 6 0x327444c867717a614fa064ca67000628bc16c87d304a2032452c84eb0dba17ac08488f7130a144c2c5858d14ca055452040c98006013c064425194ce28bc16c87d3000600bc0648a59006613ac36e85eb148201cc635832d02aa2f3c0718a6514be07843aa858b11322fec59d8b53011627a45278993229a18a452340c98006084426f8a671dfa2f4452f8be90bd215242db85b90d52299452087af193a070406487fc83eb1cd446383330b8104862c485e7021223dc479898515d20f8c28a411383f641ba064cbd30ced02d611386df04ad01b651780b50a5601b400180c907fe294420a8417082610045228a69149a295406c861b00f206740ed8121038e077c5208b4b148e297c91c8591051e18a4485891115f6250456689610226292418281ff10fe09541a68a6714d61ebc8a0411381b20f0c85a8a6709b622748f28a5881930edc1dd83a1019201fe0fa80dd07fe29245338a5314ee293417082130e8a261c15082e304ee044c1288a4f062209ec1898a4114aa299403f840511362914968861b148e071c03c4251844611644fd894f126e44720fac4191492299c5298a4505f201f430d8f13033a071c0ef8a4714be227496840c987420eec1db8a690836107406e83ff1492299c5298a4514ee29341708891042603245208305022601fc9688269148e071c0af411385b22d2c01793888193291407f804503b606442a6807980fa05a2036c00300da01e429580b50226129c1e783ff1486294452481bf082a105c2098031060a29145348a4d0206186c06488f711e648e44908ae903fe096c340834c822701b403c852b016a0ffc2538a2f148629440df8415082e104c2008a4514d229dc5268a550c361d1410482a123d20a8c13b827b14ca0b8c12e8265149e1d7404881130cf607d41d6891f14a6296422c803305722efc08141f587921f243f4884d07e2207c1f6839b0f021774369411381221d742c9874505b2137c06486a9192a299c3d7889b19c629c435e8b2280db000c03c852b016a28bc089834507fe14945218a49037e00c4182810311ee23c45638b99180e2b6403081f5148a037c1288a4d00da084c46e88df122625741319239051a209c3a289870c36109c150816702d20f4409d8281039a0c4c52f8a650b22227c552428d94920ffc2538a69080e295414683a314a627ec527827b05421c6c39e8a6514ea329453d428d879a1f1476d4263837e00c408188f712420c1433e82d9040a31545b04251837e00c408188f712420c1420d828d14d22d8412882e10d66299c16c8b15194a29920faca49060a2b6403080b307fe129c20c8405083a293452a8a6904261d144c382a104f60ce45278091018216342c88a5914be136c745411380f214ac05a8a2f041a0ee41cf83ff1486294c53381bf06ba291406f807d022607d4526826302ce09a43a2898723d20a84171830d14ca0a0444d813525a2291a134ca6707fe29a43e2840711220dac1348a5484c701f42a6855304c642d2134c13507de291c14c82e325a107d652181bf01660ffc253841b08060bfc5348a550c36059c0b4813503ea291c5f592d111362992089c20d07fe137c0898019149a09a420d8a690e7e44321aec1bf14ce08341ff8419083a29dc5268a69130e47a4171830d14ca293c2c98c9d113611645388ba52195098e13182a282272d0c1318b4a80f301e452040c98e8a137c10b880a81031bac5d54079816a28bc29583ff1486000c03980c9149a01e4530867b01020d74524811314be16f471f8617002a037c2ac8a510e8a113620b8a688227070c0898a6724b2296401b86ed0b12179c08188f71242261484185130d22159412d84a918850d7600183ff14da342c3a2854f14d242d420b8cb2810301e45308a4301922934001807307fe04445228415080a10745288a5514d2084c3a28aa7130e0a845368a6505c60c4452486e7149e1d74427801506ba020430a8a5f113e163c226878f14ce275c1d18bc513f6294a040c559109a16e42de881f14b2297c53580370c4e0202427c073109e153430a801914be00bc44f858f021e1fda427c84f14ce1efc59f484f8dce01cc44d88d914be16f42ac84db14b2338401b858b021f2a9447b407994860324526800307fe129c03c82d909be085c5a1874314920cac1888a65149e043c50080df079e294420b8a690c36202e3de884f10161aa2500c07914921b6c71f8b4b14be00bc0e1821f069f3c3c081410f8db601cc5218111148a105420e8a5114d22db452f821f13ba275c47c8bc5020e27ec2f48a530746299a064c00300e60ffc2098419083629445228a6901be186c7898e3f033a072452f8a470c520324530867b021e29240898a6724b22c5452c8a65006e0202089c2e111b1043e00180df1a1608341dc91d914ce2964075c6e911b1032603984df04321cfc2ac80c9003101e603c83230e86438205ac0b50a5603ac087807f02250afe4fa853e80ff000c91c800300fe06fc52181ad037207140ce8a5f148a291c2fb861701b218d4076866d11ea3224095816910ee161c6a38135005e012c225844514ca29545248a6914a20c2c1a78aa51285044e089810f01d614ac05a80030cf6290491c9259107e2d04524883f0006067452c8a5f0dda16f42fa893f008a0eec1d78bdf14a2294c18881ff0692293c4a18921057d)) (q (ReplayFast.packedGroup 6 0x962203cb9921b510062b2865487e3076c067405780ae2f4429743ed8aca318a1f1c5db0a310f462c982f70eba02440608bc91ae50dc637189b313622e64599867f14f50b86455908482fb120c2654113890a2de205ec7db11522042036c0bd145e01b42958a57074e0ecc1e083bd06e229845248a670cf60b8452086eb14a2294c3da81ff069a250c4a28947124226145cc8bfd13ea044c53285930612096c930803514d6296472784f514be22641478a4701da190429f41138dd62a4452c8035022629340be8a5f0b76231c7d5417d8bca05f2170ca2f017a01b42958a5707820dc453383bd1492298400183b303ce09944948a6500e61bac5288a5f0f6a22642c7887f1286251c5cc89f514de200452785e506360b821b8c0bd145e01b42958a57074e0f041de82d91492299c1b88a410dbe294c09282270fa6253c5cc83e314b22a4453285930612498416a8a6b11320f421f1c9850dbe00d42c684eb0d82144c3af85e514d60f467278a5e86e328bc29580bd00da295c1de82d914920f045338003074e079c132892914ca297c44c858f06bb1d5403986df14a6049411387d3129e2e6436082d509d60b8c170ca590b72440a132c1e7008a3c7205ec0bd1485095e30a88bf04ad09762b2864c84af16f41b840bd945e01b42958a57000602f4524825d0cf648e412b8a6707520ed45298a5103fe099452c80370dda048452f88c50bea1fec1ae8a6514820c2412d892311f2040c0ce81a71cfa18d45234265800619ec92c88090dfa290452f854b006207045328103194a0c2468442578006097491c852b0cf602f45248a2f00da295c3f682e104ca296401b8ce10bd623dc47888f311f624844c28b9915f62ba44fa887f14a20e74529817d14be0f3453287170b16420c28986910d1a1a24274856718da095c3fe8da905e208843e68a6b149e1ddc36943cd85c216ec4638fab149a07f463682e305f62a14520855306e307b4613417d85c2162456185130d221a3434485670aca15a412b865b0ffa20047bd822314d61f341b8887714ca293c3b4817d0912249a132c00304ba48e4295867b017a2924517806d14ae141413283cd0212040c2f185e9033a192c52f8007000a2b5c61b8a41079f06cc52243cd89ea0b8400188f711e62e64574887f14a20e741c68a41079a297c64385f30b6a299491283090b261b14552926110ee29ac74680fd1c750f3617084f5071a290447b859107922994184889915490f2627a800309b635fc5a385190ba617341bd8883111e29ac5f28a68871b000c26d8ad70b722cb450285d30b9a17cc532838d06f5099627a800309b60b84517806d14ae00bc0188a410b722cb41468a050bc6174c2e885cd0be61b243618a6514be22641bd8107162609940db8a4714a62914241821d1be50dee47b88fb173227d4041853e84cb16e40398107162606745238af101ae02747918a4f14d6088c1bd425d817a29240018a2f00da14ac52b82d909be0974528826904ca296437084eb0622299c1d48a530696178c2f38a5f118a0d7452083c914ca0c244e18d6d12461f5447c8a6b020618cc82543c9918a0d745208b0f2016047c1d6ca450366040a1aec5bd186207b47468671148a291c3128633033e2aec23a8a6a86970b6427586e1021223dc4c292850a2629042c5909914c90c460018ce10bd623dc479898515d24a142898a410b1616240398a6514be402c7458a4514d21ecc211834a84cb14ac0368a57017a292412e826914a2000c26f82d904ca299c1d485f9171e294c08f8103051a29040e081a714be291c46285b51d190a3656b85b917d1047e47b88f111e624846038ae925361f3408f86af0faa07e40fd89c314d629dc52682e3115a1d0c151880f07fe1ebc1a542658a5628bc0368a57017a292412e826900061fb41e5828d0bc617a452f831114820d7453283090b260dac13280b686d7022c0478e93148d0d762da86790e6a1c1493c88c70baa1eb425f8e7c862316d456b8b2d03da3c6c2ea84c11cf90a3605e8a4905c214ac0368a5704ba09a452882d90006042447b88fb124227d41468a41022629dc5268743042e0c44532830922c60964534822522ca0c3c52743118e0a35fc1949167097a1eb2146c4df00e62b5c2dc8be90d361a545a38b250ab22994071861b22c629a2134ca510006137c0178031006e290452c80730b722fa436a869b0d2a2e3c5a38b250ab2299c53280e30c36367c30b8a69149a297c3d98421111a17a4779884884bb0b64001806d14ae0ed41ce8a6714a60b843e98125044e253c4a888f9136a338452c825d02124e2408185e905c6067452f8263148209960d981a7148a39a4523426395ae3c6a12ec2e10006086426f8a2f05b200bc0188a4100e616e45928be901be1a545a38a450ab2299430487550d8213a4657869914be178c44c81b7155902f60018a2f00da14ac52b83bf074a0ec45338a5314a2032433d92390f6a094452c86e90bd6097408488f711e62614574834d0d2202f212ec06d14ae0efc53383b114a21ed41288a590bd61ba4001802f006629040398bcf14be09745328899100227cc4f588f915d219dc55e834d036e29340fc8bdb1489097619680731e3a16fc26181d501a237a4058425194ce000c26d804f1dfa2f447a284f514be2fa462f8bc70b6e17345208a650382) (ReplayFast.packedGroup 6 0x244c524405f810e032402f43418f82137c5c785f907c1051e5c785f910290326517852b1486051c524806d068209a406481c11482047c52c85e70695047e00184df12510326517852b00da051c524834114a2000c26f82d9020623c457d80c90bc6179c52c8b8f0fe20a3408f8a4114a60a3c3f08a47102e03e4461847914ca08843aa86db06121082064c52b145e051c524806d069629645c785f90fe230940648a688683000c16c836f04321f04532858f0db60f8c1a081b7148a10ec06f836c87c71f0400184df0bc6179c52c8b8f07c3395440a854907c50d0662181070aca189c47b8a6b130a1f64456814b102617e452c4147945e01b40018bad068229040e0878d14d21fc40a380c886830cb430d422d8fc22eb446180eb065e421c6e4822d0f06174c2e68485072a21bc26483e10681051e517852b00061e345348bad0fe2084426f82d900da178c2f38a59009e202c1468ba9139e3cf44dd8a6514820b8c18a84e9149a205c5278725115a02448048a6b2476274a064cc43020e1894313862911f629ac5238acd0fb222b42458aad102e21bc30785d310460874522405f810e299c0648a49145e14ac16c86df148617a4001806d00be29441348fcf02121af447b88fb028e24844fa81fb04b220045268a7705c61ecc8b28a6880bf17a400184df05b2086440c81b7148a01f421d80df06da00643d7802f1a3a017a40cc00304320b6436f85e909be041c47b88f111f626145cc8c07159a27d40928aad10021ffc52987af0d761f3c35a8a6b090a052c52c865b14ca163c7bd82d5105a0b8c40c465b8e6a1c14354414b806e196a064c52b1486021c410800300da0324529884f033a06ac0db81c1148e291452080f909060cb46358155099e131c0a58443032a1904464484f945e299c4108a510bd219e40368677109223ec5328acd13ea163c64e91a30caa1ffc8b18a6b0c4a18a43e68a69090a229c5238873133208b43bf48218a56000c41081b70382291452080df18d520862958a2f00da2082424c52b000628bc16c806d0e0e202c3f887fd14b2290436e84eb16322c72410ca670bd20b64424810714ca23dc47d858f193a1d545cc8acd13ea310c3c3878f23462ab4400862905c629ac4168a47091620665bc8a688e730cb442d44af91862c3c40844a9918616fc19983fd1f5628a440c43fd8b7e43da1f6c7b51de62af21e2c32d008e30aa10dc1c105ee1d72075cb1123f5021e517852b010e290c52b806d000619ec91c8a5f038603ac532858f113e0f14524830704361d742f185e714b22e3c27a8c5f005e1f221e2c003247219ec44f81c30006086c48f8a590bce042c3ae802f05c60c0419fcc2b0412293210dc1c314ce327446c418194d21efc52840eb945e295c0438a430386000c91c867b01d6060436a86f711b2299a0c0ca2f1492070c0c08a590dda086c5208305086e23dc58e421b8a5629240c08a590436225c5348739111616fc5658a6a843728bc52480370386042e2c485e70436042a0c0c1c30a56000c517854b14ce1bac46c40eb945e14ac52181c3000648e433d806d1622202c52c858901d6299c3ee818110ee225c6f4881114d21efc39c8be3148200cc1e284a9059b293c148c091016d0606517852b000648e4588880b14b203ac53381c3030209f652080330bce162458e821b87da310a0c0c52b00062c4433d806d0b7e011c039821b17060cc43ca80d11bc630ac11a86cf046202c40c288a9116a07e4106833f0f4e09f40c088210e360ff45268a4f05222952075c1c301d5021e52b8a5f14860b34532889f145e14ac16c808714ce000c26f806d095e2924183884f1482247452c8929971e0a3248ec6db0eaa163c01b85e718a5213e18381c3113e1b6c10f8b9912ce12cc22789d70f2627745de87550b1e00c48da84211386023c1108a53148e1f8476744af945e0b643aa889f0b1e021c53381c300da2eb42578a590bce13ac36c884f14820c2c0198cea909f0b6436c85e70eaa163c001861b05c619343c744af8a56021c5338bad0386000c26f806d051a17e40278a4113760c2c40a8ae70f5e1ef45288a69089b105c1ad42cd945e14ac16c8a43010e299c0e1806d0e060b3452487f1089a296401b85e70dc213ac6978512889b28bc295800306de2944381873509be01b46bf828d0bf22fa452089c90012113425747f18a56000c26f8a2f0b221624520828d14b10b36521800306de294438187350386137c108891d0ffa202c3548a6914821ebc20b82cc810f070c0018a2f05b201b43f6889d0bd2213c5328c9d0b1e249c16a8a71043e0b8c1858a49148208443f88221149e041c11688f1010e294a493c5e90c99244e01b858909d6237e2898a8919c105b64d989b1130a2ccc0b68d98909f28bc295806d038622744248a49109e290418280310b222376579856d016d213e517852b0386227439a85e90006137c2df80730ab2182455689b111a619da424c7350bd2000c26f82d904222c4435487af00be27c44f98985136a1ff452085910caa1594405932314b1202e6bf804f1a691ff6198861a8f93043c081475d8b1e041c62188f70e8b15ac33fcb991ae5196e2c485128c9b3c3c083461b842210322a7d0251c8d14be4da8bbd09832c7c32944bd961e1f74723442385de108a213c2f70847024406044219772)))) (q (q (q (ReplayFast.packedGroup 6 0x9945328c9d0006099453288990b1e01140f38b2b01b2004c26f82d90cf203fc0c883df034a291c07691cf0ba217341468a4906ba120c584809d03310a3602281e70cf20cb45ee8c15051a09221efc00303ce080c52c85e505b2099453287551132163c41a8a510cf20f7c524835d07c626cc4d88fbb17322ccc16a878722c60bf439843e38bca47948d1862914d6291c74e8999013b027412243df800601140f38b2b01b219e41968c1517f6022c3cb8a4701da02748e782490ba21734146c4831c4a131c1ef8394840716e44d540c9945e14ac533805f00da080c52081c50b22299c44e800309be0b6407f828d14b2179436e80c9149208446af8191059629942e4830b05aa27744da8bbd23ca195c2b686090c1e02fc53480611d050b2e3838fd504ea29341718319053b018c20c8a4f15ea024461e428d800607142c88a67113a137c16c80ff152233e4532830b05aa27745fe828f148e03b46ea801301ba0644528841505a1080e517852b00be000c022889d09be01b41468a590406067439580131655080e16c86dd0bca1624001883514a2011444e84df0cfa03fc1018b2b0026064420a829d14920b2c532875506930c1c5d342cb913a000c6628c7514990a76001807305b2093c5328755174e0c0417182f5149a30545fd8a4f0e860a2e165829c849f1c1c3fe42038dba17942c4889d0a4a073c0ed8b17148a18a420a8655136226bc5668fbb02da25044c4896b09ae0d2409f84b512e60a2c127891704050a36517852b00be000c41a8a51008a137c16c80ff15220a3453286d517a21a6c2c7875514920644395830707c310545d343c9811e118c65a438d811e1e5a1b8c20d17750da6376843686971f5c5ba42cd8c5216243cb86550ade19fc4d9427d913a0dc404086550e8a27c2134c1e7021b0114099410b8e0e2c0a064c4eb0bca16241828035250a05b454a88e9038a021e2c48b1f23c9017e52f8a2f0a56290c043806d00be0324085810d000505562fc8715102d04863888e5c821b21dc91c867b0fba0434524825d14b2048443b87dd04ba29642f3815504d22994449888714d229ac3df827d1022204c47b86c30b9a041492281ab0916291a13ec6ed0b12179c4c28b99181e052c344856714561e2c52682e3130d09a63ee8877161e12bc40b87bf0b9a29a41fc826884bb2e3c7214155806200dc520925914b1043633d923910ee247c0758a5914ca224c4438ca514d21f745d688110f7e162440b85e30f5e29445358155021a06dc0e08a451482110c13e410d820a23dc4c285150d2204320aacbad2142293c3ee88110f7e294440b85cd005e00cc520832d078a09cc10486cf149a3cd4922881f089e102452a410b819221dc5218a671132299408580030a5601b491c867b01d62924517815502422962085c0c914ce290c001889914ca223c43b852b00da48e4534867b07fa29040758a490dd607042958a2f02aa296467088f7086e0b8c17d8a828193290c064800300da28bc91c867b021608b452c825d14920486376803714a207fc090425d945e14ac03692390cf6042c12e427d865a0784268425d8cf62eb4850923914a2293c12e81ab036e07045238a4514820cb41e286cd0026082452990b3149a2954232840884bb08b452c923904fa19ec5d690a1149e08b452c85e724720f14254820914ca2934175875c845b19ec3ee8b8f0bf2051c9068816821714ac0368a2f059a29641168a490dda09740db8a4500fa042a12ec0370b12179c08288f711f6261456684010295042e37680370b12179c0858109033a06dc47b88fb148a26145668f150296182412e422d975a08b48508a41149e070401983d114ca230c075c0eb0d9e421a166c7dd0a5601b4517891f171e17e492c84db09ea051c5248c5f0a32152c52087bf005e001c00285871c0a29940e08a690dce0c245f989dd177a14bc060860f011e29148e68a4681930324521421d86d20d9421d80e0819328bc53385e900da2984001867514c6032452c86e9043a29041288a49078a08b41048a5107da2932128c6e919c223dc47d8b9913ea349a116c20d078908762c481c1163a23dc47d8985159a4a0c10dc56523c90326530867514c614ac53385e9019229443da825106b22922064ca610cea298c27a852b0006136c5178a670bd201b40648a490dd60554532821b14820e341468ad70b722c4c08386c50d92146c52381b70ba617345228b090876037c10e899506861f141b3421b83820c243ae41558dd614ac00184db0cea298c2f48a2f1afe2d1c1e48be9005e0422064c67514c613d4295800309b617a40368a2f009e2f445e38f0910162904527821b14c9017e521808700be0324533852b00da28bc0aa82cd14b2179c1168a49006e0d2a116c52b000619e40368bad0f1a29a4449887d14ca29ac39a80eb065e08b47058248859b21dc5c785f9102e30943ec8a6904d321f4535415590ee000c16c836f0f820f8c1a08a6514b2224c36c84eb14d21cfc3c68fbd1492291401b814b036e34ba064c88f113229a4532852b0006137c51782d91486032452882cd14b21b742758155149209a418841558a56000c52181551092070452042cd8a56000c26f8a2f0e0a35fc3f8828d11fa2fa452082e3063a00bc0e082cc81931cfc2f4800309be0b6410c87c3221a196c36a870714b2) (ReplayFast.packedGroup 6 0x30468b8bf3005e29ac534827d11422924576803514b106265328a410bfa298400180ed239e071c5228189005e0024002804b07a229245278cc907fe1074202841914d229545af8a4c8313000c2fe80ed239e071c5228a4114c219d4531812f001a005406e8a51082a062452c85c9067e292401a8cc8867f1f742fe89f7175a3f5c3e5883d107615620c4c7dd171e13d48554167838a1644530867514c603343ee85fd00062c3c6e6834b102a21dc45a8a6b14d21f2c31380dd0312291403e82cb148e0a3c231891115f62b344b085450c120b34526873d042611141b182a102ce0fbc09d42cd85fe3642165c0ed245907be02f8a2f00da14ac04380cd0bfa000c530867514c603fc41f804503de299444f833f0436291c13e8a4925a2294c07988d71d8200540098a5103fe433420a819084fb19d4531800304fa294c5cb801311ad09f644f92d0843703b40e791ce83df28bc0438a610cea298c036852b00be033492c8a590b12000c039883f0bfa2c3c2df8dcd069624f443b88b514d6291453486270313183c20e8e2e819b000c530867514c6299c44e80cd14b216242f286e9031229040e2838d148e0d6c16581ef165629940e3833f148a0b345268a770436292401a835904fa332452887af07fe486a10dc5e50b12227410480191856134c1868a4f14e227741eb89b50436142a1adc1c50dd2179444e80030012001c0258a49060a10dc1ac896713e2294425a8bab07fe0d6a0f7ca67113a000c53081891482071433a8a63019a29642f2838d148e1ba41658b2b038e29141668a4d1c422924182843706b207bc4f88a5107fe2eac109835b8f5e0db2166c1c50b12227417f841900c62bd44808905158e2b346f5856d23c90626533867514c6033452c86e90bca22740018045031229941658b2b039e291c19f819d05990cfe00182e3060e0c0419f8a488693082461542cb81fe005400980dd032229443da841517862eaa0c4c003008a01cc533867514c6033452c85e5113a16fc0c48a47059606c43cb42cb8116024c068831f149d0626001804501da073c0948b8301ba042e4038a48819b299c44e80030bf62a4426d8cf909ea2994926851b0b1e32745e886c50d9216e45248a41060a0714064c0c9148e1e7c968844f22a6294a064c00301da473c2f08641031229ac8a9925114a5021e036805f0a56000c04380c90682137c51782d9019a29040858a650eaa0b2c52c84eb162e0a360d7828c868307440768a7e851b1644314828c859716442fe80030e1233e44dd8f45249a205c53f84e9115a06740e88a6b162e189c146c08f1a01042e00185fd05b22a4422b809d1ce229645298a490f9a1f6427582270dc24a6c535894f0ebe1b02066c52b0006032402f80870bfa137c51782d901fe01b484c81e700e6047c022826914ca29fc52c80130b1e1d5407684eb03222c5c31481a51a02022c04980cd0636293a064ca2f14ae017c04385fd00060b6403680c9148207140858a2f0a56295c0648a41038a1644001808709be0b6433c805f00da0a3452c850309d60b2c53285c9113e0c2c3aa833b0f1e27745de8bfd051e291c0e38a450682292401a89e70a5e0184031860920d229321a0c0ed0bfa08443858d5f04e2088466a87cd0bc2205c40a86410f7a2332165c1c50b22000c2fe82d90e6a1c0c1b789c914a229a444b8417056e292418286e1006a12ac25a81f919190ade00184df01fe08446af82cb03210a362958a57019229040e2805f010e17f400184df01fe01b45488709068233e453289bb102a0c2c3d787bd0d4a29a40c8841d06b50326295800300be021c2fe8a2f05b201b441f811f14b20324085d1cf01e603b466f8a5281930b642758589000620d4528883f0bfa073c0ed8b17148a18a420a80c914ca0cec44f82d90eaa000c08583491491042e022821105520b8c18b878f149e277404985708193137c39a870318b2272431040ad81b201f4757409d8422357c0854087945e14ac036805f0192295c04e8a410b22299c00184df05b202b4146808714b206740dd81af0bca13ac36e8a45148e036403e90b301da2cac52a91cf005e002402585cd0a2629244bf8985152a26cc4eb82b714ca1724184892e856f24cc2c883f7149a0bec1ae8a4f0ec6089404882b686bb121c18e8199099e022c458923b14d502b62958a2f00da017c0648a57013a290453382d910ee220c44c8a6b14ca2a4452c85e509d61b741ae8a4703a23a7424580ad063a133a1aec5910c520a3c047890d130a265c9428751210e2922043c52b000628bc036805f0192295c04e8a410b22299c16c828d14b2179427586dd071a291c0e880ed239e17442e6835d149200d49428985152a26cc474808723460c241778a6b14ca293c458848b20750d76520800314b217941c68a4703a2164426f82d901fe08446af8191021629942e48b2b001a0d7416a89dd136a195c304860f0ab21cfc534435d800608446af810b09be0b8c1818a5b149a1a5482b428d8a5628bc036805f0192295c04e8a410b22299c16c8a9119f229941468a4906120b544ee8bfd051e291c0e880ed1e8d0a36517852b00be2a445328c9d19f217ec0648a5714ce000c26f82d90cf201b4108870d0c9e26ec7a2924d04e20b8c18a91cf09d217541108cd50efe131425c87cf10e629aa04eca670006)) (q (ReplayFast.packedGroup 6 0x17cc766865b124227d400287af04b23a2c35e8a6911221fe2066c7350006137c0398b6d18b245c45348609019a0444522841d086903362f98ad71d990326517852b14ae017c03680cd0cf2000c91c819114b2032453385f50fba1bfc723881510ee230445b87cb14ca29a41068ca50b161c740718a4106161e444ee88f917fa05a45218d5f01ba2e5c595819d03a62c5c529845b259905a60df80330205038e06686790a56000c91c8a2f0192299c02f806d0dfe1f7472388c114ca22dc534871d032229642c58ca50bea20543e5820d10ee191c2de83e31682382417183170f222e644b3893f0006011c5cb8a4d14a6293c20d8b06819328bc29580cd00be000c0c88a5900da038c2fb83e3148216340b48a65061605ec145889b000603240fc820d04120b4e5288a4d053b104c86640c981c6357c2fb8679000648e40c88a590dd209c436386c5113603220bdc679000648e411082350462226c5278a531aea11640bd41698006064452c858d01c6357c2fb85bb0df62a841a8828b053a004c09785df0bba0b4c0b4876d23ad0b4e17f8a4c853b30ac171831902d10a2e001819d035a473c0f7c0ed162d05a6526829d1489038e33c80032472064452c86e91486038c53281ef148205a41068209149a294420986f483df1ba41ef41918e022b120b4ca4301c6299444d8679000648e403980471dfa30ac52c8323062e162c2f58a4d03221c840ce811108a6185c1ff8413196605a20c8ca4f0c9a35d2071c64703de2fac5208a4d037e0b4a066c67b00be0a2c2fa852b00da28bc16c870b1846000c5628a690422137c52c850309d60e3453287550db22254066858b1486357c1f182a904e22904171822116421f347238e99115606445238a6b0372023c3168d00819b000c2fa870b184629a444a82d9158a296436c875501fe038c5208033037e163418580cc871b1c2c2fa85bb11821cd42a787a31d1e1f6462840e38006137c108870b0bea01cc2de8c6b008e186c138831704921f844dc881501c61a7462b42b78a56017c2de8e6903c601dc1c6428b800628bc2958a67056e299464e805f00da19ec16c82110eaa0d7452c858b0516290c6af83e31482226c185878f13ba240c52184df032206e41f28a4d169603741f08a5087cb06e420c8af487c714ac6af805f0bee01b403985bd17be07a410d8b62871b02c4067428b86ba29641c68a4d14ee0a2c52083df861608b2145c743042216f4023893b064630541458aaa871b0d7452c82d906023244116841b148229a40398b6c86bb1c3456242b7945e14ac533805f00da298c001867514c22c44108824f09be2b145208a590b1a197c5218d5f056e06e40c8435b83da0c9c268433f8342141a14bc5eb0b1a1ba413ec98517324a0c132c5150ace0f92086c1e9021908b62c685eb006606fc2b041ef800601cc3ca823118cd0666545932282cf162c91a40cd869e1e3a02fc05f14bd02b60ed80db1655021e3768efa80bf021c02f852b00da28bc53080030cea298c0668a57015a17f41fd87dd0682299452386290312059c43b8893110e27dc6e6881304ba29a45358a490d861ebc52c87bf0a0e294452081ff008a2e142ec8873089e4b3463b834c8313000c0d781a51482291406c826882cf000c1a08a470c52298433a8a6307f629940b3804b008a01345248a410a0e29620b3c0030682291c3148a610cea298c1fd8a65194a163c3ee85fd01fe059c5248189002a004c06e8191045a29445708a5903fe1b2436185071482066453488b910261ebc1a68943128a2e645fe8a6f259a05dc527844f01160c6c16f41998f6e183c83e834c8313000c0b38a490682291c1fd8a650bfa09a40978a410bba141c7c78a5882cf17f44fb8bad184213146a58ae0815b000c5308a6702ce29040568a65193a22640c4819d037606bc5228a4701b203b459591cf0012012c2f181ee8313299444c816714821644001867514c606245238629051e243448589111732250456691e514b2136c27a924d17a229241848a6f10fe2fcc9308a73149e29445348a6b0e424bcc526418994ca22640b38a410b22000c0e880ed239e178c2e685fb0b92062401780050016012c1e88a49149e0c2424381990116030455288ef1366277c49741898006074407691cf0bf629642f1889902ce29042c8867514c603fc5958015002603740c88a5106b229248fe8c2b149a0b8c390841f00c608043778296815b298453381671482000c5488a590bca06240ce81bb148a03640568b2b14d20024025888f03df07bc085418994ce000c5488a590bca29840b38a410b2219d45318189148e0a3c047838d121a242c43b888f11062b1c4a080eb14d229ac524803526de21fc0608a4f14a20b8c2448b788313299c530867514c6000c0e880ed239e17442e6818910ee220c535848b0ed221ca0c4c1d114ce000c5488a590bca29840c48009000e012c524835914a207bc5228265117a1a7c21e84cb06c61d2423e834284cb29a43e2860f06da2ab41ff8b5683df02b421d87c506d90626001867514c62cac00980dd14a20d6452486fb1605059e001867514c6079c132804504062cac5328a590026037444c85e5078a042a066c08714c219d4531805f0a5601b451780cd0bfa07bc5208591038a059c532889f194a0c2c0c48a47051e023c4868ac71732) (ReplayFast.packedGroup 6 0x1f430b8e691e2a296452884eb062102c616c8a4306ba29642f584eb0b1a00cc0cc407f945e14ac16c807300be2f3c52486df00f20674036807f14b200dc2f584eb19c223dc4788985180e144c092858b14a62994463900b06662914267819f0906291a03fca2f0a560b64039805f179e292436f825714d216f42f981f5165a098c53284e90baa0b8c193831b0eaa223473e8a4d149e22cc392822514d61e243e78cdb13a501e6517852b00e6017c03f8a4100f2292401882d9020623dc4788ac7130a301c0928a5306d6032453280b114b2033627583ea819300c41848593016d02c64638735201617048268a4505c63944526407f80e6017c0f68a2f0a560b6403c8a490dbe01b403f8a59006e17ac2758ce111ee23c44c28afb180e144c092855f0ac6162c529817714ca291c4638333210101fe517852b00e6017c12b8a690b7a07b416c86df0be607d456b8b2d04c6299427485d5064e0c6c3aa866b1cfa293415b8a4f0c1222cc522822514d610944238901028501e616c8bcf06ba3c645208a5914ca00cc2c985eb09d634bc9914073945e14ac0398a4100be01b452b80c9019a06042fb800306de14ac0668003145e017c0368a57019206041458a59149201cc520803500fe0b44532858b060e1f7433c92390dda17dc21b896701c629a444a816f230a02c46648a51148a38141ff80dd03be01e2071c8b710261ebc3df8a5103fe145a058c3070bee000c6c5816f230a29dc5288a4501ba185c8304073945e0334295805f00da01fc1688a650fba19e400192390192292452b81810516296437685f700e616f4022821b0d5a2f7c0f49129019e43442ec80b1058a0b1c5348df1112a1c7453d89dd17fa291c5228a6b0346118c966407f945e14ac066805f00da295c06481810bee191c0718a6502f601fc520428b8bee16d426d84f5040733e428d407f94920d4452c80350516000c33c923914ce29242c9889b060e2a944a1887f14a203744b383d1199212cc5278203089e01fc11d915286a3000c2828cf90c9505ee071805f145e01b42958a57019203340c085f7000601cc2de804504362f7c0f4817b2252033c38b85df0bba02c416082c70da5038e517852b0192292452b805f00da03340c086790006321c0718a59148217dc1a8836f833a06b48e780ed148d0d46182923914ce1bac21b890d1286259c43f8a5101ba0d445348203112212d21a8c5bb0bee185445d88f50cd2422c523420387fe29a43e2841b06da084c52641818cf2000c91c8a491486080c53388090fba296401b86ed05a22994183858b030229040df834f886e4cea0c0c6ed148600dc2de83070bea290c49f810311ee2484552825b10ee22540ff818110250b4646084bc8407292433c80032472080c532889b060e0b4452c85b50be6136c27a822d0a36290401781bf0b261f22168c5eb04a108b62de85f309ea2cb2101c679000648e452486eb190e2964168820314820c1411642d1a4721bac17c81fd18d9080e33c800324723184526417b83d216f40298f470bb21774300854d0a3505c64e182270faa32a20b3ca89181d033602f80cd145e14ac0648a4914ae01b433d800305b2059c07f817b14ca05c4520820314b20c1c33e85f50fda191c16888771112153c3ec8a6a840716d410142d18db61d542c9878f13ba0f5c29284eb006a4a1467685f109ae25bc4d042038e1233e47734171945e14ac16c87550192292436d8a57060e000c02f85f500da01cc08f88350b7a2db4022821b03d229645288a69019e13ac2c58895082e022c3c78ba713ba2e642b88967095a05c458b417b82ce28bc295867b05b2000c02f80cd0bea03245248a5700da16ec1b78b0f11821cd454880e3139229443d187ad0a9e11b452c8a4114d21d4417187cd0fb213ac3708035082e32ac3c185a5044e0c4c52541678a56000c517867b05b2017c06680c91492295c0368a4302ce29940bd8a410b2606fc01886db060e02dc081808f11ee291c4908b991386096468b8a5304422664535417b945e14ac16c87550192292436d8a57060e290c02f85f500e6047c2de8b6d14b229a401b858b112a1e3c4ee88f9127e040a0b3c67b09be17d42dd836f161e230482387350a9e1e8c3d686a50fb2176c2eb8783244a19a418f805d0aaa185c75b40cd945e14ac0648a4914ae299c02f806d0cf6000c16c80cd0bee059c532889b060e05ec520859305aa27744eb8b9912062f144b38203024a0ffc52982d101e606748e742038bee0b640928a5301e6473c0ef81d3148a291c1f291851a6229345348a51042e1f0c616417b8bee137c03988350b7a2db402281e90f8e44a459582030bb2004c38b866b0aa61aa20b3c05f145e14ac52b80c90cf603342fb800305b229240368a9114b2140c0718a41051600d418280030bee1b7c9c48a5301e639d48e78a6b03a6221452384630f3d038e295805f0b7617dc0368073008a086c0f48c34819b292452180cd14ca226c183816701c606fc52085bd127d038e16c83071136038c52080310b260d3c16a40e3860e0b6436f800309be01cc2de8b6d01c629a20b3c2d90bc617cc52c84eb006e059a071c89b01c6156438d8743149a106c22940e38c12185c522841d18661922066ca431492033452081bf00620c1416c86df0006137c1168b61020629640fc88f711f6))) (q (q (ReplayFast.packedGroup 6 0x19e40008a630bee05bc5248d5f0956291406c81df1da604ac52980ed148e06b4254c4a9198512ae232821100020ffc20e841514d2294406e83b7220d05be2fb863111360c2c33c800114c61b6401a938904c241145298a4f01e60b0c52280d903be1aac0958a51000a100c52381ad15c6259c0b784b514d20ffc60f440389323502161c1b91e050b0612485d90bba0b0c16085848027055c29580010cf2004c52f8a6314ae29045328a59008a227c2018a670bfa20fc2558a4904222eb41e182a904e20b8c1918317149a092439380f3137240246fe8a5113ba291420a89030c1a1922255c001107e227c022867914c603fc18382191062291406c88d714a62d14254c45b141108661fa800107fe107420a8a6914a21ef410c4403808a19e40008a630952292410884ab08062912255c5e5113e0e34200853b1f7512a62f2889f008a1b64000830713da134c29c853b033210044eb8a450f262ccc03780d90ffe006435e81f904a5100e03781db01b22cc400c82e309a627b21c6c1bd1ad5086610c80dd1679004e0ab852b000219e431885f714c6295c5208a6514b21b640f492ab192619ac0098a49071a12a4533438d800207a42fb80451da6294c2958631192619ac95588770cf2298c3e9838d0c3203645348b2b21ea0edc528438d90ee00045228623108222944218a6b14da11745268727060210646c0401383d214ac31885f7192619ac9558877008a00045328a570cf2298c0ab80ff060e004c45b88ab0c4629a4535813d01b21c8c41888d72012118c529813790ba275a009c00114ae2994183824b0a5617dc0f48c93080618c433592ab008a296433c8a630db21c5c53380130c46232c1c6806f01b237f473a8217019e006459585df01da160c35183c7026e27e2009c8770cf2000453185f71082229441e8a6b0ea614cc4eb8bc5024a294c079812b002a004c35444a9916e304c3584403808a17742be812b001a033a0abc52b0bf613bc67c86990b5a13742b986970d2a1a6c5e886d5195e0f3c000929714be295c5208a65113e0c140e28157080629a439183f9083a106c5228a4d01b201ec92144038002299452b8a5f113e12ac52280d9238e01ec526872707f20ffc20184a88957299452b8a5f113e0fd420283ff0953233c52a41578a5613741e7800114ce19e453185fb09de33e434c85790aea15cc34d8caf0c3e03648e3814f02ae27044158a4701e6294c3e98cce88fb0d7c23cc6b5084110fe10b843f00f6459a0b6c59d038a00d40b68fb088cb06e41fa43818ee616ac5a3838088a717a436f87cf1e1910de2f28426886b2b5475c442783763062212cc0b02e9105e571933a881b1dec4e8431199260c42204c32722c110060de8c1687f3477c3c843f7820623dc56389211732030c12c85410d721e2a1fac4b51652034a1f7c723105d0fb602484dd14090fae2d7927e87c70114000867904222c4419883ab04de2f0412443e188ba388a1efcb99140d0986477826113be3ba21e8c08b0b090f3e67c923e879b166c4498f16871b01140ed806f019e2cc4050833486df0844154436b918e07b41998d110b06452a156c8af05590d7666d89d30a650d464958252869f0c5483b431183da0a5a16ec8811c3d02e62bc8577116612248be866d099a0b7441c80b8858f1c6c35442c5865e2c4410880010cf2011c12782c504de0e943b98248858b0cbc5888211000219e40238d69049e09bc8a583a509860a5c12442b78152190a14bc31b1b590a2e44c86f106122b8a131c09f019d095e3b7866684a335a488b422d912645fa10dc3bf04222eb4196840c80e7224c039917e83eb1dcc8a54199913e0c1c8044191961e085c49a4181862e092413840eb836e35aa071c5a7061602fa064c305150e348a03cc3f505b901ce62589b280db08448c8405f800614ac039805f00f2393c2fb81eb00da28bc8e785d901e603b473e8877118a299c5358a53148e02c631685a080f301e4001407d8b26109a03cca4300f219ec91c80c9033a01cc02f852b145e01f452480e314b202c453385f5118a39f431a8a47034e067c5208f6f148902c601b80b119c20f3453488f714ca095c5208309052d038e0ce85b50be6136c27a822d0a3649045208005186e0f3a03ec19d179e06445208a59036616340198a4500fa402c30b8a651e2a0cec52881810bd61ed408488f711e6261457485150d220d32064c52b0cf648e4039805f00da28bc0718a4101d629240648a670ff620245328a590dce0c24018834e819303245328c87079a2962064c031020623dc5cc89210dd60c242c980c904b615bc9aa40eb81d606068fb8a6681d7038c520819114b200cc2c685eb0dd2041447b88f111e623ec563898515f62ba44fa86830a2a353c2b486910d1a291c06081d905c603aa0bdc0f9161103ae400834d10ee294407584d114ca10f44468a6881c707b42de8257179e08b45348a4914b21bb40588a670ff617d44628fa914ca19c47b78e8d0c12162c38e8633148a291c535875910f61e1c4ee890317fa050c60092cc816317ac1e68251111a299203cca2f00e6017c036807914ce17d446290290a9e1f343ec85d71cfa06740f681d91482291c5298a6b011e11d403fd32502e901e6517852b148601cc02f8079033a01fc52081a7036602c4524803105b21b7c26f8a47148a) (ReplayFast.packedGroup 6 0x344148a5907c2290401a82d90dba14ac2d78631081e295c182938914a6001c43b8885249e29ac0ce81d30ede291c81e83f1149d001e18980070012000416c852b001a103c52b882914b21b741f08a41006a0c149c48a530bee18c42d7846514a20a0c52782251932248c5de82c3148a077c33590390c320b4a141c00107c22904295800d081e295c18282d91052296436e80352712294c1898009000e11940798631086e0a0c0d68a4688cb17dc1d086ab03be291423283ff083a0db43e18a68886f074c201431380020b64295800d081e295c4148a590dba0f845208035060a4e2452980f30bee18c42d7879d1d82291c0d683f1149e1dcc1418877110a40f453542838002294416c852b05060c4c52643f1806a08947f387ef19310c4e39b85af0ee60c4c3d482ad11760b4e5358c7314d10a0e000828303f60b4a1f0c001001a20a452c852b1ad201141f08a5f0bca0fc421b8a5703ce004c2a78a4f05ca293221bc001113a0bb426f8503149d0fc6000882914b217940228d6905b21b741f88a5703ce136c21b854f14a20e9c52681fb0ab2294a1f8c0450002227426f8503149e0fc452381cf04c5140e18f8b9e87e306c444e845f15d62d34306808b07e2291226fc00100c201bc200c40114890f86022800d1ad2000416c852b0c6217dc0f492ab15520dac335801310ee22ec5358a57149e29a431187cf044a0bb40378dfd166203cc1958a53149a106c1f044cd958e261486980ba896f06bc05d44ad8bfa2c3c46183c1096d12161e0843783ce35a419980450a82440a20fc48512bd103e0f5840e8817225c0e280670816362a1a8c3510705102e4b38ac713cd0f3e0e2830500ce104c47589e6870716bc460924e86a316bc31881df0c46102a145cb0f0fb21dbc454927a84d3230495542618bfa1f0406e83bb231a2052123c737065601c45b94189808a000433c821106622c441c1824e825b0bb412c4013863e0284412400d8a56000400982d90172003453385fd07820f3c1a08a590db22c5c0968a410312409c3ec85df14d629fc0ce81eb03ba297c52288870c562a5a0c4c3c100020b6443b88c5117222b452f8a6914d60624391860b0ea618ac65b8786825b000416c83cf14b21b641e085fd008a079c26d8b8504d2140c2a78a5101e6036494b8a4d14a6291439382fd03f6107c113806906a102e60008a64801b00042958013025a29246af85031482153452c800d03d6077452f8a45113210da006c0011abe140c52083bd0422055c5958a51001a036452280b905c60c0c17b8a5b149a293c34a886d054645cc53483ff148e18443d981a10d0d02e60008d5f0a0629041de8b2b01b22914032815714a2153452c82d90172091c52f8899084d091e00083bd1656036452286310bee152c8e78a530bbe03b452389ef034229ac12388b319b22b1c2bb80bf10e602342448a4e817300046af850314820ef459580d9148a01940ab8a510a9a296416c86d70bc617948e78ed314be17642ee80ed14a6291c0d08247158e2e6405f808b011a293c18a8c150442266c4a889030282410c3a887530b0a02e453542479202253c09f933307fe107c2278ce5149904b600082d90dae004c295812d033a07ac0f381d103ba297c5208a47148a187c44c830900ca0dfc21389010bc617945638b990516296479080bf0f220f34299802f09ba15cc527808b0e361c9c53487510d2e29342209159232d04b600082d90dae12b45208309048e296401a84cd000e158426f80350612092c00082d90dae19e4079812d0bc617dc2e885cd14be091444c8a4704c206bc14580c31366439a2b0c3a709bf4e2452944cd8612000416c86d72712294c1d380f3136e2cac0988a5f01b2178c44c8aaf1489091e00082d90cf217ec26e84ef19f2133428d8b5914be15dc2bc8a511132091c1d380f31e8d091e12586d714a6091c0928559129e07ec5cc8a4d0a661d4c3ab8a6b20f2293a256c24b00020b6436b8679008a136c26f8a5114b2153c52682fd03f6156452983a701e626dc5958b7b14be03642f185d10b9a22644f68a45048a12b40d28a468ab3089c6b281248a9f01c4642454d9abe17ec26e918e8a970e9c4db4245a146091448d4545874e03cc8e74541801a2caa282c0450a07079c19683bd1656003459843cf89ba0f3a26fc0450bf613742778c9b0a35136e0f38045099f0ecc90444cd8bee13bc67c85a90d31130e3ff86b50a6512d635b86bb20fd0b0606e83bb165505be3ab853282af03747b0401382ae14ac00086790026298c52b8a6514b21b64185816f14ce17f41608877113e22544448a5f14d229ac3de87d9237a153c5d683af252e294c01a82271ada393435d86b5124624941eb89df0a1e14e43c542c18002299452c816f14ce17f40598679096a172452f84c3148a03642668a490422357c5d683c3055230ec46b82c104e1133618586790002298c36c803504c2271c4f389dd0a760f5c28786b70d7e1082261c1c50616086225ac5fd061619e40008a63096a29245d683c3184629a4391900913ba240c25e8a4501b2077c35844bd837201943088140896b0c2c36c8001006a09841618a4501b2077c25a847914a512d62fe83af01e604b223cc22708f235b20b7c30b0cf20004531889b02de297c0e285e513da12b629c85371b2640220b7c89b0616)) (q (ReplayFast.packedGroup 6 0x299c2fa85af118219c40ce8a43048e040c47989890cd2182418992470656291432484191499091e2d78001005e00dc0198a491482084416c41118cf200045318a430bd61b740888a5f0386165444e810711ee23ec4c28acd13ea443c6cc8537087d044633c800114c61b7452185eb0c6216bc088810911ee23c447d8937130a301c4fa8d9709d21afc35d86b706f21ffc5298877110a29ac3b787e7055a161481e887305c6022c1a38a4e822316bc0008a43005e00dc0198a4914820d44588844d148a091c0838a4d11e610644c480d28203000415e8a590cf2298c0038a430a560cec2cb836f0202297c0e185e7113e041c47b88fb130a2e64566910f0a7a14dc5b887868203000419d867914c6290c31885f5020221dc444889514d629a43de91bd175a292401b830704c2248c47c8103033a4bec0884261806e270c9898a530816293a080c0010676290c0808a41037e00cc0c0c30b082d04062fa86310b2e000419d8a430cf216c40c0802f006e04042268a49020e08445d688f704c22e6420941818cf200045318a430302040c47b892117320fe45248211175a0984209ca4d0e4e35da1fcc3071c81060633c800114c6290c0ce81a9086e291c0238a49060e11e48228a53053a293a080c59700020cec33c8037020229241088bad030209845288a4d0e4e0c0420983f886df000415e8a59067619e45318007148614ac533836f0bd6226c52f84490212041c017844d00662902226c5b1086d11262cb88f711f626145cc89f504ae1ffc29c843f8d76142a21bc0011486067408881a904c701bc1318a46857b001c0008a430a56137427782bd14be070c21b80b907da24b42d585ef1482299c0fa802f0b3a17a444e8a49153246b221bc0070002290c29582bd14be070c26e867914c60dbc1f1923f148200bc0278103149223dc36d8a5c86df227c2cd80070002290c0e1867914c6299c64e85e9124e041c47d8acd13ea0dbc88742bd89de1374000800b0b5232bc04e85f314820af4912802f017206fc1858a670daa040c44d8ae311ed092631885af0491102e3bd903c880345141c643f1844a32621f6c4ef07d90f8e26e8049247d09264638b0f0bea092433843e191862c3c3e08c5b0ba212ba1e7c72323010eae2248b5c832b120c07c81d9098e0654214843b02710e1e32b836f8a7a095a127c333185e2c3c461824e86a301bc0f18b82862718c42fa88c106ae19a4923862285b30cc458886791182003488242d3833e050214ec0f9080509d631f90a284d31d5c178853284c3011c00083231276028488242578ffe1ad43c342458c6217d42d88244849f2a3434e8fb2849346dc4e484bf06ad06060238bad0422000433c83b91c1226e40c04245918a07b4338422b8916491210cc8ad2489085e194843e840722c43b7866723fd07ee1968047166107d626e804f1745064621e86228313188c335409d8cf217cc277927880f71b5c3a98bb1143d004e36b875318f6287a005c5f309ba13bc7a940078a560004003858700160b6452c85970b32165405c8a4114be011413481e925562aa41b586310bee1e74533866b002621dc45d81890c4629240378dfd166203cc171832b162e29ac52b8a4f14d2294c526845b0f9e089420d8e22801b0c7c0fa400b8bf613742778202800f14ac0008679001a001c53385fd161e002c5248211013a357c1e18ae504c20dbc12782711392294418c8a4106a2092452f846d0fc2235c43b8fd701b21ebc52b8a4d14d22914209872f0c1620cc1bf400b8002001c533800d0a5607ec520800b05c60c142568a5680170004006882914b214ac0038a6703f6290401a82d90dc217f41228a5f0016295c73884570f9a35b4529400b800220a452c8035161e002c03d88771116225c535849514d1002e0e280010012002c4768a69042e06442058a4c842f000453487af0f821134528407b838a00d400082d90dc209845288219079e291452680d900f6085c46b801914a6134c1138d6d04b21aec11542458bfa16bc460828b08da29ac52987d51ad907ee58785fd000235a40228269048e0a2c1308a5f149a29ac528848514ae0be40fd8001107e222c14e4007800200344148a5905b214ac36e800714920844588809d1abe295c1228a4104ae0b8c17f827504de29341d58221070e294c4cd85af0fa6254c52f89f50bca366212bc001105229641228a41013a295c6af821105b21b7412b8a5f0bca22740e28427148a03641698a530fa636644f889f313d226144da8c070cae266c29b86bf0a150b4e0e28b110756363c7ea8275148e293418c8067149e023422f8f2105072b6c0ba42578002027452b8b111052296416c86dd0b5e18c41418891110a29a412b8a6a8507357c2fb800105b212ac52281df02ae3b4c3358a5114a618643e990f514d10916000809d14ae357c6b4824f03120f8c009850314be076c03085e5113a1002003c001001a20a452c82d90a5619e41f08a41000e297c2f2816d14ae091417182fb05de293452787370ee610fc522861f084e21dc44788830f4a29a4535869708821a848cb4245800205b452b85e5006a092c36e85612712294c1228877110629ac3b7863d083d09160798001084e29140ee80d9239e2cac2e885cd000a09140008a4715de06bc3048ad5241505b62f286dd113a0c140b640078002) (ReplayFast.packedGroup 6 0x104e3f380ee8813075c31a867083cb03c40f49035153505762fa800700b20ed48148413118a057420481e501c111a62598ae312cd11960788e6e86bf089c3e9835e88af163c675878f0aca42221f7c60b07dd114e383800700b21f041dc9048889b001c02c87c10fc20e8c0a3432b84860cac1d080ad0111112636b88f711f62e644fa84c2887f1b5c47b88fb173227d4811443790a2017a20fc32d21b9105e18d8e1887e3083c1cf823324c9002e1f8800a829f053c3354413918a0f040f5840888172e3c8ce44098bea40ca1b5c3bf175a001c07885fd1abe0644800836b098a316a128c0f704a10a9627e80fb05490fe631884fd01e20fe42f0419181e210220aec3b518b61a6c74b40e782ba064407344099abe2fba1fcc0f100724aac402912887ef1b5c3e9926c82df0bd40b743f18d721af44ec43ed8136499a009c88100250fae67c852c87c721dc61343bd8bee34621c5c32d000e0ef40f3838a822b08bc08a43e189ee149a1c5cd5b18290dbe1b28ffd10990dae10783b704d90d5e383902c86a3024c674434781320c7c06a433b8f820eec88a4313825604c41dd80e6862318b44c942d98b6614a4050915b0a05058e30e8162858b0ed41f042bd8c7e396a157c6310bee22ec338429d918219c214bc8851ead0a2e2cc851484c71dbc31e88b1083d098611282ef04b109460ea89da849f0cbc1d8826c849313dc0218b0c83c716bc31884fd0a522c44003867900760cc404d82ad01aa034494f81e301121fac10587370f7209bc33280290bc1091e3b79134845b0674083421f8bd21b7c48940078002001c294805e8437126c1cc42178db6087a076c0ed0bc108460ea8ed6840718d407c9276832b18d41ce819480db01b440041fb8e6a231c2e041f5912a06d486241378aa6309a088c06315fd040637983070f1d02e61828e4c813b07a48804007800e49c2036cb67105d003607c85e080171b7c23e4007800201b452b867914c6001c521852b0016027405c870f161e230c1248a5914be16542f3800d148200cc0e0810911ee23cc47d898513122b34286837f0a6e14ec5228657153e085c1718a4d22d645b417d869d14d2292443e83bf14d61f64257400d80021c3c52c88c304360ccc6b48a4904a210b4127800d006e291c53583a9149e06ac3158a5308e62aea04ec00b000201b452b8007148614ac04e8a590676040452f85e70222290401981c1021210d447d8309159a2924116878d14d104462f3859700020cec33c8a630436292401b810911ee24844c28b991b2e145435f86b70a7209643c382fd112629342048a688203000429580071486002c04e8a590b2e0cec0368a570cf2298c31882450bea40a44628a4114a600cc080810311ee23c45638921180e4dcc9998a49089e1e345d689ff236e1f342bb8579055e0de4527822123f104064628631033a069c0d9866d0ce2291c52286190aee15e40cb822b14d2295453587230ea621ec23481370f0d027633c800114c613741f18af9247e29042c385a9005e013c52f8a4903821b6c18483f6801700040368a570cf2298c0038a430a56299c0058a5f0bd2027405c810114b21b740888a4100660704084843511e623ec4c48acd06fe19cc5228a69042e1a2c52682fb1491044633c800114c60ccc1628d6904a210b45248a4714d600dc0d580ea820319e40008a6309de0fb42d58b470bde29040fa9225005e070452485d10b9a080c53580eb9106114a04ec0070002290c533852b00da295c0058a5f0bd219e45318c9d113203ac0ce81c1036e2904522809d00de29640fd844919c2292204ec0010a56001c521806d14ae002c52f867914c6299c64e80eb03822904024809c81d722642cd85e9124e041c47d8acd13ea0e1a04ec52b09de13740008007148601b452b800b14be299c44c8c9d0b3617a433c8a6319364524524809d124e041c13488fb149e2b3414b80eb03c2291204ec001033a06dc0d582631489002e0008a670cf2298c00580b9013a0fac2d78a59149e0dac2f586dd148200cc2cc810911ee23ec490898513ea0fc42898a490d761a2c19787ff14d210b443c8a6a801718c40008a670cf2298c64e800b14b217ac2cb8101021223dc47888f3089226146038989111a220486985130a2a29a453586bf0a6e266c52988570b0615dc74988d1148e0b4c52241018b2e19e40008a63005e00dc0198a4914820cb42d8831103da445c5e58a4f0a9e291c0378757149a291439382eb033e19343c5400b8c6219e40008a6309de002c2d48caf0be629040fa802f0b3e2924184938914a6040443b88811d1a19c45358a47033a215c05b877b011a293a080c309208a293c20b819d034e0a74523406d8cf200045318007148614ac15e8a59020202e40888a67161e091c52f81c30bce165408388f711f624844c28acd042214342698537221e21dc44b8a690e661ef4476916b00da07e4171838b149108462ca85e7161e000433c802f006e00cc5248a4104220cc46b48357220a29a4281889709bd091e08080b9000214ac00382bd14b204445338b0f0cf2298c52186310b5e23042fa828b0ce229ac0ce8247020623dc4788921180e098452082d91492372452987d508ba0dda16cc5af0cf2298c37083f1060a270c5278a530ee61f8493e42618a5618c40008007057a296408080b90222))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20242db852a8e232c4402587bd000e0f0c154820d0e211ffe2fb87fe8fb71da432088b10fb520ee18c8f06907317e4912483589f618c43b592a48fff07ac2a244f189e21ffa419c3c1115a2bb2310c7bd0f66188429546378c6e47fa100c721040120c60378bfe905f0efc3a1482d834e2c2a415c23d23d91f2e17787ca8efb1b8c4c28a9513e2275c60e4511806e144216dc23718510b5e16d82d709361df2412ca79145d208637381ff16a920661e6860b19e5080610089bc8c07180c7eb48178dd63e44040444b88960c94104873b239500363f4800c90231f7437f86d29017001c56082310df60c64405480d8c6217dc608480b84de3ac41048c1a901313ec2fd86f90fff16ac91247f58be61fd23d9c4fb0be616a43d947fd8b522e3c91247f58df248923f8c2f70eb61e223edc7e322591eae362922487bb1dac1ee46f7865234da25fc5af118e1dac31885f505a21bdc94584bf0f5512be1da87bf095d1f5e1d380f30bf637542f0857524811f2e111907a82fb0e9c0be41338022001428e404d8bf6013406c81dd02651f1e1a183628a8322ac2a047c58fb218cc6f847bd800e19ea38ac7150bf2483c0aa43538a5613ec3b585b30f721bdc3ee80070002011c198877306a6198c45a874f01fa24ec1048581185620342f047a789f61dac944464f808a079c2a740ed8c7e03b21d7c0450a5613ec00380010ed616cc37b92890c9e1e9c12080f3075d1e9e37b87dd1b8a0f0c1988353116a1c44640874e8c9f16cc0038503063e01c43d3864f0f550ebe2fe86f7000e0ebc76087108f73027c31f85848f6f13ec31885b117291ece38092248f5b01c43fa47a580e2498a3d1c6f9188d1bee37d91d68f3f17cc623479d8dc62204400479989f61dd489a4795808a03640ed8b2a8e7301140ed8d068bb31bec00184ff0ed6146411b85d8885f10bc001451981361d62217c76b0a021be42d58519085e1472291c5f309ea148c295434f8b9a0d3a02ac0550e021ce23c1c44f02e91d663b585b30b091c6e37b876b0e3517762c78a6e86231d6418840278fba17d429580270b5e17723bfc67d0cf51dce37d8de08edf0ee426f475d8f6231c23a4c3b71e81137e11b84de8e8b0ee45d688108e870cb401d82728e6f00fc48c46fd80761bf2094c3b7025107262df807703922b3a395ca890199168e2d18a9c8e4b01042fd8c488e3716cc788442d8b660ccc21643dd8b5e231c37d83dc8e231f742fe8dcd1dd620522dbcb470b6e2d9209bc5bb118e04dc2dd90c68e1b070c62147098be6170e01e85c309ee2d221bac75506e91bd65c785f90de90d3e279803d181908be11780a7069d1c1601d8bcc88af179c44f81c308ad0d3e3bd834e8dfb16f4678468989fe1bf42fc8af70d12147a37ac4f3188d0f2631683c88a7b000429e40c98062032221ac033086913362cc84cc896b1b5c25a452f8b2214ba379c30516c10d8601a836085c3073c170428b89aa0a2a255c6790955156633c855886a31d8c1a841e388a6078a03dc88100f5052e2f3814a8de316bc3ce46ef8dbe4e22363c1bb152d1ae627790f28c8717f457045c7835e2afa2a6c59f152512de2c884b687f31b942a643ef8b8e190a1c5c89307dd0146028838a857b180c1fc41e58002079207cc0f905790abe2d782ae845722b411544278b3a109a134c6db04d1038e0e280e2823f05fc08f46b183862bca310c04f1df915b627a856c8bff00e4310440b8bfe102a108c4870421140e2d985028a9707ac2a542ad8b5e0ab20abc04b02ad0586038816086971bdc1a546ad8e0e3f72352c70313911a8e0e08b1c8d43011c4e6469f800e48e234ec05900022942345c50100823e3a344c575003a384a343c6e71999031e01d80c68cff2eb4802466997a219a21dec8bf077919a658289bb0cd104861df81208a4f0ebc29346738ede22a48a5466d89fe3df216cc31f05b119a62bb86d2883f00ec20f46678e2a1482332c60d1971197e3ad89828cb726144f88d628c9f22d43a744ab866607b443888c71a8612ac3a7429384f20a4a1b3c34306cd18e60528638812b25f447180948c9722744ef89f501060202252c399094a0e5a324c077126245c43cc8f6e8c87026c31885dc894b0cf42524635807203c41d991288c4303c4894461b97a6041a30bc7e301f608fc5c4461583ce46620bdc7e902f50b8604b91471dc9081e1dc85f505c20b4411b86ff0a021f74369820704e209b400e830d0ade1e022f7c207187117763b591328bb3175c36945d58fc630a22e0c3a31dd9169e44991768b4b0ed4462825c8b430ed4668457d83be40d22b9c3b5118639121aac355095d15be2fa86311c2515b63f18e3a8a4718c42d485230a361b1400e85e08acf1f8c71c44b7811e12da2b0c631224d156607885010bf601045588dd90af21b24016454d8e420bac86a428b8dda0a2a2a0c7d90c6621aa29ec0430bf213dc38a811a80a717ec0298b488a77222c158452d917e47121cdc33d073504a601f81288a4f1f6c409447b89360b7a19cc48108f60d0a151c2a1054609ec19c44df8076313226ec4f30921130e2448ba0895b0e748d9400b8dbe002a255c43906b5127e5b483f6892b127c6dc44859ad2026c731424f841e1c1c127447d844a11f2236c31d08d911f63b18caa88f30cf409c435f8dbe0d7a236c773141d) (ReplayFast.packedGroup 6 0x2da03fc519046e13fc26a86e903ae284c159883f007e47ac0788a1d14422c5c2b0808d08be06b43e6807e83af06fc01984f881132844011809b0efe00ec2d8851524e614641f784ff09aa19d451b871f0dca18c45ca85850ea21dd4044819d03ae2c5c5128a1d05ea117c3c58b9912ce28f444484b28113033c06a806105c60c8c3c5808913ba04f41eb85430c1219ac33785e30bea232c285882709da184c4d389768a33161c2cb8599142228dc28ac03b013613fc28c876b06621dcc32c80d487df2fc4508859909aa0fbc58b8bf114220f7424b8033034e28dc372834f09f317ac6ab43ef97e228441ee80a5092e00cc0ec898b01ee39b451b86e507de2a541a78a1d147a275c16e4497a386284a1f7c6e50a2a17ac1a7d1f714710af601f91ea80471dfc01180030cfa49cc2739297069e289c15e849709aa000c27f809b147228dc42d85b307de091c58b8a31147a17942ca87c9090a28940b2c46302c9125e00184ff013628dc28c876b10b616cc24b83ef0e362c3c12386251b9e2c5c50e8a31144a28f45108463036243b44fd42bd89aa1c7c2cb84f90c6a13e42cb800301362894183880114621edc2d882a5057a28743cc8a21142628f44fd803711122a944a74801860e165c373871f09aa227c3c889dd07ae200450985e7181d200604d8295007218fc8918b170c72288231ac00301361f2451c8a2501e200e431a83071056448c5188a07143a288432fc9d7178a27ea31ac0f109fe026c31885b122661b2c2b044f98b2e135400184f91462091402c86350f9113e6373871f09aa000c2cd865f100203c401c81e71056016451c8a1d0766215444c82f1142a281c30689dd131e26d409880f10bc617341708b17034a439a1a7c34f09f120062cd84d50f93284c0b38a388cbf166c38f80030d723e2c51384d50f92197c58b47c989aa284c01b85e7181e06ac697465f8d72289c0018f8b0dce18fc07b821104a2384c2f18a13143a28f401b82f10cbd18e644f86388cc319841bb4719913a06c48f2871920a91a3e01b92e08c730c1c2cd88d525f1168e2cf879115c627744d98bbd22f1072e0e58b16804719f427380228a4732fc58b442f8c561b1a043c3050dd6168c2f2868f010d058e3e8888506ee30243fc4027834e2aea011c0270efe4a5c50880230dce1bb43758a27085e28fa011d2730efe000c27d8163147228c42918a2709aa00d42cc8023146e1c7c1848167142603c42b087cd0fc628f444085599f5a1a3c5aa416799c217ac0b34023806a000c27d876b106a16bc0ad86390046287458b82ef0652284c41f8561081e28843e68a250f96116c1118c96865317ac0d3843482c71dfc02c8559144e00d493984d50b3a191c0018a390bca2e1c4c08985131223dc4f8837f19c2285450980db0ece28dc3b5832905c60c1417d82ef144a286c50e83b30876077411e92871602350c09d816286531794043868f03fa2a744008a1b144a21dc22283b3065235423b3c4d50b3a17945c38a9513ae1c7c1848a068ab349cc001842f0ab228e451b8a8f1425009e01380588d1326444804637833a040a2f8c1c10bce10d2232c6a30bce23dc4c28b86851736f458b40278efe000c3448a27252e2844376927309aa1dfc00187dd09f61fb433a80350b32009c47388f312122604145850f0bc613b44ba899f08ca28c42f892cb162e069c0814465806a000c3ee84fb0d46284c0788295077603b462e8625162e28f40d78fe702f228742278475047a454c510402793121bb43bf92730fba009c51283b508ca1efc25788b910a228dc7ad85e30bea0c245098a31038210d2232c0350dda49cc26a80030fba13ec51d872908ca28c42b784bf0c6217d446291b7259603c451b8577162e284c1848637034e040c51e88f710f62a92232c03506fe28543b38a370612224c58d85e30bce1194509476787f6125c5098a1d0382179c1778434804f49cc3bf8003006a1bb418287671476009c51881c5112e1f2451b876b161e125c6e78a1d1442116459789fa8f93225c0e2860b14ba2e744d985e70ca6284c3128294804f0c1400187dd09f615bc31885f5259603c40138b17142628dc0d688950f911d9e18292730efe000c01a86ed09aa1f7427d8675119a28c42b786310bea4b2c0788027162e284c51b81ad0e3e040c05b88f7011a26145cc8aa50a1e1e2c44484ed12f61d9a466c00306fe071450a88cd146e297447b890d0d46284c14a83bb0bfa0b2c312863d162e4b8c0bc48cd8f7e1f7458788b5101e3d6c2f18435142513be45b861903be38a2029c4ef00a50eae06f820d07720eaa14dc29b001e0a7a464c59f00ce2642463c6e7138d0d061a08b168fcb1f945b7468783fe1a1a09ac135162d23060eb8b1691770bf45aa48a5838a225c8bf48718646329a0e9c1d3162d21be2d98333222d1ef688b8b168d9b01140ed8bb4839f073c58b46438f7a2c44366463b8c762c5a262c8ad223d07460e88b1680970efc0258dcd0c86352c262815690db1ef448f8ab70a55216e3b584fb0b661ee21c5c38b197a0f32428c8b9109f1efc84d484d8f7a496435c852a90931de418d80a11e9d211e8b98b16908707ac1e08bf51c51210658b82310ef2347a41fc4fb0fd2203225cc3a5046a1fa402580f322a63cc41068157097230aa41ecf45041a3cc227ac7bd09ea)) (q (ReplayFast.packedGroup 6 0xc07d8a330cf614043f4817b125e01fc29292730ab643ec30b83971e620e6419e844f1446287451e8765004e0154513812114721ba4172849703e2284401d84df20221c141968c2b146e286c03081f905d61c8444082930f1107c62f58a3300fe069c01981f1175e0412172ca3300fe156c497867b0fd2000c28080fb21f6185c1cb8f3102f60e64227833d1446009c0908055143a024c51e86410bc2181c4a1803f1fd64a7a090c8110f020d54090405580aa3fac4aa4027943a28cc03f8a3d004e0b9451883fd0bf617e451c81f11426242c4698b1287fb28cc33d807f146217342f18003143a024c2929273144e171c4a185fd128a21f44438a3707fa28ea4a2ca3300fe1e5c0d58a12928728cc03f8a31144e178c0018607147200e444180ad127f1e5c0d28a148b8f28cc03f8a27252e14042ad8a111fd60bbc01a85c7005a220c02e829514710b96519807f0cf6000c94b8a1d0126140429292730ab617cc2fb82e5143640447f58e1a804f28cc03f8a1d012628f433d80030a02156c2f08641146619ec00185010bc2189403f92970a4a49cc2ad82e5143640445088feb005a00bc0f8890d158e24d40208027142524d6017807f1422289c02e858d1cde4d0c7f342e5946601fc292927300060b943b28279126a0ae2172c2e505de24f650d9011142124d6519807f12722ff40f84933980641ea0bdc92f02f624c61ce8058925f19ec11f800282f705ec33d492d8fa636da495c59b0a662e6c1c649298fa62c82493c1cf02610d261908348907b03648e942718e02013c3f48235074a09c400b883c812b0efc04a49258fd203cc53e491f8d8615dc912491d91262d5248dc8c50bea346214ec5af0539140e2818b1690df21bc58b485b90b62c5a3dcc7b9162d03b60768b168fb71f6c58b420384062c5a006c00d162d07260e48b16894b396c58b42e185c22c5a0bdc17b162d031e0638b1682d705ac252440988122c5a2a3c547162d09d613a8b16923344b458b4495892a2c5a128c251162d08461088b1681f303e458b49139c022c5a0cac195162d08ae1158b16856f0adc58b440388062c5a47ed01f162d0b2e1658b168aa3154458b46f18de22c5a25dc4bb162d23d69188b1691db331c58b438987122c5a475c999162d238e8c38b1691b33b9458b48d793162c5a467cffb162d23367fa8b1691974bc458b48c39d322c5a45dd2cb162d21c650b8b16907748b458b482ba39a2c5a413c91b162d065e0cb8b16904b3e0458b481791ea2c5a400ce37162d1f7e8718b168f933e4c58b474f99162c5a3a1d0c3162d1ca674e8b168def270458b46939d1a2c5a344ce61162d04ee0b5813a8ceb39a458b466f9cee2c5a336ce6d162d19a676f8b168cb3369c58b464d9a522c5a322cc83162d060e0c18b16830b061458b41f382d607ca243c487162d124e2498b1683b3076458b44a182d61282055c16b0155127624e8b16891f123c58b448389062c5a0c9c193162d066e0cd8b168c7f18fc58b4187830e2c5a320c16b0c8918d63208b16838f071c58b40a5814a2c5a054c0a9162d03de07b8b168933126458b40a381462c5a0eac1d5162d025e04b8b1681fb05ac07e41cd839a2c5a043c035010d184e26a8c0e8ab31b8c2ac448b89162c5a308c04710e117662d987728a0716c46e042a78b5e0a9a007c503001e1e822eac1c30bce462a2e2c89b154913b62fc84f080d722742ca85e50dda135433a87290f62182c040881713e227cc4c28991136a142c1c684ed12f201aa2d1c7b50d2515be03284bd0c221a222b0cbad0fbe2e5c7eb81f90f5e26fa04fc09f162d150e0e18ec68a3307f445d45158bd2226401883090382168a27fc60d034a2634482814089cf19343c844d1962220ea221c7b5040105f60be8b1687df019c17489fd11ce02fa1efc5c506661be40388e2b0265035e02483330b8a01bc0f080d687a334e458b4137866607b409b42d187760b420a9c153162d01fe8e4807e81d303a458b42bd98fe2c5a103c2231f0901fe41280238efe008c03f867d09f6139c5138003008608dc3344095865e230c8b584d10dee110c3a7407f80fe49cc011877f000613fc11b8207144a0254509803f057a179451c80f11022160c33642bd8efe000c27f8237012a284c15e8b170b2a05941ef40e3913e191c059830b0b921e444ee89b5177a1954873862507a2038a1efc00309fe08dc15e8b17036200fc15980f1147a287433687750baa117c045809b102228dc0ba8a1114721c7c18583df121902563bf8003046e13fc2ca84d50cea179c0e183ef0112284404d803b018e176494f8b17146e28840b2845b147a041c3ba88f711e2234c408898515f6259451c850b02ea36d404a84ec87df1b9437483ef146d081e001859509aa19f41038a3720e6284c28a85d9142114562f38003046e022437483ef8f4e28e2103c207147222642f286e50e3e000c11b84d500b20ec41f78a11013600ec1968743018e246433686c3162e286c54080f1143a284c1758b131e1e281a1f7c0590b2a109c50a8089142600fc42a408983820222103c6e5000608dc27f8bad105e284402c88111bbe15fc50d8295060617c450940898066355a03fca31000649cc011877f09fe08dc1f780890166289403f8a39175a1e9c408856f00b21de400e83b9040e0cdc13944f98116) (ReplayFast.packedGroup 6 0x287408181a9093102f6517800b144a016433c8a350006038451c87c10fc21c0c1d18fb5102a02f488a88770bc628f451886270b121c32070c0fb0dc200dc51784eb0a5617ac670821f11ee28c44c28511250a144c2698a110ac6157c3248a15036a2f9c963809711824adc0c98051891e04e2005c679000628d40288a1301c2047c50c800b144e1b840ae400b9426038402c839d0a5628bc26c84f7001628dc58691ab1f8a417c017801f146228442f185d1021219345d7828e8017284c070811f143228bc2268a3909ee14ac0058a310b6a17cc8078699142200bc00d859306120e0432e400b942613dc29584d900b20e7407d8679146a28bc2c785e91132002c508803d0b722e2c28e8699143a1a6c34b85cd05e2087421f833d1626120c466415d823e286402c839d01f619e451a8a2f09d600dc0ca8a370eaa0e3c2c58a3902ba1f8451891b30bce052c50e898505e223dc6758105110e06740d588ed147906560ca8a1100b219e451a852b145e0b148068a39043e28c20cac0590cf228d45178195146e0b1451c872b19c10656517858d0cf228d4275838f08da28e40ae8a30823f01641ce8679146a14ac517841f049e083c1198a11146e49942c98755144e13ac01986d900c628c40ae852d147228ec2f580cd111a261467588f705c604140d3819481c3284c02c8679146a14ac5178a2101c200bc08f8a190076093c0218a11146e289c36c8063146205742968a3914761f4c2f5888d17a9047e33c8a35145e089c08f847d142200f41288a27147a13ac370875f0faa36541bc411f805e016433c8a35145e047c51b86db03aa28e41da815d146206ac3148103157623dc227846708ea24845118a3d138610a445682e309910756017838f0dde289c184803d1421047e02c8679146a14ac1628a39024a1bbc4a882e311f24c545898a2703f628c2070ca211426016433c8a35145e07540708a11034e047c50c8031092d047e04780590cf228d412783b1146e04543aa8a1d04520bdc2388add2599038650980590cf228d429580e11432093c10783b1065a28dc1358ba91ab628e40f6805b146103865098679146a14ac51780e1146e40347e290991462289c10f8a3881c319e451a8227142601642958a2f0eaa0aec50e8c6503da078451880e10b1e016c51c811f0f820ed45138b4f006e179c50d82fd07e50aee049847105e20aec4a6837283ab288433c8a350a5628bc07b846b1432089c23e8a11012e09440ea8bfb147a3194199875f0faa28741218a3708e600b436d84e91b6d11f602c8679146a00c423e8a310382125e08188f711e224846039375024a28dc1628a3888fb19e451a815d11ae28e450e82ef0ddd11ae02c8679146a14ac51783fd049e0ec45088a37022a1d5450e8229086228c40ae8b931472289c36b80cd0fa613ac4ce44318cf228d42958a2f0382018c51384d90af613dc4e785e314721b5c63e40638b26125a028c0590cf228d451780030a560ecc0318a1907c2014401f824f022a0dac8e18a27142228dc50e8a39146213ac2c487550db20bdc44c828d09422884114892880c701641d9800301e2018c510843110aa285423584a51422068423e8a310bee3e8a252c46b0cf228d411380f10a5628bc7e38fc9170a28745138a390ec611c427586e1125911f6517862900b219e451a852b051e242c5e2812514723b8c1628a2708df141c51b446b80b221541d980f10cf228d451781d1233204c457e8a270b9a28e427586e10cb20b843e98a1d14220bbc01a847c886319e451a8a21044e0164517801b0082007c0108039144e284427586e1086228c42358729147a1d7c3ea896d12a6049451c82c5146e0c244438cd488d713ac1138629035e0a3c146850712161d4435a8763146e2f141be8a1d063a3112218ca2100b219e42958a2f0bee0574727852d14721fac51e8a3b117621e4058406380b20ecc00180f10cf228d4517852b0942018c00d8041003e00e45138a1109d616340478431146217dc7278e6f147a28543af862d03423402218c4eb0c5206bc14685070ea21d8c51b8a1d063a394a031c00300b20ecc25080f1145e14ac42a854b142a28c40d2846f00c628440f38fc71f922e145bd8bfb143a289c51c85e30666024c3cb8899146d018e0018a2f08de01641d984a10a9628c442a8a15034a19e451a852b011e0a3c2c8890d158e24dc2528221005608e450e876305de4dbc15d80bf144e11ac03185fb18be288c50d869b0d2e10c2252c54b146201641d984a101e200b427485db051a484c3af8a3c88df01641d984a1145e152c518862910aa28540d280f10cf228d4045802502ee24445668a0d094a079c7f5885309021f343f387e1072228f451c833d0ebe217c2378a22894b01641d984a10a9628c442a8a15034a03c4517919902622bf451385e30ba228e42c4921322d228f2250c0f103a2128409885cd0ba21294012864c89430744078801b003e12942eb8826892f13ac236c6d90bce00cc77886a280b706ac02d43fd8076025c465400b861200c4005438f8dae13ac2c580370bd6237a1c0c08f034e02da1aac38108d90b661c782d885cb16e401e85f9171e3ad2149c2f1270507c6455852682f72eb42fa8b7680eb0cc4454817b00ea14aa0bdc5b30ce5048611b86ff105d01fe40f84a080ab0c1468a40279262))) (q (q (ReplayFast.packedGroup 6 0x16fc719831f068e1c4c50d87a9033a073c50c887705f2333a05cc679146a28bc05c8a11017a1d443aa87630ebe28dc50e8a3d063e08e404c847a817b28bc2958fc9144e162433c8a3509d601641d080f1017a0b8c066833d01c2287417682f505ce286451b83571435038611c922a819b016401c80f10742361450a81bd0a5628bc5118139080a03843148455259a243448489971312255c0458093027e0f5450e806104ee08e406885bf05ad02f602c803901e20e846c28a15037a28bc2958fc9144e162433c8a3509d602f45118139080a030451d873f0f86038422a80cd2599038601c80f1039e025c09885cd0ded0336202890915f626244ab896102860f642588609103621dc42240bd80b200e407883a11b0a28540de8679146a0cf405e80c114761f0c2198365042a286c066844f091e1234966862905922872066c059007203c41d08d85142a06f41ca83910f9a175c3f3823901d228f450e86290a7503060de88970c1e050c4828989159a258c32984b10c4a18a422780e8817b016420e84191476286c3e19142817301641d080f10cf228d42958a2f0b22071405c8a2709b20f842fd80411fc613dc7718a190a3e04bc51b8a39060a1a6c34b80db0eaa194450a83ff080a0d9419e8a2281730714517859101e2016427580b9147a1d7c4458627051a030405e844f091e12645118a1d01220bcc91d857112c224e450584b105720f4c43040c1945e189c44581c50b221f343f08a390dba17945b540bd80b20e840778399143208e418280351ade287205cc3a101e21f9c012828d0ec6287411c821a804b1f9c1d080f111d623b431a849d004a071c0cd8479072900860018a2f0026284c07880590cf228d40058a250bee0fac51384eb0042286401f820f076e26940988a11033a074c2c6808f0172288482886d5162228dc3aa80e1019a27744e98bfd062205d451e844f082502e6517801314260164001800b144a008450c83b701e217dc01f813103a6067433c8173146900865178679146a0fac51384eb00b21b840108a37067628e40158a21044e1f4c092894f12421b043af8a3d155202e4508402b8bee03c402c83a10bfe2844182858d006a00ec028808f0792030451e88e51cea1f9c57d802b0f060e62028c3a10bee03c40e992c7107604c400d86f700a24ada01dc9e100b1008633c8a3507d6289c370824b145e13ac02c83450cfa14ac29287850eaa162c183803b142200d40578a21004228e438b889b05aa0dd42108ced13ae2e640fc86bd09a6135c59989670ff225cc4b887af122e279435482050f7615242a98d8b035a205a010c059074217dc07887c10afa07c450a8a3d03720f240e98203004204c2057c307145e1d5411386ef1ada108451c87cd10ee1f047ad403b8bee03c402c852b145e00e42ff81e5050a19a41d08a3901b6288444d8a1503464b42009ca2f00162894001852b0026289c01d8a37017a2864057858f0b2628c48078a10817b000c0058a250026289c01d8a3709ee0164295820f15662f442488043142228c48288431144102be5178679146a000c0058a250026289c01d8a370eaa14ac36d8307015e28e422682e5081628845088a31044e00c444f8420815f00ec51b830709ee19e451a852b145e226c16a89dd11f2018c51885b50be6403c34c8a11005e31a2031c1c30ced00ee27b852b09b228bc1248b0d23563f1482f8a19005e28c450885f90b22070c18288dd1471004e02c8a2f0016289400180bd1432083c057839f002628dc383905104da00bc01d82e30632284450e858d037e0a42009c0bd143202bc33c8a35145e002c51280030eaa162c36c80631462038406689dd11f228bc2c5823300b20e7c1078679146a05a4508803b20a209ac38582e3147217ac0098107147a06a447540e18016289444d8889147205ec51e40cd8a5628bc3c78a7106020c2c50e8a1b0dfa2842031ca2f0b1608cc02c839f041e19e451a85e700c6227c508803b20a209ac38582e3147210fc2a140af80b202f450c820f145e19e451a84eb00162894001852b144202bc51b87550b161b6408080cd1462179c0e18543113e23dc5eb8985173228e428587870f822eb426982c6819b03dc36c80cd02d2284401d92c7012e230407092b713ae113c42e4101835205ca070c5bd11820af43a182e30aaa0f8c3c740cd8db223dc47888f311a626145cc8c0713122594999845908b6117450e80f7147a028c48981cd11822854508803307ca0c2c287878b03ea1cc2057ca2f0016289451080bd143219e451a80030a561cd40708a310b76114c0808a390dba17ac5eb810710ee23dc0578985019a2842070c5890bce070c2a188f111f6301c5669333234a116422d8a3d143a1dc418c8494817b28bc33c8a3509d6002c51280370dc202f451080e1146e047c518814b1512150a08fc52b0e6a28840058a250cf228d400185bb0202040c47b88f11242301c4e1812505c64a32080c19d037e06d40d48a11142a03dc96380971ede072447e92b7115e0c7c09a84a281c3089c3708037145e13ac2958755060e162c22b817113860fcc2108a31147a248c2f188770c6623e431b8d1a817b19e451a86e1006e28bc0058a2500b2000c07d80bd146e1d54183838f0b16115c51c8a310f821f841d185f5102621dc080842113ba088411288f90732) (ReplayFast.packedGroup 6 0x2882040ca2f001628cc02b8a25004228e444e8091142a07142c8800301e2016433d85010dd217940408a19007e08dc1db802d01161e5c1c48a1d05e603d42e88101147a00946148a21146e004c3be80cd23cd0406179889d038a164402c91690eca26cc4d78b9913121e3c1f28a3714362c442f740f5913a000c078867b0a0204c40c385e10f9a1f8c0c58b6a804328bc0058a330122285402b8a25038a164432380b300b2000c33d85010a5617f434580c5052a0eec51384e5143200d418286ed01ea151c51e888b004228ec3df909b116a28dc2e48d1713ba240c5de852f07ca279c3048a1b00c23a9a07ac625145e190419f80f4812328bc0058057144a0714323800301e2016433d852b012228e42fe868b018a0a541dd8a271432189441d85070c8203d61a58a36812328bc0058a3300b2036c02b8a25000603c404881c7025228640408a270bf601042914081860a07142c885e5010e0da434689f101010246517800b00ae289444e81c50b22000c07880590cf61404295828f0c52244456691e50caa289c2f180410b6e04bc51b83a1017a288202bc00301e228bc0058a3300b219ec0808a390122047c50880571cde17dc09e81af1461015e0058a330cf6000c5178091023e28440808a39004e2884078852b142a068409e8057008200fc07a8a311c9e28f423a87d1264a4b3207aca19146619ec5138003003e006c5088a150342023c02c828f0bca243449f8ac706d2220c49a82e3147a425450e4057945e002c51980030cf6040451c8091023e28440d0813d00b20ecc0788501026207ac518815d1432015c8398a2701ea28da0aec00301e2002c519867b0a0228bc0138a21020228e4048811f142201641d981a1027a04c40f58a31051e242c5e2815d047a00b44888acd121a248456386290b22023c29586eb02e205cc50d830f087205ec184824d146e12dc2db873d00c2289c14f91e5059e43e20bdca2f001628cc33d80030122047c508808f034201641d980f1020228e409e813103d628c42c8828f121a2b1c0b98a1b0dd6009c510850112162f140ae8911159a2e64314852b06d2289c2db8a3724c2169c51e92f3147505ce17d91f082e3000c519867b047a0dcc2338475144628f43bb8b01143607f4602415d943a3fac238802d04420dca09ec08f0cf6000c2f185fb0b9a17442fb8a27146216343cb828f01ea21dc441890d146e28f456390730ed22864439936f0912287208fca2f020228e402c83b301e214ac0f38fc700722a8c0568615143a04c45188a270126178c49f8899111e28dc4348a3a812301641d9800301e207440488a11007202b409885cd05c10246517800b146601641d9800303a2466433d81011472140408f809102ba1c5c09e8a1510aa0b2c00d801f0b9a174439486591ccd04f60e880f1027a06ec51885f7258e04c400d80ee82bb016401f91c310aa28c40dd8a14812328cc33d80590766000c0e89199144e009c51087db20e6057451e8a19143a00d404882ef04461d942398932823f28cc33d80590766000c0e89199144e16340138a21023e28dc3ed9073147a28643e8803502e205742118a1c82bb08f40ae417191ca23a4603879306f21f2c1108a1d02bb0c743b6874e823f01641d981d12332289c2c68501023e286401f82370e6e21543ef8389143628540458a1d26e22f241fc411f80b20ecc0e89199144e1634374803506120da44d9811f0cb2287414987ef00f9047e31292c7146222648f2410180b20ecc078852b145e17f47c5868b10a2031414a83fb1cde28445138a3b1432189451b8a150b1a00d43768309067e4b1c51881bb0c1e2fcc449852f13b903d604781af0bca22643cb40ef8326233c09c40cd8b12179444e896912ca26d45998655019a1594346850a8183107406040e1974a479a02ac03500a903362f28baa817b226c18581ad25a1004e22c845b002502e62c5810911ee26145cc82650a2502be2c986e30066042413e88f68133150c5124021838a10743078143120224145638acd0981004e4128a1c801728bc0058a250cf2000c2958a3500b2004c50980f1004228c405c8a21013228440578a1907c200fc1078a27017a28e42fe8ae7237219fc3e68a3d04421d7c445845d0c4e218c656837c817b19e451a84eb00b20edc0e285910dba22743e985e516d636642b5862913e627141458903044208a450a83e5182a28741868a1a815f28bc2c880b9144219e451a852b015e289c7f18ee3146e28e410b92b5024902be18280590cf228d451786e1006a02bc3778d6d07e628dc51c87cd0bc61c0c3e08f888133000c0058a250026284c0108a310172288407880590cf228d429580391f92289c05e8099143a038450c82ed01990386517800b144a19e451a80131426000c0788021146202e451080390a563f2451380bd01322874070858900b2083c1db8c150552356c51c81cf0c521c62070c459145e162402c82e3019a28641db83310646361451b8a1b142a1b6444f8a71037a106420340cd8452116451784eb0dc227ec6db894f0fa624dc51c83510bfa0eec4934099945e13ac01c80f10a5602640668bfb05c60c7c18b8a3714321b6444f8217044e33545cc87d512ce28f497c8912819b28bc0ce81cf0c52116c07a9054817b00e433c8a350a5628bc3a886b50eaa1d8c51b8a1d0e6a)) (q (ReplayFast.packedGroup 6 0x6a431987e30a02041c5f388f10116023c0498afb142228749669055047a1ddc2278a210d4e1b4c59a80fb1cf21c5a015c021145e002c0098a130cf6000c015803b144a01443148057147217a4358856317cd015e5178629144a016402b88f115f64b3482a844f144203ec2e040578a560264513933d24090146517800b146600ec512867b00421f8c0098a130006140425d8051147217e45138543145e002c519867b0006140401087e30976004c509803b144a014451c85f9144e16242f18635005623dc47888fb130a2e646038acd00ae28dc44f8d750caa28742b2823d01461a0c01787de80af1f8c28088a90ed22c3c6e7928910e62884110844f06e5014628087e30976178c31a80f700c6227447d837b0c961b8c50c82db146d00ee001800b146628bc33d80131426008401587e30a0200ec508805101ee12ec31a87db0bc628dc02b8a390dc622641bd810680af18d42fc822b144e1ddc3518033143a23dc563807c80a30164517828f1216234c3518a27162628e41da84c4807728bc00580030cf6004c509802100560944314803b147217a45f38093143a08f42448777082d00ee517800300420944314800b146619ec0098a13005614ac1728121144e28642f386ed020e2f9c47b8569130a052a015c1c1038606ac508825114490086517800b1466004c50980590cf6000c2958a3d004228c40158a39007606740e081c3036e06ac5088a25142a031c17283b51f2a10ec50c8a27146e00dc37685e701720b8c17884c7090e287201dc00b0cf6000c0098a13147a0084518802b14721f7402c8051144a00ec443887d146e12bc51d403b945e002c5198051144a19ec0018013142628f40108a31005628e43ee862700b214ac01d8a270a7a48141728573143200bc5088a3702061644184810e80a328bc00580511442000c33d8013142628f40108a31005628e4313852b1116117401d8a270a7a48141728a19005e2844081830519f90146005867b145e000c0098a13147a0084518802b14721f7431380590a0214ac07d8027125e0e8c7768a25072e113c0e1888b067a288c01d8a270a7a0b945c781471432284436987bf060a1d4451d881d1ce500ee2c4855c805728bc3138a330bd200ac5108027144a070c35880630ac6164447d8be71422192c0638a188057220c2f48501145e1f440588d6301ee27cc4f488f9180e041c0848377038200bc2398a11031e2872010ca3d00422894517800b1466009c510801314260164001867b0a0214ac0158a39069e17d43ee83b50ff628642d288bb10a228dc3738a270c5a11d451d858b006e1c7443d8abb0a32069c49e402b804e28842958a2f0fa200ac51385eb007611d405883771102254451b88f9026e20b4508403b8fa214ac46b8a1d08e60ddc4a888f919c24c5450c803307fa2842015c027144214ac2f9803b01ee00aa01dc7d10a5628bc23a80b106ee21dc4a88ca117fa28540cf92cc8057140445d866f0d8a006c08d4021801628f45178a330026284c001867b0a0214ac01080f711ea4b1c51c8885004a00ac50c837b19c2289c2f986751176285436287f7005e046a015c52b145e140407b88f51472009496380c717262844513858d02d2075c47d868d057d009637586e90b95008651e8a2f0026284c001852b0352118c966890b11a600845088915020500865178013142606a451e8463259a242c469933d145e002c0098a13035228f423192cd12162f1431684a700b2000c33d85010a56008451c92050fba289c0128a2106e61a3c1108a1907722eb43b7881104e60c5c3c0402581f624bc1d18b8b02d500860d48a2f08c64b3457d89611216234c280852b110a02c408384b3144217ac07d8b8b144e28745c982ed1431004e517800b1466016433d80030a56015c5128013142200e40108a39004a28f4442802b0bee17fc33483a101622882015c0f10a0200e40c78a1d146628bc518802b144e17942c48165018e025c50c87df0c9608fc4a989fb144100ae01c80f10a0217ec08d86c90d8a00b47cc8e2c804b28bc0108a3901e2140401c818f143a14ac3f18567146222740128a2707c217ec50c84bb05da117c0498266804b227407885010072063c50e80590bca009450c83b7018e02b4049893e804b0164176864b12a625ac4fd8b81004a2882010c0f10a0200e40c78a1d00b214ac51785fd03ca1a2c0628295077628c45138a19015a04c42c482ed142a073c0608641147622844274013945e002c02b8a25000603c402c867b0a0214ac0108a310bee159c0098a390d16031414a83bb05a223d45138a190c4a00ec2374013801628cc0108a31145e015c5128003147a22140098041007e289c50c86e90056288422e87d102c60ddc95a8082802728bc0058a3300ae289451e88850cf60084518800301e2140429580510106020451b85b7144e1ba405e8091258e004c15f89528123289444281ad011e118c04840bd80b20b8c1828749143102465a68a248103164c18586e31a2d01464ee89d717fa2f1400981ad011e18b40bb40138bee01642808051117628843e686d100260dda010ca2f0016015c512800301e219ec280852b0c8e02440108a39113a020451383e10bf601042db811b143228dc36a86c5060a02f41c484bb143a28f42ee846101c102f60598a2500b207cc05e81310742) (ReplayFast.packedGroup 6 0x28ea03bc00b004a000c00e819d034e0704052863f01ee03e413a866d14624adc5108a1d147a113c11487d506fa254447c8077146e4a2c2f1810880ef002c2ad8529004628cc00e819d0006069c05280f9144203dc31f92b7089e00943368a3d0faa09d450e822906fa253c49b89210ec2233c1408343144601640d98a150876064c17b9375056a286413c820f0762286c1b18321050d007600e810280a3166c44c8386804318340a085350ca50076012800b0ab614a40118a3300b2000c00e8a210042113451c802914321b7c005855b0a52008c519805900060074510802100522864012844d147203ec27e88fb13ea23dc4908051147a39e451885e900fa01dc1ce8a251b321af412c80c905da284450e803d171501f6005855b0a52008c51982210472096450e82ef05da0bc45088a25085a28da03bc00b0ab614a40118a33003a288400184fd01f600840288a3d1cf228c43f38059005228642268a3911a6259403b8a2507322274227849b157212ca028c00b0ab614a40118a3300b2000c00e8a21004200a450c8025089a28e447b892101d628c43848051142228dc130815b143901de005855b0a52008c519805900060074510802100522864012844d147203ec27e88f712423f4c51e80eb146216a402887090be62d2451b8a1106aa098450e4051801614a4001927311f627d447b8b99004a287c44087530bc614cc2e18309142100a6005855b0a52008c1f88a3280430094005855b0a52008c5198a2724e623dc4c28021147217ac36e8d970d7e1aec869801d1442016447d89f511e6262407f8bd510ee00a451e8a1f1106221443c8a371462289451d85af0c6223443998a15227618240a04029804a002c5138a390dba000c07d84fd00b223c457d88f7124218f43f385e10c0e00a450c8233073e0e64475844f093605d450e808b011a499c50840298016156c29480231466016412c82e3055a28dc18382f1144a12b450e40218016156c294802314660074510800300b249cc47d8acd11ee2e644c2802507461f843e082a5146216542f3850d0a6e14e432b88771f6a1d1436a87031432365c51b81990d6e1e2c4498887144a0b8c51d8113147900760058529000613f493988f1180e23dc4c28025003a289c0158a392666010c3e686bb0faa1abc0148d97147a178c25d80510041010e005800311e2301c012804306f2029c1148a1c808723c460380252666010c1bc40298016156c294802314660094939802b1472000c27e805911ee261435d87d50d5e365c51e85e3237231740148a188087002c2ad8529004628cc001805924e623cc4c488f7130a009435f86b3044e08a46cb8a19143a178c107870b23722fe451e8a1108ea01da015c8f1180e23dc4c285eb0dba365c35f899a8053002c00180f70052022c4788c0711ee248401282270dc2096494d837305c61f54155845b147a28742618a24803b002c2ad8529004628cc00184fd00b223dc49088f1004a00ac045807d0086174c00e85df24ae2d2450885a90b5628c451b937500b628645738a388087002c00184fd180e00940218a390bf2317451e84750faa0dda021c00b000613f4021802480fb002c00184fd11e2301c01280f700fa28e4021c1251432266c0218d528057002c00188f1180e00940158a1d014e014407b807d1472049450c8043031901f6005800301ee18fc27e88f3131223c4603817f0bf2284462e85e1147a1f341bb8077801614a400180f70c7e49cc227845d256e28940ec81cb1462015e1bf8a1480a3002c0018c0715f600940ba817708b6113c23a8625144a28f4117877b1432086401dc125147100ae005800309fa301c57d8025004e1f343e987d5147228f42fc84bb08e205d2013c79b004b002c2ad85290046467a010c4711439004e3028832801714ac001800b146619ec2808013142600843f1802b146218cc01380f711ea38ec2728025033a00ec51281bf036a284450a85bd018e025c03b86491ede1f2438b92b7003e219c369403b8a021f8c07b8e3b144e28bc47a8a390976178c46b82510fb628745088a3705ee02ba012c52b145e140407b88f5147200943f184bb0bc618cc509810711ee0dec563887700a2289444d8891007628dc51d86c90d9e16ec76a40518a5628bc46b82510fb628745088a37122a01f201dc8770a021f8c07b8e3b0c66226c4488a3714761da4614902f10e623040c2805d0fbd009e010800b0cf600ac51886330fc628bc0098a1300b2000c280852b004e17d467a88ab1a3603ec00e819d144248140288a27259a242c4698103006e313c50c40278042002c33d802b146218cc3f180131426000c295803b144a009c4598a2100a2015c0d3819f14223dbc50a40578a5628bc966890b11a6041c08185e3122a346c0f68a1080a3113c23888730eee287201dc00b145e28e433d80210fc6004c5098059000606a401d856b0abe014408388f115f64b34227845b08aa288451180fb125e0e6a028ca2f001628cc0098a13035214ac001867b005628c401280210c661f8c28085e30bd6178451380fb003a2e4c5108c5f1432116c37c92cd146e243444d830718f100ee0058013142606a451c80210cf600ac51886330fc6000c280852b0076178c2f585e1144e03ec00e8b931442317c50c905508b61be457d8a3712c20c1c865403b945e)))) (q (q (q (ReplayFast.packedGroup 6 0x103c51885e5049e28641d98a2d142216640dd837f084e240443b8ac72442044450d402b801614a400e8a13000603c45168a11004e289c2cc80590052036c50a8065005628c401e837f147224040c885fd06262b1c50c802f13cd00f62f2889d084d00ae29485f70c6216bc15781888053002c294801d142603c40128059145a04a47b58a19147200d4182816d0dde28c451085f70d55009e00e8a130006002c2798724803b0094005855b0a52008c519801d005e01640018027144a00ac51b803d147201445088031006606fc50c8a27041e00a42e78bf709ba288450e8a310fa608a444e811c80a3002c2948027144a009401e8a39005628dc00184fd003a00bc04d85b3048e28f40288a270e12495c51885e30ba6018c01688f111f6088460389f513360a5c51086df253e2862028c00b0ab614a40118a33000613f40158a37013616cc1238a3d004e2894012803d1472007436e85eb006e0a5c50c89f303c623e40318a30807b002c2ad8529004628cc0158a370006016400e802f161e00f450886f5144e00dc50c820f077235f201ec03d001600ac51b800309fa007401780310066286451385ab0ccd00f6028800b0ab614a40118a33004e289401e8a21005628dc587801d004a178c2fc8107144e23c40198037180e284450c933300ea117451e4051801600ac51b8027144a06740d481c30c7e28c42fa829c8057002c0138a2500060074017802b146218c402d8a390bea01440ce81b5035206fc50a80a501ee284447e85b1029e1d0a028c00b0ab614a40118a3300b628e401e8a21004a009c5128079266625445fe88f9005628c42fa8059003a041c03d817900a2222451e862f237226a450c89a3006e17b2028c0790016156c29480231466009c512805b147200f4510800300b20074017802500a2010c03b8a1c80f701e40058027144a016c51c803d144200ac51885f5000613f400e802f004a029407b88bb0a8e00b43e68a3d044222246588051060e28740c68a1880f3002c02d8a39007a28840158a310bea009c512800309fa117422d85471479016e0058529005628c40138a25000613f4939801d005e009444d805b00f2288407d807b020e112418582f516fa284203dc00b0a52000c03c8a2101f600ac518805b0c62009c5129273004a06740d48403014a287440082f500f628f203cc00b005628c402d8027144a226c01286d70c62000c5eb83f7033a06a44f480a501ee4adc603844f2665016e0058529000613f400e802f0bc617ac6518a268057002c2948027144a49cc012805b14721b5c015405b8016156c29480231466009c512889f0386191c0018059003a00bc012803d1442014450e805b008601de18083071436286410583b9187d016e0058003014e00f45108027144a13f407f844f08ba114422d8a3d144618fc07b92b703361f6415b877b10ea15440fb80cb00f1014617a845900872cbc999403d8016156c29480231466000c27e801d01f611345138033006e28441f68a18804f002c2ad8529004628cc00184fd00b249cc00e802f004a00f4508803100662864513820f049e0ec408a84dd17a200a49328a371e7a28745188a210442286c3ab82f70e4e010c51c87c10f1a3d440a38a3b09a61f3430588c9129e009a021c6d7113217a43e984b506b900f6005855b0a52008c519800309fa00740178025013600f451c8043143200dc51385ad0e12495c51885cd22661d440288a37085a19148e08a3d162628743e788830c5623c423b88da80a3002c294800309fa00740178043143200dc51392570ba6178c3848a31004a00f451c92730b362264028807d1716041c50e82f1087d0146005855b0a52008c519800309fa026c00e802f0086286401b8a2724ae174c01685cd0e1228c4012803d147219e4510824300b60842021c00b0ab614a40118a33004a00f451c8003013613f402c801d005e4a7c1078bf1065a093c1d88a21146230541368a370fa617a444c82210daa368a01ec00b0ab614a40118a330006016400e802f058a1bd42718a27006e28643c6870b1b0e1d34470402b8bd2070c03188f711f62e6456689f500a1007600e819d004a002c2948a2d000613f401e8a25038606fc0da81a91462284450a80a50c7e03dc3848a2700ee010c51c86dd021223dc0158921130a28846cb926710e21afc50c812d1439010e00e819d001614a4001803d144a06a40e18a31037e28440da8a150e12289c03b80f709fa0a943448a210f9a010c084407781ee002c05288fd026a16c431f84fd00b2178c2f58409117619ac51c8803100a05340a887e106cd00f60058529000601dc508803d010628e42f485eb0101020e00580030dea091494a403d8016007403b8a11007a28dc03e8a210006026c012819d010628e437a8245144e28c40d5810901ee19b402187d51479020e0058529003a01dc508803d146e01f45108025000628b436b87d302122f5401588990103289c3848a3080fb002c2948003013613f40128a2d033a03ec93380f91432067c0d586db142a28c43848631054a16c45138a390246234467085970bd6286c51d88f711f61c9c4468b9913ea095a01ec00b0ab614a40118a33000601dc508809b004a0164516801d033a0b141278c41066610b451c8a19007a28f43e786df144e338401585eb14422f541ce88791a86) (ReplayFast.packedGroup 6 0x2c2948a2d004e28dc0148a310b36006c512889f003a284c01285e30bfa0e3424f8a388043002c29480291462006c512801d1426016401580db142a06f401c80f1013613f40168221004a28b40138a370b36227c0e7811924ae289c0108a2108b6014451e863d18ba178451c87cd0bca10041be405188b6227c3a9862b0faa243c82a4021804a002c2948027146e13f400e8a13007200ac08c9257144e1b640e780291462006c512805901b628540de80f10136227c5168b8b24ce287450c875705ea09a449589dd0bca240c4da8a390042317413f402b801614a400e8a1301e213f40128039145a009c51b80291462166c00d8a25113e00ac50a81bd00a2073c029812f0bc617f41c68a39136626c436b8b99166605bc1fb8a1d17162882029c027146e006c51280291462227c00e8a1300b200941db83a11432288418384a880a3002c2948a2d004e28dc0148a310b36006c512889f003a284c02c80251ed604ac5958a390bc60e841c6849f144100ae00e8a1301e2009401c801b144a009c51b805903b602b481a812b02520e8451c85e3143228841fb8c09024900a600e8a1300b200ac06d80291422000c01c82888053000c005855b0a52008c519801d1426016401580db03be006c512802907d6289a015c0030016156c29480231466007450980590cf218c427e80f10056284404d80390bfe16c40f489a5005a0e842c28b5101a900ae00585290ab6008c5198a2d004e28dc00e8a1307d6289c2cb80f10bee285400d8a2500b202cc18581b900ca0214028802b0566287403a83b703a604c2015c00b0a52156c0118a33145a019400d8a250372009c51b830b0166165c02c8a19006a00aa028c00b0a52156c0118a33145a019400d8a250372009c51b830b016600745098059005e00fc015c2c311ce26241f284bd027e286c51d83ff080a007e10a87410546288a00dc00b0ab614a40118a33004e28dc00e8a1300b228b401283b3000603c40158a390dae007c1f581eb0bfe17dc31891c3144e04c45088e6f1432165c01a801b142a0c2407780650342030c47388ef1312277c0a083cf0c120ef451d401f801614a40138a37004a00ac51c86d7003a284c00180f109fa01641d98a2d146222640288e6f01b621542f185cd0ba217ec0a4802f0036007c01f8a27142217242c28a190ea20c24299835f13ba28845de805a80a3002c294802b1472009c51b8899145a166c00e8a13000603c450a860d00a2178c2e6842714220b840d28657135e26240a0806100d2056450d4051803a284c00180f100b20ecc0288a1103ce3e82028c00b0a5200ac51c8027146e226400e8a13000603c427e8059076628b4012837f084e1b1c47f85e50c4a2f145138e2d233201043e681d1169218ac2bc8a3d005a1f9c1108a21024a0df450c847105662872015c00b0ab614a40118a33003a284c00180f109fa009c51b8059145a00947c5836b0bfa284450c8e6f18ba167c18486db142a28f43a9802b1462221c81f837e805700ac005855b0a52008c5198059003a284c00180f10bfa39bc3e083b303d60a9482788c5123626b434d86950c46039c1f4402b801614a400e8a13000603c427e85fd18ba28f402c8e6f142a3e2c5088027146e28b47b58adf03a228c431588870d8d009e005801d1426009c0158a25090a000a015c00b004e16cc2ad8529004628cc00e8a1300b228b433c800300a613f4078809b0072289c0168247147a00ac51c805100ee28c40f185ff02b60e8412140778b2a049a028c00b0ab614a40118a330006009c04d801d142603c401c84fd005a16cc02c86790c7e073c8e080d5019e0cc4195402b8016156c29480231466000c27e80270b66026c1238a3d003a284c02984e3007203c402c802503ca0eec2fe87c1161e3ed472b8a310262205435282d910ee286c0ce81cf0f9a28ec50e841b0c560ac2013c00b0a522844516801d142600ac0288a3103be285403281eb144a074c2d7819d004e289c2cc86310006470450e82f300eb117c0468283017d0146015819d001614a42ad8023146628b45088027144e1664271801d142601640288a25000613f407880750bc6179451c83bb0f822c3c72b8fb518ba20543528a1b10ee28f43f08a3b00ce0bfc510860b0e5e11741668967158e264428490de80eb002c2ad8529004628cc0018051144a00ac0ce802709c6284400e8a1300b228b403a8a19041e1c1c1db86ad06ae00fc5fb90511476286c50e8a21112e229422c8acd12d60b3203ac00b0ab614a40118a3300a22894015819d004e289c508801d1426016451680250dc200d4182816d15aa28e44d983bb0bfa22943528a3a80a3002c2ad8529004628cc5088a2d003a284c01581dd142a0194042819d004e289c2cc805900060dfc127890114322b1c01a81110186286c1718439042a459a015c00b0ab614a40118a33004e289c508801d14260164012800301e200ac51283b3058a103c1278a39146228640288a151cde036c42a843b0ba2007c03a890d129e049451091b3104e098c50e9303147901d601a80250dba016400e8a1307662b1c490805b144202d4377826103f20b8c50e83630672131a02dc00b0a52016400e8a13076603c451685992366209c50e81af26dd0146005855b0a52008c5198027144e000c02c802b144a0b1451c801d1426)) (q (ReplayFast.packedGroup 6 0x165c01dca5f0be62962013c00100061a7c38f87870f12166c2cb82f114be29643109296803f000400188810d3e1c7c3718525145e00ec521803f13ae007c2e98027149e1d6c3f887870f1229042c382e30f79009e00180010a4a28bc31f869f0e3e1b8c3bf802704ea084452481d91482145452f401f8006000434f86e3110200ec521803f13ae1494517863f0efe13ec0068a530fa201046b18bd513d2301c0158379149e0884013801f149200c45204041800600042928a2f0c7e1a7c371877f09f617ac2f48a5914be16a448f85850f7202a45208a4f0b3e0b7201fc00300021494517863f0d3e1dfc27d8bc5166600fc0068a530fa200ac6b18a4f0bd617a43bc80a914b2480452f403f8bc6234c116803e80571f44015403f8006000459988d30a4a28bc31f869f0efe13ec2e981070a7e358c3da87b10fa21a745348a53073a10f407c84830996027c45f8a410382297a01dc00100061494517863f11021a7c38f86e30efe13ec0f7884703a2293c3ad803b0a66275c4ea8bc5166600fc2f185f70bf6297c52c859b09aa2c6c01784cf14a21ed46b08201252e47f4526403f800600042a285e114a61f34015c47306ed009e18a8840804b22042cd85e90c5606ac5b54021800649cc292869f0efe28bc01180250b36167c2cb80010eea1f8c52f8a4114b222cc42b8021255603f42b64025800600049398525145e1a7c3bf80230eea18f43f1871f0dc613ec01285e30bc200ac48c8873081a21ac3f280fd089e11fc527881b14a6295401f8a4d004e09e43f983db06ee2f144ac403f80060004527803b14a61dd431e869f0dc61e143f684fb0c9e47f40558a4904821614111890706e61c5c4a785a917322d6c52f403b8002000c17b82eb1482193c526402b800e000c00092730a4a28bc31e869f0efe13ec3f185e30eea1b8c3c288771166229c52f874714d217942f487b114b2290c3eb80ed14a600ac527848910ea206c411838b05c600ec5268303148216b45ca403b84f610ac14d80028057000c0008525145e11c40158a4d0c9e290417b808d035e10941e6402b800600042928a2f0d3e1dfc3ba863d0fc61c7c175838b1032206c208887508fe2952012c023004a001c93980230f0a22cc45388770e8e000c0008525145e1a7c3bf80230eea18f43f1871f0dc629a452f87b10c1600ac2448875103601b2015c00300021a7c3d88525145e1dfc3ba863d0fc61b8c527803b14820bdc5ce838b035e00aa01dc0030d3e1ec4371802d17660f32016c0010006293c17882eb252e1e94526402b9036122c43a4025800600049398525145e1a7c3bf87750c7a1f8c38f891910e6103443591ff089e11fc40d828114aa293c0128a5f005a293413c83db12b62ff40158a410b624aac3cc88d11486022c522819f02e900b600180010d3e1c7c2928a2f0c7a1dfc3ba87e3123247fc439844f10d6206c206847f05022954527802514be1f9437187ed09f611040168a41015600ac2c2890d0b52261452c84d5170e4a5c8fe82f70652290a016c0030b6207b4955832706b605843d683ca805700040468175034e06845218a450bee2522012c00300021a7c3718899004e29340128a4105ee06bc0468029884a1e42013c2eb04f21e441ed895713a90096220800300021a7c038832705321eb4104810a804700045354021916618ec48c401f800602a424383d10636457a00ec62b1e09006e001832d1061001e003800280030004001400b88c618ac835825480070074012800b0ab614a40118a33145a01645098027146e006c51280291462227c0108a11000603c40158a3b0f8600b400f820f007e063450e803b14721b5c0b789dd12060dfc8c98a148077002c2ad8529004628cc00e8a130006007c01f80f1031a0164107802d005628ec3e180210052006c01385fd18760aa406d83370c3e02143a0844706de0a8200fc02d001614a4012801d1426000c07884fd005228c400d8a25004228440e28027146e0c2c516859b113e016450c86db003e28e42fe8c5d147a1d4c3c789dd12062ff41bf8a15164e20ea01cc46302f1007e005855b0a52008c5198a19005a00ac51d8025003a284c00180f1005228c400d8a25004228440e28027146e0c2c44f8059145a05b451385fb008204bc06d8a15010a0fd41ff8419080a007c50d402d801614a400e8a13000603c401280291462006c5128021142207140138a370616227c02c8a2d076e0e841dd80531432288451c863f00860494228844f12a2288c48188e300ad00ae0058529004a006c5128027146e0084508830b145a00a4518859b113e007450980590e4640244eb8bc500560edc1d083bb143200ec510402b8016156c2948023146601645168025004228440148a31003628940138a370616227c2cd872320122774481837f142a0074509800301e22e644b381c50056286c222821501b601cc2f1836d025e1f04020803f1472289c0b68a1880570714185889f1b110086001800b0a52009c51b801b144a00a4518889f003a284c02c8a2d004a026c01c84fd01e200ac06d8a15004200b41d08b8b24ce04c450e8a190bc61d5c17a86db125500b6010800b0ab614a40118a33005228c400d8a25003a284c02c802b01b628540de803901e2026c27e802d0cf228840288131076e014c121863f01d22364249813880a3) (ReplayFast.packedGroup 6 0x290c1fd83c114ca0d0438f800514820914426864f0f2a297c52c8a4d148a135403484fe800b000c000801d14ce00ec52183c1068217f493985250d3e1dfc3ee8a2f09f6001401a8a590ffa004c026825d14be008c5228877085d00160008003000e007453392730d3e1dfc01d8a4307f62994184871f07820d042fe802b0fba009434e80dd10a2010446281eb1976210c00282c0804b1b9c0ff88210a2e21dc01240418006000452f801d14ce49cc34f877f0076290c1fd8a6506121b9c38f85fd078200ac428804114d21a4448e40418006000400e8a6707820d0452f81af24e61a7c3bf83fb14ca1c7c2fe802b01ba2144534861d0c1633dc2a6806100ca29348b78a44800b001400486231f0e132c0af836307ce04ea01dc003000249cc00e8a670056149434f877f0fba28bc27d803b1482010452f84bf0bea23143fe8a6514b2135402483a90406204c3d780030002069c184869f0dce1c7c01880b7199602340ff8a4f00861a72024c001000e000c939869f0a4a28bc3bf84fb003a299c0208a5f0bea1ff452c84d50076290425f8a6506121b9c38f87dd0c621784462803101fe03f40ec8693123615e4024869d076a168442887af0c46332c7c3819701be07e43e3404980060004184869f0dce00c40ff868704b629a4491861911f20eb2020c003000200ec52080310056149434f877f0fba28bc27d81c1008229645c785f9123e13b453283090da6088467d907a80831354232403b800600040158525145e1a7c122884d14be29642f380371516184a015c0030002149434f877f145e00ac520871b048a29942cd8a5e8057000c00085250d3e1dfc517859f0b3a299425f8a5e804b1ebc409401f8b361c7c034860d131e272c43b80e4803b0004001801f24e6149434f877f145e29943b5801d00461f8c31e8263116210345298873149e113c0108a4904821bac111890706e61be44a789511296296449088f915d23264670887f1482290c26d869c8043000431e876b11621f8c8ff886b103e2954439844f081a293c3ed84fb16220cbc61483dd0bb245ac1108a5f14821cec0d7808d149a05d4174827916710076001800124e6007c53285250d3e1dfc517801d14a61f44010929707ba297c4418025148221bc2828a430bd20102012c00300021494517869f0efe0f7452f8025148617a40e0861b1ac5009600180010a4a28bc34f877f07ba297c1978b1109ea296c52c81dd0bca109c5224021800600043e88525145e1a7c0108a41004a290c27a840f14b2297c26a80350b32220c2f2865b2105009600180010d3e1bac2928a2f0efe13ec018802b14b216ac3fa8a5f11063f3a010c00300021f442928a2f0d3e1dfc27d886f08ea0ddc4a8894b11f22ba443f869d09b6290c670803b0f46296200ec001000649cc00f8a650a4a28bc34f877f09f60084524801d110621e452f8a69081e18c42d787f511a2290c52c8a4509aa3384015816711e62904298853513120b4c437402180060cbc321401d800600040108a4324e6007c53285250d3e1dfc517802514822124527801d14b213542f5816706b2165434e8a5f073a12aa00ec0070006000400f8a6524e6149451785b3066621bc34f877f09f61e8c1ef80d700921fd401d80d1148a297c478808b036e2bec00e4025800600042928a2f0d3e1dfc27d8031005629642d586f90fea13c452f85e3004a201a015c4d50b32059a012c001073a17a40e0859d084e04246218a4511a618ac21d8ac90906072c5ec40218002000c93985250d3e1dfc3f4801f14ca28bc27a840f01e60e9c25c8a5914be43ec52484d50bca165452783590d3a136c5208b87084e25fc5228afb03ba215421d9303000a05f478a88bd0c39007e000800324e61494517869f0efe13ec0108881004a290c00f87e90ffe1f5c25c8a5f14b229242f283590ece1a7426d8a40803f00040128a43003e220452987d108ea000c0008a530d3e1c7c3718377129e254c5cc89f50ff21ebc3da869d09b603741d9921d14820dc4526859f1aba2922012c0010006007c440869f0dc61494517877f09f603fc015805114a603f43e88041004a17ac52f8a590c6216a43d585e080a3000c000802b003e220434f86e30a4a28bc3bf84fb00a217ac2f48a5914be247c13886310b5229242c28053149e02ac3ad804903da009c28d854f0ce227542698a4d117e07f43ae8a6880a7000c000869f0e3e14943bf8a2f1092010c5208a510b3e0c24018882080a3000c000801f0d3e1b8c292877f145e014494b8271046a0e9452c8053149e1de42408849062a0b7c520808b034e00cc2668eb880a7000c00085970d3e1354440871f0dc61dfc3ad80271e76275401780330692290452686a108862942028c0030002007c440869f0dc6149451783590d3a010c527875b004e27744eb88f91666041c6708b130f3a069c0cf8a5914be1ec45208a450b5a18c44688a688087000c00085250d3e1dfc3f48a2f0ef2120411d884907262904858859f034e0c2401884f88057000c000801f11021a7c3bf85e30ba617440158a4f0082294c4f191f5021501063e884750cc100ae0018001003e220434f86e30efe1d6c01389dd13ae23e45e2802b14a600ec94b82710082296452082f7065100ee0008ce1162600ea020c0030ba2174c3508235074a3cc201fc0010b36))) (q (q (ReplayFast.packedGroup 6 0x16cc01080590e3e227c372808100e2070c03d879100fa277403688f900c501ee0408003005a00042d980590b6215dc2bc857500a613ec685801f05c60c0417a80470076014403d823121d21e8461588110d8a181c2f08385003a060a040c003005a00042d980590af214a40158d0b003e014c04082e30602011c0218051010a0256615808f822e0062040c05b0126000c01680010b620084294802b00920104306801f037a00942d980590dca227c38f858709aa1e444c789dd00c2240c0408143082a1a72024cd0b015a01d4064806f04be006201ec7010bf61482019c2f511121184425401f800a007a001c0db000a000c04d803d00a6000427d927300b2007c01280331abe20fc2fb801b009206740d681b903de010403a812a8093001402d86e5003e0c2c2cf871f00e61e445cc896700a6022403687dd175a180c46187af00910226002801f00a637d425981ef08ba159c0114073800a007c0298877113627dc0364033800a016c04d80250dca135400f830b0b3e0004318805309f601c40df8033086a075c2f1806d0fba2eb42f0807310ee222444a8dc9101e008c02b801d0eea1f142a08183106e3462039c005003e06fc0c04003800a00f402d8053000213ec93980590042007c185889f038a000c036807300e201f42bb8013004a1b942f8407d800a2eb400f8053000213ec33188110036088411890e5007501ce002800300da2eb402987dd0042007c0e2803d00b2227c18592730b3a000427d8d5f078617f440a80ed0f5e0124012892501ae006c408845b0462155c01d4049800a357c00f830b00b61c7c02984d50dca15843c889bf003627740fc845b17fa19fc0ba8231014d000e0028021003e071401e8059113e0c2c02d92730e3e1674029800109f602cc371879113ba2e6447c8903136a259c1bf804100c601c46af80730056009400184d50bca011c07190e70d861b3c3bc85a3066e1a74024826e80e7357c029870100cf001400f800100a617ec4928075003637d40f781c7025500f6588800100a602cc01e809b00ce001402d800100a620d4045876b0126007c012859909aa01c40df8033016e0b8c153806d0dd2075a033c8350b5e1dac27d8d5f019a0294039403d96220004029876b09f649cc010807d0116023c012802b011201c401e85e30bca01b43ee80ed0df6029a01ec005003e014c0338041007a109c036887713ed019e0028d5f00b6135400f81c50b3a014c001804705fe1cb40338ddb00ae037403686e90b461a7404a83b7038e1344053c08d00750226002805b09aa167400f85e70d46022447988fb0dd21a14340898915d22b34036834d06fe229434e80410196015a047c76b09f616ac6e980bc80fb001400f81c524e61674053808f00fa00bc6af8071020a23dc47d8ac7159a439c05d408f800a007c0e2800100a61dac27d8877113a01b43ee808f13ee1bec0128071007600cc17980b6814f001400f81c50b3a000402d80530ed62c4427d85e3017a00942f385e509aa01c403687dd014e037437d832500ae00ec023860b07dd01f6002801f038a49cc2ce8427008201f4038810711ee23ec5638acd114a439c02b80bf01620bfc023407d800a007c0e2859d00b62c4400080530ed6198c00d882900ea0094015807d09aa011c17f8067017e35544738ac700ae2ba44b380dd00da330c55e81c7012a1a7206ec053116a27da002c00501b714a400040d98e2e1b4a001c83d0005035e48f800281ab140c00140cd8de2000a065c3ab000503263668002818f054c001400f801e000a062c7b3000503061a98002817b13c400140b99012000a05ac3af000502c62258002815f1ce400140ad8f2a000a055c10d0005029e3888002814b202c00140a38266000a04ec7f50005026e310800281331ff40014097813a000a04ac1570005017e0b080028003000402f4093800210da048d2410005023e3878002810b494c00140839276000a040cad1000501f685a800280f7216400140799bfa000a003c0070e8d01d606c8002808b0114001406f80de000a039c001015501c60008a4280db0004533405b800e000453040598002299202bc00114d1014e003867a80a30824001404f8426000a026c0df0005012e06e80028093083400140198032000a023c0011499010e038800280830004522403b8002293a016c001148100ae00384e0802f005c00140118022000a012c00114b100860008a5e803f000452b401d800203f200dc00114a500260018009002e146a00ac00301e617ec760401380062e3c41c40058006000400392730a4a1a7c517877f003a299c0158005252e47dc5d683bf2142297c0258a4f1486004c520801b148a005452c84d50d46179c478808915f61b945328021012a008c98181ca802b001c001800124e60074533802b000a4a5c292869f0efe47dc52f8bad0096290c0098a41003629141df87dd145e13ec0aa8271009e273c38a886d1172004400a80fd0c3a20aa00dc00300022eb42928a2f0d3e1dfc27d806506fe183447f890511a61a8c52c84ed009e273c53284d30e3e2632009c003000e000493985250d3e1dfc00e8a67000a4a5c8fb8a5f077e2eb485087dd145e1c6c4268047078a18445328a59003607e43a58a4d0dca1354522802d003d0016001800124e60074533802b0a4a1a7c3bf8a2f0076) (ReplayFast.packedGroup 6 0x8c02b863d0fc6228c2f08b9501e600f2003c05b0a5249cc05c802509aa007c27d85cd0bfa17dc03680210b2a021c016885b0b661d640d88b95003a00ec57d82ed12c22e02002c00100b61dfc0058071001a14a4939801f09f60164373871f000a00b42cf80070042071400485e30bf6038a004c05b000214a493980590efe002c0388005005a167c38f801f060e1b9c0038021113e1e444ee8bfd038a13ec004806d0fba003c31c801b01e6178462e86250072008a004c05b000214a4939877f001601c4002802d000e008402c859f0e3e007c18386e7113e1e444ee890306fe01045cc896713ae25040e284fb0ece21fc012869d19f20054033801b0d8a4be407640078a5249cc02c8005005a167c02d871f0dce007c18384fb107e17dc00d8007008206e4004806d113623540444009803e06e4294927300ca016c04c802509aa0d842b7869d00ae0eec45b884e800f007c41f801b0bee18c42948005005a016c02c86e7060e49cc27d800700da026400784ef004a06b422d8057006a2254234400783be01d400f85f70a5249cc2cf805b0e3e1b9c183889b0f222e644b38089035a07bc076812b0f9a00bc2ac40058006001400f852900b20c1c006927309f6011400b85fb0b5a1ae4004851b01221ee400980110b36008402186310f6e20fc43286010156025c0d1803b066a006c1e3808b008227ec2228619129e001c49b82a104ee081a00bc003008a14a4939805b00b21c7c373801f060e003427d80250056165c00985b10042227c3c889dd13ae240c4da8793002e010403a806f003207e41298221004e17442fe80d8804f016c38f86e700f2031c07986390035005e00f81bd071a034c2f283ff0832107420a806d008e015c34e87bf0776012c027836c802714a4939805b0e3e1b9c00f8307002618943188581004202bc3328040802713ec00687b90a5249cc02d871f0dce007c1838585172a022c01d845f00260084955883f10ee006c32f87908027227c0d88028801b14a4939801f09f6016c3a8857f0aee160c3b587750d961de402c802300761b9c444802713ba275c1eb89b5178a27ec00d880d01e600842f0859b0bc617ec1c68025008213545c380af0059002e000852900b61dfc27d801f24e6002c0ce81bf038606a401680210c7e216c06a80170b621edc02c82e30ea21b0c3ba808500761b9c38f879f004600bc012888909aa165c4c184210bc6088c006801a8017007c294927309f6016c005863f006e00cc0168305006231a447b8ac717323a4404580490b0a004c3b580d700da016401f85c4809314a4939801f00b616ac2d48059118e0082019c63f0a5249cc00f84fb00b6216c04f85ad00b21ee43cc8b950dce1c7c06b8023007600fc01940378016007c294927309f6016c012802b006e1bb40288103004223dc5cc804910b6005c02c8751060e1c7c2cb878a8093000c00f8025006e040c47b8921158e016c37680ff005a0174182804c8017000c00f852924e6016c07f8049005a0c140188c6911ee2b1c4908b9920f60884005802500560174376804d8b32015437980c305861a740fc80610082013400c400b803e0c1429492731d22023401d8779011613ec02d800b004218c4900400b803e0c1427d800b118e008c02c86f91f39012600f852924e6016c024802100a200942d686b900da2c4c4788afb003a1e645938022803b007c00e80a10075014601b84d50b2a1752024c01f0b621edc01d82ed08be010c0128037020623c44698afb12ca007425988350f32016444480228087007c3db803b08be16c431884fb0d7217cc04e806d01ae016444d858501162d3201ec0050eea21ac03f8872801f13ec3ee800e802f16c43dc400f8bfa03b2001c00300b6014c00f802d0002024c68584fb001e1ae406287010b5a452403680210146311c01e8017113a173403887a1010a018c01d88f711e22e6457d801d0b0a1d64068875100b20b8c2cd8d72803b022c983809e801f00042948003005a342c02d8093003e014c015802500f60074024804100fa003c02c871f0dca165c039879113ba240c034804700860144191809500bd01a620c806901a605140de81a30c12205c010400f80fa000c01680010a5200ac00e8049008201ec6858093003e014c588876b10b61dcc00781a310ee00ec22f8b4d07ea022c20c8083008d01f600e807b000214a40158003005a342c00f805300fa0164588800f00760b9c023804300a2017c0478dfa80fb0004001802d0102007a00ec07b0002000c016801f003a01f402c808186020bd4023803b0142020a03ec01d003e000c0168d0b00f601c40428025000214a40298b110182216c007806d007617ac22f82e7020e011c478808315f6022c0ba401d803e000c0168d0b00f601c40428025000214a4029801d00b22c443b580c110b61dcc331806d10ee006c2f58ab51985007600f8003005a342c03d8071010a009402d80930e3e1b942cb80810042007403685eb1136139a00ec0010c62007c001802d1a1601c4042805309f61f745d685f500fa178443b8dc9003a1022042c001033a06d40d48041013e01bc067407d80b6024c38f80530002000c01687b70076007c03e87750066008a040c05b0126165c372871f003e227c3c889dd11f2150a03dc0250002016c0498003005a007c2c385770b62)) (q (ReplayFast.packedGroup 3 0x1bb4003800d033a002401085af107e0e0c1579039003601b402b80230f6211740b14009801a007c0e28008801b016c000800b00e21dfc00280b9004a14a4939801f001a008441a883f0116006c00788e512c20044016885b25561edc22d887700760bb42594011860a00d4748400f8116007c57d8c0713f600ec5f080a8801b000402d877f001601c400280070a5249cc05c802509aa007c27d859500120c1401a808700da1f743d3800f0442003400d80f30476178401d862508be4dbc56d8178801b116c897907a8013000402d877f001601c40028007017200942949273003e13ec01680b510b616cc036807700d6) (ReplayFast.packedGroup 0 0x126149400192970002016c00f877f001601c400280b9004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok56099 : (runProg 6 (evenMask 217) (s56099,get4 s56099 0) p56099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3212 := (m.upC 62 0 [63, 60, 58] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.shareC 4 0 8 0 (by decide))
  have Z3897 := (m.shareC 4 1 8 0 (by decide))
  have Z3915 := (m.shareC 8 0 16 0 (by decide))
  have Z3919 := (m.shareC 8 0 44 0 (by decide))
  have Z3923 := (m.shareC 8 0 52 0 (by decide))
  have Z3927 := (m.shareC 8 0 56 0 (by decide))
  have Z3969 := (m.outerC [1, 2, 41] (by decide))
  have Z3991 := (m.outerC [1, 7, 41] (by decide))
  have Z4012 := (m.outerC [1, 11, 41] (by decide))
  have Z4032 := (m.outerC [1, 13, 41] (by decide))
  have Z4051 := (m.outerC [1, 14, 41] (by decide))
  have Z4069 := (m.outerC [1, 19, 41] (by decide))
  have Z4086 := (m.outerC [1, 21, 41] (by decide))
  have Z4102 := (m.outerC [1, 22, 41] (by decide))
  have Z4117 := (m.outerC [1, 25, 41] (by decide))
  have Z4131 := (m.outerC [1, 26, 41] (by decide))
  have Z4144 := (m.outerC [1, 28, 41] (by decide))
  have Z4156 := (m.outerC [1, 31, 41] (by decide))
  have Z4167 := (m.outerC [1, 35, 41] (by decide))
  have Z4170 := (m.outerC [1, 35, 49] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4196 := (m.outerC [1, 41, 47] (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4199 := (m.outerC [1, 41, 55] (by decide))
  have Z4200 := (m.outerC [1, 41, 59] (by decide))
  have Z4201 := (m.outerC [1, 41, 61] (by decide))
  have Z4202 := (m.outerC [1, 41, 62] (by decide))
  have Z4225 := (m.outerC [1, 55, 59] (by decide))
  have Z4244 := (m.outerC [2, 7, 41] (by decide))
  have Z4265 := (m.outerC [2, 11, 41] (by decide))
  have Z4285 := (m.outerC [2, 13, 41] (by decide))
  have Z4304 := (m.outerC [2, 14, 41] (by decide))
  have Z4322 := (m.outerC [2, 19, 41] (by decide))
  have Z4333 := (m.outerC [2, 21, 26] (by decide))
  have Z4339 := (m.outerC [2, 21, 41] (by decide))
  have Z4355 := (m.outerC [2, 22, 41] (by decide))
  have Z4370 := (m.outerC [2, 25, 41] (by decide))
  have Z4384 := (m.outerC [2, 26, 41] (by decide))
  have Z4397 := (m.outerC [2, 28, 41] (by decide))
  have Z4409 := (m.outerC [2, 31, 41] (by decide))
  have Z4420 := (m.outerC [2, 35, 41] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4449 := (m.outerC [2, 41, 47] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4452 := (m.outerC [2, 41, 55] (by decide))
  have Z4453 := (m.outerC [2, 41, 59] (by decide))
  have Z4454 := (m.outerC [2, 41, 61] (by decide))
  have Z4455 := (m.outerC [2, 41, 62] (by decide))
  intro h9 h28 h73 h81 h107 h109 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u106 := (R u107 (R u105 Z2101 105) 107)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u9 Z3895 9)
  have u69 := (R u9 Z3897 9)
  have u17 := (R u9 Z3915 9)
  have u45 := (R u9 Z3919 9)
  have u53 := (R u9 Z3923 9)
  have u57 := (R u9 Z3927 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have good : Claims4 f s56099 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3078 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,Z3879,Z901,Z901⟩,Z1520,Z2267⟩,⟨⟨Z293,Z3269,Z293,Z293⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1603,(R u49 Z2524 49)⟩,⟨⟨Z583,Z3455,Z583,Z583⟩,Z1216,(R u107 Z1830 107),Z2664⟩,⟨⟨Z752,Z3653,Z752,Z752⟩,Z1390,(R u101 Z2018 101),(R Z2837 u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z3152 u109 109) u117 117) u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R (R (R Z4131 u2 2) u42 42) u106 106),Z936,Z936⟩,Z1537,(R (R Z2378 u106 106) u109 109)⟩,⟨⟨Z336,Z3291,Z336,Z336⟩,Z1146,Z1619,(R u113 Z2555 113)⟩,⟨⟨Z608,Z3512,Z608,Z608⟩,Z1238,Z1888,Z2747⟩,⟨⟨Z779,Z3726,Z779,Z779⟩,Z1442,Z2047,Z2886⟩⟩,⟨⟨⟨Z176,Z3198,Z176,Z176⟩,⟨(R Z983 u81 81),(R (R (R Z4244 u3 3) u42 42) u106 106),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1560,(R u107 Z2427 107)⟩,⟨⟨Z378,Z3307,Z378,Z378⟩,Z1180,Z1669,Z2600⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z3566,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u37 Z1934 37),Z2778⟩,⟨⟨Z795,Z3782,Z795,Z795⟩,Z1458,Z2073,Z2987⟩⟩,⟨⟨⟨Z247,Z3235,Z247,Z247⟩,⟨Z1029,(R (R (R Z4450 u3 3) u42 42) u106 106),Z1029,Z1029⟩,Z1581,Z2478⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3385,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,Z1200,(R (R Z1778 u97 97) u106 106),Z2638⟩,⟨⟨Z719,Z3614,Z719,Z719⟩,Z1353,(R u37 Z1980 37),Z2805⟩,⟨⟨Z817,Z3842,Z817,Z817⟩,Z1499,(R u107 Z2221 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3094,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z3884,Z921,Z921⟩,Z1524,Z2329⟩,⟨⟨(R Z298 u69 69),Z3273,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1104,Z1607,(R u49 Z2528 49)⟩,⟨⟨(R (R (R Z589 u10 10) u11 11) u28 28),Z3462,(R (R (R Z589 u10 10) u11 11) u28 28),(R (R (R Z589 u10 10) u11 11) u28 28)⟩,Z1220,Z1852,Z2668⟩,⟨⟨Z760,Z3660,Z760,Z760⟩,Z1395,Z2035,Z2862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3159,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z954,(R Z4170 u2 2),Z954,Z954⟩,Z1546,Z2391⟩,⟨⟨Z346,Z3295,Z346,Z346⟩,Z1154,Z1640,Z2574⟩,⟨⟨Z612,Z3528,Z612,Z612⟩,Z1242,(R u101 Z1908 101),Z2751⟩,⟨⟨Z783,Z3753,Z783,Z783⟩,Z1446,Z2061,Z2890⟩⟩,⟨⟨⟨Z180,Z3207,Z180,Z180⟩,⟨(R Z988 u81 81),(R (R (R Z4322 u3 3) u42 42) u106 106),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1564,Z2436⟩,⟨⟨Z397,Z3311,Z397,Z397⟩,Z1185,Z1673,(R u113 Z2605 113)⟩,⟨⟨Z702,Z3572,Z702,Z702⟩,(R (R (R Z1328 u10 10) u25 25) u28 28),(R u101 Z1953 101),(R Z2782 u117 117)⟩,⟨⟨Z805,Z3791,Z805,Z805⟩,Z1462,Z2081,(R (R Z2996 u106 106) u121 121)⟩⟩,⟨⟨⟨Z267,Z3252,Z267,Z267⟩,⟨Z1035,(R (R (R Z4454 u3 3) u42 42) u106 106),Z1035,Z1035⟩,Z1585,Z2482⟩,⟨⟨Z543,Z3394,Z543,Z543⟩,Z1204,Z1784,Z2642⟩,⟨⟨Z723,Z3618,Z723,Z723⟩,Z1357,(R u37 Z1990 37),Z2818⟩,⟨⟨Z821,Z3858,Z821,Z821⟩,Z1505,Z2242,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z925,(R (R (R Z3991 u2 2) u42 42) u106 106),Z925,Z925⟩,Z1528,Z2349⟩,⟨⟨Z310,Z3277,Z310,Z310⟩,Z1117,Z1611,(R u49 Z2532 49)⟩,⟨⟨Z597,Z3467,Z597,Z597⟩,Z1230,Z1861,Z2672⟩,⟨⟨Z771,Z3675,Z771,Z771⟩,Z1407,Z2039,Z2866⟩⟩,⟨⟨⟨Z158,Z3181,Z158,Z158⟩,⟨Z969,(R (R (R Z4196 u2 2) u42 42) u106 106),Z969,Z969⟩,Z1550,(R u107 Z2413 107)⟩,⟨⟨(R Z352 u69 69),Z3299,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1166,Z1649,(R u49 Z2578 49)⟩,⟨⟨Z616,Z3534,Z616,Z616⟩,Z1246,(R u37 Z1926 37),(R Z2759 u53 53)⟩,⟨⟨Z787,Z3760,Z787,Z787⟩,Z1450,Z2065,Z2957⟩⟩,⟨⟨⟨Z184,Z3211,Z184,Z184⟩,⟨(R Z1010 u28 28),(R (R (R Z4370 u3 3) u42 42) u106 106),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1573,Z2458⟩,⟨⟨Z402,Z3331,Z402,Z402⟩,Z1189,Z1677,(R u113 Z2616 113)⟩,⟨⟨Z707,Z3578,Z707,Z707⟩,(R (R Z1333 u10 10) u28 28),(R u101 Z1957 101),Z2787⟩,⟨⟨Z809,Z3824,Z809,Z809⟩,Z1466,(R u107 (R u105 Z2199 105) 107),Z3006⟩⟩,⟨⟨⟨Z285,Z3261,Z285,Z285⟩,Z1039,Z1589,Z2486⟩,⟨⟨(R u107 Z547 107),Z3432,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1208,Z1816,Z2646⟩,⟨⟨Z734,Z3639,Z734,Z734⟩,Z1378,Z2002,Z2822⟩,⟨⟨Z826,Z3862,Z826,Z826⟩,Z1510,(R (R Z2246 u42 42) u43 43),Z3057⟩⟩⟩,⟨⟨⟨⟨Z87,Z3104,Z87,Z87⟩,⟨Z929,(R (R (R Z4069 u2 2) u42 42) u106 106),Z929,Z929⟩,Z1533,Z2371⟩,⟨⟨Z332,Z3281,Z332,Z332⟩,Z1142,Z1615,(R u113 Z2551 113)⟩,⟨⟨Z604,Z3501,Z604,Z604⟩,Z1234,Z1884,Z2680⟩,⟨⟨Z775,Z3684,Z775,Z775⟩,Z1411,Z2043,Z2881⟩⟩,⟨⟨⟨Z172,Z3194,Z172,Z172⟩,⟨Z979,(R (R (R Z4200 u2 2) u42 42) u106 106),Z979,Z979⟩,Z1556,Z2417⟩,⟨⟨Z374,Z3303,Z374,Z374⟩,Z1172,Z1659,(R u49 Z2588 49)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3542,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1252,(R u37 Z1930 37),Z2774⟩,⟨⟨Z791,Z3764,Z791,Z791⟩,Z1454,Z2069,(R (R Z2967 u42 42) u57 57)⟩⟩,⟨⟨⟨Z190,Z3223,Z190,Z190⟩,⟨(R Z1014 u28 28),(R (R (R Z4420 u3 3) u42 42) u106 106),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1577,Z2471⟩,⟨⟨Z496,Z3339,Z496,Z496⟩,Z1196,Z1769,Z2634⟩,⟨⟨Z714,Z3593,Z714,Z714⟩,Z1345,Z1976,Z2795⟩,⟨⟨Z813,Z3829,Z813,Z813⟩,(R (R Z1489 u13 13) u25 25),(R u107 (R u105 Z2209 105) 107),(R u107 Z3031 107)⟩⟩,⟨⟨⟨Z289,Z3265,Z289,Z289⟩,Z1044,Z1599,(R u113 Z2506 113)⟩,⟨⟨(R u107 Z557 107),Z3437,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1212,Z1820,Z2660⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z3645,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,(R (R (R Z1384 u11 11) u25 25) u28 28),(R u101 Z2007 101),Z2832⟩,⟨⟨Z883,Z3868,Z883,Z883⟩,Z1514,(R u107 Z2257 107),(R Z3074 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3079,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R (R Z906 u2 2) u17 17),Z3880,(R (R Z906 u2 2) u17 17),(R (R Z906 u2 2) u17 17)⟩,Z1521,Z2268⟩,⟨⟨(R Z294 u69 69),Z3270,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1095,Z1604,(R u49 Z2525 49)⟩,⟨⟨(R (R (R Z586 u10 10) u11 11) u28 28),Z3456,(R (R (R Z586 u10 10) u11 11) u28 28),(R (R (R Z586 u10 10) u11 11) u28 28)⟩,Z1217,(R Z1833 u97 97),Z2665⟩,⟨⟨Z756,Z3654,Z756,Z756⟩,Z1391,(R u101 Z2019 101),(R Z2839 u117 117)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z3156 u109 109) u117 117) u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z941,(R (R (R Z4144 u2 2) u42 42) u106 106),Z941,Z941⟩,Z1538,(R (R Z2380 u106 106) u109 109)⟩,⟨⟨Z343,Z3292,Z343,Z343⟩,Z1147,Z1620,(R u113 Z2556 113)⟩,⟨⟨Z609,Z3514,Z609,Z609⟩,Z1239,Z1889,Z2748⟩,⟨⟨Z780,Z3727,Z780,Z780⟩,Z1443,Z2048,Z2887⟩⟩,⟨⟨⟨Z177,Z3200,Z177,Z177⟩,⟨(R Z984 u81 81),(R (R (R Z4265 u3 3) u42 42) u106 106),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1561,Z2428⟩,⟨⟨Z379,Z3308,Z379,Z379⟩,Z1181,Z1670,(R u113 Z2602 113)⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3568,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z1950,Z2779⟩,⟨⟨Z796,Z3783,Z796,Z796⟩,Z1459,Z2074,Z2990⟩⟩,⟨⟨⟨Z261,Z3236,Z261,Z261⟩,⟨Z1032,(R (R (R Z4451 u3 3) u42 42) u106 106),Z1032,Z1032⟩,Z1582,Z2479⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3390,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1201,(R (R Z1779 u97 97) u106 106),Z2639⟩,⟨⟨Z720,Z3615,Z720,Z720⟩,Z1354,(R u37 Z1981 37),Z2806⟩,⟨⟨Z818,Z3847,Z818,Z818⟩,Z1501,Z2223,(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z3885,Z922,Z922⟩,Z1525,Z2343⟩,⟨⟨Z300,Z3274,Z300,Z300⟩,Z1107,Z1608,(R u49 Z2529 49)⟩,⟨⟨(R (R Z590 u11 11) u28 28),Z3463,(R (R Z590 u11 11) u28 28),(R (R Z590 u11 11) u28 28)⟩,Z1221,Z1858,Z2669⟩,⟨⟨Z764,Z3661,Z764,Z764⟩,Z1399,Z2036,Z2863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3170,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z959 u3 3) u17 17),(R Z4171 u2 2),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,Z1547,Z2392⟩,⟨⟨(R Z347 u69 69),Z3296,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1156,(R Z1646 u28 28),Z2575⟩,⟨⟨Z613,Z3530,Z613,Z613⟩,Z1243,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2752⟩,⟨⟨Z784,Z3756,Z784,Z784⟩,Z1447,Z2062,Z2891⟩⟩,⟨⟨⟨Z181,Z3208,Z181,Z181⟩,⟨Z989,(R Z4333 u3 3),Z989,Z989⟩,Z1565,Z2442⟩,⟨⟨Z399,Z3312,Z399,Z399⟩,Z1186,Z1674,(R u113 Z2612 113)⟩,⟨⟨Z703,Z3574,Z703,Z703⟩,(R (R (R Z1330 u10 10) u25 25) u28 28),(R u101 Z1954 101),(R Z2783 u117 117)⟩,⟨⟨Z806,Z3792,Z806,Z806⟩,Z1463,Z2082,(R (R Z2997 u106 106) u121 121)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3258,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1036,(R (R (R Z4455 u3 3) u42 42) u106 106),Z1036,Z1036⟩,Z1586,Z2483⟩,⟨⟨Z544,Z3395,Z544,Z544⟩,Z1205,Z1790,Z2643⟩,⟨⟨Z724,Z3619,Z724,Z724⟩,Z1358,(R u37 Z1991 37),Z2819⟩,⟨⟨Z822,Z3859,Z822,Z822⟩,Z1506,Z2243,(R Z3047 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3101,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R (R (R Z4012 u2 2) u42 42) u106 106),Z926,Z926⟩,Z1530,(R (R Z2352 u42 42) u45 45)⟩,⟨⟨Z320,Z3278,Z320,Z320⟩,Z1118,Z1612,Z2548⟩,⟨⟨Z599,Z3491,Z599,Z599⟩,Z1231,Z1862,Z2673⟩,⟨⟨Z772,Z3677,Z772,Z772⟩,Z1408,Z2040,Z2873⟩⟩,⟨⟨⟨Z159,Z3184,Z159,Z159⟩,⟨Z970,(R (R (R Z4197 u2 2) u42 42) u106 106),Z970,Z970⟩,Z1552,(R u107 Z2414 107)⟩,⟨⟨Z353,Z3300,Z353,Z353⟩,Z1169,(R Z1650 u28 28),(R u49 Z2579 49)⟩,⟨⟨Z617,Z3536,Z617,Z617⟩,Z1247,(R u37 Z1927 37),Z2771⟩,⟨⟨Z788,Z3761,Z788,Z788⟩,Z1451,Z2066,Z2959⟩⟩,⟨⟨⟨Z185,Z3212,Z185,Z185⟩,⟨(R Z1011 u28 28),(R (R (R Z4384 u3 3) u42 42) u106 106),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1574,Z2459⟩,⟨⟨Z403,Z3333,Z403,Z403⟩,Z1190,Z1731,Z2626⟩,⟨⟨Z709,Z3579,Z709,Z709⟩,Z1341,(R u101 Z1958 101),Z2792⟩,⟨⟨Z810,Z3826,Z810,Z810⟩,Z1475,(R u107 (R u105 Z2200 105) 107),Z3008⟩⟩,⟨⟨⟨Z286,Z3262,Z286,Z286⟩,Z1040,Z1590,Z2487⟩,⟨⟨(R u107 Z548 107),Z3433,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1209,Z1817,Z2647⟩,⟨⟨Z744,Z3641,Z744,Z744⟩,(R (R (R Z1381 u11 11) u25 25) u28 28),(R u101 Z2004 101),Z2823⟩,⟨⟨Z827,Z3863,Z827,Z827⟩,Z1511,(R u107 Z2254 107),Z3058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3105,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z931 u81 81),(R (R (R Z4086 u2 2) u42 42) u106 106),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1534,Z2375⟩,⟨⟨Z333,Z3282,Z333,Z333⟩,Z1143,Z1616,(R u113 Z2552 113)⟩,⟨⟨Z605,Z3508,Z605,Z605⟩,Z1235,Z1885,Z2734⟩,⟨⟨Z776,Z3686,Z776,Z776⟩,Z1412,Z2044,Z2883⟩⟩,⟨⟨⟨Z173,Z3195,Z173,Z173⟩,⟨Z980,(R (R (R Z4201 u2 2) u42 42) u106 106),Z980,Z980⟩,Z1557,Z2418⟩,⟨⟨Z375,Z3304,Z375,Z375⟩,Z1173,Z1663,(R u49 Z2589 49)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3543,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1253,(R u37 Z1931 37),Z2775⟩,⟨⟨Z792,Z3771,Z792,Z792⟩,Z1455,Z2070,(R (R Z2971 u42 42) u57 57)⟩⟩,⟨⟨⟨Z191,Z3232,Z191,Z191⟩,⟨(R Z1015 u28 28),(R (R (R Z4430 u3 3) u42 42) u106 106),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1578,Z2473⟩,⟨⟨Z497,Z3341,Z497,Z497⟩,Z1197,Z1770,Z2635⟩,⟨⟨Z715,Z3595,Z715,Z715⟩,Z1346,Z1977,Z2796⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,(R (R Z1492 u13 13) u25 25),(R u107 (R u105 Z2210 105) 107),Z3032⟩⟩,⟨⟨⟨Z290,Z3266,Z290,Z290⟩,Z1070,Z1600,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨⟨(R u107 Z558 107),Z3439,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1213,(R u107 Z1827 107),Z2661⟩,⟨⟨(R Z749 u11 11),Z3649,(R Z749 u11 11),(R Z749 u11 11)⟩,(R (R Z1385 u11 11) u28 28),(R u101 Z2014 101),Z2833⟩,⟨⟨Z894,Z3874,Z894,Z894⟩,Z1515,(R u107 Z2258 107),(R Z3075 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3085,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z908 u2 2) u17 17),Z3881,(R (R Z908 u2 2) u17 17),(R (R Z908 u2 2) u17 17)⟩,Z1522,Z2269⟩,⟨⟨(R Z295 u69 69),Z3271,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1096,Z1605,(R u49 Z2526 49)⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3458,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,Z1218,Z1837,Z2666⟩,⟨⟨Z758,Z3656,Z758,Z758⟩,Z1392,Z2028,Z2840⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3157 u109 109) u117 117) u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z943,(R (R (R Z4156 u2 2) u42 42) u106 106),Z943,Z943⟩,Z1539,Z2382⟩,⟨⟨Z344,Z3293,Z344,Z344⟩,Z1148,Z1622,(R u113 Z2557 113)⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,Z1240,(R u37 Z1892 37),Z2749⟩,⟨⟨Z781,Z3730,Z781,Z781⟩,Z1444,Z2049,Z2888⟩⟩,⟨⟨⟨Z178,Z3205,Z178,Z178⟩,⟨(R Z985 u81 81),(R (R (R Z4285 u3 3) u42 42) u106 106),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1562,(R Z2432 u109 109)⟩,⟨⟨Z387,Z3309,Z387,Z387⟩,Z1182,Z1671,(R u113 Z2603 113)⟩,⟨⟨(R (R Z696 u10 10) u13 13),Z3569,(R (R Z696 u10 10) u13 13),(R (R Z696 u10 10) u13 13)⟩,Z1307,(R u101 Z1951 101),Z2780⟩,⟨⟨Z797,Z3784,Z797,Z797⟩,Z1460,Z2075,(R (R Z2993 u106 106) u121 121)⟩⟩,⟨⟨⟨Z262,Z3244,Z262,Z262⟩,⟨Z1033,(R (R (R Z4452 u3 3) u42 42) u106 106),Z1033,Z1033⟩,Z1583,Z2480⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3392,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1202,(R (R Z1781 u97 97) u106 106),Z2640⟩,⟨⟨Z721,Z3616,Z721,Z721⟩,Z1355,(R u37 Z1988 37),Z2807⟩,⟨⟨Z819,Z3848,Z819,Z819⟩,Z1502,Z2240,Z3043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3097,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,Z3886,Z923,Z923⟩,Z1526,Z2344⟩,⟨⟨Z308,Z3275,Z308,Z308⟩,Z1112,Z1609,(R u49 Z2530 49)⟩,⟨⟨(R (R Z591 u10 10) u28 28),Z3464,(R (R Z591 u10 10) u28 28),(R (R Z591 u10 10) u28 28)⟩,Z1228,Z1859,Z2670⟩,⟨⟨Z765,Z3668,Z765,Z765⟩,Z1401,Z2037,Z2864⟩⟩,⟨⟨⟨Z139,Z3175,Z139,Z139⟩,⟨Z967,(R (R (R Z4177 u2 2) u42 42) u106 106),Z967,Z967⟩,Z1548,Z2402⟩,⟨⟨(R Z349 u69 69),Z3297,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1160,(R Z1647 u28 28),(R u49 Z2576 49)⟩,⟨⟨Z614,Z3531,Z614,Z614⟩,Z1244,Z1924,Z2753⟩,⟨⟨Z785,Z3758,Z785,Z785⟩,Z1448,Z2063,Z2892⟩⟩,⟨⟨⟨Z182,Z3209,Z182,Z182⟩,⟨Z995,(R (R (R Z4339 u3 3) u42 42) u106 106),Z995,Z995⟩,Z1568,Z2456⟩,⟨⟨Z400,Z3314,Z400,Z400⟩,Z1187,Z1675,(R u113 Z2613 113)⟩,⟨⟨Z704,Z3575,Z704,Z704⟩,(R (R (R Z1331 u10 10) u25 25) u28 28),(R u101 Z1955 101),(R Z2784 u117 117)⟩,⟨⟨Z807,Z3816,Z807,Z807⟩,Z1464,(R u107 (R u105 Z2197 105) 107),Z2999⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3259,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1037,Z1587,Z2484⟩,⟨⟨(R u107 Z545 107),Z3397,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1206,(R (R (R Z1810 u3 3) u33 33) u43 43),Z2644⟩,⟨⟨Z732,Z3620,Z732,Z732⟩,Z1359,(R u37 Z1992 37),Z2820⟩,⟨⟨Z823,Z3860,Z823,Z823⟩,Z1507,(R (R Z2244 u42 42) u43 43),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R (R (R Z4032 u2 2) u42 42) u106 106),Z927,Z927⟩,Z1531,Z2369⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3279,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1119,Z1613,(R u113 Z2549 113)⟩,⟨⟨Z602,Z3493,Z602,Z602⟩,Z1232,Z1863,Z2674⟩,⟨⟨Z773,Z3679,Z773,Z773⟩,Z1409,Z2041,Z2875⟩⟩,⟨⟨⟨Z160,Z3185,Z160,Z160⟩,⟨Z971,(R (R (R Z4198 u2 2) u42 42) u106 106),Z971,Z971⟩,Z1553,(R u107 Z2415 107)⟩,⟨⟨Z359,Z3301,Z359,Z359⟩,Z1170,(R Z1651 u28 28),(R u49 Z2586 49)⟩,⟨⟨Z647,Z3539,Z647,Z647⟩,Z1249,(R u37 Z1928 37),Z2772⟩,⟨⟨Z789,Z3762,Z789,Z789⟩,Z1452,Z2067,Z2961⟩⟩,⟨⟨⟨Z186,Z3217,Z186,Z186⟩,⟨Z1012,(R (R (R Z4397 u3 3) u42 42) u106 106),Z1012,Z1012⟩,Z1575,Z2460⟩,⟨⟨Z404,Z3335,Z404,Z404⟩,Z1193,Z1743,Z2628⟩,⟨⟨Z710,Z3589,Z710,Z710⟩,Z1342,(R u101 Z1959 101),Z2793⟩,⟨⟨Z811,Z3827,Z811,Z811⟩,(R (R Z1487 u13 13) u25 25),(R u107 (R u105 Z2207 105) 107),Z3017⟩⟩,⟨⟨⟨Z287,Z3263,Z287,Z287⟩,Z1041,Z1591,(R u49 Z2490 49)⟩,⟨⟨Z555,Z3434,Z555,Z555⟩,Z1210,(R u107 Z1818 107),Z2648⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z3642,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,(R (R Z1382 u25 25) u28 28),(R u101 Z2005 101),Z2830⟩,⟨⟨Z828,Z3864,Z828,Z828⟩,Z1512,(R u107 Z2255 107),Z3066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3109,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z933 u81 81),(R (R (R Z4102 u2 2) u42 42) u106 106),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1535,(R (R Z2376 u106 106) u109 109)⟩,⟨⟨Z334,Z3283,Z334,Z334⟩,Z1144,Z1617,(R u113 Z2553 113)⟩,⟨⟨Z606,Z3509,Z606,Z606⟩,Z1236,Z1886,Z2745⟩,⟨⟨Z777,Z3688,Z777,Z777⟩,Z1440,Z2045,Z2884⟩⟩,⟨⟨⟨Z174,Z3196,Z174,Z174⟩,⟨Z981,(R (R (R Z4202 u2 2) u42 42) u106 106),Z981,Z981⟩,Z1558,(R u107 Z2425 107)⟩,⟨⟨Z376,Z3305,Z376,Z376⟩,Z1178,Z1664,(R u49 Z2590 49)⟩,⟨⟨Z671,Z3563,Z671,Z671⟩,Z1281,(R u37 Z1932 37),Z2776⟩,⟨⟨Z793,Z3773,Z793,Z793⟩,Z1456,Z2071,Z2983⟩⟩,⟨⟨⟨Z192,Z3233,Z192,Z192⟩,⟨Z1020,(R (R (R Z4439 u3 3) u42 42) u106 106),Z1020,Z1020⟩,Z1579,Z2475⟩,⟨⟨Z499,Z3375,Z499,Z499⟩,Z1198,Z1773,Z2636⟩,⟨⟨Z716,Z3603,Z716,Z716⟩,Z1349,(R u37 Z1978 37),Z2797⟩,⟨⟨Z815,Z3831,Z815,Z815⟩,Z1497,(R u107 (R u105 Z2211 105) 107),(R u107 Z3033 107)⟩⟩,⟨⟨⟨Z291,Z3267,Z291,Z291⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1601,Z2522⟩,⟨⟨(R Z559 u73 73),Z3452,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1214,(R u107 Z1828 107),Z2662⟩,⟨⟨(R (R Z750 u11 11) u13 13),Z3651,(R (R Z750 u11 11) u13 13),(R (R Z750 u11 11) u13 13)⟩,(R (R Z1386 u11 11) u25 25),(R u101 Z2016 101),(R Z2834 u117 117)⟩,⟨⟨Z896,Z3875,Z896,Z896⟩,Z1518,(R u107 Z2259 107),(R Z3076 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,Z3883,Z920,Z920⟩,Z1523,(R Z2275 u106 106)⟩,⟨⟨(R Z296 u69 69),Z3272,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1101,Z1606,(R u49 Z2527 49)⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u28 28),Z3460,(R (R (R Z588 u10 10) u11 11) u28 28),(R (R (R Z588 u10 10) u11 11) u28 28)⟩,Z1219,Z1847,Z2667⟩,⟨⟨Z759,Z3658,Z759,Z759⟩,Z1393,Z2030,Z2861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3158,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z945,(R (R (R Z4167 u2 2) u42 42) u106 106),Z945,Z945⟩,Z1544,Z2390⟩,⟨⟨Z345,Z3294,Z345,Z345⟩,Z1153,Z1625,(R u113 Z2558 113)⟩,⟨⟨Z611,Z3527,Z611,Z611⟩,Z1241,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z2750⟩,⟨⟨Z782,Z3743,Z782,Z782⟩,Z1445,Z2050,Z2889⟩⟩,⟨⟨⟨Z179,Z3206,Z179,Z179⟩,⟨(R Z986 u81 81),(R (R (R Z4304 u3 3) u42 42) u106 106),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1563,Z2435⟩,⟨⟨Z393,Z3310,Z393,Z393⟩,Z1184,Z1672,(R u113 Z2604 113)⟩,⟨⟨Z698,Z3570,Z698,Z698⟩,Z1325,(R u101 Z1952 101),(R Z2781 u117 117)⟩,⟨⟨Z804,Z3789,Z804,Z804⟩,Z1461,Z2076,(R (R Z2995 u106 106) u121 121)⟩⟩,⟨⟨⟨Z263,Z3246,Z263,Z263⟩,⟨Z1034,(R (R (R Z4453 u3 3) u42 42) u106 106),Z1034,Z1034⟩,Z1584,Z2481⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3393,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1203,(R (R Z1782 u97 97) u106 106),Z2641⟩,⟨⟨Z722,Z3617,Z722,Z722⟩,Z1356,(R u37 Z1989 37),(R Z2813 u53 53)⟩,⟨⟨Z820,Z3854,Z820,Z820⟩,Z1504,Z2241,(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R (R (R (R Z3969 u2 2) u3 3) u42 42) u106 106),Z924,Z924⟩,Z1527,Z2345⟩,⟨⟨Z309,Z3276,Z309,Z309⟩,Z1113,Z1610,(R u49 Z2531 49)⟩,⟨⟨Z594,Z3465,Z594,Z594⟩,Z1229,Z1860,Z2671⟩,⟨⟨Z770,Z3672,Z770,Z770⟩,Z1404,Z2038,Z2865⟩⟩,⟨⟨⟨Z141,Z3179,Z141,Z141⟩,⟨Z968,(R (R (R Z4186 u2 2) u42 42) u106 106),Z968,Z968⟩,Z1549,(R (R Z2403 u43 43) u45 45)⟩,⟨⟨(R Z350 u69 69),Z3298,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1165,(R Z1648 u28 28),(R u49 Z2577 49)⟩,⟨⟨Z615,Z3533,Z615,Z615⟩,Z1245,(R u37 Z1925 37),Z2754⟩,⟨⟨Z786,Z3759,Z786,Z786⟩,Z1449,Z2064,Z2946⟩⟩,⟨⟨⟨Z183,Z3210,Z183,Z183⟩,⟨Z1001,(R (R (R Z4355 u3 3) u42 42) u106 106),Z1001,Z1001⟩,Z1572,Z2457⟩,⟨⟨Z401,Z3315,Z401,Z401⟩,Z1188,Z1676,(R u113 Z2614 113)⟩,⟨⟨Z706,Z3577,Z706,Z706⟩,(R (R Z1332 u10 10) u25 25),(R u101 Z1956 101),(R Z2785 u117 117)⟩,⟨⟨Z808,Z3823,Z808,Z808⟩,Z1465,(R u107 (R u105 Z2198 105) 107),Z3004⟩⟩,⟨⟨⟨Z284,Z3260,Z284,Z284⟩,Z1038,Z1588,Z2485⟩,⟨⟨Z546,Z3399,Z546,Z546⟩,Z1207,(R u107 Z1815 107),Z2645⟩,⟨⟨Z733,Z3633,Z733,Z733⟩,Z1360,(R u37 Z1993 37),Z2821⟩,⟨⟨Z824,Z3861,Z824,Z824⟩,Z1509,(R (R Z2245 u42 42) u43 43),Z3055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R (R (R Z4051 u2 2) u42 42) u106 106),Z928,Z928⟩,Z1532,Z2370⟩,⟨⟨Z331,Z3280,Z331,Z331⟩,Z1121,Z1614,(R u113 Z2550 113)⟩,⟨⟨Z603,Z3496,Z603,Z603⟩,Z1233,Z1881,Z2679⟩,⟨⟨Z774,Z3680,Z774,Z774⟩,Z1410,Z2042,Z2876⟩⟩,⟨⟨⟨Z161,Z3190,Z161,Z161⟩,⟨Z972,(R (R (R Z4199 u2 2) u42 42) u106 106),Z972,Z972⟩,Z1554,Z2416⟩,⟨⟨Z365,Z3302,Z365,Z365⟩,Z1171,Z1656,(R u49 Z2587 49)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3540,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1251,(R u37 Z1929 37),Z2773⟩,⟨⟨Z790,Z3763,Z790,Z790⟩,Z1453,Z2068,Z2964⟩⟩,⟨⟨⟨Z187,Z3221,Z187,Z187⟩,⟨(R Z1013 u28 28),(R (R (R Z4409 u3 3) u42 42) u106 106),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1576,Z2461⟩,⟨⟨Z405,Z3337,Z405,Z405⟩,Z1195,(R (R (R Z1756 u2 2) u33 33) u42 42),Z2633⟩,⟨⟨Z712,Z3591,Z712,Z712⟩,Z1343,(R u101 Z1960 101),Z2794⟩,⟨⟨Z812,Z3828,Z812,Z812⟩,(R Z1488 u25 25),(R u107 (R u105 Z2208 105) 107),Z3030⟩⟩,⟨⟨⟨Z288,Z3264,Z288,Z288⟩,Z1042,Z1592,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57)⟩,⟨⟨(R u107 Z556 107),Z3436,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1211,(R u107 Z1819 107),Z2659⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z3644,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,(R (R (R Z1383 u11 11) u25 25) u28 28),(R u101 Z2006 101),Z2831⟩,⟨⟨Z829,Z3866,Z829,Z829⟩,Z1513,(R u107 Z2256 107),Z3073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3135,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z934 u81 81),(R (R (R Z4117 u2 2) u42 42) u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1536,(R (R Z2377 u106 106) u109 109)⟩,⟨⟨Z335,Z3284,Z335,Z335⟩,Z1145,Z1618,(R u113 Z2554 113)⟩,⟨⟨Z607,Z3510,Z607,Z607⟩,Z1237,Z1887,Z2746⟩,⟨⟨Z778,Z3725,Z778,Z778⟩,Z1441,Z2046,Z2885⟩⟩,⟨⟨⟨Z175,Z3197,Z175,Z175⟩,⟨Z982,(R Z4225 u2 2),Z982,Z982⟩,Z1559,(R u107 Z2426 107)⟩,⟨⟨Z377,Z3306,Z377,Z377⟩,Z1179,Z1668,(R u49 Z2591 49)⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z3564,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u37 Z1933 37),Z2777⟩,⟨⟨Z794,Z3776,Z794,Z794⟩,Z1457,Z2072,Z2985⟩⟩,⟨⟨⟨Z193,Z3234,Z193,Z193⟩,⟨Z1026,(R (R (R Z4449 u3 3) u42 42) u106 106),Z1026,Z1026⟩,Z1580,Z2477⟩,⟨⟨Z502,Z3378,Z502,Z502⟩,Z1199,Z1776,Z2637⟩,⟨⟨Z718,Z3613,Z718,Z718⟩,Z1352,(R u37 Z1979 37),Z2804⟩,⟨⟨Z816,Z3832,Z816,Z816⟩,Z1498,(R u107 (R u105 Z2212 105) 107),Z3034⟩⟩,⟨⟨⟨Z292,Z3268,Z292,Z292⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1602,(R u49 Z2523 49)⟩,⟨⟨Z565,Z3454,Z565,Z565⟩,Z1215,Z1829,Z2663⟩,⟨⟨Z751,Z3652,Z751,Z751⟩,Z1387,(R u101 Z2017 101),(R Z2836 u117 117)⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,Z1519,Z2266,(R Z3077 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p56099 ok56099)
