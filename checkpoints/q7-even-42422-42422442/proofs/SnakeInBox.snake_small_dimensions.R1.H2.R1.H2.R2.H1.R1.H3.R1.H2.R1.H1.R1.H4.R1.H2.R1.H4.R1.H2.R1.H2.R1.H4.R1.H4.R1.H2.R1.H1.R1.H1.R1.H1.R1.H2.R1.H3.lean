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
private def s34911 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (lf 819750800968704134) (lf 1026937276964864197) (lf 108203214782563847118569510)) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 6376005711) (lf 139104127393965)) (node (node (lf 963870386419851398) (lf 116561923833932) (lf 963870386419851398) (lf 963870386419851398)) (lf 8120623129) (lf 16443416725) (lf 1135043461982748852)) (node (lf 53330676293663) (lf 139100905971869) (lf 140202833862871) (lf 9445881518900173848766))) (node (node (node (lf 13355786375) (lf 3522861) (lf 13355786375) (lf 13355786375)) (lf 12483657899) (lf 127007486173319) (lf 66527500754985)) (node (node (lf 113811198697607) (lf 3539313) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849681) (lf 16040714383) (lf 69826438094895)) (node (node (lf 12483543195) (lf 136353804222584) (lf 12483543195) (lf 12483543195)) (lf 103916399648923) (lf 66526963769369) (lf 140204310192311)) (node (lf 123705863954585) (lf 34638307647519) (lf 53332690018337) (lf 70926889525345))) (node (node (node (lf 110510650499207) (lf 3375425) (lf 110510650499207) (lf 110510650499207)) (lf 34637770743823) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12483739827) (lf 53331750363153) (lf 1144045712428351662)) (node (node (lf 8117414155484147122316) (lf 117659422212142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026797) (lf 123709622395033) (lf 140204713140411)) (node (lf 1351717) (lf 140200551866551) (lf 9445746397715736690848) (lf 141304358772929))) (node (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (lf 8781505959783715618958) (lf 5167947789) (lf 68727060930637)) (node (node (lf 954848893111279748) (lf 116559507914792) (lf 954848893111279748) (lf 954848893111279748)) (lf 135801968418967) (lf 123709085524113) (lf 9445818463007429755056)) (node (node (lf 7010483411371519295630) (lf 123159530487904) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557187765) (lf 139103322218653) (lf 9445872513900345131196)) (node (lf 1026919682631049348) (lf 1153027620231151776) (lf 15638241477) (lf 3514795)))) (node (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1026937276964839556) (lf 15638257831)) (node (node (lf 25840603766799) (lf 3359079) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 7449731143) (lf 1135039063399170220)) (node (node (lf 119307817394325) (lf 14363033732) (lf 119307817394325) (lf 119307817394325)) (lf 3557105689) (lf 16577667287) (lf 69827109511223)) (node (lf 35736342732817) (lf 35738356244527) (lf 140202833862815) (lf 70927023841393))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (lf 90673421184014633310388236) (lf 1035941177416278150) (lf 62129454227497)) (node (node (lf 927837191354318991) (lf 3424633) (lf 927837191354318991) (lf 927837191354318991)) (lf 106114751766673) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 51131384602653) (lf 117657408946192) (lf 51131384602653) (lf 51131384602653)) (lf 138001394393243) (lf 136904298930391) (lf 1144050110474928310)) (node (lf 88521223381137) (lf 106115691405495) (lf 106390194929471084095471648) (lf 70926621089857))) (node (node (node (lf 84122371432581) (lf 3547567) (lf 84122371432581) (lf 84122371432581)) (lf 91277957880799342247591950) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 134702859460757) (lf 132505178595529) (lf 111225344864161882050265136)) (node (node (lf 1288063580436160526) (lf 117659959083062) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 68723570860077) (lf 9150593986187708924056) (lf 2072701)) (node (lf 55528894341157) (lf 140200551768223) (lf 1884388) (lf 141304224686305))) (node (node (node (lf 42334217805837) (lf 3490127) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622125) (lf 100344827939109294114897932) (lf 68726792429613)) (node (node (lf 100615985504407) (lf 116559910567982) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220161174) (lf 8855446076609772716176) (lf 68727329300533)) (node (node (lf 8191210140627843072142) (lf 136353670021240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103916399665325) (lf 139103053652125) (lf 9445872510601273245884)) (node (lf 56628540153895) (lf 55530505183301) (lf 16443547845) (lf 3375377)))) (node (node (node (node (lf 13221601413) (lf 3473695) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 118211393167559) (lf 16577781927)) (node (node (lf 87420906365063) (lf 3244399) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783085) (lf 7449731087) (lf 62129856897103)) (node (node (lf 7969714099905612644488) (lf 131955623493744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120705065) (lf 14967038103) (lf 140204444672231)) (node (lf 53328528744465) (lf 69823350956087) (lf 140202699514015) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (lf 130304007577741) (lf 48933166948361) (lf 66528037642313)) (node (node (lf 82208726765350394861289480) (lf 3187075) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607913) (lf 62127843434513) (lf 140203773452495)) (node (node (lf 1279072875734867980) (lf 117658214252572) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 138001528610971) (lf 136903762043033) (lf 9445854497302812360920)) (node (lf 123705863938193) (lf 106115691372719) (lf 141302345490593) (lf 141304359002353))) (node (node (node (lf 110511187370117) (lf 3375433) (lf 110511187370117) (lf 110511187370117)) (lf 97318524477583) (lf 1687756) (lf 132506789159081)) (node (node (lf 99516071190661) (lf 116557897302032) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574676) (lf 132505178595473) (lf 141303419363505)) (node (node (lf 1288081174635470862) (lf 117660630171712) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 68723839311925) (lf 68725987057693) (lf 114852675792886373586534460)) (node (lf 99517145063557) (lf 96718788228421268288176160) (lf 7315693637) (lf 141303956250817))) (node (node (node (lf 112710479126669) (lf 3195229) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 14027432077) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 116560447438902) (lf 118209782161559) (lf 118209782161559)) (lf 3691421737) (lf 14564368581) (lf 136905641205973)) (node (node (lf 18144022470673) (lf 125358687961188) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138605) (lf 1135030266232406172) (lf 141304358953183)) (node (lf 127005338443943) (lf 112713432342661) (lf 1892455) (lf 3490065)))) (node (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 118210990497927) (lf 66528037642343)) (node (node (lf 113810124972175) (lf 3441009) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 16040730831) (lf 62129856700463)) (node (node (lf 972865490711117960) (lf 123159664689248) (lf 972865490711117960) (lf 972865490711117960)) (lf 1414164371881812010) (lf 9076798002144061472918) (lf 136905775440055)) (node (lf 106113677910173) (lf 34638576148511) (lf 1144037465621381278) (lf 70927023611969))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486540) (lf 99135754491495030974873608) (lf 132506789404873)) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497287824) (lf 62128917192781) (lf 1144046262788341966)) (node (node (lf 121508719730829) (lf 117659019558952) (lf 121508719730829) (lf 121508719730829)) (lf 9224227824150620029098) (lf 136903762026697) (lf 1153058410315186392)) (node (lf 123708011454617) (lf 140200686117039) (lf 9445746397716005191888) (lf 141304358969569))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 110512261177481) (lf 110512261177481)) (lf 131404458745999) (lf 7315529805) (lf 1941613)) (node (node (lf 117108525670533) (lf 116558702608412) (lf 117108525670533) (lf 117108525670533)) (lf 1396180759832092710) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 105014166282383) (lf 117661435478092) (lf 105014166282383) (lf 105014166282383)) (lf 33538661785629) (lf 139103322218709) (lf 141304224653533)) (node (lf 125906229502117) (lf 141300197728417) (lf 6778560549) (lf 9482770506746634698944))) (node (node (node (lf 112711552835717) (lf 3473761) (lf 112711552835717) (lf 112711552835717)) (lf 62125695688721) (lf 15906480269) (lf 132507057627309)) (node (node (lf 118209782145159) (lf 116561118527552) (lf 118209782145159) (lf 118209782145159)) (lf 4362526745) (lf 16443482325) (lf 139104664461493)) (node (node (lf 35736342749209) (lf 138552827494524) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 53332689936415) (lf 9445881521099734106334)) (node (lf 100617059360903) (lf 125908377247941) (lf 7047274535) (lf 3424537))))) (node (node (node (node (node (lf 1097860) (lf 3440925) (lf 1097860) (lf 1097860)) (lf 1035927981531660455) (lf 954875284611965060) (lf 16040927463)) (node (node (lf 918828892453732493) (lf 3457381) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446957) (lf 7449747535) (lf 1135039063399366860)) (node (node (lf 1253401) (lf 117661435461708) (lf 1253401) (lf 1253401)) (lf 4362510377) (lf 9003002018649834291348) (lf 1135041811574325428)) (node (lf 18143888220177) (lf 7084401006900703232156) (lf 123710025162911) (lf 9408965512754617893054))) (node (node (node (lf 10134610055) (lf 3359023) (lf 10134610055) (lf 10134610055)) (lf 12483674283) (lf 127008023044231) (lf 57731273269289)) (node (node (lf 113811198828687) (lf 3228023) (lf 113811198828687) (lf 113811198828687)) (lf 106114751766697) (lf 8781650092566125265038) (lf 13503584176538181550126)) (node (node (lf 1286173) (lf 138552827478140) (lf 1286173) (lf 1286173)) (lf 138001394393267) (lf 66526426767385) (lf 135805189939383)) (node (lf 106113677910161) (lf 69823216672815) (lf 106390194929471084095537232) (lf 70926889525313))) (node (node (node (lf 92919001325703) (lf 3408193) (lf 92919001325703) (lf 92919001325703)) (lf 61027123585039) (lf 7969930299079227113608) (lf 136905372803301)) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387172460931489828) (lf 62127843385361) (lf 1974385)) (node (node (lf 8117414157133615890572) (lf 116560313237556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 136904298930329) (lf 17047716091)) (node (lf 29140078370853) (lf 105015642808479) (lf 9445746396616225063072) (lf 141304224751857))) (node (node (node (lf 24740957921293) (lf 3539277) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959233624260750) (lf 7315628109) (lf 68727060930605)) (node (node (lf 954862087250813060) (lf 117659019542568) (lf 954862087250813060) (lf 954862087250813060)) (lf 135802505322647) (lf 132505178546321) (lf 2007157)) (node (node (lf 8191075032088930599054) (lf 125358553743460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187757) (lf 139103053717709) (lf 9445872513900345000124)) (node (lf 1368103) (lf 1153027620231053472) (lf 15638241445) (lf 3547567)))) (node (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 1630279) (lf 16577847527)) (node (node (lf 43432789811215) (lf 3424615) (lf 43432789811215) (lf 43432789811215)) (lf 62125695639569) (lf 5302181903) (lf 1135037413527748780)) (node (node (lf 119307280490633) (lf 123159530471520) (lf 119307280490633) (lf 119307280490633)) (lf 8120606761) (lf 14564384919) (lf 66528440279095)) (node (lf 53328528777233) (lf 35738356244511) (lf 140202699579599) (lf 70927023841377))) (node (node (node (lf 13355901063) (lf 3473717) (lf 13355901063) (lf 13355901063)) (lf 90673421238059478307651596) (lf 1035945575462789254) (lf 66527500738633)) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607917) (lf 44535523123217) (lf 140203907735759)) (node (node (lf 1279055281669775372) (lf 116558434189336) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 105015911276715) (lf 123709622509721) (lf 2039929)) (node (lf 106113677893785) (lf 106115691405487) (lf 106390194929471083827036192) (lf 70926620958785))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122169870) (lf 8560262142083443753096) (lf 136904835899561)) (node (node (lf 86321931657349) (lf 3539327) (lf 86321931657349) (lf 86321931657349)) (lf 134702322458773) (lf 114912858284177) (lf 111225898279995991998988336)) (node (node (lf 1288081172622204942) (lf 116560715890746) (lf 1288081172622204942) (lf 1288081172622204942)) (lf 68723570860061) (lf 1810525) (lf 114852675792889672658419804)) (node (lf 99517413531813) (lf 9371810785588751483038) (lf 1876069) (lf 141304224686273))) (node (node (node (lf 86321394720901) (lf 3539279) (lf 86321394720901) (lf 86321394720901)) (lf 26941189365777) (lf 14027432133) (lf 59930162339885)) (node (node (lf 118208171548823) (lf 117659422195758) (lf 118208171548823) (lf 118208171548823)) (lf 1107986125593821334) (lf 1761493) (lf 139104933028069)) (node (node (lf 8191210140077751713934) (lf 138552693276796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 103916399665309) (lf 1135030266232471756) (lf 69826438225983)) (node (lf 56628540203047) (lf 178127595208773) (lf 16443547813) (lf 3408145)))) (node (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 127007486189767) (lf 15503777959)) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 100949364644900102929432590) (lf 62129856897071)) (node (node (lf 972865490711134356) (lf 136353670004856) (lf 972865490711134356) (lf 972865490711134356)) (lf 8120705049) (lf 16577650887) (lf 140204444672215)) (node (lf 53330676293657) (lf 35738356146207) (lf 1144037465621446862) (lf 70927023808577))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 22541666230281) (lf 22541666230281)) (lf 6936768500368374268044) (lf 57730333745161) (lf 66528037642281)) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030800529) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 86322065875085) (lf 116558836842526) (lf 86322065875085) (lf 86322065875085)) (lf 102816351084699) (lf 123709622493385) (lf 1153058410315284712)) (node (lf 123708011454621) (lf 106115691372703) (lf 141302345474257) (lf 141304359002337))) (node (node (node (lf 110512261111941) (lf 3408201) (lf 110512261111941) (lf 110512261111941)) (lf 131403519221927) (lf 1679437) (lf 136904835670185)) (node (node (lf 117108257235077) (lf 117657408929808) (lf 117108257235077) (lf 117108257235077)) (lf 1098977826827436180) (lf 123709085556937) (lf 141303419347121)) (node (node (lf 88521357615247) (lf 116561655414856) (lf 88521357615247) (lf 88521357615247)) (lf 35738221912093) (lf 68725718491165) (lf 139105067245789)) (node (lf 125906229469349) (lf 106115691323553) (lf 7315693605) (lf 141303956119745))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 13758931085) (lf 132507057823917)) (node (node (lf 100615985488007) (lf 117659959066678) (lf 100615985488007) (lf 100615985488007)) (lf 3691421721) (lf 16443449557) (lf 136905641205941)) (node (node (lf 35736342749213) (lf 126458199588966) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 1135028616360984732) (lf 141304358887615)) (node (lf 100616656707719) (lf 125908377215173) (lf 7449944167) (lf 3522833)))) (node (node (node (node (lf 9597689991) (lf 3391789) (lf 9597689991) (lf 9597689991)) (lf 32438747504683) (lf 127007083520135) (lf 62129454243913)) (node (node (lf 113811198713999) (lf 3457393) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 14027448463) (lf 69826438291535)) (node (node (lf 102815008792731) (lf 125358687944804) (lf 102815008792731) (lf 102815008792731)) (lf 1414197357364871227) (lf 1777753) (lf 136905775308983)) (node (lf 123705863954589) (lf 34638576082975) (lf 1144036915261587614) (lf 70926889590897))) (node (node (node (lf 1188972293469110281) (lf 3359035) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 8707709974640019669132) (lf 99135754527523827993837576) (lf 132506789404841)) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816619602099) (lf 53331750395921) (lf 1144046262788341934)) (node (node (lf 6936696433977169445004) (lf 116559776366636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227823600260169882) (lf 119311307448473) (lf 1153058410180968664)) (node (lf 123708011454609) (lf 140200686117023) (lf 8302034753247350751392) (lf 141304358969537))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 110512261243017) (lf 110512261243017)) (lf 7010555477762724118670) (lf 5436448781) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 117658214236188) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841239) (lf 123709085556881) (lf 8892402629997261095088)) (node (node (lf 122606352326799) (lf 116562058068046) (lf 122606352326799) (lf 122606352326799)) (lf 68723570810925) (lf 123709890928797) (lf 141304224653501)) (node (lf 125905692565637) (lf 141300197630113) (lf 107598678076773038304034852) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 819742003801809030) (lf 117660630155328) (lf 819742003801809030) (lf 819742003801809030)) (lf 8120705079) (lf 14832803989) (lf 139104664330421)) (node (node (lf 53328528793625) (lf 139652339122302) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 69825498701855) (lf 9445881521099734106302)) (node (lf 127005875364007) (lf 117111747289221) (lf 7986864231) (lf 3473689))))) (node (node (node (node (node (lf 9463472261) (lf 3473693) (lf 9463472261) (lf 9463472261)) (lf 1035923583082487942) (lf 1026932878649892996) (lf 16577798375)) (node (node (lf 918828892453707908) (lf 3506533) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672337) (lf 5436465167) (lf 1135039063399366828)) (node (node (lf 2214797321) (lf 116562058051662) (lf 2214797321) (lf 2214797321)) (lf 4362510361) (lf 14967054551) (lf 2023543)) (node (lf 35736342732825) (lf 9298023808194401632412) (lf 140202833862863) (lf 2105473))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1035945575865450695) (lf 66528037642341)) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (lf 97318390276241) (lf 1712209) (lf 140203907735783)) (node (node (lf 33537319477261) (lf 139652339105918) (lf 33537319477261) (lf 33537319477261)) (lf 103916399583387) (lf 1549304248956297240) (lf 1144050661371723990)) (node (lf 123705863954577) (lf 69823216672799) (lf 106389051217826615441096736) (lf 70926889394241))) (node (node (node (lf 110511187370119) (lf 3473729) (lf 110511187370119) (lf 110511187370119)) (lf 91276186993368266130636814) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 134702322573477) (lf 62128917192721) (lf 111225898279995991999184976)) (node (node (lf 1302559) (lf 117659824865332) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 136903761928345) (lf 16913490106)) (node (lf 55528357437477) (lf 140200551833775) (lf 843877) (lf 141304224751841))) (node (node (node (lf 42333143965709) (lf 3359055) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 6241755149) (lf 62129722466349)) (node (node (lf 954862087519248516) (lf 116559776350252) (lf 954862087519248516) (lf 954862087519248516)) (lf 855784546461073558) (lf 132506252353681) (lf 68727597867109)) (node (node (lf 8191210140627843104918) (lf 126458065371238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 121510330736797) (lf 9445872513899808129212)) (node (lf 30239724216359) (lf 1153027620096835744) (lf 16443613413) (lf 3178761)))) (node (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 56630151028807) (lf 16040911015)) (node (node (lf 43433863553039) (lf 3457383) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446929) (lf 7449862223) (lf 1957999)) (node (node (lf 119307817394313) (lf 125358553727076) (lf 119307817394313) (lf 119307817394313)) (lf 8120606745) (lf 14967038151) (lf 69826975162423)) (node (lf 53330676293661) (lf 35738356211759) (lf 122609976598687) (lf 70927023841345))) (node (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307602444) (lf 1035945575865442438) (lf 66527500738601)) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 1279072873855819788) (lf 117657945817112) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 105015911276699) (lf 136903762043081) (lf 8658034777)) (node (lf 123705863938201) (lf 106115691405471) (lf 106390194929469984315408416) (lf 70926084087873))) (node (node (node (lf 110510650499205) (lf 3162439) (lf 110510650499205) (lf 110510650499205)) (lf 91277957943850287122137102) (lf 647245) (lf 128108474212521)) (node (node (lf 99516339658901) (lf 14228177028) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 132506252353743) (lf 111225898279995991730552880)) (node (node (lf 1288081174635479071) (lf 117660227518522) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 35738221977645) (lf 68725987057741) (lf 114852675792889672658288700)) (node (lf 95119098552453) (lf 1581121) (lf 7315726437) (lf 141304224555201))) (node (node (node (lf 95117487743109) (lf 3178841) (lf 95117487743109) (lf 95117487743109)) (lf 62125695688749) (lf 14832771277) (lf 68726792233005)) (node (node (lf 100615582834823) (lf 116560313221172) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220062870) (lf 1753300) (lf 139104933028053)) (node (node (lf 1318945) (lf 139652204904574) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 1008927826794610844) (lf 115457138711704186097745982)) (node (lf 100617059377319) (lf 117111747322053) (lf 15369543845) (lf 3440913)))) (node (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 113812943986823) (lf 9076870068535266164902)) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 14027448519) (lf 69826572574799)) (node (node (lf 972861642219094152) (lf 138552693260412) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120508441) (lf 14430036119) (lf 140204444672183)) (node (lf 53330676293649) (lf 69823350956079) (lf 1008928926440472734) (lf 70927023743073))) (node (node (node (lf 40133852274697) (lf 3473719) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486564) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 82209907429028706310520840) (lf 3391869) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607889) (lf 62127843418185) (lf 131407143362735)) (node (node (lf 121508719763613) (lf 117658348470302) (lf 121508719763613) (lf 121508719763613)) (lf 138001260109995) (lf 136904298930389) (lf 1153058410315284696)) (node (lf 106113677861009) (lf 140200686117047) (lf 141302345474209) (lf 141304359002305))) (node (node (node (lf 92919001391241) (lf 3424585) (lf 92919001391241) (lf 92919001391241)) (lf 105015240155279) (lf 5436448837) (lf 9150666052579047833768)) (node (node (lf 117110136316053) (lf 116558434172952) (lf 117110136316053) (lf 117110136316053)) (lf 1098981675319459988) (lf 132505178579145) (lf 141303419117745)) (node (node (lf 105014166282391) (lf 117661167042632) (lf 105014166282391) (lf 105014166282391)) (lf 68723839311917) (lf 1567320846489067548) (lf 141304224719085)) (node (lf 125905424130181) (lf 141300197744817) (lf 7852564549) (lf 141303419248833))) (node (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622097) (lf 15906611405) (lf 139104396091597)) (node (node (lf 118208171532423) (lf 116560715874362) (lf 118208171532423) (lf 118208171532423)) (lf 8120623157) (lf 14564368533) (lf 136905641074869)) (node (node (lf 53328528793629) (lf 131955757727856) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 1826911) (lf 141304358756543)) (node (lf 127005875314855) (lf 117111478853765) (lf 7986815079) (lf 3375385)))) (node (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (lf 102816082665643) (lf 127008023109831) (lf 62129454243881)) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783057) (lf 16040845519) (lf 69826438291503)) (node (node (lf 10604478619) (lf 126458199572582) (lf 10604478619) (lf 10604478619)) (lf 1414197357230645290) (lf 66526963769417) (lf 140204310323415)) (node (lf 88521357598865) (lf 69823216705583) (lf 1843297) (lf 70926889590881))) (node (node (node (lf 84122371432583) (lf 3391803) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488437388) (lf 99135754527527676485877768) (lf 136904835915977)) (node (node (lf 97317584773263) (lf 3506557) (lf 97317584773263) (lf 97317584773263)) (lf 12215287987) (lf 62127843418129) (lf 1080995317645164718)) (node (node (lf 8117288054694580748428) (lf 117659287994412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 136903762026649) (lf 2056315)) (node (lf 8265006124671624773784) (lf 105015911309487) (lf 9445746397716005191840) (lf 141304358904033))) (node (node (node (lf 7379454317793767399558) (lf 3391821) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8781442908838841073806) (lf 6241755205) (lf 62129722662989)) (node (node (lf 117110136283269) (lf 116558836826142) (lf 117110136283269) (lf 117110136283269)) (lf 100617327796375) (lf 132505178579089) (lf 9445818464107209818288)) (node (node (lf 87421577519247) (lf 117661569695822) (lf 87421577519247) (lf 87421577519247)) (lf 68723570810909) (lf 139103322218701) (lf 141304224522429)) (node (lf 125906229436549) (lf 869299194305052832) (lf 15906709733) (lf 3449251))) (node (node (node (lf 774704907479523460) (lf 3514795) (lf 774704907479523460) (lf 774704907479523460)) (lf 26941055115281) (lf 1695823) (lf 139104127590573)) (node (node (lf 963857191877664902) (lf 116561655398472) (lf 963857191877664902) (lf 963857191877664902)) (lf 3691323417) (lf 16443416773) (lf 134705544077493)) (node (lf 35736342749201) (lf 103915996946589) (lf 69825364353055) (lf 9445881521099733975230)) (node (lf 127005338427527) (lf 125907840311429) (lf 7449927751) (lf 3522841))))) (node (node (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 1026937276696404100) (lf 15638257863)) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 6375989319) (lf 1080994217999302828)) (node (node (lf 1261056276323049480) (lf 117661569679438) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 8120705077) (lf 14564384967) (lf 69827109511271)) (node (lf 53328528777241) (lf 1564735) (lf 123710025097375) (lf 70927023841401))) (node (node (node (lf 13355835527) (lf 3506479) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307651620) (lf 963883583378350214) (lf 62129454227529)) (node (node (lf 927837190414786694) (lf 3277175) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 53331750412361) (lf 132507192058063)) (node (node (lf 51129505521677) (lf 116557897318416) (lf 51129505521677) (lf 51129505521677)) (lf 138001394393259) (lf 123709622509769) (lf 1144050661371592886)) (node (lf 123708011454623) (lf 69823216607263) (lf 106390194929471084095537184) (lf 70926621089889))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (lf 91277957943850287122169894) (lf 8560262138234951729288) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 3473791) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 134702322573461) (lf 123709085573321) (lf 111225898279995991999184944)) (node (node (lf 52231030431759) (lf 116560447455286) (lf 52231030431759) (lf 52231030431759)) (lf 33539064504349) (lf 9150593986187843141784) (lf 17047707834)) (node (lf 55528894308389) (lf 140200551833759) (lf 1892581) (lf 141304224751809))) (node (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (lf 26941189365801) (lf 7315496973) (lf 68726792429645)) (node (node (lf 87421443301511) (lf 117659287978028) (lf 87421443301511) (lf 87421443301511)) (lf 1107989974220161190) (lf 8855446076609906933904) (lf 66528306044981)) (node (node (lf 8191210140627843104910) (lf 131955623510128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472891) (lf 139103053717661) (lf 9335178535360133824700)) (node (lf 56628003282983) (lf 1613893) (lf 15906676901) (lf 3260681)))) (node (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 179227241070663) (lf 16577781959)) (node (node (lf 43433863667727) (lf 3506535) (lf 43433863667727) (lf 43433863667727)) (lf 97318524526761) (lf 6375989263) (lf 69826572574823)) (node (node (lf 720660063086346376) (lf 126458065354854) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362412057) (lf 16577716439) (lf 1684415537855905846)) (node (lf 35736342700049) (lf 35738356211743) (lf 140202699579551) (lf 70927023808625))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 130304812916909) (lf 1646665) (lf 57731139051561)) (node (node (lf 26939175837705) (lf 3539321) (lf 26939175837705) (lf 26939175837705)) (lf 106114751733905) (lf 53331750412305) (lf 132507191861423)) (node (node (lf 1279072875734892573) (lf 116558702624796) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 138001528610995) (lf 119311441666201) (lf 113643749955258445950943320)) (node (lf 106113677893777) (lf 140200686117051) (lf 141302345490641) (lf 141304359002361))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (lf 131403519221931) (lf 1695949) (lf 136905372803241)) (node (node (lf 117108525703317) (lf 14362394756) (lf 117108525703317) (lf 117108525703317)) (lf 1098981675319574692) (lf 123709085573265) (lf 111225898279994892218925104)) (node (node (lf 10551960982613844549646) (lf 116561118543936) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 35738221977629) (lf 53332555702301) (lf 114852675792889672121417788)) (node (lf 125905692598437) (lf 4362575921) (lf 7047258181) (lf 141303956250849))) (node (node (node (lf 112709673787525) (lf 3211609) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 15906513101) (lf 139104396091621)) (node (node (lf 118207768879239) (lf 117659824848948) (lf 118207768879239) (lf 118207768879239)) (lf 4362526773) (lf 14832836821) (lf 139104933028021)) (node (node (lf 18144022470681) (lf 123159664705632) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021021) (lf 1135030266232471708) (lf 115457138711701987074490430)) (node (lf 96218610196615) (lf 125907840344261) (lf 9003074085041038983332) (lf 3457297)))) (node (node (node (node (lf 13221798021) (lf 3375401) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 127008023060679) (lf 1908841)) (node (node (lf 96217938927759) (lf 3408241) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 14966989007) (lf 69826572574767)) (node (node (lf 972865490711134344) (lf 139652204888190) (lf 972865490711134344) (lf 972865490711134344)) (lf 67624059232299) (lf 16577650839) (lf 136905775440087)) (node (lf 88521357631641) (lf 69823350956063) (lf 1144037465621446814) (lf 70927023743041))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 40134926016521) (lf 40134926016521)) (lf 8707655931444491223180) (lf 99135164195684672269221896) (lf 136905372803303)) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855301943827497320592) (lf 44535388905489) (lf 140203773255855)) (node (node (lf 121508719730837) (lf 116559507931176) (lf 121508719730837) (lf 121508719730837)) (lf 138001260109979) (lf 123709622493337) (lf 1121531563521933528)) (node (lf 123705863905425) (lf 106115691307167) (lf 141302345375905) (lf 141304358969585))) (node (node (node (lf 110511187435657) (lf 3457353) (lf 110511187435657) (lf 110511187435657)) (lf 131403519221903) (lf 6241787981) (lf 9150666052578913616040)) (node (node (lf 99516339626117) (lf 117657945800728) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 114912724066449) (lf 9445818464107210014928)) (node (node (lf 122606352326807) (lf 116561923850316) (lf 122606352326807) (lf 122606352326807)) (lf 68723839311901) (lf 123709890928845) (lf 141304224719069)) (node (lf 99517413499013) (lf 106115557105825) (lf 7852564517) (lf 9482770506747171700928))) (node (node (node (lf 112710479093893) (lf 3440993) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 14832738445) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 117660227502138) (lf 118209782210711) (lf 118209782210711)) (lf 4362526761) (lf 14832804037) (lf 139104664461525)) (node (node (lf 18144022437905) (lf 136353804238968) (lf 18144022437905) (lf 18144022437905)) (lf 106115557073053) (lf 69825498701903) (lf 140204578824383)) (node (lf 127004935774343) (lf 125907571875973) (lf 7047274567) (lf 3408153)))) (node (node (node (node (lf 11208302727) (lf 3506477) (lf 11208302727) (lf 11208302727)) (lf 11678351531) (lf 118211393151111) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 3506545) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607919) (lf 14966972559) (lf 61029808201775)) (node (node (lf 12483526811) (lf 131955757711472) (lf 12483526811) (lf 12483526811)) (lf 1414197357364863018) (lf 53332287234073) (lf 140204310323383)) (node (lf 106113677910169) (lf 69823216705567) (lf 53332690051161) (lf 70926889590849))) (node (node (node (lf 92918464454791) (lf 3506491) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 99135754527527676485861384) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12483723443) (lf 62128917192777) (lf 1144046262788145326)) (node (node (lf 8117414157133615939732) (lf 116559910584366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 136904298930377) (lf 69827377979451)) (node (lf 8265006124671624773776) (lf 105015911309471) (lf 9445746397716005126304) (lf 141304358904001))) (node (node (node (lf 7379454317793767399556) (lf 3457357) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8781505959783715651726) (lf 7315497029) (lf 62129722662957)) (node (node (lf 810733705035423876) (lf 117658348453918) (lf 810733705035423876) (lf 810733705035423876)) (lf 135801968418983) (lf 132506252353737) (lf 9445818464106941382832)) (node (node (lf 122606218076311) (lf 14363033734) (lf 122606218076311) (lf 122606218076311)) (lf 68723570745373) (lf 123709890863261) (lf 9445872513900345131228)) (node (lf 1026915284316102788) (lf 1153027620231151792) (lf 16443580645) (lf 3482023))) (node (node (node (lf 918820095555379332) (lf 3539297) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672361) (lf 5436465223) (lf 130307497500845)) (node (node (lf 963870386419859607) (lf 117661167026248) (lf 963870386419859607) (lf 963870386419859607)) (lf 8120623145) (lf 14295802005) (lf 1135043461982748884)) (node (lf 53328528793617) (lf 139100905971885) (lf 123710025162959) (lf 9445881521099197104318)) (node (lf 127005875298439) (lf 125908377182341) (lf 7986798663) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p34911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215e44e8856969303cc5024b478cf208f25a2c3b701460982328c65100a6112a5a1c6e50e5d2d062e0846d0b792cfe2e184970b792cf63cb86950d992cee13c80890171173e21e85cf086d03160628005018d2ce60258002966f1ba44404b3580d60302149c07305252cce216844096630144597c04500052cb623487eb116e217250ac8b50ea10a4e04982930185220636785db1102225a40cca1510312cae21c8b2990aa1b32593c82504992c964d48896964703b408b4b218f8216142e04a1b895a1a44444445988b21b32460ca1b11812c7e3ea85c2910322dc44048b5956e22d258ec7d30e692c6e45b88b49633286c4324b178d9e2c5653485a89627053c588c9e50171231626984c708a120ce41988ab1189222630086cd1436222240bc601102e230c44449af839a085a19cc9af0175093e1278338961f26844204b0d8996135c2284b0b899e136c2284b09821e13d408b4b07876e0982582c4f108892c0e2ad85ba95bf068c56f4b018396085a57fc1a5018d2bf63dd873a95f7299c3664af981da206a57bc3a9057d2bd603889d295e70ad426e80c895e301cc15489d29457024c14e8a2b08e2031a577c29703de0852576c46b088d2bae389851895d31bcc39d4ae780e20302572c073054a030a571ca2f15c51fe615982148fbb1f743fc4ae389921122570c4cb089120061c382608fb71f6c4004adf856a1344063432b86560b0256ec0f914b52b6e37a873695b326ac05b4ad7854e084256ac013042d2b4e06080c9054202aa568c6ed0a052b3e0788114957b2af40964acd8c12083240dc3b105d908a640d8228959722042ed4ac98d5e1b7a563c7c7158b1bac39d4ac38e321852560c5c70e052a9e15781b5154e085a55fc7c90d152af640489c50b592aee0a5880b8b56195e40588c310e5195632b85c70ca92ae619982c09037206c55bc8b7112d2ad60658572956703c428c4ab18faa1702557c4cb08852ab64fe88949063230c4184a2f8c7228ba555c3a905760b9a554c38707c12a9e0078a24954b06bc5124aa185362a823f0c7e110252a8e0638471017d2a860f78210915f1f8c4574a9f812a0abc0dd84cf018d2a76298853d09d92a6e222844b0a0e10b2403c7e1100d2a6615986e0952f01bc0db84db01912a560f6820c9527032c00c4a9186f6050a547c6410c9a1722546c06f1517136c544c1bb150f0abc06447f18fe221f444f4a8590461ffa541c80f150322ac4194a7f899e06ec04d80c694fb255c275895894f71f843f84a7985aa0b4c53bc361058122c645086cc909b22c44264a2780d62892122ca27048929d64fe87f4892b111c24a844a94e718fc32585c894e3192c10b4a6f8c9a1112536c09b018529ae2d686cf14d321e4533c89d113529960fa863f0425298e157820c94c3026c35a84a294bf28dc22486410b91297631e86490b91296e04981f9005d20963ef88249047230c4114a59876a0bb2465c7e31195295e0da811694ab10840ff802e94a706d44ff4a518372045a527c375149b1ed41ef4a4b836a043a400c801025929261da8780948f01b400c4a4586c6088a521c5270a6613b2520c21d04bd28fe37782d4947b1e9c3674a3b8a5e14ec2764a398fc62022450c7e3114128ce5198442946f110c2f08448946b0dc416a4a33889217842044a318886112c303842c945f19142e44a2d93521fda4dac419136928ae049829d017d28a6295853709d9289e412889d102121ee43e887a915322ac4544a25817e126c0644a238232142c0874a21836e045a50fc3fd003128764118a1b9186225250cc905089e240250bc43f0d9e215642a8a1591562262509c93300022372508c1b109b6170a507c5890b79283631d86470b91282e31b86430b91282626a83ef0889281e1588214940b0ecc1764a038c82111422484f1081128063e085810b790dbe37e81d305a904f60a1813d06de04824ffc531022d27f6461880a93f714d429484ec93f314b429c84ec93ef0e840a849f5827a050c1b2812093e71c4431e873893e3192c4f7c6f30e6d27b6235840893d707cc17649e98172124c3f488c310c9279e031814b0162279640588c30fd1278e37a87d30a6a1cd24f0c4db0aae14d42e149df8366050a4eec041009a000a4edc5570a66140a4ecc5ab136602e24ebc53b00a2112a4eac1d1009600624e9c0c9003603124e8c289130126463408990939f0a0405d822d0fd6273645b881a939707d410a49c983ea084a4e3c1f104211d8e1ba87cb0ec5216643e8858938b1f8c43f49c38f621b5a4e0c31311a926fe18888e08fdf22743f749bd900222dc43a49bb8c761aa414d86da844f09a411383d1103622dc42149b986ea1f2c3b449b7808e11124dac52f088526ce3f7889d10f1169e2d384810b5926c605c8439135f215445587ec935b22ac40c49ab8fd626a645b8800933b0d4c4ce49a7862624aa4d2c99b0b59268e188894e9077230c41d49a19186230240ec7df1039267e108860d0db526760c48063045a04ac40e889d1009266e3fc88ab10ed26661888936932f22ac42a499583a20b524c9c6e10c061b724c8c07903ae0dfc11e498f8d0208f24c6c31511a9262e42b889d0ff5262612e8261075608824c3c47d08a12616275800300f224ea4c1c28313031b3c24186c6844f0d0410d822692ff09dc4bec6990d99) (ReplayFast.packedGroup 6 0x32ae0038caa98f70a3c63d4a6b897229aa5c6c4b917192c662588b18968314ac5a04b8980022e2260bc713182d2ed631d8bb496e309dc5b84a038b8e280a508c1b114212eae31d8baa944301545104aa780aa2a9a4cec281133932ce1518cb2994b00f46524c8985223222616c4d918592fb60778bec979706a45e54c2381e2308a5f2c19f17c92e1e0cf8b8696ab131c5aa4bc18c762f0256fc09915bd29fe14e8a7e9413191450449b5808a26d254fc03f153d2a360258a8c93b70fb44ed49d787ea275a665c0010b8e0fdc2168446999303bc6614cc7944614bc66180150a2a110a124c21b049133161db8160998714bc08b49b3936616b2660c50b0a2a111a65fc5c9141a32f60fb821499771f4439d4ad595aa288a65cc2a3039e085a65bccb70d892ade10685e30429217623486cf156e217265bc89f10b210fa65ac37700f608f25b1cb63154532ce0e58371047932c62a5847a995f0bb4656caf705d5314e1588a0d140e1f5410b86df0dc218346294cab8002004c00a8213088e184c21648839106176a566cacd042d2b0651180d10026000429889ff14e6319428b821704261cdc39c8297040e1f1c5604ca988a2327c2764aa9867a2aa2653c1fd005d32960768a5a937b26f40964ca38a56045a650c089016d327e2978c5c993b01bc5794c9b89b601bc0644c998faa30c264bc6610d9d32561b980d70285324e3e886de99230a5c647c1f104292a5614b8a94991b1fc405d495b8a4e256a645c065017532261b1821d0465321e5478c62990b0eec0b34c838cb61b3a640c58301ea2e1250eca1d049931fe0fd861498fb262c21e4c7b842a085c0f781cd000531e60ff871905d931de3e1870298eb117c3674c738f6e1ca2638c21318df00a408a4c6d8002171c1fb8a9a9713171c20d8b8898d707445324c698c92111a5d4c5c908122ea2633c09702d13196078811698c7149c2698c4e98bb28bc62e4c6180f6050a62fc1d301c9317626a8c4e98b7034408a4c5994e61c6c4f887370b92315453280f903a2000a62bc1f3005d315637985c914ca0b145d74be3854e2f8a629c5e70b9131460ea85ee989f112c22483f10832000a626c6050b91312e1bd85690285312637585ee907b22dc41e4c478d0211ea508c55f1422311628285be98870aec1744c4181d6067c60f4b418372044c2888b40987f150c2dc4c3d81d63062522c237148a08f261dc6f314f130e62c181a701ee304261bc3c305d930d61dc877e986702e422d80b0986328343704c2f8b06069c2e048bf909222fa616c55d0cea11ea588cb11029530ae2ae8c298cf611ea613c5c1179e16f2612c7d10dc1204e409887d1191308e3908bf697630a8c5d84c038fa2282c39c4a018a5606e43e0858118062802610c1ab019a044a60fc58f183b0eec0b44c1b8d7e185260cc9fb0b06146260bc58113f6146260aca0d18270ac41074c11876605a2607c7d50b7d30361b88238981707643398a0b18131bcc2f74c0787620982602c6450881300e23685c0980327ec39c4bff8a5a1ce25fbc52b17ed2ff61b981b307b92fee3a0876097f3149c5fbc5810a312fd60238053000520a6455882897e7076c00c4bf1900e22f25f7c12f137a16a25f6c52f083214625f5c60b0b912fa633086c497cf150c2de4be5876603a40b24be3941a2f2410a81cf039a17240fb800297c309e434b86cc97bf0ec41d4822297bb1c5c211851897b712dc1f48b2d965a02ea5ecc7cf14161b8242dc67d10b52f5e3d6819517ab1b3c23380ba965f13b4297844108920fc45974bd38f6e1ab436c4bd186ea0b525e7c46d08a12f364d580ba97970124065811097932834153821694bf21f4409814892b7011c269841914bd2416482800112b528e63dc878090ff21fc51c812e9737095422780bd17352f1e3ef880486730ce421e4bc58dfa17ba235c47108d6006254cc4dd15312f0e2578195016d2f0614d86a9177f1b6423786de977b1a2c36b4bbb842a2ee6004820e976f1c6439c4bb58566085430686de97670acc36f4bb18396083a5d7c71903ea0baa5d6c7a516f12eae0fb8ba69753106c2234ba780aa1fe25cfc423173d2e96297805102292e8e28284a2974322dc42e8468973f1c8c0ff8614973b1c5c5ca4b9b82b202a25ccc71b0e712e5e38d8b958a621ce25aac09f082a2d525c9c09901891dee3df877a9723065c44d4b8f83de027413049b3936602ea0a7c181029e16aa5c6c873112a168c23186c49717026c0624b898812111258cc08d04f2124c58c86cc970f039c5c2c3b7013a05a2460c76f11821b1a5c1c49908a1115621d845508792e0634e876e94d719842a68a6a96ff29a42d64b29965210f25bec35507a12dee074810e96f315343338b5f0b592dde1528b009137033408747df8fbe226c3674b6d85322db25bac4d5099211421a0c2b3042d089e1a0822696e701b40614b718d3225fc5b7c5cd0d952db604b80be96d702344f44b39807e2ce25b4c54f0b592d9e26884dd08a12d96021804f00052d8e012800296c306d4512485b86f208f23f1c7e310b5220e44e888296bf21e442fc4690fbe217a0a7c657029d2d760e8821696b7133426c845096b3262c21f4b5786ea0f925aac58709452d4e051816896a3197c4c14b4f83760abc0634b4d86ee0f925a5c023003a031a54bc049152d)) (q (ReplayFast.packedGroup 6 0x385e2ae8e0c9c2b155c1fc847a9c2700f407781169c230fec2ab847a9c1f0fec27649c78532271a706c9fb0f8a170a705c7b10dbd11fe1fa8413088910ee23f843a9c13073403a801886cb0d9408d80770275381e130826305220882702c55913f616e2701c0d113a938065768dfd08a137fe209871713f237f628c8497089137ee4b184eb12e1028e05183b702d137e664881f1177137de33386e5110d37962ab84db09d637926fac859110937ce4fc87bb0e2a192439c4df18a6e1bc43e985030bc21cea6f7c53d197537b6275864913f22cca6edc03d1bb535e62b28d789bd7215c21e4de993fa21426f3c73b0c0a1cd26f2c03d0a6e170c2dd87c11bc7166c0738b0893c306ec3e989e0984b137415a86711849264e33a87cb132537861dc86b304c1377e1d980f318f137764c5810699cf13746734d0b89ba342a6edcaa31bb3008c584461393f208543098611088e13f439b4cbd855e29cc0018b3919792d665ac81069baf07cc5a44dd589a63652642c5891909283e3e08a0e988b0fcc6224dd381d20582694c61d1a5137460dc8d8c966736545994dcf81d2044a6e6c6fd01aa28d60ec8a349b97074c1b78dab0bde0dd43444dc9856228345df4dc794e61c4439c4dc581aa04526e1c62f087d37061bb89de9b7f156c4ef4d618aa635826dec54f10b936b61dc8dac9b771cec39c84fd0c1e11026dcc3b904c136de2b18d549b0729cc6c14cbb8de2190c65d4db583722c7e2ab8b1e98c3033c6304db38f0a1b126d8c0431ae936be3ce8b789b5b1ab412f4dab839628d2483c90509d6241a6d4c0ed0229369e33f847a9b4b1bb43b447f9941a1fe26d1c6fb0a0535965058d649b43177423d4d9987da36626cfc3810ed13676190811e963f136458f4d9b8b72069c2cd4d9989aa28bc6ca4d9187da14ec02280cf0356364408885df0056365e29d8045088d365622580210881364e1fc86f10a7a36462b280cf0a0531861bb8c609b1f14f406781ab1b1b044c00e81189b171c6439b4d898a6e06b46c3c0cf023136161dd85890efe0f841b2837b0e89360e4fd87d31b031bc439d4d7f8cfe0a8c0e78cb49afb190420d845107da111a69ec67f1a7935ee1c7814c9af30dcc0a14d778dea1cea6bac2b1197d35ce3e882b1177e182c6b8c7391adf13cc3994d6d83e6084a6b5c7d315d135a602182149acf27ec6b2c7cf0e75358e59c8a0d039e030c012821088b311643634afb95f620126b0c6610f3621726adc52b0fa6356c2e04d5f819a335a6aecc271ab7143c6a74d598f121b2a6abc1cf1a6135561bc87689933136464c4d538e3614626a8c9fb0fa61c6c6a7c7391a9b177c39a4c99856219c464c4d4b8de61c6c4fd864b0e6d35261588c309a8b03bc6a24d47875a047a6a2c03d1999350e1f784d313693506021811695e3136c0dd8af089c30fbc2704cdb8faa13640dd8ba108ee336a69fc6cf0be61b2a69ec1cf0bdd34ee45d87509a73045c08a81ab01c934de1588d3098d314c420c83ef008a31a269ac335044534ce20c83ef09ae19344db4855887e21543644d31842e007c1074b57836a1f2c5ab4d2f833a02440b44389828a02a2113c389044d34b601e81b5018d34ae0448271017134a60f3820a984b190c6124d278cca1b2268bc6490a2e345c6604c5f80aa0acc2988c5f042e145c2f587369a4b074c37c8d238cde17ba690c0670cca2cb268fc7ef14ce2272451c6eb114534760e78bc89a3719943674d199982045268bc5e90e6d34561b882329a271c6c4f84d11839e216a687c3ef09ae26d2686c03d036a28aa683c37b1a0d317e32182b3042e317c08a4d0b856a19c42e38a0d007e2a6436d87bf15de1b02684c41913ba2822683c5690ed134160e98c089a070dec3b44d018e66142439d48b78c7a22da67fc1b7000613b4077852b19dd33f601f829299f71e6c3a54cf98cf20aac4c94cf783761f4c2e1489b8352226a67ac1f70c7600fc5034cf393ba3392673ccdb056a11e46734cf181de06dc677c03d022d33b63ea81bb056a336c23c899299d727ec66c4bf197e21d42674c0910b31339e31b8c24963b14ac38b8b1c99cb27e431e8aec99c703bc01e8a5299c30dec1b98702960f02745834cdf813a00ba66ec1f7005d336e26e82b513a533663e987389423136c5084cd78a62044a0adc1f701de108c021802f0e2e14c45398bdd042a185408b825702b602f40544cd58356288a576caed189d334e5398b9c99a314c439a4ccf81de28822d9c7610b661d9a622ca8f00b6111a5ebc0471155137e26f8a2f0881176e2ed88210459138629384e113ba10642214437887e17dc21b4ba1988a170a271ca2f09c61112565c0670cd62e82461c195050e02ea45bc9f9088122ce0488c1e915727e43298446914b11a443448a38f861cea44ec28d17ad224e0758162911f14242898446911b14ac632488b876a160443ec7210f011f9e44987e690e32294451484b9166212a424c8b310e1176e42485da90cb212443248639092218a249c87d092511a643e84688c0322743004867913a219a435c8ab10d5221e45b8aca90c3230c4304601911a1802442c88f0c0121ae44586008bb7221c2ed4869910a176a249c8690925219e433849290cb21ac249486190ca124a234c86108d1218e4318468999b06e46514ba980022ea24f3c17113cd) (ReplayFast.packedGroup 6 0x17e479c8a33092a234425284c716ea0f9c2f6890b12221e9c18082f505f6084c10b88d511da23e401482650546308447288d900ce19946de45a18b8a24342768003083e1684489861912222dd451b85f9947617d618088d48b4317144868a8f089e24042768003083e2f5c29685ed0bd23ce451988d1094a126c2638b75121624442d089170e261cda2d0ca8f0bea17e42968f5b1072232c41b8807106a299c2d088e903de366a2d0c7950bf217cc2fa85c5121a0e8c13c8b810d9615ec330846708c63a8450989150b4203d475c812d11f2236417c82ef11aa2e444764f5b85b2084c39b81ef0e2623a41d189169d6f03e462b4ea18cc219942338463122a239475c8eb711f2245c0ca85ad10f221dc3f78a811d4202dc474839501120b645098e9711e13d6600184a5095212c447e88d10832277451b4f5789d63d5649b800111c13d4e3ea84cd0b813d4631b87170c293d1e3578f469cfb16340cf8e7c9e9f07f45834f4d895600dc21e4f4b806a148c21e4b73854a2dca7a4c09509962774251860317113d1e14f87d51cc1354e2948d5298f729cc63d4f459202255e00089569e8718a432f86c896df2dbc3664f418e66179473b4f3f9672315a6cdca8f008e084a522c1cd0546291258fc7d5141627ec39c89fb089e1f5430587110e2e1b5c27684751b362c7a716c9dd099614b47164ae193ba2b8279ec6950f1e1b3279dc7970d2a2dbc59e49d796ea275a0a7c799072e053a658c6cd0d9e123432c8cb10b4533ce20b8cf29e73113c2658a329e6f15fc29585c09e6b28ec02884469e67171c3028bbf0d161b62626ce61189a1b7a36ecb670db93cc62bf89fb0362133c2e04f2f8e261e02796c015000e110a795c9f90c92125258bc69b0aee218219ac18d0f5a2c5a02fc335065e098a02ec05f00020172794c0011bf5306638b8c189e4f0ee43c04f25819a065c0894f23877a0b92535c7a114d53b0e1b98ec29e43290c78fc4410016112278ec1fb078639a278dc37105560f9278cc54f00ca26ca78bc0e90766044c1f084f30f961bfa78ac37103ae0b521b2c19906c93c4e3528ee89e230cb41604f0f81d2281273dc1ab1cf53c363e98f0b8ab606cc2e14a918ace2a42784c5591e0532b66568c789e0f07fc38f80ed14b13c1603a8dc09e07034c780c5370a053bfe2e38b9d1dfb1cdc77dc7c70e053be61fa84469def21e42d64edd896e019c05d4e258c063b72410c2a303962b3240fc81f104221ec4508e251d9d3bd60688a229de703dc61b4ab984762ae40a04ef183a2013c4e44eef8af6053a776c7d11ae11b4639986d10c293bae0dc8e189d0b12ec7424ee98ef21e041d787449dcf0734151804f15992ee65dc89ca9bf30a5c6fc4c15854607341074a07940e002460a4ee5833e2c22771c29704c13b86539871719d530760d3858918393b7e03180b69dbb0a5c0fb89cb076218144f5802304c13b6e050802e9db3039c04f802e9daf068470c4ed58df60b52769c19716f539a60788e689da31574068853707f6368a767c51d0b55337e0738cde9d9b107439186149d971fbc42b8e1d017535fe0f8861493bf157c03b89de90b7113c03c8d7f09ce216c2b7847a9d93013c7044ec59d8a045a763c9ff1d8b001c0894ec38332050a760c64b1d721f1c2848732999712546654ebf87ee014400c4ebd8aba19ec72dc3751cb53aee0dc80ef0a563502562c7c515893ae63258ac69d6f1c4c3d7873096331a6458c49d9811615e44ec4eb589d2128a759c5790b5532860bf8ca09d631c4c4f84eaf832200cc05c481b83f2206a5e2c1d317893ab614d8e6c9d570a9c6ab4ea98b0614ac2dd4ea78c8a3a7a752c7991d4715dc2d541cf8c96073c1518d309d43073c1478d309d3f0fbc6ea4e9d8fa61cea1d5c29107553a6e4fc8494999301146644e998ed21d9c3da87469d2f03cc62b4e95891e02da749c0cd1d230e0416a4e8f8c9617ba746c64d09293a2e28b811486d30da416043298efe047c19483e09d1300dc05d4c498c863122743c79b0d9d3a162a685ac9d0721dc3f681911c5202ea740c55b0a0539fe2a885a89cfb03ac0514e7b86ee050a73cc66f0f9639da5c1c6e117061b6273bc6e109321b6273ac5770f2216aa739c673047939c60ed806d10b539be34485ee9483031c0d4808487570eac5204e6d83de2ada735c3b11cd31c8c1764b6d83462db2733c6f50a0539961b882209cc707ec6034e618dba177436f4d479a8e05a272fca8110ed39760ec8e58947b18c451e4e5b8df21da2649c2b51925396615d8369059d395e2c584a29cab107c2514a358dfa28d2729c3bb0f012bfe0488afe994706dc6514e518c2e1852727c6b109453936278844894ab03b452a4e4b93f227ca5c9c1a3172539262c285be9c8f27ec6b24e458c86302250fc06f143d390e11d811b044538162c28e049c83064c2d64e3f81b2006271ec1dd0df217ba71dc6f905a930260ee8c089c7306d402480c8933f073433c899e9c6f03ac2988bca959f14c45674e3593ae14ec1fa8607088538ce30187809c6307ec40d4e2f856a264a716c63d089138ae04982a10185246e48684eb123538a622d84650b59389e21180f5005d389624686cc9c4707cc55b4c2b87fa30aa710c7cd0ac216fa70fc4a90d321b2270ec45b08c210fa70dc6791c21386629b80d30231))) (q (q (ReplayFast.packedGroup 6 0x27140a584850b5539ae00184ed084600bc0188bdd0a36041c3fa89fd1ec2310c1c38c7911e135662bd814c988715e47b0814b071e0e841d2808b11f223a448b88d1053a37821a2c003084603e439185190b0623742ba85c718f20e1c0a8881114ce310c47c81790689310e001842301f21c8c28c8581122e07fc2e3890d0fa639ac39c873511d2282c37786a11222245425482730cb63562606c58f0a312c9e2b481408fb7017401740b18a22143c28280b11a72295c5288117184223440b6819f11b22c9c3ed88f50752310a593c5050a2202c408b819f11ba05b452b88d10006143c2ba858b14b23c1c48281e303e607e4487808b11c223a434f814b1eba09c44f3cb2710211f6e46e890b0aea245c2cc839f089e0534480880d00ca153c3ed40b18006144428785050aea00c400f8043007a29641768af916920bac47088d1122e0e1c1d48bdf11d22374138808902a20afc4088c210fde23640b889e71eda02c461988e5122201844808679055630327aec38707360e841c988f511e223e452c82e90576007c69c41e589da162c482869904e6204441285110a1e09340f181e703ca243c47885c714b20d1447c4af791ba13b4288850502da2bdc2c08f5c95ef05b446e84ed0a22143c28285751eea113c4838af71f02045a7c1c40d11f93e0600f803d11a205f40b888f911b22be47bfcc2111e23df617888ec95ef245c34a816d09da23a4139808f074e05444088825049a078c0f381e5121e23c408b803d11a205f40b888f911b239a41758c2115ed3dd60b684ed0a221414228857f1ebb242c0bf8cef11a1317627685810b1631742284ca591ba13b4288850f0a1a14142ba8917150632940a6881114ce3db4017849f012624142cc845111a23d7414584b11e7a244c59e88f9037227fa7b6c7ef09da00c401e804511a223f414584c30c6a02e40458905089e15fc480890b0f2a2f52652c397074a23e457c88f097ab1fbc5338bd49507078c0fe81f9121e23c438683a505b22a0c0a64c5d91ba242c2278f790b32329448886ad18ba23445b38d0d007a0a8471588f908f23db436d4c5d889e241c27685050aea12bc045814b10221fbc7ba80b9006200dc62e88fc9eeb13b4287850504ca09f414388e511f219e460187bf1eea1b62652cf79089e241c276850d0a0a15d42568ca511a20a2c045814b10221fbc05c8031006e23f45768a5d1eeb3dd44894f79830205fc7bc4ca59a1a32947bdc8f91eef0bdc4784f75889e000c288850f0a1a14142ba89071eea23f45178a8f008a24444708f770296021c045808f005e234447481fd1a1e17227bbc44f120e12b43d380030c2e2044533897d11d23ddc144828b1ef323e468688d09eef185c3d384ad1022299c00186cd0d223ddc4874a4d86fe0a441dc8a4c9eef0c4417f88f91e0e23c24bec27312f93dd63958575089e241c21784a71eea238432a8f6d05fe23e44788f0714b2243c00f81f9081a295c47488d1011e1a7c138803713d13dd62278907094e1474506804312221e9c2d5887313fa052c043808f005e07bc4744f738116023c4688d0d11d13dc615a86dc9edf0ee41ef4f6d9416244c50689be9ed7160c2c088dd113b0e5c48b43458b920d147b64775913a244450589130f561e4c3ba489d8f5a1e5c3bacf6b12150d16304861713fa210440885110a1e1414187831105ee0c0c46a891311e223b47348a0b14ba0bac48888fd05760a2447a834507a21e143d187350dde24521a2ca670fde14442878505068a0d0c48a88d90dde3c940668735022604543ba87c5035200c4485859911a212fc227889d12013db62e489fd10821444287850d0a0a3db418882f70606244c47888ed0e721cdc0ff82eb0dde1e1415d891507a20d1447a4f6d84de0a24474891103fa1aa430a4f69889e09942e3867117b2244c18888e1141a30c436d87bd0d8207bc55b82650ce22f64489831111c2010c59c88d511a2099414088e50cf22f647b14cfd80063da4146828904ee0a0c46888e111d233f44724f6b8b02245a7b4c0031eba113c483831312260c3c17c88e111e2256c539871b11fa1ce425487b9167a245a7b3c003089e241c3f08f611ecb0e1c1c9838f072e23a4478891701f21c840fc82ec9ec70c4c4894f61829a123c0a44f5f8b0603d428c4f5d8c2e3d6c47e895b1d3e2384314890c9eb7189c30d88369d83171c48749d38b021134480847d184e1e143dc87bd0f821ecc489891111f224544e985c9121a1c7421186250cb614644c0801d004609941468aa311a1274e22689010b8e3d6448786910c321b14366866304ca0a3447288d100e62c2c4e94c239846245c760879711f13b0627685c5121a000c077852b03721e1479b8b3f1846245c3c787891226245456386eb1aa2158408985e30bba03941ba85b3859e0f842d9832f0581308e276800301de107c6118c1711e23ad617f89129d431b0c34686910d262414474844f01423ad26dec1b716163cda575c58b15d5345e5ad84a29073113c4834837921e171c48645f98dd63b022d0c5c5121a113c2768003083e2a3c2d085f912262f5c29685ed0bd23ce451988d1094a126c24b84c716ea242c48888371072146401787050e2607bc7ad891711d220d4533879517c120e62968d16906f078c6cd45f98b4217144868a8f089e24042768003083e) (ReplayFast.packedGroup 6 0x62c611890a93d31c6c47880030596010c4708717121e07a438989170a1e1c1400d82d913d20e940cf88dc8c031c5c4878713122e000c2e485a50c86244434782cb008a23f467188d10986010c470828b0c461c6c47881e90a1e1c1400d88890c021e5441a890b037227a22d2c0030596010c470871b11e23df429880030e2e172456389150596010c470804511fa243c311871b11e207a428787050042338c46880ef18421bcc57488d91d3a1e143e8890b1222062c260855105163a8444488c7081a227c4828807089e04b403289008597000c67188d101de14c408b8d39022a05b40cf88dd0b4a238462c8a7311e22bbc4748089074205244078a8105961c1438b82d903d6243a165c7370e720b2c1ed8d308b4b14c400180ef022e06ac46c819f11ba06e40b68d3919c623442d287bb0e26080c601873511d2244437980891eba17240a481e517b9169648588dd000603bc29889170af616944748a830eee24142288599011612bc5ee814b121e1724408869b18d23e0c4334777883e3b6a2d2c9171216237413880890bca20443f788250b4a240425d80651941169648b88dd074e000c22789070b321a845ee824d03ce243a101c4ed0a6203bc3dd87130e721cd42ef85c917ba163c62e40a9889e241c0dc890b033e23742bc8e51029620544e284af01521e143dd8ecf122502a622789070372242c0cf88dd0af239440a58815138a20344d488110fde12bc0d588d9015224542a8812f0b52169419e87a10a36080c48840a9889e241c0dc890b033e23742bc8e51029620344d481ab11b21ddc76080a9076a0f7a760c4ed0356236422789070372242c0cf88dd0af239440a5880d13521ddc2178815138a204453387ef095e02b4077891109ce3d6c75a88e50d023b0405c80b7006200dc03088e11966344469c84070a3614c465887a712253b0613c8f6f11d13ad61428ede8eef0cf41bc812b0ecb018c47240a9889e241c0dc890b033e23742bc84ed1ca2052c40a89c510221fbc25780ad0152080e27680ef07be0ee4474810d11c2010c6d88a0d1a72074c69b410d806e34aa054c675033e113c077851b0a0e04342d283df0a960ee43b280a90eee00bc6e48bbf0c12080a728c44f1ee6241a709c579094e2aea6bac3c70e420bb2673c02502d1331670984ec95eb2414228857d1ec205440b6808f11d22bd446a803d1a1a3de447c890b02e62c2c57388d895eb05b40bd817902de242c47c88d916160a7457a4ca58e0a1c4c38d891711e20e9416c8ca503d2238265ec2fd11e1329628487170e3629cc2e488f105f20bcc47c8d6b11d92d6e18a88e095630c0447849e98a2e1c1438b87130e36243c48b88f103d20b641c383a502d22372486c17111b117fe5ad8ab0859324441458917006223a434b82c9121613143ca85ff14ce231e5b786cd121a187476045ff8062245c48888e90592242c276850f003e007440888c70bca23742c689050d7e17fc1d1839511e2281447c45ff80620b244858795098a1a5c276850f0a0a15d400f801d00421dbc2ff81950322062c47c88d511b202c47bf45ff811a0a2c05c89e90fe617fc450890f1ca225f22f2c089074e05fc0a442c98aea13b42c1857f11ba241404483a70962054440887ef1a5605dc57b88d4849f13b428785050aea011447e88d1122e082400d801f003a008401886c309860a2c7ad8c431ebe1634485890508a2139c3ca86950d9a227c42c887b14f617942e38ca5080e180c65e8af9076e067c66288f11d6a180c28785051dfe2e7466b8c210e6e1f1c16382c9023e1d0c12783dc997b242c47c88c3032a018476785a91226152c23d87390e6e1d543ec4ca58b8e101c01084ed0a0a143c7af858d09ce1144485857500ba2344470801b003e00740188615194a195405d85a900c2152c23d8cbd11f20bdc61b88f0997b006c00f801d160e0edc0cf8cc50522381c13183250d0a1f1c1f045e589da16342288905004214142878f5f121615d400d801f003a00c448785c90d72103421e84390a3a0f9c4898ca5017616a4030854b08f617742f28736994b05b40ca818b11f223641db8cc50236381a621caf719492e6e3548f50890b187c7a5414f920a167400184ed0846053c2428b9b1eda00bc276871d000600c400f81070fea27f47b08c43070e0bb44784b9b89da1c74482857908a2000c211851f0a4223f4489863d19ca33cc018801f008e234430a88e1095e022c359814b11d220443f78d2a890b16740a789050af20514043814b1022299c001801b004a13b438e8451120a171c4868423197a23c417683b5078a23e447480a9061e0c4c47089130ff2339448888fd09521eb45b8414f921624140a2800309da245c2cc8f6d090a053c28d852117ba244a0a7c9050af2021c0a5880f0fba000c00d814508a213b42118107197a23c439182ed029e238418a80391226339447e414f828a24142bc80870296203c3ee8cbd11e2041c40a89c50006006c48b85c7029e244c3c883130b5623e42568d751221053e001801b010e245c482857908a213b42118ce50c7e23f410a8b9f094e00d412a8b9b029e234435f8ce711f132f6001801b05f20c0417e88f91226238431f8cbd192202a27b6c00303fe07dc4788e6b85fa2382242c579000613b4211802f006239ac48985210f22041c3fa87fd13fa)) (q (ReplayFast.packedGroup 6 0x1dd44bf8481955a3d820dec481003a00f40de88d48903113c48384ed143203bc1cc848111a9286627681bd194623520dec4ed029e1464227890715e61ce43e988f915ca3dac0a6881114ce13b45398ceb0e7223e43e78cfd1221053e227890709da0b2c28d850b0a6227ec2968af311aa242c47e814f121e10340de8035007223444708a1911d21a7c04782c988ae052a0dec44f120e243c20682cb020e1fec3fa885713fa0b24573814b11c22444043808b037a2342579c4ed0aea15e428c89fb12152b9618788e0943307bc0498b39005d17a6132828704ea0a0414688e111d2239448885e911aa21960218be28bd33d8c0f784ed141a17a46ab85c88bd32bfc5cd45a1800600cc01a88e112b623f2271c6af01423952239c4ed0a36147447e8419145e2dd4241445790ca2052165c4ed08ae23542398a3b0a5623f4165890a88e7115c46a800309da129423988d114322bdc47e8911083228bc241c045089111ce00184ed08ae2354077803d08e6120c651890a8907115c46a82cb1d3a23f4654891088e7000c22b88d5007a13b42278cc5083e3ce448081b71d41115e00184ed094a11cc48584e309062404228845708b6107c2bf85a111a2025425185e911fa12d448886a71dbe000c2768451083e15fc04a84a30d4e243c2e483151226282c3e78f310b8216e446c857302da0694375812d11ba1cc44018a81194917a64ee8a328b4311cc48584ed0006120c228841f09c6040c2528a1915ee23f448884df146610242f48bf511c23594270c98d1225120e27184731216000c276848311a2286457b88fd1222256c5178ea711c2172418a89130e2e1f3c39c4483889e241c27184731216000c27685a10b9213847ac88fd1222120c66d88e1061e23e22d0c44f120e11cc485800309da171c2d088e112b62b9476088fc8b4313b42e3847312160c544898cf31db623f2271c4731216000c2768a4313f623f44898a1911a2138c22789070952244466d831311f1138e239890b148623f450c88d113f6244c27685050a0e000c252890108a212d404a891109461a9c2418b5a88e7000c27684a505963a7447e8911083228bc239890108a212ec46889dd15c202545c489f9121e244c18a85a111c111ce16588fd000613b474e8911145e1064252844f120e12bc46889dd1a12112427185c90a1627e4239891315e623e40c98301029e23c446e81ff19eb02447134af3889e2bcc0b681a3029e2372572c0030b9233d41598ae511f13b7e24188e09db7000c2e4844f120e1294254891119da23e418788e105662b92760c4a91221286625584b714313a8648584b311f93a7625684b91431317648981e511f1310e62e8c428d5b1ab43c04c5f82da062408980cd11b1308e0ce816297b303cc0f982e495ff108c0014af583a60b4a572c003007e0be418988f1122607cc539821494570be447849d3913e1b323b2c1a3055e2a8a240c4ed01f223c428580290a2a00c417e82f90602238447c891314e6085457682af11fa00d44684399919a13b44c3801d004603bc46a80f511ba2b9407c88f10a16145428b8399020e0bf417c830111c223e44898a7315da33ac47e851f12150e6646684ed130e007401180ef11aa03d446e8ae501f223c428580290ff61fd43f78a6713fa3d841c3838f074a0e841cc88f9122e23a447a8a2b11a2022c0a584810af202cc05c890b04ca274c12d81b3043a1d9446c4a2b919a13b407c88f101ea23744c3801d004603bc46a8ae50fea27f47b083a111d20e9448b838f11f20e1c3fd88570a1600a428a829d1456378413081bb0b921ab44858911095a15e40a5848b15ce23f426b83ef08852b9e7ad851f08792b960b6817702de05ec46888d912162c2c5734a99919a13b47af851911ba15d42c08867122e20441d38150837b13b400184510b9219c450689051672342c5b382b31532342406388f915ca030c3c288fd02da23940308071090623641a9812b101226a44e2884315ea242c0de88dd033a235428f8e411d460c4c2a8891712261ebc48a41bd921605b40a28579037a3b3c62f891295eb05b43c284ed00062d9c57f8f6911ba3d941e844838006172448784a50596242c611890508a212a42558481090624444688a0d0ce20acc64c8b3918621b6c5ec88f915fe1e143de891311ba245c3608707072e024c57a8e5190261dba611c2cb121612942768003089e107c48084b7096a23444888b39153e02541598eb7018e23e447881b705f22352601c177011612ac0a584871e952bde25884bd143113a63528a0d0c2902c6276801d0036010c47082ff062223c447c83b30162067c0b444e789d2113c2734abd808e3ada2d0ceb70b4223c24f4c9e912022aee0328a838a9e2af24f4c44f120e39442bc8aba937b0c2c47048c7875a05a22b0c7cd0ac216f241bc57f1ea518062a78065137a16a22d2c2ff11e107960f284ec859712cc2538a18859310f42e78623106d080e0dc854302250796298800301de338c46882cb0042010c47085a518061464488824f0406163c47488dd15ee02247ae81e50291093e488804311c2234412782c88b4b000c165804511fa010c470803119c6234407785310e361c5c38988f1121e172448b85a50c86244414584c30d1e0bc44768c2111b218042068905089e240403289e9106a1fbc53380bb118e) (q (ReplayFast.packedGroup 6 0x542640c1a719012af620c8abc8ac306cc2b04b7380962dca697c0e71a5d3dd607689ea9d5306847544c498cde31227b9c04f1dd53bb63278eec9a0b192c6824e2183663882507c1a7141d36b614f8dac990b069c6424db58a6e36d271ac0511c693dbe0218b229a230a8c6884b57856a2d5a445c7c1111533560668cd49443150c5104af983f22be253ec44f14f93db648284eb12b93dae2bd8d7a8bb707241a685da9ed313ac22780eb0342044479b8ea901961f242b94ca986e208f400682d493af28ec5ba8a2f1ed2000c4eb80511e3e13b42088ca89ed328ec5ba80450892112c20a845107da32a27b3cb6701892c7e26c8b1e98ff1c6463f4d778fa23314276853d1aed206631481c51e8620641054d1583ae34527b2cb390419382e3558e0a9ec72ce43fc4f5f961638527aec6fd03ba0b525dcc1f517713d6e0278a2299ff11442af81ad09da2c2c67f85bb0a222f2a7acc0f102252fee15e836d05811ec63d88bfa9cf30ac473c4f318f3a3a12789c0d900d600624e1c66f13853bbe3e186ed0e753b7e3db8dc69db707d47664d19842e005c0098d1888ff2dd423f4ec189163d2a753c71318193a86313843891bb1fcc45087ed132e186c46e4e9d832a16a26abc6570b51350e51d80b09a8310642d74d2d808628ec5478aec981b03d46064cad855632b2684c04303e608525cdc42303fa2e6a67ec0470b5d33d638d8cae972f282c5cb4ceb94161f445cb4ce78af616a266dc6ab0f7e398241bc52b106d30fe3e78c3e998b282c3e88b9c996b1efc7894cad8cf232d2653c5d10d91329615886de97131abc14ac673052a1b6a0a7c5c7029d1b8633787c30dc12e0e15986da87071d041c14b0f8c4e186c4b18ae78b8e259254cca5d0a7e1102525c269072a0f445878b8094331aac73049ed94e6085a441c8831a7526f62bf8d5291db03bc50c48dd887217f436648cd8d220a243d686cc918b024c653424f8832093a405c0ed0e3207fc65647758dc61cca2f8c2a503c117a60fb8cf4887710ec21f447390ae26a421f845d0259053e1f78b32815323b4054814f057e235400184ed061a0c24179891311c223c438d81f301f20baa1d4c57b122d053e0a788f901522354476800306122384276830d05e6244c47880f907521c6c4f5433f8af2022c0a542cb82561194097424f93f2010452e8b0d0891053e47680a9060a2352058c44913da111a054c8ed029e244c054830711f102a605888cd049e28ec47e84ed0a56242c28d814f122603bc16583c111a20cfc4708043021e05b40cf88dd0eea1e143d3879d0f22244448a89171b620ac4506866f01522e0a1e0c03d14950cfe476814f0616244a127c14f122623b405888cd09da03bc08a8043137907963d5851d072e141a0a7c8ed0162233427680ef03ca14c447c81150086093a085c54f00ca04b2071c1b5171102c647680e301ca13b400180ef15ce23c465288f902160afc19f88dd032e053c284871b122602c408b414f867e23740cb800309da03bc2f4814e867f042c47a833f000613b4077838b08e6245c39083c08bd3000c27680ef0a62244c66282ea88e713b4239890b0a5606b4405447389da000c165818108e61e642bd8507029a146c4fe85f1108206a41e885e911a10f061e082ea88e71c1439187210e36243c48b8913072e11ca405c5f10e360c1c48945f1800613b4077814f822e007c175410b8006042c0a783c183e6093e18188e0829f000c27680ef05960c1c489871b05da0e1c1e083bf077a245c46e88e9101614342f8890f049e11442cc8cff029e05f4468424f8a1a03bc24f849d005e3d4401e824e8be3143407785f11532127c017803d0086093c4708a0b11892a662f885c9122e1a7428688dd01de24142288599011e350c7c18a98901714645ee840b083e243c482869d02a215f422bc08f08ad11ce3c9857b0302141c0a68473102a2444465868f0edd141e2bd818110160532085c4ed000603bc165851b0a56141c29885090216242c48987ab198a0bb4017838707820efc04389171dde2372662c1f3137d32966528cc5057d32960718ae711e20794489800309da03bc4768ca50a120bac0f989bc994b038c276800303ca244c07281ab01de32944764cc581c607944898ae711e213b407281ab000603bc47683a9061623846a0850913d532966a089bc95cf038c57388ec98bb03bc0218c4383de1dda5c4c03d16230aa45124aff8f2215dc3b74af7852e2ada0a8c08f0afa0542579c1fd19bd2b9e17782f518b928662988bdc826704cc11949ef8ce617ba4f4c2b51a59231627685c903ca23e417b830311e223b438d89ee8eeb05b40da81ab11a227a446c45af9486231451b45a18fe23ad21ccc0f5078e163c6738d74868b1edc39c41bd81160a2c01b8b10829f053c52e834511f9053e0a7844f120e13b41cc85190b4223540f288f91ed63d8440887ef037a23442d7803113fe16c45ca45af8596022c2f480b88b4313b40a783990a321ce43e987cf0b5e23e44888f67113e33f21ccc44f120e13b4077839911aa168446881bd961606f21a2c44f120e13b453988e1068a03bc1cc803911a90d162768a7311c2053c22789070a321dd446a8ae505fa0c2447c88f111da35442e483451c62023c474477589da29cc4708a0b1222185c0a282cb03ca310c47c88e91ed6) (ReplayFast.packedGroup 6 0x26542d4502994161c5c600502784f2023405c5025938a173c811c4870b55350e24486cc80b7016c5478d42945b1fec51687fca043144c220501f896209e434c808d01721fc45b7501980aa406280ec7c51bcd406e3dc8dc6a0330a6410a4d818a7a360280bc4e51f9140561d983e0a02714e452e873aa0230ed4527500f8e2a1edc3994fd394763f4a806c4db09da383c03780491c22034c2f38018974306d40248c9c8abb15743e684db1741277e1b989de974306ec5d049dd93ba135c4ae500b89d6021c0458c391265402637186e90a06158c4bc500793f237b480389f914ba3be2803c007179e140a802c5df1e3d36862e3842d09da383c0188033007224a44aa806f09ae28dc63684ef1b413f8e70784ed0a42148c7f189549fe7186430f8ff312e9400e38589489c7f01dc71f50018c5a18844b9cdfb0b8e25ca7ffc95109d6253a7fec0710352050a593c4eb12d5263e03b81428ad315f40de4475964e24f4039833d054a11d4498834f06ae25144bc81cb131d11d619e814108ea15a411e897903960d444a24b27867a0d4c1aa8931164e25e2789c04b1e252c9e0388b26945b1fbc4e28a2c9c6f000c0c9818d030213ac495892f1c6e24ca7fdc30b12853fe64958a93125d3f961f884171fc93fde296841709aa3c7a7fac12f125d3fce50489549fe31474290895513ae24b2568c56315a13fbe30f84ab1e95267e2e484dd00062ce44cf4feb882e3faa7f6c4eb00062c3c4b18f690c52172420b8f551fd7014c6724fe99fd22b9c4b486251bf53fa630c89689fcf13ac4b34fe589a62a621fdc40d16510e0e37883fb079a1e143d687a30f2e25bc4bc838312f53ede2e389730c2e187430d89391ed2014c4fc8cca8707155c7db867b1b4a1d7c7d180d907053f8e518896e9fa70fb426b8fd29fc31a4430c86cc95a701240d48bcb01d62b4a7efc67107fa3912760cec10171262e4c58f4a98c7014c6314faf80923eba7eec1d51672287a7edcfa31289273e25589ce9fb313ac49e4fd79c2a000c03b8fd49b3f1bec6cf4fd589d624c27e9c05708853f4626e806f08f5314633a83f90dee191c62880029f9f1bb47db4fcd9ef200d47b44fcb85361b027e4c1b71452170a7e3c5c7085a311629d8c449f8b046408a8213034207d40804fc38f8a1cea7e0c1cb05a93efe33386e9110d3ef65338d3e9f770abc10b4dc38072370a5bfc7a116fe320a54ec04915393ee63e386ed0d01320e3d08c829f6f27ec2ab8502953b2a740698fb5836a04627d9c1d51f2d3ec606881189f5f03440ee8a1e96db01bc5b649d581ba0fec03789d49f5b012c10b4fab86f2263a549c07715253ea601b8dc2933f0a9c4cf40c98566012c0644fa78f721c5439c4c2b89b630aa7d2c0c1053202aa721c07903ae0df40a1813b08ea390a5f9c07907fa2fca518c4d314613e8e4fd8e6781ba399a7cbc0d3009e0062706c04d0895257e1f8804d0885257622284171535233e0248e1888a715647064237879a233c4af84f509e6114c11b895d001e01b4182894505aa3e5c169495d92be13d42788e0b12ba233a11bc45312620c3c49c82371f430c4c4bb445392be13d427884531c170c3c49c4d59872e3562229c8cf00d6257211bc95f0a7a24b429a896f0a72255427a84f10a361bb453988cf08a6256411b8f7900de25764ea8f7c846f257c29a896f0a72255453986ed0a3613d429e892d08a629f44ae84a712b2064c27780351f3a1fec3fa87f70ffa1fbc41d89a9138a28b44ba87c3046e3a944bd4a2d8f5a0a342d58995891e02e211bc8cf0cea1da43af833d0e7a1d040958f8b129a018449e831d039a0a9c10c823688a7064c46784530966153c4ca84510b5a1eb43cc897512f6382c494810b145a3e72705cb670566382a7cfc7c70e75265643a89a905960c1419e899512893e7628f8035020d3e6e25d84b31ef227744aa4f99830e147c08387fb0fee215c4d48e1d02593e5e4a8838505f20aec4a44f9587d2199c42f4a318a6628c27c1c6230c5e3e0a7c9c30b023214f44bb4f9186e6046427982d49f1f0ac410b4e8984fa3a227c6c95f119e05b40c78191030625444b789310ab632527c5c06302553e262a8833f12623e1e0cb89349f0b000c3678d3f0c523e0e4b985c71e513e0644f8a7b0172022c188830f05ee24d44bb892d129214f46e74f7f89da152c2b1812f06ae25e27bec305128937ae3fd86231bd53de649384eb12513da64aa8d6389d6254a658c4ad1961130e1538d62837b130c0de4f4988363d2240fc631103d3d0e5b28be29e8314ac7b44d19809e3462283c7990a0d180625d860097ab12f45ea4f1983163c6277fc7171dfd3b2e25b8eca9d0712ec74149d9895e27624cfc63b133d37fe31e8dfe99e314c46784d21850a348264fcb31193d32a60eb8ca8903309fc40c48cd895a2332799c6431e813b1e2988ec68c2718f43094de5837237926fec4111bf936ee29c8dba9b0b066c6c24d1f898a347a56ac04f15a93bbe3278eee88ff18e423f4e1b84fe3d0a51ec60b1e6512fe25f8a3c99970fdc6654ded87e637b2630c1ab18c136de03c8e1a8d031a046db4d2984e634a26adc1b91ab533b626c8cec9afb011c6be4cc780a2331a667c52b199d3d7606e8f5c9cf3191c73c410b8316042a370c6430dc135d607b8d74867f05fc19f4151874e))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c19182be93bb3db422880030bf22c9c5398bf503aa0ff42758ae70a5a014c82189dd173229c44558cb9152a3f9c7bc87bb04ca102c49d893f12da198c0468b17112a34fa531cf6d08a2000c2fc8b2714e62fd40ea83fd09d62b9c28d851f1ac6014c82189dd14e222ac65c888f1fce3de41328297081624ec39c893f0cc61eec0468d3f12da2c5c44a495d88a229cc5fa800303aa0ff47b684eb15ce3f7c6828fe70cb211bc348895d1ac6147c30d840d0d8a227c42c843d006200d453882af1ef116560ab84eb12d2165449b84eb133f0c54495498b807240fa2cac15709d625a449581530b2a168618689428b2b114400184eb0b2a061c0c8892f1ef2035c7ee459589d611447b689690a422b9c180894713163f9c2568fe90b42358c206859518fa041a2cac4eb15ce1034256800303aa14840188035152a3de449f82af205e01bc7ee8a630bba32cc06b81e3127624bc1368fe11436227c383887b12da169c1da85510b291686228800303aa0ff47b684eb15ce014c54789dd18da32e45ae8a951ef211ac49d8265127e035c7f0808d0b4224ba4c5c45100063db42758ae70c8e410c5fa86511ac63de430f840d13163e722caca4f164d055e0ab84ec86b71a946e442bd855e272a0abc96f057a24b40a9835b127217244cf8b75062a25dc3c286f505fa252438c8e2f0e6625d430486030f421e544bc897b06ea0ed41f0878105da055c2ca499f88a2000c70785c9062a25dc4cf851b0a3e255452e860f16eb0c244a2460f8dea399c39b846d0c1e22da4cfcf6d12e20c544bb85c906120bf44a289490dea1c647178975095a18a44cf8b750aea15dc2bc897b126a1eec1dd8e330e6538be3e88a0b0e652dfe185894493731bec4dc4b758006003c0eb8fd904fe197c367889f10f616ac2d1816d030e152c64a8fd4933f000c37a80dd06763c5416a89791fb20dcc13f8fd5030e15445bf433b81ba0cea365c4dd1c5d0d6e7b6892d12e217245ba8977133e29cc4ba835b0f0a1e546b8871112f50d6e7b6800314e637e44a08699095a39140e081cd03a23f644a2865f04da0bcc365894911321c644148d710f8e25e4374835b058539162288a730006383c7b68bb508963de43a18191203d2dd60018b7503a22fae186894496eb25c42e480030a422dd44ba86250f4e12b45da8f7903220c044a48beb151e25547ce87fb0ffa215c4e28caba0463d2a5f5cdf913922504018901e976b0abc0258acc96eb0ac45068a9b977228b61808948940f2834503453986b608b2225ca730a72014c2258cab08d5267e22882b10fa2193c7768beb177d0cee1ba8ed4857b054c4b782bd09da171c21685cb1eda1144496800312e60cec49c897506120c544a289771eba037437e8f150bde0dd47ec895512f209fc3d083fa8bdf1bc41fc85c7200d0cee7b685cb08a2000c4b983f90b8e10b449681d512ea12b4348899f12ee1bc45398fb7067617bc4aa87430cb219ec28f840d087a25e44cb87a111321b124cfc4ad0b96000c4b987a7061a25147ae80dd0dfa275478a833d06e63de47ec8fd503220a147c58b251fc11d0e0188fbb1f990cee0298a9b1df213d423542bd925a0af449c833b09d90e0e2f185df05a50cee228867107f2000c1848315128a39144bb42bd88a224b415e84ec829f2dd40a742bd941a19c41fc8bc500062514186903c82a73db41c184eb08a240dc4958fff12c2054c7f382bd061e24da15ec4ad0326000c2e484eb060a0be418989691fd629cc7b4851f1286251c0e889c90062012c0838a2d1ef1087e56681cd1275054e1c190370b9213ac4958fff061e0c14189893712d2283438b81530f0a1e943998b270dde250a0a9cf6d08a2000c2e484eb12d23fac7b484a70a3e064c79481531ef200d47ce87fb0ffa215c8124159891e16aa0a9c451000628342e484eb09ba012c037899f01920acc7b180c3176a2b340fa860d03e202ac0ac87b70f8607040e882bd0db6087c0a987430cb20cec49d893f044e252a821c3f116ea257281bc38309d63db42288fff12c22b9c00183fd1256064c1898969206e3f9c25687ad0d220c3c1828937128607545398c090cb219ec23c846f164e25746b1851f081a186c362889f10b221ec21e85a70062154400c80d7125d2576029895ca08329744ee43fb8c3a1a4425680390a3e0fea81bc45109d624ac189896900063f7c182894297eb114400183fd1eda12bc2538f7913ba358a328c2b3205d0e0e7ff892d070640dc00189770ca225bc4ba8bf51c151b4652e86d097eb1eb47b684ad0326114427685c91e5229cc18282f9128a252437a89d503a21c644e489290e6e00c45fa828d0a36041c80f842712aa1fec4a08c7f0c4e299c34686cca073299c5b746d189ae3832328ce0b08a213b450585c91c1e1944213830505f225144a486f503a21c640fa86d1041d383629c8e0c8ca32dd429c8650870724b47ff90390706382a81fc4a708790e0e0018f6d08a2171c81f85cb09da383c0ea897712e629cc37885ef0cfe11bc7ec8ded12aa10344b7897507063edc256851f0d220a0c59483051f9a27544a2503f800640f6506867109da383c0ea85ef20771bc44bb50399ffe40de189892ca06b0c4449c5033941a19c42768e0f178a40c61838944a05f07547d64d4d9a9a3002542ca85049940b643d8a7b2057) (ReplayFast.packedGroup 6 0x25ec2468dc70f5e2dbc4bc86d1913e1f847c444778a7a074473384771f2d11d629e800301a62d9408c816d1c1e3d0c76f8eef1fb225ec4bc857706aa11d42d4854b1f12399c281880f128a1b8c41481c9058511d60b6887510e626a44fe8f8b0ed1047600180d30a7a2d9408a811914e6383c4ea806f033a06a44a28f97023a040480481c108ea1c640fa82c30c2a08543fc882b0d1a099481c8974889714f4228800301a62d9408c8a731c1e3db44eb860f0da2112c4ba89451ef207040e690091fb20d3432f899d05863f5441681970fc20cfc49a49d38dea0b4a4aec4511eda25dc4b885c912ba255431590350006383c3d58b65132a3de40ca89d312ea0c8c1468f97152601e47ea8fd906a63e2c32f880514ce26024e9c00316ca18ec81881d113920bec4a4499593aa40c24aec4510006034c4bb85c9166238d4235832320691da67ea833f1f0d0c8e0e8903082af054c2288f6d0b8e10b40ab8fff0b9613b400183f901a60c8c4aa876912ee37bc6c9853d0de23f54281854b08ee158c7d98979127225744c88f79132a1e844ba4995806e25cc31184a712ea1a44145902d13a526460da8049023125760b6818b023201247bc476989da25743c2879d0f4e25e42b1867b0dee1da41ba894512ea13b4628830b1271257600184ed01a6257449c8991132a3de40c5817f1faa24d403b85651d862dfa4cac16d000613b406989949323172c001897312ba24e428e861f094e10344c889750d2232d47bc80371c7f0a2c5944cb589da000c4ae893901a606d44cacfaf00923e4c4a249918a3a129c5d08f79006e3d344288857132e27f443c87ed067e3a8c34c893512f609940cf83bb0f7e0f8a4aec5cb000625cc30f84a709da034c1fc8b6503aa3f747d98bf315263de40308fd91faa062c2f789750d220a14366889f10f629ec74a8ece8bdf191c7c7415782a6055c2e3842d0b9611447b684ed00060fe42f78d930a7a1bc406989551faa140c4b984a7031a152c23b856312f21e947d989390c463dfc402880914ce271446685a912ea15dc321897b0f6e36020abc1570f5625da0abc00312ee055c81a4699894e265476743239476014479a84430bc611aa0abcf6d02a6114427680d31c1e2d947e381d51fba38fc5f9895520663de47ea8fd9094e06541a981571d9e25d42478f8b13563ad20abc87513523e2a0a9c15709d625847b6815709d61144495815306461a644ae8991000532ce29686530e71304e3278c12932313ac79485c91c8624dc7b187850e2e2ffc7b4851f09d63b546598fe70f421e54593896d0dde264439987350ff6180c28281071e5e05ec1dd8932932318bc253851f10ae299c6e1898b0ba2122470d86c9127609944c84cb38e2e1e142758a0b1c5e1ce43778505164e32d46594bff94ba2ffa76ac03300723de46798f689c87172479487851fd639147b48fe70f423fb4593871714e61ccc37784a70e72146c6fc84eb128624fc7218ed5030e06444978f7906f63bea76ac1070ff6215c533843f0ba2387c17982651772251a721c4eb14e61c5c39986ef128600d4721495d8d3213ac4b4892b00061e9c7f3878509d611442e48e450b291a66275892b12ba000c2758f290b921a6476a89371ec70c244a14ed59eda3ca42e486991da93bee15781af07c93b562e48a7309d6250c76a81911c87390c7bc4ed589d617245398df9127e250c5e98f691e523b547bc8035203e0bcc7f3894703ea281a76ac4eb0b9229cc4a18e43855e2ee4179894697a7172438b84eb14ba14b46048efb0e711a662288f6d17a63da425384eb1daa24dc01c862f1ec605b40bd8187126624bc34c881985fa251a34cc0d706e61c5c27580f7076638c450283e1127e390c0f187d112763f9c34c88189ec700e4253851f020e1fec3fe8857138a408c4c54ed589d629cc7198df91ef224fc0c88035203e3f9c3e88e45940e18346e44bd38e2e13ac2288f6d1fd629742968cf307e2105c604893715da11047fb8f790dde00c40038005094a2f3c7f38191164e18a41458c83113e29ec81680b90aa2022c4978ec312652576275892b1eda13ac4b48963000617144b2895d12a618ac5e98f79062a24dc2d08e3383a22ed25e9c4a703223e743fd87fd10ae27147a589dd890e3b3a4aec4eb12d21684275896312d2165427585c512ca000c0298a8f03a227241fdc301128d0c8e0ab84eb1256054c1fd895d12d213ac2288f6d13ba250c1918309126d0c8e22880030b8e13ac53985f9164e1e843c58fe712da19c450382b106462f4c1034cb38f1625b24eec4eb0f0a000c5738fdf0de627743be8fe71ac61e8430d840d164e19ec2fc8d07126e24bc01c898b030e37724aec79d0f4e2c9c7f3845109d624ac2d0867b00060ff42758e3d0c8e165618a893687f7055c0a983fb0b291df637983fd14ba14b44ae43fb9eda13ac228892b0efa24dc0018ae706120bf44a189471fbe1bcc38d8fe71812358c1fd826504fe24ec33f8ca898132974296873697eb000c1fe904094c70dcc06b82d493bb1bcc00183fd0a36147c6b18a5d12bb302439b846f20411df67b68451000629cc3608f79032213ac4ae894317ea2b9c2e38a6305e6251c4ee83231ac63f9c2068f9d006a186c63e46c1855e40ba191c71b14e61f4450382b11b922e640f686c10a1614141da82e90efa)) (q (ReplayFast.packedGroup 6 0x240278505087a24dc4288857132e21e444c82491fce139c1458cb08493208c2578cad127609f4356893f0d3e079c04682488d5b0edc14f816907c6021c3df8b1712d9029e08e84511eda054c3288fff012e3de4275896915ce1e143c887a712da3f9c64f8d630a3a103430f86ad1266067c62083bb014e0a7c1f146ad895e13ac2bc833f0116204442b88671e9a1a346e489368d33047422880031eda054c3288fff012e3de425784eb12d22b9c4538d630a3a103430f85a31266067c0758ec50a12141442d8937006e3d3442b899710f21fb434c8ea3051609c44b68fe7127e1efc1dd86ac90b713ac7bc80031ac614742d18933033e12bc1fe8ae7020607545b28ff90bde3f9c2738a23001a216c7f0889f10f616b42a5855108f619ec593485b800607545b285ef07fa13ac132828515aa24ec2ee885a914f04742288f6d02a619447ff80971ef212bc275896915ce327c5988fe7114e24dc1458fe1113e1f8419f8933033e03ac66148a79eda0474275845102a6327c7f38fe9166228ec3288fff12d2000c1fe8ae70b8e07543268d19111e330479a821304ca0a5c762840b0a1a078c50d86bd07b60f4c383878112d9025e2758969000601240da8a230196004c2758faf12860ff40818ff9012e05d449980eb1d8a14242828971009206d42e382af16da2adc4ae8206812f000c0da88a71ac614742758ba11fce1e9c7d78943012e25c61858936812f000c02481b51446032c2e384eb055e2adc55180871c2624cc07580971d8a081c284850512bb0ecc5f283dd1b3a0ba2453c4d7198d19467b68451023a13ac4b481530ca23de40ca84af09d625a43d5800307fa2b9c08188a71ac61474188893703aa2d947fc88af1fce139c1468fe1113e21ec53d8ecf0b5a123c2a58551016e2c9c0308c28915f191c68e82171276099414d806306a624fc7c5808d15b1229e00184af09d625a43d58ae7193e3f9c1468fe1113e1f8419f893301d62e94417c0d10b3d194608e84eb08a2054c0018faf0b3f0c1c4a1446b8c8e194208ec11d12dd055e3c5897a8253022c1cb8b12823b13b40ab815308a23db408e81290a7a25c42e480031c1e034c4c88ad11ef225e42358975105e1e842cf482f8a7a000c06989911ef212bc7078ad112f23b1408c8009009e014449c89550c5e0a2c641889f0fc20cfc49a80e912921da417889448ed31bd453c459f895e14f40b681ab033e3f5449a87690af2355c19f446b80061f445058e451aee2edc49c8427928a0bc44a44129823a055c0a9845112ee172400181290f0a1e743d3897912ea158c33a8e4513722dfc49c412988a2000c0698f6d0b9225c42cf8939200211ac4aa84a70a3a0c2c4a281291ef200dc41788a70012001419d8979084e3f540c585510b4e21e43f7885714ce3ea47a685d10912122c36280b9115e25d2213c565084d22be132827d1fb20dc45a348a78a3a000c0948f79105e00dc25380d302322c2427784f31e2a3f6413e88a7001e32547ea818b13b21b42453c00301a6383c00c8a93067601847ea8979031615444d9482f82da067c49a85a38116384a094c0d31c1e06d45d0806f009226445848975003213bc0e0851d094e075c64a8fd91faa197c13f8f85113e225c43d89cd105e16ac2d18129024e08b2417c5790da324d407482ff129111ae00180d30b9228ec4eb8b311c6a264408c8975094a11ac7bc816d0356067c7ea8935067e022c40887ef1d6a0c2c7ec81d71289167e228800301a6383c7b6859f12aa14743688f79105e24d4045817f1c2520be5b2800301a6067c5bd8119129213cc3f3882b85ea25123f3c1d114f11b467b684510006383c069859f12aa18ac28e84a71dce3f645b282090b8a040c05681b51742275403782af176a2a1c5518975128a07045e780870cbe1b9c368882f058620ac53387e7105b122436247e79056215c41688a7087a1f9c01d482f867a0d647fe8fd4905b20ac4178867115e1a5439782f50e1d1b462bc893516f60bd44a4459f96ca000c51d864113ae264408c8df91e6a25d47bc819f1282102c31289350af22c6223bc0d505a5109e1b9898e823b055c0a984511ffe257429e80031c1e034c56889790f4a3db4228895d0a7a000c70780d315a225e44b885c9023a24e423b89550c5e129c213859f1ef2065401b8287105a25d4641889f205a1b447c0482d832a129c0018e0f14160d144bd8577105a21e474e854b1cce112a416c287006e1fbc05c82f7011a25244a086a918fd0d1638883448b3f3db4228895d0a7a000c70780d315a225e44b885c9023a24e423b89550c5e129c024859f023225d40ce81a90512196c49a8fd50af20cd43b4c54b0aa2140c37689788c1f15e42538e130b56124481c88788b3f172400180d30a7a012408a8119033a040438c8a0b0e6e0c0c37a894488ef11444ae89710b92047449c80031c1e14f452e860f08970c0c4a2411d8a7a11447b6844b084e255408e87850f3211d66e3897a823b000c7078477128a129c29e80d316ca046408e8f7908ea25d4313828d0ed2167c3688e9d10f2299c6418f3b12f225ec3d78dc68da3000c0698e0f0a7a152c28186ed12f21b44641459f82da12342bc859f16de24d444f8197100e3f541a7812e8ed3189c253876910f2215c5338b6f130212242e884348ed305b475185ab0b4e) (ReplayFast.packedGroup 6 0x3de452980f106cb0bc44a3422d89d6000c10f89370d3224cc6628fe70a62264408a8f790a2a06f46728952843f14c42758cd314e62b041ed8b5d1dfd0506275800312c625a40a08f79043e3f9c7f483651fce1e9c0a08f79095e13ac00185c512ca08b44998579067e204440a8a67138a3b3c4a983f1082e3cd45478937051625f41858c831e7a260449f8943164e25b432f8a4d127508b67f387a702823de427585c512ca000c1168031009e407c49b893f1e3a0eb617f8946845b13ac001819f01d63b1451d89530f4e05047bc84af0b8a25940818a23002a004c0688ff912860c2c49b8ee7159a24ec132865f06b2018c0e4881f0459087e275896312d205047bc8003043e0d960b6818b125e032c5118009009e0d94286421f89d625a40018c9f12a614744b181411ef212bc2e28965043e24cc19f808b0b4620443c2879d0f221fbc7228b2712da24dc01b810d061602e449f894304ca0ee4527421f89d625a44b185c512ca000c0cf80eb1d8a1424282821f0f0a1e444b683bb0d4a1e0210fc19f09d625a40018c9f12a614744b1821f0012001c02789370616250c1b2892f0dfe1f2c5e8837507c20b3478b83ad05811bfe2758b270dfe154416a85a7067a21fa1b2c24906e61bfc16a421f89d6000c2e289651446004c0688943061624dc31d8f8e828313ac00185c512ca06d40248a23002603445da850c81930474275809712c617144b2815308a23db40648531043e3de4257819502823f9c3d68fed051a0d94499833f011620443f78a6701722cf4641803112da2c9c39c87af126e27cc01b895286cb3f9c7bc84eb12c617144b2800306ca00c4027901f126e24fc78e85ef85ee251a1b2c4eb000614c407589630b8a259408a800d002a03444a1836509ce17bc38b853109d6334c53987370e061d5c3aa847a86cb1c5c52e84171c0105060ca84af09d6258c2e2896501921c5c298800314162e741a287370f0a1f0c4b68b270e0615dc0688365125e01dc3078933067e0e5c40a89fd138a210474e854b104624ec33c81d706fa0b3411d814106660482411c28116f9183e0758f24843f054c08e8f6d08a2025c064853109d6000c4b185c512ca33cc71b804912a6129c3078fe71fda087c35689330e7224dc3bec2f7128e03c462d874d8606250a39cc4eb0b8a259438b8531000629cc39b8739128e29940098ace8e7315e42758d7b10220bbc533894319061bbc59346ad81d60674762460f9eda0474275809712c617144b2845102a603246798953094e000c0378e370a62282c26e8b9d068a2b4c3c287c312da24bc593857706cb15441ab8bee819313ac00189630b8a25944b487ab06ca254c28e862b01923de40ca85a312661ce441786ad14463f9c0cb892f0c1e24ec4c289990a3a129c3d581cd00322b341f3828f127e25fc44f885910f6277421a47398006013c4cc46ad89d625a43d5800312c603247bc81950b8a25941b289530a3a168c499882f1446065c497860f12762f8c4cc460f832a129c3d5828106a6018c7c5880510121fbc4e28bc3091e3b3a064c4eb12d217144b2836512a614743d58003009203247f3882f14460674499821f02da183a10fc4eb000609941448283043e24da328c1cd159903262758003009201bc4b485c512ca0d944a9851d0f56137406489330ca206047094651810e023c06182a1127d03262758003009203ac0ce810f01920344286cffb126d0d96275896900060fc420b8f35151e266205fc2fb128d025e0a9811d08a2000c04b83650d320ff47b684eb15ce02fc7bc850d1fce1a443288d63081a284c2f5c17f0bd51a660cf80eb1d8d17ae25785790bd519462578531000613ac3248b31111e330479a87391d8e102c3dd816d033e25b450985770bd7022c164450d800613ac7ef8ceb014e250c4a382f1126d02fe08e845100060d940a980970a620ff47b684eb15ce040c61281b500de2fd402489911fce3b1c6b18013095a1a44075840d1ff2284c2bc81750592021c04780bf053a24fa1b2cfff02a6047404b8531000613ac1b28ec50a2e03c44a382f705de24dc4f8894286cb3db42288fff023a0d947bc8195095e000c04b83fd09d62b9c2e381530a1a358c214840d0bd63f9c27387ad051a1a4458786cd113e29ec3f0833f1266065c4978651126e00dc461902d00c2018c2a58da712751946075853103aa192c5b2821303c6286c38285190e721cdc2c786eb0fb117ae0ca84af000613ac7ef89430bde15be00183fd020607545b288af1ff114362288fff023a0d947bc819502a6025c298800307fa171c2758103193e19243be8b311fce223c6608f350e721cdc4a187ad174a143437186eb0bd6032c59387d91ff206fc1ab85511fea0c0c1778809126e251c45f8213078e1d340f6873d0d7a1e0a1b2c11d08a2000c0a980970a623db42758bf51f5e358c4a183651d8a03c4177894686cb13ac573840d094e000c7d789430a6206740d48a130af20d947f38b0f0f5a2b9c34880030ade17be18189368adf01240ea89ed04ca0a64366893f113e023c249436587fa19c43218fd1114615ba124c0cb00ee312a053c1d516ca17ba04bcf6d08a204740a986511ffe025c7bc84af09d625a400183fd15ce029c45386991ac605b40c5817f0a3a103430f892f1266032c03b836501d6288c4a58ec50062))) (q (q (ReplayFast.packedGroup 6 0x1e8c19c84a912562d9410f89ed04263de413281e311121c146008c3d0f723fe4499896d0312022c2be82c8867314a4275830505f2250c68989468587192c29484d90f9e19c46a686d718621c4c7e5412780063db4228807909d625a40938fe71fd2025c2e48ae703aa1a440cd8d6309520c4c4958b65043e3de43d4828d0d9a227c403892b07fa3fe4124893b105e2fca124c18906a63e2a10fc07908a22d9404b852b00de136c54b81b70d5a3e920cdc64d18c5049e7b6845100f213ac4b4809709d6259400185c51bf628340ea846b07fa318c7bc8d6309560c4c4958b650ade06247fc411d83760aa41f24079823a025c2288f6d09da000c2ab8e0f043e25540cd8fff00f225dc58f87d313c23e8c7bc894512ea049c49c8309125a06e406982031c322f9c002857505e2252407489f5126a1a147ea4127800613b470785571f4625144fd8f730c7e33644968719024b0bcc4a440799eda11440cd8fff023a000c10f89550b8e3ca4707809709da155c16183391ef212ac4ba8079125a06e451480d31ee63c0c70c811312721b8c018828b0492227c44b8a7b16360c2c4a28ed113be25e47ea879b0cb6049404586d0824b02d405c8127024a1d42124c2c312ea3db4228811d06723de4276819b1ffe000c04b821f00f224b47b98939051628a40dc89550956171c794862b0aae3cf41a8897b12f21f045078249184e24d47ea85750d0b05c40de40799ef2000c4aa85c71e52148c7e687570ff61a14145807912711d5e00184ed020e060c1868fd5128a03644ef46858a4612ac315885714ce3d2c21f8489194d01e629184ab0b8e000c794862b09da155c13282851fb201e40e68acd1f56001c4bc8dc10cb61e6c7ea8183020e1fec42b8a67105a3d2a1a8c65b0f36260219cc4510006066c7ff84ed012e2a3449c873906470c5449642c3823a1144001819b1ffe025c2768db50faa24b4722833883373db4228811d0006087c4aa85c71e52383c04b84ed0aae0c8c7d1894503361a147bc84ab12ea189c14687570006383c27685571f4625144fd85c71e5218fc33489790cb61e8c37483510d9e226441482c3060a0bbc0e0892d12922d9453246858006383c27685571f4625144fd806f09b638443428757860624e2342c5c70c7e012c33486850eab0734380c2a5159919a63768fc283373db4228811d0006383c04b84ed0aae0c8c7d1894513f6087c4aa85c71e5218dc26c8db71c8e1f3c1a28fd90dda16e42e1834d039225e42cd816d033619a40d081a51faa24b47bc8063006a273a191cf6d08a2047410f8955012e25dc380832320691ce60db88ce8647171c0018f290c56383c27687391ef212ac4ba828d0f520c4c4968a2901a62d9408c8ed702da24d4191808b1f2e018403c80b71fb21fcc32f88a113051ce6001899509d91c0608e845112ee025c81a800312ee383c27685570b8e18ec189892d1452034c5b28f031f8a003c0e88c2d0e01087e08e845109da025c26987391ffe087c3e9863d1b75087e228811d09da025c001821f00a624e42698e35125a0c544bb473988a20474276821f0006014c49c809709a638d4216c30f1259047608e85c8843f025c22883ed14610476216809708a23db408e84ed00060fe42ab80070eae255410f8fff0e7224b47b98df11e0624e44bb86fd16fd1ce60018955043e3ffc39c8f790956172c4b9840d000a13b4018810300ba360c4bb8523090a215c3fd81071f1a2faa39cc00309da2784806804b12ee24b419cc3151271087e001800709da155c1fc803106723de43aa84ab0b9625cc20684ed07f2087c4ba8691051a1ce43d487a312ee3f3c4bc475793b6134c52190048673000c806804b1c1624b208ec11d1ffe025c276800306723bac496433988a2000c04b842d0b5e255408e8fff0eae3de4276855707f23f3443f885b0f0a3db42e58451000625cc04b84ed081a12ac40f89750c363f8c3cd89790cf61bdc3408d071fb23f54031828503060ce242dcf6d0b9611440018973012e13b420684ab103e25d42ab83f910b621fe4bb8d831f462dd449c485b9eda172c4b9861b0d2212ac20684511fc61214594885904ca0a2c14289391fb22adc03c867f148a078c0f690031109207e2e589730aae0fe433884d91b6e314c70a8fd71fb224e4030800d0306188c13e83390a36148c81d85028eaf3db42288003012e16bc4aa85cb12e6103427689e1201a06ec0378c9d18562a344bb892d193625d44bc89391fe63f8c132869109521e6c6d08b28823b10b404b845109da000c2d783f90aae04743aac92d1e061bf437fc6f1128a0c1c4bb411d9eda114400189550b9625cc206809709da155c1fc811d1ef23f34255821f12ea1a4414687390f521bfa39cc5cb000625cc30d84ed0aae0fe459485230dff25dc7d18f7c843f063c2e5800312e613b433884d91b6e38547ec8061050202ec3f68997090a054e4bb81418de2391a08ec00309da01bc7af85e7143e03747be4097823a13ac04b8960819306a40668a22812f025c08e84eb02a611447b6800301923ffc0a085310d3224cc10f822d800605fc0ba8f79125e032c4c8421f89d6000c34c89330af2258c2e28965198a3f9c10f804f0092014449b8f79037a254a10fc4eb00061a64499857912c617144b28cc51fce087c49b822d01a22f4c4a18953037a) (ReplayFast.packedGroup 6 0x3d7443f833d126206241654a4788ba3902518c45109d60004518892d12a2255418989770b3e382a518c3ff09d600044a889551362266481a8976943f19843a545ff945213340dc87d50bfe12747304a19899a3d1a508c5671a05283e57a82dd0fcd27be1b98f5c930b01244c246d394161bc41ff81d516ca025c4f686d31b01277e27683ff16ca34747d98d89010527761ff80d3136614f40ee89d31eba0b8409a8ec493b7282c08c88a3035215c24eac73909d9274653384be85871e8c0c482c2939f1fcc46e88a118e90ca64538499114e126c3e985850e2a040464283bb0651270e2c288a709323ba2192c3ff0dee3c2212fc087094508c65b2823082cf20bc04d8499092e2a5408083b702ce0f7412f8325023d1d661ff86fd03ba0cec73742318de20ffc0ea8fb30eb2025c11889ec93671bc429e850293632cc479549a789721e8464b4999947601da3acc0d307fe1bc429e8a73012e140c6c087590d11265619e8f5c931f07544f6498583b6291a4c0c5590f7a16143558963130216fa4c1c7bd0b0a1aac4b185c1130302f4251497d8cfa35524b8c7d503760ad406284a11cc1258e3de8a188f67290c0268a2f199516e62ac87b30b71257e06c855b1e09257614b8db8919f06ec41748b18f1e2f82457cf5309de303a453cb2109de22163e08e4890ff0364740486f828213b242dc2831a4d08be04b80dd13e23d741698ac5045e1a2216fca4300ed08be11782df041d212e5b38c92905f0a745c5482d8f7630d2319c7a70c660a2c5ea48298d56270a40fcb6717251dfe3d08e848eb7075453982af1f59088624b849b040e1ca41dc82211b59053e3d0814f1d090c9e3ee8e8284431dfc1ef832704411b5e0358a908d5b1eb41448d3e8abb282c2d0438594e61bc41ff902f00963c4c1528213070a0b7c2ae45a183b627ba2cfc9f900ed15be0c38b688abf0ffc3248b0d1c1915763ad8732898b282c8074485898a0a3405b44298dee348a1f8c45d0b590b0e05d87f11a7d053e7de8878812f07547474079945e053a03bc64d00a6332a037c00300f201bc04b80770a5606e42758ec50a2203c461387d312d20b0c1d6893685873b1407884eb16ca3ec44a1825785ea251a03bc0770005049e258902680ef01e4275892b024e172412b816d00de01e4275809708a201dc49b831512d214a43e98c270b0624cc0bb816f1ef22844497407782da13ac5468f79030624bc03b855f192a250c18683f084af114403c85c91e5201bc04b8f6d09d6095c7bc82c3126e00cc18a8969163e14a43e98fe50e2e3f9c60087351ed218a4254828b0c060bf418489471286402c44586ef017225b459387f30d2a1e2445842c389d60b0c1f8cee112d10b0e12b8f7905863da401a84eb0a4618ac08387fb0fea215c4fe8c0312660c044a3872303ea0fae07b8a0484af13ac0dd84db0aba2a342cf8b27126e3da4317831512d22c7c29487d319ee3f9c2e08a11185e152c254865b0b0224bc499896d0d2a1e24362889f100e1f840978aa91ec1049e03c84eb125601bc04b812712d2095629487d31aa2251c17e82f3126e250c5398ae8824f01e42758451125601bc04b812702da09547bc818309d624ac49780770abe32542d0425580f213ac228806f012e2a342ca419b881a3fba093c06f012e3db403c84eb08a216542758ae7151a066c64c8f791ac63f9c01a84b10a4610346ee848481571fec083406f80f201bc7bc80971ffe049c2b7852b000613ac36b807908a20fac0018f6d012e3ffc093856f07e23da4275893700de3de401b84290da23f9c25482890b8e3ca4317852b06060bdc4a1894701a23d640d08933011606f405c8487091a1fcc4d888a1194d01be7b6807907d6114404b84290da23f9c38b85c700063ca42758127126e3ffc2b783f11ed218bc295806f09b601243568cff152e06dc65180c11c2e1444055825504ae2c9c51c87a30cb6274444f87e1126624bc4b68173072e3d821f8c52b09a60fc420b87039662110a10fc937043e3ffa36bc16d02fa3b140758932843f13ac10f456f89d615bc49b46d18f9e40a22cfc4db0a4e105c4af43eb80f2025c2148f6d09d6114409389371ffe17240018ae70b3e040c3688fe70dae3de43818d630512172c294872b09d616741f587850f2e1d5e6a6871312d91c0e269870287d7187434884b10d9a227c42c844d081a00dc7a68b2b0a4a0fac425886e8e0719245988c6c8daf01e42758451024e24dc7ff80031f5e1d32368c07909d611442e480030852049c49b8fff1fbe1d322cfc07909d6049c49b8fff0adf0c3c495442980f213ac093893706733ffc10fc31112d1049e7b684511ffe01e42758097024e171c0018f2905863da419c89690a521c5c31f8c010e6e1e143e787c50e063f9c59381d11fda12a432d821f1ef20a34367889f14f61f84214892b16ca03445328a2302da06845098947071e3d82214c28d095213ac0c78035203e02e4045893f126607c417c8ef3128d087e09385c700f2000c275833912d2025c31f871718021f1429487370e06074410f892b0006012c53282f9128d0ce603c809706722d94295800309d60ff617d894701e2316c2cf433989d6269a161c64118c5049e2e48079012e049c29484eb08a23db4573864b158a000c6318b2703aa0ff46b18429081a0b0c7f386910c36)) (q (ReplayFast.packedGroup 6 0x42e584eb12e61874145827304fe3de44a0893d0136076c117806d130a25e4644892d0cc21d141c2896f097215341128955007228d47cc889f12621b140d7868d0d1e20bc18a897b092e20b44bb4225809a2c3406140dd800213ac4ba813908a208940ea80dd06b225bc3d387a112ee25e42cf823114e63edc75c8955125a1b043a1851b1ef2064407443598f0a00042e584eb12e63dcc16f8d83132224b44aa8fcd12ee3de430d85230f1e25ec074816d02ee060c4538935126212646c240e99d9602aa06ec225000213ac4ba813908a203744b783591ef203a4496819113de283e4bb859f12aa3f3428f8a8293df0004228813909d625d411280dd12de0d647bc80e9125a064425c85cb12e60ffc39586190a4221fc535893112f2036437b85670a06151c3268dcb17d503a60008451027213ac4ba822501ba25bc1ac8f79097207541ff80d31f6608c45b2899900c225dc4aa851d10fe24c40d58e0913de2c2449e89450cca12fc44f8a7b05ea25240748a95126a32844a0487f83162aea1acc4b903aa00042e584eb12e60ffc02582af1e2629c449889770a9e18641ac892d030e148453585ad12f221e41178a67127a199469f4359800213ac0ea83ff1e2624c42a7804b055e29c44bb80d31f6626640da8985154e01844aa8f65161224f42ef8a0f0cca251425f8359113e201c09840dd844a075400084eb12ea172c4b9813908a20ffc7b982df1b0624b44aa89770c3621fc7bc8fcd061a251437e80dd1b5627bc7ae893d010624c419e8f8d1f162f54402487f800213ac7b9892d00960abc7898b0b037629fc5a78b931262229c4a08087126a25ec349816f074e1164194caad0291089600084eb12ea172c4b9813908a224e430e82250f0a14e47bc832912de1e9c3ca87a112ee25ec4bc887f125a06440198a3112aa147c7ce8ecb0ff528c6378901290ff1bc427580010a7a1cd45188715084d0ca625e800109d60ffc194892d00660c544bb86f113f621fc4988065030602ec3f589a9025a152c1848fda938716142638a430b710ca63c284eb0002034c0dc8a29064a2cfc4bc855b0f361e244bb897b04060ca44e145398002172c275897312ea187409c84510a7224b44c8896f0f4e1e844bb89790abe1b5c4aa8931007227562a78f98932313ac0008b0b0376229c4bd878f0f1225dc22989788a73000427589750272275454e82e392de1e9c4bb42258002172c275897312ea24e430e813908a20b8c4b7822512ee14e44968a8d1ef206440198bd5100a042c4c84a8d897200042e584eb12e618742af8955146a227c7c289a70cca25e4117893c946b147c00084eb10f615bc4c8c30911bb24c4467c9ef128914e625c80010b9613ac4b9861d07fe034c4d88a9d0a7a26cc4aa8f79006e14e47c289a708ce117c4bc88dd0ace02ec0c589308a7300dc06984b9000213ac44f8897100e29ec4e6810b126206ac4f7856702323b144a28979001200143308463127a0ddc09d82f1129203a449a812102fe34ac644894088c7019c0e18538844b0004275893906461cac00084eb12ea0b8c4b784b9127204e406984631ef208944aa8655006e147478c8931119e24f40ed807506ee39ec27c82d516fd233e5488138844b000406984eb02720ffc51d8b311996178c2ef8ebf0a06089449e80750ae22f445bf4225844a020c3acc1ab0231118e069872b000213ac49c8139130a118c32a875888c728ec4c842e38002172c275897312ea24e430e813908a20ffc4678f79097a28d44bb86f113f621fc498806505c624b4019818317aa02ec40287f3025a22842318f8485c7000427583ff13f61bc443f89310fa6171c06981b9064a080c4d989790e6a0ca42a586610e523e14171889f07c2201c19e8130946b000427589751272233c7bc84bd02721cac18a892d01a60c9454689790caa19847c2889f100e2a4449e895f126201942a9813106ba28d44a24a9189d6000411287598eb22dfa546ca4301a62cc40dc8118919f00042e584eb12e625d430e813908a20ffc4ea8b0b037624b446788a7128225ec3498459113e1f8418a89770de227ec3e9887f0b8224c42ba8587126a05bc1d3814c949f1adc793498587fe034c4c24a3183ba0cea36bc0d9035e1b5a1c2cb0b119d08be1548e7082730ffc2758001146210bc4ba8951045e25bc3d6813912720754527892d0326147c189830505f225dc4a289490de2037457a8d051eba0aec1c28f791f9a0a34541c3271f39293e00084eb146225d44a8822f027224e40ea896f0f5a12d42e589730c360ffc7d9823100c225dc28e8307128a3d7452689311e260e047bc8979032a0a345354a4d831a2a0a09cc00109d625bc25a85cb12e6186c1ff8289061e0c44181892d12ee2514069853d03ba3d747338a4d1262159c1be813912f224f400c89a70062012444f8f7914f6065476e4a4d867a048c0c6857105960dfc402893d14ce1994356422f800213ac4a883ff149a24e40ea8a4f125a0c4c18282f912ee25144a486f114e627ec1174a4f800213ac5268939146225d425a85cb12e625440698a29064a1ce45b289791ef219843d1828d1a7e227c40381191b1205b449883570595293600084eb12a210b400084eb12a225d41448a31096a0ffc51483250e7225e47bc86610f463e1444f880706220c0c4bb89450de2) (q (ReplayFast.packedGroup 6 0xa9414c893b040e19940788c591a7e2f2c4a1889f125e0d3c403854f1fe90906298804900021df210fc001067a0d5c1a7896b12861bac10f42378092171c00089650462088449742318a3a1eb430d818d045e293443c887508ce299c4d486cf079e0b2a110c1a9044108be0c68b68843f077406882d482af04e42288077000215fc295894f1ef206dc6de8b0b0b76087c49b822f02ae25a2117c077000206dc09c852b0092319405f421f836e04e4228857f0a562c2c2dd8dbd009201dc10f87c5044b15cc110c0cb1445087e03b80010671055e3e28ab51eb5054e09c84510a5e2cc41fb8495151e26c403b8001043d04e603b84ec81bb2f7c1954077800213ac03b8958812f159c281407788a213ac00085c700ee025c09c878501ba24e45068e79056225e473b867302a625bc3ce878b12ee25ec77686ab19b61c541108a0682a713ac73c8979056213346c1896312ee1e1c4bd40dd827200041ff84eb01ba25dc3788def0aba24b449e815312f219b40ab8f79006609f4033814112de12ec0c880bb0fd626a44e6810b08c623720abc00116ce0ad44b88cdb02ae25ba0a9c00109d603744bb83ff1bde24b4505866f1c7a2dd206ec1390f0a000427580dd200225bc3ce87911fe225e44bd866f02ce1aac4988f711ef212ec0c5810b100a1ffc41d83230fde00042758167126219bc7b88f7900ca1bdc06989d712aa00dc7448ecb016624f41328271010e076c1bc894107562f4411a8761129a251410c873d068e0c7209cc00109d604e44b7815312ee37bc4968225127207542358e790562167c5388f7912f225547cd81910a9a3e7428f89a4844b0004275815312ee0ffc378855d127a37bc49687d1027225bc1128f790976064413e8067006602ec3f687dd1f3a404c4aa4225800213ac0a989771bde24b4505813912de2d9c15a855f10961b844aa84a112f23e0c01c8f670a9a3e640d7893082a70004275813912de3fc40a98939014e11ac4968f79097621fc498830d119d054e00084eb027225bc7f885cb12e6054c7bc84bb10fe0894498407583b60ddc03a8e72844b13ac000830b119d059e37b866f0f9628420a9c00116ce0ad440f8cdb126a25ec38383230af600040da8e39105e01ac4a08931074e05d40a68813170104e600084eb02a6000426689711ef213ac50c89410faa172c4b980dd1272029c16f8d49125a25543398fcd0c3e148c49e826b01d20c340c188dc81bb000426689711ef213ac50c89410b9625cc0f3827101ba25e41918001099a25c47bc84eb143225043ea85cb12e617fc51481b905563d4c78588a70b8624f42c3893112f6152c033893506be04c434e83a701122a1206ec00109d60c9419140d9900e0b2a04bc00100ee11441ff84eb12a2037404b893903aa283421489790f4a1e7c4b7886f12ed025e00083ff09d6025c4b787ab0f4a25dc4bc8a0b0cde38f422540978002025c7bc84eb02a60a1c00084eb20021e7c3c9897912f60c944e1892d12aa00cc0b3409789d600045b3809712de1eac3d2879912ee25e44bd8a0b1051025e5b384eb0002171c04b842b027225dc4fd80d9130625e43c6897a827313ac3cf879312f226044bd40dd800213ac4a8807707fe037449c8a0d027208947bc8281127a19cc2d08bc50dfd0896235807682730004275807712a2037449c81391ef208944b78195045e24b41898a0e845f12ec0ca800109d60ffc50681d5085225e40698fb30da62d9403089771fe221fc742893110f2271470487ef103a211c49e80b7104619b41aa822b0482250414d8216844b00047bc84eb12a2172c4b9807705be277c4378955125a25dc30f803502cf063c29180e882730004275807701ba11ac49c40dd800201dc22883ff09d6171c09c826504de0a1c13d89411ef224f4357809b16ce076c339806d130a037436d86dd1ece39cc061892d0856177c00384a3046e140c2d8875d026a15c209cc00100ee13ac0b38f79027225bc216800109d60c444bb83ff0de2157449e8a0b032a034c4eb853d1366255401b8edd0fd626a44e6810b1262159c4bc866d08c60bdc4a2873713ba252209cc00109d604e20b3c00109d610b400084eb00ee059c188897707fe034c024853d13b626ca0b3c00109d601dc09cc31102a5037635784c9145e0a5206cc9fb0de20ffc62485590026140a04bc4eb0f6501de22883ff09d6000409c897501ba099403b80d91272059c7bc8285127a08bc4b787a70f4225dc4bc86f10cfa025a0b3c1d509d60004025899114e20b8a06cc07701ba00042758975051614e47bc407781ba0004275897502721144112893902ce3de4142893d045e25bc118892d01b2146c28f807712a903660c884bd00020ffc275887f1262036470480750062344408389790ffa27143bf4231800213ac09c897508a20374112893902ce3de4142893d045e25bc25e83ff1f6608c44cc807512ee255449883598a3a21fa117c0011ef212f42e584eb12e63dcc16f8d8312be24b44aa8fcd12ee24c430d852300ca060c08387fb08e61fda0b3c00109d6089449c81d504ca0ffc0258f1314e224c44bb822f12de12e42a78167125a061c29085ad10ea26a418682cb132a25120b3c1d507fe3c4c025826509d600040da8985161224f41368167128108be0258001161629fc544894100da09b449e422584ca) (ReplayFast.packedGroup 6 0x1c495822d129e0c5449b830d128602fc6b184b50a460c044a385c712ca029c7bc8035016a03a41328279050a24fc49d81ed02a6305205ac0350afe12d40b6817703060944499892f127e30e41d9816506e609e404382a307c224ec3c28067139e02d2053c4510002133c1c281bb055e012c18e893f150e03140538b9312761a4c035808712da24cc332826d0d9224bc1d3889f02de297a05fc1d500020fdc20880530c9a02fc2d78217092a1b04252896104ca146c7bc87a7032221fc535892f06b225aa128c16d02ee0944499422d800e000403b892b02720c4c187830505f225a449b8943128e29cc379871b18121ccc39b8d630f0a146c4fd8961032608b4089846b0f860d047bc896b020e266c742422d8966064c0008b0f045a041c3fd87fd10ae2714523843e845b000458784b3032607542e38965006200d410982171ef207b413282a5127e29ac49d869312d6216c1e7889f045a24ba1a0ca0b000200c401c8035126e3de40ea834088c7119450f442d9cbe08ba1b2c2b106c910ae3e88a0b0de62ba42848e2e8853198474343ff83660f921fec381147d0f3e06b8e9082cb0ecc07b81a707ba05941b083ad86e6047a1b2c71b1e650d6637c81dd83ba298a128c0f704a10d360ee86f314c5028e2c680a286731a4c139845884a715fc4fd84cf0fa606ec2e0422587763cba10fc7bb1e5d081e379871b1811054e2ee85df195102fe1fb805314dd029e3e083b5110a0f841b9807586ea15ca006c5730b75001e09c845100ee000400384a5001a358c25a84b70966044c7bc8961009206dc6de857f0a5616ec3e48224801b14bc1fb84110e05001e09c845100ee00042e38007001a25a42988a0b00ea24dc0ea80a716ca3d0c0a9898f08d6084c451894305363de410f820712c22e5c38d8acf0f0a1cdc06586e3129e24ec4b5892f069a19b42a68bf1021501d60008139000e01dc0068969141614c403a894f0fa233ac574894705e2250a03ac5311416000403a82f70e6e1c6c4a3407580021bcc3a6400d800204e40038077001a24dc0ea8a0d16ca01d4132821680eb00044eb8d6308d63de4053894f16ca075403a89610a3a1eac43f892f019602fc0ca8a0d1da6347410b893312760a6c033893f01120e4c650820593ca052203ac001014e253c5b2852b04a500360008139000e275c6b1807715ce11442e3800d1ef20ce44b0851d0622253c102826504fa09c449d893f0ce61abc03a892f0ada21fc3c2879d0f221b644b5896d0bbe0de43d88e98840b0004188894f0a3a00dc104861f05fe251c10287850f2225b4355858b05c50816078800110fe24bc0d580cb1d8a288c2848505000a0814000893313ea05fc2a58ecb1ded0ce60008139000e01dc22882571345003609c800700ee0004188800d129d0cae1508a6c86471fbc42b8e1d016500360da8b67056a01240068e3885c70ed443e4257837220da10fc21f046313343e78f36845b21ec117421f899a15fc0d68573187d054e29886f301a23a2c39b40078272114403b800102a62b9c089800712d214c410f86991ac6186c50982311ef208b46a787130a2e25b4763816d037206ac4b0892f0f2a15ec300422d80022b9c3c287d30f8e1eec4b0896b12da08b4330854d0d1e15ec58a86c48463000402481db14a608c44a180f106ca3d5a089c00112cd001e09c800108a2054c03b8007126e2d941188f7905c6358c08981b90356258449787a706b1044e0008b6504623de451180cb125e3bd44a1811304ae25843d3887e84af00044468256822700045b28ef51286146c6328256800f000403b8ae70c32054c09c8451000e05b40dc81b5033e06ac4b08f79126624bc2b687a705160194085887f100a146c28e87ef14ce18cc6b18ca1016e1b3c4d3845900620fdc24a893f010e1964332896b0d1a177c49d837907563a62003c00106463de41958d630672001c1d68037051608240008ae70c32171c07881130a3614ac284850512c208143d38933139e05fc31980bb10f238a219cc0011dea3fea195c0010a5e2cc47d88ffa864b0a4413043238002076c7fd431d80da2c42171cb650a5e0fdc746420581460814787429581e23b12006c00d144508de0248231836a0abc511800d1449087e1fb89b083b706d40248ef482af1a4c22c415382a604e422880770002055c4a789671ac608c44b4853103b61e143d687970eae25820edc00112ce358c11889690a6202b42e3829509ce258410f892f0196076c49b81d516ca29cc4f68115159e08dc10941db832a0a342e3800112ca186c01b89cf1dba24ec0ed830312861bcc121c37d05a9087e0ca828d0b8e00044b2861b00ca042c10f880513521fbc5338d1f1086121469f8459006200dc1e882430cca24dc49f8c7b12750a56298828d0b8e00044b28295126e29cc562896b0cc234fc44f880705be24bc06581ad1eb50b7e0c480650aa604b214ac28d0c36000401b89cf048224bc06581ad0bde14c47ac4231851a171c00089650c360a544b081950a3a08c41888a6b125e24dc4b580cb03aa0c1c4a183811c750a56000852b062224dc5b2825380020ff2128c3c316a509060c48c8a846f081c288851504a60944251415782a604e403b80010b8e055c4b08965129e3de44b38d6300921eb411b89690a6238dc120893703aa29cc4f6821304ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108435a8de11e9e27ba544c4990c292a1e52e8d96950b1c646574a838a7a379a369c03f0da529fe0da8b0894fb07841094a6f8b22394a536c2651a35298e132888094bf039c7724a4d807a06d40768b08948f14d43e981b91b1a13ec59f49cd8a6e06e44e64a418a6a1f4c0dc8de709f22cfa51fc55b167d28d63298448946315643e28b3e944b10546224a1f882a0fcc6cb45f1819e06a408c44538f462cda0d8c03f0b8e07dc10985f10429037e29a86ed0ab2114c28181b101bd26de72689b69433153c19a4a09807e025452a8a0894231a5c42a4a0f83be1c0a504c20d01aa0abc0da89551b1a021427984ef06e60b441ee8f11027d27be2cb84a280bf017c3b349df8f861a2a3b1c0230daa128a197c6f51dda1f4415887111bce28f44ef84ef09ea0dd43b1832f05a1277e1ba87cb07bd08a610d822881bb072c1b882a3046625c406e83dc93bb131c501409781b6025a241c5350dea03543c98de70b6e16d428184050c7a120a04bc6fb012d276e00d8dd893af1bd44eac535139f1f4c6f349cd8f9a156459f477383ee1c5c211863f0c2a03e463c8c5507961dcc68043cb85da0f2c17549a3812a15fc4d143cb85760f2a4e1c71d01f207fc52c49bd836a33221f5c72307d526d60488d47184526c6294901b0da207dc31f84230e2e18540e582131a62007414789850d7d26960e58ad693471a9c72a49a18a1e18524cdc71d09d126663d08e7e932b1f4c5ff49918afe23b24c7c1ad1abd0b161628e2e930b14a42bf8bdc93071c745fc49818e3a2fda4b9c0ef084613ac51d8045136a2ea424d8609005d0b4e32f826d1c3d083606a81cb054a0b4c10684f318dd25c6167850105990d66317835892cb14f46e249638e2616043bc495f89da011c4fc84190ca602c24abc64f0e7631cc39b43ff86e60ffa1b2c1cb06c925561578b60926728ec02b8a3291bb035429d8fb4919f036c74048cd8f163a8a459c84d081d22b63cc8a4a835f113c4fc807880e301c40d780db1af12216199811e90fb171c71180f31bae006c60e872490e71f3475e486f81aa3c0242dc043021d212e1fc86470ce22f1241dc64b105120de38a873485a700fc15282d303e60832417c41507e6131c54c482d83b2090a40fc64b103d20a602180d50a7a31c240fc3f3008e3a6a409c0d50a7a00f46d447b3878a09821c1c6fd01aa14f46c087350bc60e0c38a8bfb147d192620a83f30c92365a3d8c64309a220a23cfc0d50a7a06d46c6479381aa14f46c642b9847608f410e82b88f1b035429b81b71b191dfe01f87f88b83170427785be8efb105467e464d8e861bf420a83f30c9a011c6e584f5088d1d863e685591cb51d7605083b103f20f7c12d83611cc91d6e266841507e614cc602475781aa14dc6e843c987922e3a3a6cb67012a27a23a1c1d30c8e34da397cb3101aa28ec6d4470784fe199425f470386e6036c16a46ff8576047a357c5f9039e1a22339c7211ee918c6291863109621cbc456885714ce350c7a540e5834a160c2e040e193f613ac00380a91aa21abc3e980e50ce606cc07046f781de3082375c54d143d1b86323800709d602a43798d66840f001c275820701510ab615680c901091b7653e806e8da70abc71146c183de4062357c7d3037219ca355ca5d1d3d19ce4fd8d5c898729cc00380ef0a622d941b48d3909860f6c574434d81ea0d32337c41f01f226f21b4c0ef06d104de53d84690176152c0b68b3e81cb2ba42f18c3a80eb04dc03a80e486d32d944ff42d385a60da416a463581de00f4651432f865e1d1a05ec0bd156d055e13b81568c67025479f45ff83e617be0e98d9a8b5f2cc46a045a18a562cfa2aec2af000e06d42ae459f83de2bda2afc4191a5915765b18ab68a830b3c69a87668a732c5c4398ea48a2b150403c44c383a634c2039c4dd00e6130a288c6471d5511ce3798e4688d715f4430446789a2113c04d8a41065511961d881f91c0d0fde2c68c10870b15fc29587c90b810d961538d3086b312dc21f42e38d56162c3df82e2869b068c45943418832011c50442558d56395a003c001000e113c0374251878a0bb2116c61d119907b6075851883bb068c63341d58b0603dc6a941658b0605920a9c51d094e188434887a71c7d04e63dd8d708227018c74440c58c6a0a2436640778bba177c3af4007800e01dc4ab40bf853e2b2205ac9a10ed9029e07b8518800f01dc000813908a2001c495822d129e029c05a8d63017e044c3e8842b12860c24179893706ca251a05fc001018a258428f8b0f02a624dc3ad85f91ef225ac0c880bf0efd054e00080390612250c1a689d5125d03160008254816b00041fb8f2b00a624dc17e8309128e081c4a140a780ee0004116894f0b8e2594003892b027211444b48315061a0c0449b8943128e029c0898a0708d639e41588a0d03da3de44b58b5d127e00c40298d630a46187c05a896103223cc405fc99b1f3902d6158857f0faa13340b28d49126619cc0bb893b04d603a2053c0770002001c495813912d20c044a3830d12860c5449b822d129e11447f480bf1ac6148c25a80a712c21e9c05a8f79006a064443f80e9125e09e414281dd127e24ec2ef81ed182902d60ea85c700022594360804b0bbe2a540ee893f125e1a4c2a7856f030e21e443a8a6713521b14233812c814f000409c807708a2) (ReplayFast.packedGroup 6 0x14423f49838f7627ca293cb950a4e260c2284bd38cbe2f4a552c06b154911160258b950996104c1fa8a8f08891aae15786ab001e2b3256dc71915b606c25fbc42114ba27e42248499152521be37e886e97eb1f4c0dc8a830a0236325f9c1a718212fc62648a2f16091dde0fe87768a931524275854696272c4c557845084bb0ecc0cf8dd284b7097412d83c50d712fbe483844d17cb2e044814be1808a131c52e8b0497bf10840fb80431db20d142cb48af899a22ba329c9f90ca516f627c85bc942b269c2a68a1497b313f428080188ca7194c7cf433b83a20cea5e9c1c9110d24765ca891c8a87150c39b40a78e46029a55fc7170c7e18524ddc007137607c431d829b157d2ace2bf852b15652f3e0fd8ecc957f084462681cd157d18e620e8a3b0c722e9e2648f1e8a4f107429384c7174d2f2e2638a5d1e3d2ef638e8e52968b07c45a24a7f8d4e29fa5a6c2ab16992e963778e2e947303c451d8ba50a32125c796475994760144065875892c7013c08747138f72258a2c0c7130b0228e25cac0070b912c0632989f909d63bf465949df8b160ed410f463788a21a9c2688637000e012c1598b7b17061f0c328868a8db710743538f50863b01240da831c83db16340f642018092114420e800700021a9c26886371ea21b6c4ef820101e22ef24efc6370e2e2e541598b830f8627a4580868a8db71344003832b054201b436d89df0dbd2ef62988637000e316c4f44bb3813216342514ba9883a15fc2678a60974f190478f4ba180da3452522c06d148918ee31d8d7e972f10743588e56844301241104b35809206a459a49a18c76000c21086a7171607dc4d04b8b812a2e2a5c7c28d1e750af6282895c80b3016432082bc96df1e5434b8b6e97171a9c26884a2965f18dc3538b2e943b28745b7446b8d2a11aa5c0c4eb1e892dfe2e585c8960b2c142244b7d89a20ad436f4b7b8c762eca5bac0811d852db632d86e519f51ef627987bc96d31bd43e88a8296cf1bd4505853d0e751da637a876909ea1cea5b1c6f51416362a5b0c6f51b152d4e37a8e46937307dc3bf4479807e13744dd84791c5519d633a856313712d1e31c8aa987da290c6ea4a7994e61cca50fc2af007e0852269c043104101ee1b880db00f5110e20d83ed1486134c0208442852700fc1494a0f81aa06d45268a8b1bb6363415484f303be29e23dec565141d1c9e5218d7c8c8b191450f45b9899a1a9c21085c70c7607dc30a8b4715521c9c15385850f7a16e45de4ae3808a28ec5714b4f8e221edc6b78344965f13446494a7f899a1f5431d8ca493d31c5c2758531173a31dc39b44d5945e13545974023807a137453f802313d12d1e0218d0904260a9c0f04b3794763662595c0430562388a593c1f30ff101e651d80788cf319e435487d10db12c8e31d8d72964318ec20d84d505a52c7e37687c715052c4e1f68b128abf157c2764ae18a7a113c2ab84db036e3f242dd87b91bc51b0653986c088a7196c2294a3f836628fa557ca5d13f22b824aec41500822aba0f7c1ef01422572589ca5d13f22c4a58dc7bb106d2a2e1578a02944300fc54545b78de20fe45398d3d0a7a1cdc6c08d930086171c3dc872901da07cc5918a21111e16dc03e85e71c29221635c85930e520f0c0b58263110a2f6258ac299162900a615780289633010c2e386f114e614f46c08afd0e6e1ca471183db1edd2c560218e6c9627135c6ca4b11808e2f5c0168ab68053010c014495d8d6e2572587ca3b1af92c3620d864109ae0b4a544c9f91af90a4e26d829290d3196c374886894a318fc0fb8d688a5b108431e852d116e2a24223432587620c922cdc0ed0a7a06e43e98a5113b616f441b801f0b361ae41d9816108ca0b9419982629617158c6144ae1882a2b82094c57d0251257e000895e82a700dc0a940e9806a03a2191c4b706452bde257902c954f13ac55349b5833a26d21acc3e906b1277620989dc92e7171c4b9464d889e19324c5c51f13152ba606d8f9095cf14bc68c4ad9899a3d02300c18b0c012b5e2088e2c952f14c477f49d982fe27624dbc4bd1a41268e3258a9685a7011c4db420d8c4e0b4a02ac0550419139627289a2898713ac26143838f5e0e0a28ac44f0a291bae3d086ea8abb01542ae43f781ee0fda1c2c4cd070908963dd822490ff12ec43f43398c3a0ce2242c19509090d463128350955b113c6f24a318f8236124c1c053190d255629b8aac91bb105c4c146ab80aa255202bc05711b914fe29a8a3080eb13ec03a43b78a7e1aaa0eec3b703b90cae268832a911b06e44464ad3809e3bd21a2c63706892b463238d249147190c45146698a6a19a203cc44f00f12b3e0c88f9c9593159c6cf4ac58b8e37b2561c0071e512b06054800112852aee211804519c92a2624b801d17b915962b28c6080f701ec6df4a8787da106c5434a03836a376a2f4c03f0bd1223e53982128f9b2a3c44745a18f9a1682327c2b10c9e34c2014cab7005229fa447ca03111e2a2255ac53d1ddd2ab62ad81ad167d1f263e48559202d2aa66848c4d0f7a1c9a53ecd0914fa0852553c2b30086193c29e8ba71a1229f64ab80290a020452432c5c903ee010c506886514f92a662108cdc952f0ac43e88d310bce39da0d8ca730361119e1508466952b03b46574a9383fe2b0a548c1ab1b0d2a365928d3e93df)) (q (ReplayFast.packedGroup 6 0x2c7c46d88ef1232297c49181c711be0d74434817501b1174e21086a7165e282c5498c64846b238c49085d3046a2484276800311c6175e5268b9a83bf0c4447d41998332237a05fcb7f0b9602fc1f3840909e2101427b84eb09fa238c46989030006077c49085d711f60c3c46b804517ee318a2ebc003082613ac2eb891917c2275c20888d68baf000c27585d711ae18f427587370e32176617e88f28baf18f42758d8f008a2a0c52f813911b61e1446f8925055715ec30041df89d6240c00188d311c6104c316831111f6077c48c84bb0bae235c57180450555175e27583ff862a238a0efc4eb11c6234c481831111f6174c3168003082613ac3ab8ae3037223bc48f8b3f038e1b9c32e828b097a1e1444040bf96fe02fc4b9892109da077c11ac8fb11c60c4449041df9206238c469823503be0c9618588ee85572a4448f88db0cba0a2c3d38bc70215077e47182ab1232000c0ef85d7123d077e47182ab123212ec00184210c5a172c18a88d701aa2b8c47f83e90a3a3ea442989a91bee042c49188db0df61f2c5648bd10cee077a155c74b000508d648180030c5a234c0e085d9038a071c47388ef06e20c94475827107fe08d4155891f0bae24643a5c7570ba5175e5b488ff05fe23cc39785d3862a235a1ffc003084200c4019803711ae23fc3ab80d515c628ec48c82d5123e2a4425d86fb11b6248c1dac0651ac108d648181c1038a239c0e388ef064a0dc42e985d70b9625c43bd88bd05fe23cc15d88f7044608cc11a807f0e061bec49186830e8a1a9c1da89250e7e1e1c3a5854d12321f541ff477b838e23bc001890311a6216417f831511e6235c3ab872f123223fc28e8358876b0ed438f877a864b000c35a80a1064a2e6e17f88f292e702fc2758f5511a22dfc27589731226242c18a88d5142616925c8c52302ee03a24b9cb7f09d625cc47e8b8107d212ec00184eb122614747d4885113fa0c5446a84eb06220bfc47c88f10e462be478381ff169223a448b85e511bd2da61f484bb0a3a3ea44cb88990cba0a2c25f4973800613ac4b984e0817f2dfc05f8b6909d602a25b4c8e30822235c001880b91de0c0c17888fb101623ca37bc85f1009104618488ee817f2dfc20888e311a6240c27686f711fe18bc5cd8b6911ae2e44145828704e2247c47d88eb14161f4405f4b9197b62e4448c4bdb8322147c0744b699206000c37b88ff096e18bc01b84210dea172c06a853d0f26120c2818de702da24642a5878516d2247c32e828b0d9e2f6c5ea889f00ca21e453d88db0b5230cc6c780970aea021c72787d896d314f45b48c6697372dfc48180030dee108437a85cb1736235c29e84831bce139c3e88c6796c6319647d8c6385ee23ca5cdc8d30dee23fc25b83e91736133448c8ba5959e147c3fd88571f512e6e2738b9193ae0c3c47d46f78006108437a89f90c7a362c6cb88f305fa235a296cb9111bd10465bf84eb000614b447e8f5511a218bc5c083e916fe000c275872b0b8a00dc25b84110fd61fdc406885306b210e428d840f109a21b437b890b0a4a19bc65e46f7806e000c38b841d09d62b3c46a80ef11da07b4575857511be245c0bf8d2b029a23a41c383a503fa39a44784411935218bc5bf8b8109d61c5c20888f90dee1bbc5d287c718522444668851b0a520a2c46a890b032203a237bc62f17020fa400184eb122a199c37b8c6312151bde01b84eb021623645cd891105161e8450b851b0a3e1bdc46a4b9b89d633145cd88d511d2064428f827101d110465c084eb16fe000c01b862f050e104448a8c651216319c48886a714162e7c7bb4c678f4a06542a684eb1a3e29ac43c851f0b5223542ba88ec98cb000c2758c63930a19bc077893391e2227617e88d488230a1c5c084eb16fe00dc31786ef0822242c294901c8823000c275810b032a236420889111a3e1fec4088acf11aa23b4298860f0aea162c46f889d02991046377871709d6282c3e1873119a2146c07488d481d703ac46f43fd882224ca06bc0d703a20ff211cc235001e08e2630c4bd00ce217a34cc69911bd292638f8a4898b31c7c5374b9594e62e5420989f900a63be262ac00100dd31365058c4c98a7046c46f45638ac6368a628c04f023131363e88c30989706543d28e84935f0a944d74c398a6a1f4c61c41a18342237a5c9c4d1056a2e4a624c2b51ece127c4574c45899638d2513c0490352289a61fc19d11bd30e66f384f9099e33da45bc3f50826132c45b4a078dda4072308cb95140e18447764c35972a28345dc45898b12237a399c6f50e6530c638c8d7082731c4409c4c2f8f76392a616c19f11bd2e760278b9d152e2d741ed8ad298572e547f58dff08a1277e353841d09a22eca45ac6b113bd1bae37588b5134d30a63e38c278dde379a611cb9519e62b5c2284c158d6a0a7404d8e62864b07ec1924bbd9cfa237a509c41d0e462aca1e9c1f50e46013c0788e69195e074456983d31599135666081d1195d105e5ca84ed082e18e426a845093d328340278b95000e27b40e889e8852b28a414a49358d4a163c3df8bbc91bf284c27589350002237a607c29b191d30162098c0393f23c7a026c04d08fd1fe620e857f0d4e345a14ac1b90529004e1598a0d009e2e54003800113da1fe400981d103ea27a408084ed0a7a04525fcc4c71c692e9e2098ba693e7) (ReplayFast.packedGroup 6 0x24440a488830aaa197414689d11021114e5bf800303ee108425983e90a3e114c27584bf06ca220c04a803f1d6e28aa25fc6270c5616f436d855488a7147c5bf8003084212cc1f48453123e189c1b28883012a00fc18982f90aaa23cc5398a931d2e1ac446f82bd1249114e28f8003084212cc1f486a7141a26e444183650c56155454981a585f223ca04bc003084212cc2ce83e90b96025c2de86a7141a36c419781a5110600fc5c58b7d15be26843df8596834b147c50686a7000607dc21083650c56155436d864f152613b40d288b0880b0bcc477432f8eee235204bc00303ee1084259859d07d210bc361865d0c4e0cbc2aa851d0f4e114c27580971106139c43f836511b6235c067804303ba06ac6c689db09de27d404082a310422b344f788ef038223ac37382791101025e27585cb085e101404b88d714122934477810385ea23ca04bc09509d6167421781030a8e025c241c30d11dd025e157803f09d61e9c28e86270cba07dc25983e91042287c56688e70c0607044c488eb04da12fc440889f0dca21ec491856f012e236a229c7a70a3a189c001842107d213b42298883012a00fc54c8eb701de17d44784453815212cc43f88d906ca23540218cd486cb06441b2432f8c4e000c0fb842107d229cc50f8883065e13b40548abf1762127447288ed050a2f6c46a432f83ee108425984eb027224943ca81b3065e235c28f8365806a2d62197c4eb03ba363c46f82ab11b506ce275818b0322236c6c788d6834b072c1974085810a242c2758918810b000c5f280bf16fe10840fb81b3010a02b415281a50aaa29cc1b284eb0db62afc4c280a90d6a00744d882b704290d961f484e5034a15541b289fb14e613b446b83ab85f20c144798b6111dd0d964fd81f70842172c0218a51111e09940e0899109da120c503886511de248c2de862708a5069627283e90c5603640d284ed11aa284c1a3c2fb11e1069639581f7084213ac46b80431db2237c0be81a50b7a197414687a90d9e227c53d82fb11e629540438d89016e019446d41a59452010c27581f7141a16e41b28d890426239c46d81c10cd6267206cc18f006a0d1a042c883017e02545bf803f1532133c1d58be509ca06cc21083e90b8a16f432e86270a0e128c34686b1010a06dc0d282a50b6213b446b80d90b7f0c4c2aa45b189d63adc51588d48b0b23ac27588e88aab244c2758920854b23ec27588f8810b0304063806104ca0a943648085113e048c42c84690a9616ec2df851b13f61f5c21a8749081e1554424884e8a0f025401f8a99099e15d42bf85850b0e13b447d892511be03643cb83971242141c063826505321b3c475889f0d2e1f84460814d0e1205e44798a5511ad141e0db831311ad139625284b5096e220c2de83ab807e02542108b8b0d4e0acc5bd85b1018d06ce54f8883096e0fa43c388df036615d42bf849f093a13b454f888314fe07dc2de83ab0ba6010c3ab89cd1482362449188a70f3624821d5c03502ee25c43fd87f50fde27f459d814d11d60e1c77141b387d21e1c46f8a9f110629fc27285d3006a05dc2de8627036613ac11a83478a462d620d9ca7f07d22a7c44184e50ba616f43138177006a07dc27689710ff61fdc3f7885713522cec21f850711d6148c0d982970d6a02844c483ab1242236c47b89d700ca04ac1a388ee92e3041c2918921126729cc4eb87d3186222c647782f311e5139654f888314fe010c75d81b9145204642768d8909f6035427289cd167e1e14453c5bd1242236c47789230cba01942a986e706ba3e5469d4787953e220c53f81f70842027c2c381dd0f0e174a441c8d109d6234a3c3c03510d2069c3c384ed09ca23cc180892089cb1f4c4fd84e490d303cc5f94787834e13ac64080f5183e16f43138507132e08d44748917113222c22e9c5d30eef13ac46b45d389da3aec46a45bd923e13ac48845078c4e10fc28d8523046a13ac49087d309cb16f46f3423589da3b8448941dd80863b6206fc04713b9036653989fb15b603fc3c681b0817f2dfc05f80030b9603642758b8108123d5411a88fd01be0774275800308420254489891113be1344272825511be242c48b851d096613843a688f9057b0e5c28341dd89d6000c48886a7165e282c5cf8f7a81bf037c15e80df09d6000c47c81dd121619bc31a893283bb0a2425a86290cba0fa427587ad0d9e227c42c81dd11aa147c6e141dd89d602540ee42bd89d6000c04a84e111f2077601e8a551eed037e275800301be242c12984eb0c6a138206fc6290cba0fa427580030972037c0ee80ef007a06d43bb80a9122623a466a87a704e6236425f854f113e217443d811701de146c28289b511be05d4714423589d60af47a441dd89d6138206fc4b90cba13ac0018ad719c623f41f481dd01be237a0eec3e909d6235401c851f1b8605ec6ee40df89d62b5c47e800319c618a42c680f503ba0d345ee851b11aa23a448b803904e6284206cc0030b96238c2768903046a2c4c20288ff07d2174c48f865d096a036446b8039061e23ec06f89190a3e370c42b877b8ff6041c17e817b0e9723cc6ef88de81bf000c2768b1311fe18bc26789d713f606ec4538f0d19ee23bc06f892511b6152c0e389230f121ba41ae888281b3025401e8a5511e6036417b88fa81b300f458988ff0c5e0fa46c7879f1482))) (q (q (ReplayFast.packedGroup 6 0x29ec0858ca11262237c5488ed3147613cc20487e707d2071c4a242d3810a013c0058001056230d45ae882b129108f6042800116fe08f4496804f1dce12fc142826b06ea250412fca0d181d08f61328b7f010a002c0008a9b04ca0b845bf808501fe002c00086170c0628343208375081212f413c83e90a4600d421f894110ae2d143fd88df02ee041a005c00b010a00044bb420b810a0004496419f96fe0214719819e838f1b9c5e9419f810a00045f5415f8f8231620aec413151e131c7904125a02a237a07ec1bb1891002e04280ff089e00044ac82d316fe021407f84ed0002002c0ae86f509f213cc27e81250e3203f40cf8c310f0a1f441ba865d097a114c2048413172a301424a83e5093200c4314828b0c2a1b3c0f18899135a057c105419f941629741ba8453081103f63e98b3f034e03f46188609150904960428001024a24b20aec00b05a62dfc27689d5033e1024229815d06e9067e5bf808501fe13b40008b9513f218f41f287370e3224b417e894882bb0b4c25b83e90016021427680010c220f94317842080170b4c0568b7f01fe13b422785cb14822c7c29e815d0c2e181430386090c06282c5398a5d06ea1a0c27383e50812197425e828b006e0fa40e38a830f0a1eec367889f112e29ec005816d033e30cc2cb825e8017021407f84ed01a6113c0008ec50232002c00480050a06152c2b88acb097e0ddc09d823d04760a441ea822302360ccc173c2e70201071e1698b7f02ba29cc1f28a0b06ea0a2c30b808501fe13b429e8b1f1482034c37186f509f2071c54881ab000a109c6e789f4838f1974042800112f225bc4a289310f420d7450a415d96fe0214276853d01a600040ae8c3115061bd4213819f0202045402781c6884f0214276853d01a6000462881c7884e0f920aecb7f010a13b429e80d305a600043c287d106ea197425e84f707ca18a414586cf112e13fc08c805108120fa40ae86e30dea221c0afc1c71289057616987d106ea12f43c2865d16fe021407f84ed01a614f427b83e50c520a2c367889f10b213fc08c8051081200c41f48ea1081602b452084e7000a002c7628897163e113c00085030e6e152c2b8860b0e322b2c08084bf06ee04ec0ae815f094513fe16987d106ea12f43c2865d16fe021407f84ed01a614f427b83e50c520a2c367889f14f6225c22785cb163e1a0c000816d033e0f6c1ec8547022a13fc6c581008a8f02140188009000a02ec11e8067097d13fe04280ff09da13f4371849508120fa401b8887017607040308bd889ef00040278c51022a067c1ed8bb9020112fe04280011279114e31384b707d202140008421925a25bc28f8364881302140008f6887cb0214000893885a72dfc07f84ed05a230e41694375810a00044ba42e181fe113c042800112b10b4e04280ff089e00044ac8b7f010a03fc27682d1153a2cbc45b800112ea24b47b4896f096a189c28f83e905a624e46e1803910ae265c3fd8899020e05b40c3817b05fa0c2449888df1292251436b83b306e625e41ee826519050b4e00084ed153a24b45398e33055e2ee4092c12512890b4604280011ef10826033826b15961fac05b41e180ce09ac59640ff98aa021206fc58311bd021641c8084817f34bc46f408597de017e5bf80bf17ca021410488ff151e104c00184ed03ee011c06f82d317e2246425284cb0932126c48f88830c2a2a6432e83e509e213fc27b84fd06ea077407f805f0aaa1484312832f0d9e295444f88f3100e042c17d88db15220a9202fca8f09da000c06f89190826011c5f8891f03ba07dc16984990996220c24d8a9906ea18541f284fd09ee13fc27883e70cba12945fb8711124a0b8449288f3054a0e4448c8195123e172c10982150e7607043ec840916de23ac14788e703c21a1c4ce88db0702017c168440991e6299c42283d105de0cf44778fc105a20adc343805f80be0b02170c04709da2a3c329861312462bbc151854d11d6239c5b78acb112d07763d687a70f2a0a942aa8139124903fe32e8a9903ee21fc46d821303ba0cbc07f87190aaa18943ef82e081ff23cc07f82f305f223bc15281cb16e907760fb81dd1522295446f82a511e60af4492871108690f9632e82d3094a011c5eb84951b2e155428d84f509e60cbc31287a705c2299c367837584ca0852170c19110f20c347428313060223bc49182a511e60dd417082d08413172c275841d081223f4001804703ee1f3204bc2b10fa239dc1f28b4d06f61a2a042c08517ca02fc5bf8003084207dc04b82a508a60cbc02182090a3614742aa84bf01de2afc2508a98897f000c02181f7111e0704528826514e610840ee88df030212cc2ce83e909da12fc48f865d0c4e1eb43678881113e1b8c3f087370e221c644928f6b11e512fe52880430842172c353886517be25943b18b6684132dfc001842103ee114c19781dd11be12cc15e84bf124a082427487110e3e1554283c2fb11e508265bf8003084207dc0ee88df09660af449286b10302010c1f4842f0412171448f865d0c4e1eb42728883012a2954479803b04ca294421ac2fb0aa900ee3678a17113e00ec42c87e5116610d2272c7ad0b3a02b414684e70d9e227c43d8a7b0b5638a42ba825f090912fe001842103ee077446f8181008613ac62e80ef122e23a454c86b113360e4c0438095157e) (ReplayFast.packedGroup 6 0x7840808051097d0676029847e82bf021407f84ed0002189c3128409172a25da08cc085009e0b84005800112a200641208249051a08f425f40af85c22dfc04280ff09da002c0008951003217140b68195031e05f40c4896f125a237c49880af17f214dc2c389550ab610243c285bb07d213341ba865d051a189c3678a17113e2164750840f109a21b4292811907ca013c76b4119810a002c000831112a102be5bf808509da129425b8e35081101460e68a64803300c40058085000201442048019007200dc4a8892d05a2020e026808501fe13b4000808312f202bc4b781b70a7d02be0428001010625e431784b316fe021427686ed0a7a034c005800112a204642f88de7033a24c43e187af11be153c1ba897b0cba0a242bd83348107021400084ed0e7225bc259800b010a00044a8896f0f4a1534333874916fe03fc276853d01a6113c08a81190be205b40ce89310ae2237c080835705961c6440489c5117e16a43a8874f0aea15ec37186e90e7a25ec28189450d621e0c00b82db13a500661f28051081200c40058b7f010a03fc276844f000225440af892d01a6004c16884b7038a25dc31580af12f20b9c498818900ca0cc425f80830cd62674140824906a607040e4880500322f644a287ef103a13c423b82d5016e08ac08a836d17f6021c10c82dd129a272416d821b0c06098c4a0433180ca002c042800112a2062427680d3039a2f241ba865d051a1ea4367889f100e04ac19e834f128a1bec7e042e780160214000895109da40c40e886fb079d0b4e37385da815f01442048085000207144bb84b702be24b4276800b12a20fa40188667015e25bc13f8d89126109fe03282df0aa61bda057c051081218ac25b83e90062021428e81951b5e019c05784bf14d608f60e68bc906e907160288409096e02145bf84ed0002057c49680d3001625441f480310a7a29cc08a8c5102360dd455a8b4f181e25e44bd8941033e1f3c4b781c51262065c46f8101057a17945b18a65101a25140e084331f7d07162a684b7021601947ca8804833f29cc29e8b67176e2514177894882372dfc04284ed0a7a12dc005800112a20fa4313811b0f0a1e5c23a411b801602140008951051a19745bf84ed01a614f462881150d9e227c403803b02023b5c0cb896f021624c201dca730e32299439b81c10dc62202009c08516fe03fc2768001125a034c005895107ca0fa401d89770a7a29cc08a8c510e7206744b78013020212cc1ba871903ea299432e862702361cdc5dd81c10dc6298a01dc0ad010a000449684ed001625441f283e90b8a18ac0cf83750cba12d43d481c5097e0a0c01d851d0e7225ba0e2c0850eaa2dfa0cfc085000203fc5bf86a7141a0acc2688b83144e1b7c4988785033e07345e4419f8cb2002c042800112a20fa407f84ed089e172c25f868b00d21f244b7851d096608bc2a78b5e82bf2dfc042800b00022544018813e8133026446f413f80020c4c18282f912ee2514635894882371e143d687a30f2e25bc4bc897b099e3812028c00b16fe021407f84ed0002104c1fa805107ca2e545478f3504163e844a84051810a002c000895100a203f6187820a80a3002c042800112a22dfc07f84ed07ea104c79a8a5d009b0c444bb400b8016046c1f2804d062a082a026cb7f010a03fc276805106ea01344f98408809b0214000804d125213b406982e102360f94005803701fa25bc28e835910a626a4085830b126225140d5813f1f622ba4277800f192904fe1b98009000a0b5427c8c9481fb0214000804d12520b8425b83e900a20dd407f84ed099a06e44e685370faa22bc4bc89550b86161c33389310a96237c032886302e204fa028c0850002013449480ff09da034c170800b02360f94316865d097a0a2c028840907d22da4185896f128a06e44e685371f6225e400286e50f3622040e284bf06e236fc1da893080a30214000804d12520b8408d83e5051612f432e8b7f01fe13b4005862d17f214ec028896f0f4e1b3c44f880702162a44498404d85c2046c1f2800b16fe021407f84ed063a12fc026837501fa311420440fd84fe0714335862d00020fa425a873912de1e9c3838881113e1b944bc86d71262153c0348468809b0b8404280ff063a12fc335804916fe13b4000804d1726134415a80fd0812237c71c8aa512de0fa40308931096605762a7817510c604fe404812c8237002c07f808500022dfc08d82d10096067c355892c8237021400580010236082c09f8375056230d4516413f827e0b8408d820b047a2dfc04280ff09da002c000862502be10241fa8053092a057428d896f032229ac4bc830d067625120afc00b0c4a0b8425e865d04162dfc04280ff00020fa429180351722108442a8a1711be1a343c7897b0602057c4a4413f85c2046c105823d16fe021407f800b0002185c3028603141a19041ba84090cba12f41f48523006a2e4450b88df0f0a1e3c537897a823708f41708b7f010a03fc276800b089e00042e580d31ee6013c773896f097e12ec335806705a6185c3028609141a19041ba868708121e9c1f4851d10ba21fc2a5854d126225e40d58a9106f6258c279813f1d321d9c198811b066e0b9a169c2e116fe021477384bf00ce19ac00084ed1ee625bc25d804f01a608f40058df912820b4c1ba86250f4e1b3c44f8897100e)) (q (ReplayFast.packedGroup 6 0x34c0798161081d119e5c4846689c32a3c55444418f4e286a020c4d700822c4c4fc8a5d189e13b21f5c9f905d6366422842eb889e11f420a84c900be11041f9891a858f1ee441b42c594e627ec7d3426783ee18fc50f4229855e00fc55140858c4a12c4362405d827e05ac0d3859280b3000c07c891b0b92108c39183eb09ee02142268b8109d611f471889c305d632bc17682bb070e23d42c289170d42017402c88fd04ce155431582c51d76174c0a888d1007e26e45788a21055e2b342de88e500c20704136865f0f1e08a436341518a46246c0428177006a054453a8106858b246c042847d09ee17243918003084603e471889c305d632bc1f582ed070e13ac15d88f500ba099c02c8585011e245c0ce85190a9213f402183891d6d099e55f86bf058a304a02cc05907122af202ec4eb122e3d54163826700ba28ec4fc84e080bb246c2e484eb010a242c282851b00061614047844d170223f402e84fd0a6213fc3c587950b7a1b2c48a44ff89d6246c0428e1302f6235227ec91b010a13ac48588fd0a36000c2a48555007a1e4406484f99c2605d446c405d923613ac04288fd1eaa108c23e88d1071209c401b89d9005e1e4402e88ed0aa9099e48d84eb010a17240018f550b0a023c211844d170211f45218a2904ce239457883890fb50b1e48d80850b0a023c27589170b92000c211847d0a32067448d85c90006108c27580851eaa11345c0847d04ce23945788389005e0b1c2aa815110221fbc27c8045131913e6018808511a223f402e84ab1842243469542c7932a273c3e9805d058e2d02133c91b09d602142268b810006099c350821b09f2092a133c26704e2239457888d089f3246c04288270fc205421f5c3eb09ef17240ff800287d70fac2e444f189721164534822e87fb13ac1fe44df8e16222226ac2a30ca112fe0658ec888ff1904029872303ea084c00b84d488eb00140088cc088d31c8c0788dfc88a7180c24c8f1e88971f4c4fd8b3e888b21a446f443f9766237a0f6c1ed11bd097612e88de884f24d446f41d583aa237a053c0a711bd108652f88de8827221446f440f9822237a204c9b511bd0fae1f588de87ef17a446f4145828a1dca1e5c1450795039607288de87eb3a9c46f40a38146237a1f2ce5311bd0f5643e88de87930f2446f434d869a237a1e7cc3711bd0f1e1fb88de82cb059446f4225844a237a1e1c60f11bd0efe56c88de8777303446f43b59832237a1ccc39911bd0ece57988de86f735d446f4377918e237a1bac76511bd0d6661e88de86773d3c46f43379e4a237a19acec311bd0cce78788de8663337c46f432b9d52237a193ce9711bd0b9e60e88de85c3389c46f42dd9bae237a16dcb0711bd0b4651888de84ff310446f4263970a237a121c89311bd04860a28120847b307c46f422b970e237a105cb5511bd07265a488de82ab055446f41bf828a06fa0d3c1a711bd02960a280a4838b0f1c46f40f781ee237a0dbc3bf11bd068e1d988de81e703cc46f416382c6237a0b5c16b11bd067e2c688de833b05142cc41978b0e237a0b4c58f11bd05862c888de827f058446f413d828a04f207fc19711bd027e04f88de81fb05a446f40f581ea237a073c0e711bd03ee1e188de813b027446f40d38346237a048c09111bd02be50288de8107051407d4051899e2c0a026c3e91b8501261dd88de8033012c4d7401389a22dea007c32b001e271a005c00b16fe021407f84ed0002254400c82d10026102445b844512ee0c441f24013810a000400c82d105c2002c4a88013061e24b402480828027006416882e116fe0214005800112a20f94025813f002500661708b7f010a03fc2768001003212dc25e84bb08120dd44b7841307ea14cc26f4019810a002c000895100a20f940268b7f010a03fc27680fd0032102420983f50c7a3cd200ccb7f010a13b407e853d01a6002c000895105c201441f28287015e0064317819d06ea19740cf89450dea379c3c286cf113e29ec1208edd126212fc0eb8242833f002c042800112a2014418183e4833b01441f280fd00160214000895116fe13b4225853d16c60bdc4a4415f8216046e4d5824081fb002c042800112a2014407e83e4823327e45d341018c5e2f6a028c2e116fe021407f84ed001600044a8805106ea057c0808977172a29cc20483e90232082c210830505f227ec4a28b6112910466170808501fe13b45ca8409009e046a080c2e100a20dd40af800b010a00044a8828d0cba02bc00c84ed0f520c4c1838bd50d9e24b44a28805113e034c02781d114f602ec08c806100ce24c45ec8243097d01461708b7f010a03fc276800b00022544506819d08120fa4080805112ee036417d8307125a2524778894480a30b845bf808501fe13b40ce840907d22834057800b0002254400c81b701a614f40278ab5033e314408a8c0f12f21f3c4a0866700a106de08082e116fe021407f84ed033a10241f4800b000225441058421060a2d4c4a2410185c22dfc04280ff09da06742048a0d001600044a880190c5625dc080820b027e0c1417c8009128a25245a981f50e321ccc5b1896f041e1e1428d8acf04ca0c9a080c08500020b845bf80ff09da0674204862b12ee17341f48a0d015e002c4a8801901a614f40278ab5033e314408a8c0f12f21f3c4a0805184fe25bc498854d032e) (q (ReplayFast.packedGroup 6 0x114448383750e862344488859f0d2223a40f581af121603844ad855511fa18640cd870b081a37d20d7c5c709d6243c2288907005a23f41f78419115601761808554805b12c42364027804613ac05485c7121e241c0018451005a23842af855d00861d0c2cf84c31d7623f4468891111d21554485840d094e1a4430d82790f4e17ac01388f103d6137a016c02309d602a400180ef005a23c402e8cd511b206bc0e488d102e2070c666890a839303bc52980568387241c2bc84eb0152114417f855518d210ac47e81bd122106be0778c2d13fe015a02ec5c709d6243c47881e90152241c00d8045003e00f447e88d1081a188c02e890b035e09fc48b870d05fe1554215891105161e5450d41af881a07a42bc817f067e17ac0de880f0d1a17ec34f891115020b642c2829f1001017627588f101c2015e17f8554805b008c27580a9000603bc2e3890f120e1144013802d0036011400f803d11fa234420684ab0116015c485852b1402308448b88d90d3615f40b882c880af10342bc817f0bd606f4346869f1222161414f8c06805b000c01184eb0152009c077890708a2335444688d9121605d402b802d11a206d46868d0f14a6295c55188e911fa155428d82b5011e384c3d38910805b000c483802300ae13ac0548027111a242c66a88d902ea171c487845101160cfc25788110fde209402e81e3005a07e4474869f04e2043412680b711fa0e6c0318a3b15da23d447285e30bbe396202ec4eb111a242c01380ef005e102c28985eb14b21a6c48b405789d602a40138907111a242c2bc8cd511b205d407785c7121e021c012814b102a27144658057036a0e2457c83b10e0a1c8438d82e5122e155415d869b15fe0e7c47a405789d602a4013888d1216335446c817501de241c664811713fe23f428d85090aaa129c52c8e75122d009e0778c2d004e045c2828509081e00940e44027985a03bc00d801f081e143c1994023920e171c00184ed123a070c48c8027065e06bc01188f3149a03b402e872f11a623fc212805711c6097461681a30842276c09f801f081e0b9419985930ee20aec1d6812484bb241c19f8de904b9015e0768a4d0086167c62b83890841008e27680d50dfa0b5c01188e303a611dc53b836e8047171c48e84ed1b9a239c1ef82bf08a2241c0f484c111a6015c0da879f0046376c47f8555123e09942068623088113062768451120e12bc045817f067e09f440887ef016e0bfc03185551b26236a15fc4ed01aa30b4073879310b6155417f88e2835f23bc0d782bf11e50f8e2bc808f13ed0f7e2e3891d09da1c14386870b124a15543dd86f10a7a1cd215fc2bf06430bc447142bf89da2c6417a8554835f24642e3891d09da241c52680ed11a612bc02e81af067e204440a87ef10ae299c4e282bf11c62c640218b2b0aaa388c48f87a704ca3f8215fc9070af205fc04584af0b8e2474276845104ba23fc03c8a3b1b22011448f811511b61a44145850109f6266475a86cd1246239c3c2897c84bb241c2bc817f0b8e2474276840d037a247c7a68def0a3a15520d7c0ed185a10840d189db003e0b94176825d01fa0afc19085930ee2049202eca4d11a617dc2f985eb0842011402188ff0c46238a013c9070386246422884ed07f2171c48e8003035e238c013891f0ce2342c42586470562234c477830d0aaa1bc43e884050db21a342f582f311e607cc71180f303461314172801b00ba0f7c19082be804f241c0d788e3038624642e3891d000612b41f188d3004e155418088f303e60f6c47f846d881a11b21edcd9b03a6120a013c90707c6234c2e3891d0d22070c48c84ad035e238c22884ed07f2000c3788a73080a17ac23688ff13f22c445eb90130e6e2bf41ed80270056164c207872888db186c28f803518fa2b3a202c40b081a2f5c47f43e3835e238c001803f055e1b4c47983010aaa29c41dbc1d308090dd601f809106e906be0d782d1862a15520d7c90709da171c48e81c3123206bc48f84ad0c3a0b4447f869108a20fe400186f1008227e452e8ac511a611b40d9828b0a061cec3c287bb0f8e1b3449289230612227c2bb88ef10f6036c4cc88da85a31144483840d0072147c21e88570ff6041c56781870612234c46d807111dd06be48381c31232171c48e84ed08a20c542aa8c25035e32ec46988ff0a36130401a840d1bd62b3a0e1c4ed000611440e1855505a2247c64c81e711c50b4600181c30aaa13b422882d111a62ab419783ff09da114400182d111a62ab419781c30aaa0d7e369830111e50b4648385c7123a000c0e185550d8613b422881e711c6138447f835f05b60cbc0cd852310ae1fec180810711e6060c0bb82dd07aa236c39282970d7a0b421afc035065e0b6e29b8757037223bc7b7810283cf0c5418584fc838713b422885c7123a241c37887d31b0627841db89fb11c6234c47f8cbb0c4612ac206891f0d220a2c39d85e31a9e1c1427f88f3106e249435c81c311ce3ee449187891112078c0f3858507620a441f182db02da15a20e1c5c7123a360c4718451076e23fc31189e111a600dc48f828b09fe23cc4838691081a12ac378855706be23bc0e18411065e166c47581e7102e34a21afc5c7123a21cc3ab870312460cbc46d835f0cc61e240c18a8d1f1513fe17e82f109fb0cbc3ab88ee82c305ec0a540d3812a) (ReplayFast.packedGroup 6 0xc22888d3017e01f447180fb1232054c03c88ff006e0c442aa8d9311b60a1c32181e90f0a36020f4c53d09d602fc48381c91146248a0e4c19506ae1544097880510121fbc4e2902a82a713ac4698919032a0a1c05f85c7123a11441fc8907123e1eb4116889f14f61f8419f81c911fe139c206803702a6230c57b855500c2364c58588db0aa2248a0e4c0e70387011427583110aaa259407040fb804213ac4698023054a02fc03e80fb11c506de183855481f713ac22883f90aae21bc070c30311dd02fe2288907096212ac257891f11fe145448c407d8006008c01084eb11a602fc479807d0aaa010c07682a501f6246429b80e1022903ee0f98043156e03b4584816d0b8e13ac22883f9054a241c3d580e1022a146c277853b11fe109462b80871c260cc407d884b018503ee3d5859d04ca234c2e3891d08a2241c48f84e7056e3f8433f889f08f629ec0308bc281c313ac06a80c3860e23ba03ec1f300862adc0768b0909d6234c2e3891d08a20fe415289070de2101429e8d930b6e29cc39b873b111e045469e88db037e246438a85e709f6239c03e84af124a092423d869b0aee1ffc36a8861056e021c20940bf8b8e0084275845107f2008c15280bf11fe28ec5478b3308de2f1417788ee817f0b5c0108023054a10d448384ab0b8e13ac48e845107f21bc429e8d9314e6236c4ab8d811a7a247c3c288e70d22186c14686cd164a0922010c90700460a942e3800309da243c05480e1065e008448580bf11e2030c470804303a60bec2aa853113e23ac44478705122e078c34d8799072215dc3b7883305b1030e7bb80bf8b8e243c276890701f6234405f868d0d221a7c34d89110b0a245c15081f901261eca05fc90708a2343c47e84a70b8e243c20680a901de02fc13280c3057606dc474826f04ee09a447089110a2223920dbc1f91e45030e054803d01de226c46c818d08a2241c47a811f0686070c2bc838b1ec220444068867135220f4043808f02560c642c28061043207e406184dd04b502fe054803d01de226c46c818d120e114468788fd094e171c487840d017e23d408f8343038a245433d86f903860e2c0db8f60838700f40778c3f0122045c2828242836f0d0c40689fd135220f4420812f06360f442a5873d0f0a1d7a05fc0a9007a03bc44d88d9031a171c48782bb0386071448a86f906da0b3c0ec88e5017e0e1c0db83bd1ec215e422b88e8817f02a401e80ef113623640c682e905ca1c14287872103f202fc48b88e90af222b20e2c18d0f4a154409788091352271442185a907a215d42bc8387017d070e054835706a6245447286f91cb903ee27685c7121e114407d88fd0abe31a40b5c1af11c103ee0ca8907095e13b407780a9081a05ac48b869b0f3215dc2f581c503860e1c0db80fb11ea23a40468275162e124c420882711920f4412583170ed90716483840d032a12bc276871b0a26155428e85390622021c4708043064d070e7ba82ed11c207e4143803716d623a20b5c0ef0e4200942f5869f0b0a07e412840258e4203bc1bd839902d2071401280ff02d61bfc1744021800613b448380e1065e03bc05485c7121e008c152852b0b5e23f4206802111c2010c0e98ccf022e23440b681a10956022c0e188f11ada185c50689110d2207a40e4889f112a1f842358149122e0e1c33941c3920e038419780a90006008c152802111c213b4077852b0086045c0d688d90b5e23f466788d1095606840b681d30b8e243c1c78f611022203453389a904920bec47285550a2227b4758891104ca245c30d8b3c804302a4010891108e606ba013c52b01de068406f8337022e006c121802701f9059662f80a8804313b42d788fd120e12a4144816511a200dc17b88f1004206be1888554804302a429580ef0de6263c16388d9122e062409481a103aa008408b41658c6a13b2070c16501c223820b2c00300460a940b288fd038624442768419015211440e98d33151e33f402388d1121635b40d788f0838713b4228834115c9059605484ed120e008c152800301c223840e98165038624443238d6d1a6200c401f82650536234447484ab031e023405c83130fda15543ee86e1159e242a0e1c0e111c202a40b284ed00460a9400181c312160c4c6a5855483d3008c15287a90f2e155416289168393114448386cd12fe0a0c146858511ca0a4c46841c3920e02a40e985c7121e00b4468803f1ada192c2df4165804628ac15240e180460c3c1524027836e047a011c5c70006008c275890f004e23540e1816511c2072447e862301c1072627588d503860594470820705a10386275816511c203e42e3890f120e103401c81c912221a4418a84a90aaa038438d890b1036147c4c588e910ae09cc3fd8b29020e1e540b6817b0732245a0e4c4eb015210ac168416589d602a42e3890f08a2241c369874303a607cc46889111b3612c434888fd081a00d430d802d121603844398555122a148c0cd879b10ae2ca43fd8265020e05dc0b241c389d6235405485c7121e241c47881c305fa238401f8743008e234448888fd005a242c070805c838713ac47888d5120e070c0e488d102ee39ac04580a90b8e243c3a189110b3e1a4447481eb04f20e844f38f60839313ac46a80a9039223840e982af14e201720e4c4eb1139070e27588f11cd613ac05485c7121e))))) (q (q (q (ReplayFast.packedGroup 6 0x2eac02a878d0b7a239c48c84a90f522d4428e889f10f60bec47980ed021e05b47598c3e80830d5c0e2402d8056030c2aa402b8042008c19784ed0b92000c29e802b11de202c17788e311e6010c53980ed0e320454280873680570084276890700460cbc29e85c9000603543c986f502da379c3c2802b11c6010c5398a511052045439b8d8b04ca072c07387050e2223cc4738925071e15f47b0881513fa232c420876f07a21a541aa891f156a248a015c02112361724276890700460cbc29e86f51bce1e14001879302da114454388ff05ee02fc479888303fe2d8c0768719095600dc14385bd18f2407c2c283c5079e04a44924023804213b42e48023123200ac2aa89fb0082238c539802d004200ac2aa85c90046246427680411266238a020c4ed061e0c2415289d711dd00b61d582a480570084011891909da172400184510056247c26c802d11062d1c47f831511c60c4c18082a511e60ac43ea899319f237245e08a3d0d4a23ac16e8151124900b6010802b123e114401189190b92000c676807c8057241c010891b0046246427685c900061144015888309b6110c47f8313062a0c0418682a511c623cc4778af103760dd4157822900e200fc4e588e71696024c46d860513d623ac0b7838709020832015c023123213b400184510056148c47f84e107fd00ae010891b09da008c48c85c900060c4c152802b0306236c0bb816d120e12c43128451062a0c04186810511c623cc477872705ba068c1b9807b11fe1c145fe83e111ce09943c2865f142e1754318402b920e008448d8313054a12c43128023123213b42e48003062a0c3447188ef0e4e23fc01a81070ff61fd43f7885713fa3d2c015848b090e0a14059814b11ce01840d380dc805700d476040238042246c27689070b92000c228802311c600ac2aa802d0b7a12b43d3862500f223fc5868a8f008e106c6be8883160a13bc27984f508e2010403ec313054901064838521095a1e9c020819100fa1fcc18688ef1922208419a88eb11ce236c0468eb480fb1e9c48384ad08a222844e28e750b56249424680850cbe196c47389230f6a1a02020c33f0cae010203cc52103ee11444838313054a01e45678883007e0dd40bd8e130602023c50f88f31c4a161203cc52108a2241c3fd87fd10ae2714020837511060644655404182f63aca016c0210046238c27685c90006114459088ff00821fd43fe89fd138a1f8c01640418042000c2e481f7159e1dfc441402d920e008448d802b0aaa008c47184ed0b9211440018b2111fe0c4c15284a7141a1484016848b090e05841ba8883032239d42d589250f0a0d6a016c90709da114459088ff06260a9415884a70c5614842e78f4b0062220c4e5847906ea23cc1f188ea8057000c010891b0b92241c01188e303ee13b42288a73151223fc28f84a700561fec3fe8857138a00b448f8b23054a064c75289250e221a943db84e9177e102c15985cf006a220a016c02b0ffa27143fd8a67120e13b454488ff094e147c0ee8627005a0a941338139110624940c88ea2805b064c5a88ea512fe16ac47389250b0a15e414786b3079100ae48384ed151223fc253851f03ee2b3c441803f04ce0a940c982f9036226e410a821311e62ddc2de82990382239c3d6862711d62d4432f8227113e23dc43d82bb0b562ebc2bc80f28047008448d84ed120e17240018451061e0a9401185bd0056147c29088ff0aaa0104441802d10220cfc17e874a805b0a2c3148907095a00b4228402b85a2008448d89070b92008c2de8629095a0c3c15284ed0006114401588ff07da27e420d804114ba111c44180310516064408387fb005b1fbc5338eaf190612444918e1b1f72239a015c0390ef618a448384ad08a2215c53385cf087612242e88e1b0d8a239c3d08fb91245008e010830f054a13b42e483150aaa31342ec402180460a9401084eb00560cbc016830f11c500b6483802b065e171c01084eb123a114401182a5000601e4469818f005a246427088ff081a12ac01a807d020e1fec42b819b087a155430d86f11c8e247a03ec907004213ac03c88d300560cbc0018451005a246427088ff006a12ac2e3891d07f2008c152851b0a4615543788a731a7a239c14084eb060a359433488ef123e248c467866311b6018c161402d920e0084275807911a600ac1978023054a171c48e8451017a23fc016891f109601f205ec02100560cbc01182a500062a3c02380bc80e70c1403988ee80f300ac1978023054a008400185bf007e13ac5398078817b13ac03cc07900fb0c14477407989d601ce0e98d6d034900ae01084eb0046000c03c802b123213ac22883f90aae21bc477803d054a2b840db402b800601e42e3802109d611441fc8023054a01cc47f8a3b1fa6135c0158b33151e070c4714073800601e401e85c7004213ac48e845107f2241c01182a5085e1034253842500fa238c58a88eb0d3e01cc05e85550de214f46c98aa714e6236c48f8d3d0e6e06343d6861b0d9a239c382889914ce0d4c435884507a207ac1c988f301220c9a05ec4eb11c6171c2178425007a0c1c17d88ef11e6035407681f318ae02f442d407384ee09a448f807311cd01f600180790042008c03e40bf89d602fa03ec4eb054a01f42aa80bf85ee0c0c479881311dd01f618882a480f300842758023054a) (ReplayFast.packedGroup 6 0xfdc04888e105c207fc7bb4041807a03bc21184eb147602c43048605005e33a45f6402d920e009c2aa84eb01de108c2288981121600b43d584eb01de108c01e88c511d202a428e831111c20fdc064808f09f1009e27580ef084600f446288e901521144483853119e22aec0ad88ed121623f447080c9022e129c13788d9187e01040ce89150f5e309a012c907004200ac1528003004603bc27585c908461144012890b0a56260401385551576056c47686d1076a23f4470857502ca06f42de4027804613ac01582a50006009c02189be804f241c010891b00560a9401184eb122e1724012890b000603bc02d80631222009c15284eb0152108c17d88f106221c8c27b82ed0796238431d8259005d018e258828d0c4a2cf202dc89f0fc2009c0be808b0afa052a013c4eb0152009c1a3402580560a94001802309d6114402d8555004a00b647e855f137d00964838021123600ac152805b0aaa1eac01184eb005a23640ca800301de02a42e484230c56147418888e1008607dc01780871c260ecc4748063122e00941a3406384ea1eac0ca84af015239d4350887910ea299c4d486cd049224444728a0d1349016e48380211236008c275802d11b200ac1528195095e167405680a90006172421184510a622aec0ad88ed11fa101c4708037050e18bc02d83f5122e1e640e489150dde379c3e185bd09ce2cf444f880714f62bdc12488c30a9623940308c4680b715d4483819d0d0a016a016c907004200ac15281950b3a000c01180ef09d602a42e48451005a15542988abb02b623b447e88e10aea0cdc0de819d00b70d14488402d804613ac05480cd00560a9400180ef005a03fc42d89be805b241c01582a50f5606542578003004603bc275833f0af220544e28ecf0b5623f428d8045022900ae001802301de241c010891b09d602a42e4802b0aaa00b403888d100b63084514807902fe242a02dc0211236172401184eb000600ac2aa805911e2236402d804300c5016e48380211236008c00185c90056155401684eb00e223440b8807901de108c08b81b912160214470805b1b6223f403d85bc810b000c011802112361724275805911e200ac02b4079811613ac2e480030a3614bc2828509145223f448584ab1c260cfc03d87850f22204448889170fde36c435288e10f0204341dc858480e3241c015855509d602a40778451036a343401e8d45019226f44748117121623f4047851b09f21e9c3ce891116ae2452016c02309d602a400180ef185a00b4441803d0192045c2828408805b241c010891b004613ac0548003185a33242e4802b0aaa108c016807100f2195404288d919aa0f0c00d801f0a0a142413f822b1835021661680ef09d6048c0c5890b0a56037c08b801b011901e627580a900863aec66a890b03162362038c4eb0006016403888f0805b246c2e484eb00060164478802d122201c66d8806385fe2382016c4eb015230b466488fd0956108c17f88e1008607dc2698cd505c20ecc47288d9010e23a475a87f1041900ae27580a901de1144483853119c62aec614815b11da331461088d111fa245447085750b7a236425580370c5e0a2c34280df1216062c2a88c830f422bdc44f4023920e00842e4800309da008c197802b054a00b4031888300f2010c5878db111fe16f421084ab011602142aa853d1b1e2c7c5288bf511b6248c151891902e201c475a88e6810b241c58788ff0086108403d82db123101ee045817f0a3a1e9c70940799236018c44184ed08a2241c471807b0aaa079c48c8085095e05fc045833f10221fbc53380b9061600dc47788ff01aa0fb459b8a3b0b7a158c03c4085985a238c2768451010a236c067830b1b1a1ef44774093806200dc088853b11fd021609180e7185a13b404289db011b058c1bb811e810b164c7838b9a80f71144483853d1b1e2a1c58f8bf511b623fc4918919031612ac01b8071022602e44738087011602342108585003e0a446f08593045501c66c788db0aa2062c3f487eb13fa26a419f812f185a0d743c988ee80c713b42288a0f149a2a2c477832111e500b601582a500460cbc276800308a209940168a03110501561858554805b0994010802b054a008c19785c900061144016855514a2238c145827104fa247c2c288e7141619e2016c265005a23bc18588e3008607dc10a8605152a040a016c26509da11444838757123200b4471828b04e209f448f858511ce2cdc33a86a90aca23fc49188db0a3a1e7419d818b0b4500b66d884d30b7a0a14473402b8042246c011832f0b92000c0158555005a06bc471804300aa220c0318265051a32fc48f40638006008c197802b0aaa00b40d788e3008613b406a8063123214dc08a80ed0a0d018e010891b0b92000c4838023065e00ac2aa802d035e238c02a888309da2c3c47f87ab0a3a06542d189070006008448d84ed00460cbc01685c9005606bc471855500aa220c58788ff09561eac28e8071113e065402180d501ce14b408a88db09e601ec473824900c6201440487ef138a05645e1407b805a241c010891b00460cbc001802b035e238c02184ed01aa15540e58fc117920dfc2de807986a2248a038c1950086035443d8a7b0fc2169c2d5833f091e039c2968bc3022a236c03184f30aa2239c491837f1f8101562768b0f11fe18ac02180d5120e)) (q (ReplayFast.packedGroup 6 0x187c29188f301d20c8c0f9826507aa2adc044801d0b0a206c0f7872480f70104015805b0aaa079c00140798966147c1f8843680ef0084227890308fa017c48d8003004a20bc3dc87cf0f8a23fc492891f124612d4347861b17d1018e2a7812d08b616a202dc041004211f4227805f12361bc4012802b1206000c3fd805b123e018c15282f9061e0c1447988e311de207c32581d311fe35b4698861b007e09944698bd501d21e1428d873a80c70104015805b123e0084227890300061fec533802500c601dc479807911c60c2430e833911de1614042875d00f61f4c25c8918810b0084227890304ca0a745ea88d280f707e41d880210142113c481875d04c21f1c3468be9124501e6010844f120611f402f891b0006009440f81cf0da623fc47388d30c360a145ea40778042113c481847d00be246c001802505fa0bcc47188ef103e192c0e781d311fe239c69884b50c3629b2031c0410056016c48f802108fa113c02f891b0f0a01c403188f305fa0bcc47188ef0c96074c3b440718f0a008423e844f00be246c49287950f12246449186690ab201dc2ee874706ce3692031c025008200ac02d891f004211f4227805f12361bc480988ff0c36240c25a87f713521fec42b8715106e35c428d864b0bc610dc70e88e308ba04b418488db0e0623ba02dc041004211f4227805f12361bc4012802b1206000c3fe89c50fee26a43fd88571416391c1f5891911fe12cc28f843708ba11842d6812d11b6018c15289a302ce238c49182fd0f16016a031c2f90f32016e47984c512490106276802b804211f4227805f123613ac001802b11e2010410380570aa90166010847d089e017c2ff891a80af008423e844f00be246c05483150bfe2382020c4eb004211f4227805f123600ac478800301522e043fd8a6710ae009447e80410aaa148c30f84550bfa0c5418988e1054a1b4c3a188d1122212dc0748279086e09942c2845f1b661d72020c4eb004211f4227805f123600ac478800301522e043fe89c50ff6299c42b80250e361bcc337890b0966147c21b845d08be16b43c28d0114f2185c32188e108aa244435685fd0d921e843ca82a504ca245480889168057008422784eb0056100c1808555005b008423e844f00be246c00184eb01520bf417c88e1054a341421586ae8057008423e844f00be246c27580a90fea00ac043802d0082142c28b82fd060223844f885548083008423e844f00be246c001841f09d602a44fe83010aaa29744fc86f315d6245c1d2814d05f215ec68082a50fa6242a016c04100b900ae010800309d61fd40158585014200b407a80410aaa0bfc470804718850106010847d089e017c48d800301ea067c20f84eb01521fdc4d487f51062093c4fc88d115d6146448b870500820b6417e81e30bde2382020c021089e000c07a819f170213ac1c3839101fa0a940d381991216042c46c402d8042000c27589fd0292052c1c78387074a15d4152891703de1adc470821f00ad00ae0108003083e13ac41889fd004a009c382870b0e1a155448b89f907760e840a44027804a07ac0108003083e13ac16c83a107460c0407a89170aaa27e45754025804211f4227805f1236171c48e84eb121d008e2a289828043009c01180210b9213ac016890b004a2354001842300821cac60b80f911e200ac17c82a4805713ac015404180460084275802511aa15540208555004613ac01289c0805b009c010802309d6009446a85c90006016c02c82a5005a16fc4838579054a13ac03187f513fa3d846bd838711e203e463c4063854a13ac03188fd12be2b92031c2a509d602a4211851f159e041c18782f9110600c447088f115ba0512016c02100b20a942e48023004e1c74275802511aa000c21183bb062615544fc88fd00c62b3c187802d1105018e48380211236172401184eb0006108c013871d0776009446a8059054a0c4c2aa89f911fa129c28d805b0ff61ff442b8a67138a018c2de87ad16e216ac2c2848703fa02742e7803105c1018e27586a514162e7c51540598006008448385c9004613ac01288d5004e016c38e842300b223c403188d100e20eec21385bd00ba05a427589f9044a23f43598acf006a23a43fd87ef024d01c6483833f101e1f7456788fd060230bc2aa4063804613ac010805911e2009446a805d0006008c275802100b223c42e4802511aa099c735405b8322064c0bd8883069a0a92016c3f711c1009e010802309d6009c4858917120e009446a802d0aaa0c4c020c301054a0164478402d8aee13ac2e48003005a0a940c98799061e23844af88fd094e147c2d582bd10ee0fdc3ee8acf11a100b62e4871709d602a4001805911e20bf4470826712be234447e84ab0322147c56787fd138a233475189150f0a1bbc53c40278042008c275802511aa172401382a500b223c4180802b85fa08d447040278042008c275802511aa000c2e48423004e03d41da85be804f008401184eb122e241c48d802511aa17240bc83971ec22044533802711a200ac48883130da21552015c4b1171d009e01184eb004a23540018027007e2b92013c021004613ac01288d5079a02a400185c908460c4c2aa8717145603e427b8a5b07950096010802309d61724001802b054a009444180270aaa00b448b863509d600f4483890b008223f428e84a7057a) (q (ReplayFast.packedGroup 6 0x246c4688901003a235400681ab11b2019403f816d004e23f425b80a90006042c3a1880511c21fbc01b811301762394132837103b239ca006c02108fa113c02f891b004e23f4468801d11aa02a400184ed01de0034152842b04ae1d0c2aa890b11c200fc46c8c2119aa142400f804710220bfc478881b06660b8c47485e5122d011e3f785a500830084227801d11aa13b40778901096e206c19988e902fe043201fc02108fa113c02f891b004e23f400180a909da0034152842b0aaa007446a8257121614743a188e11202234425b818b021621fc40287850fde3c6c08988e4801b0084227801d11aa000c27680ef1202234401388fd096e02a401580cd11b20194006890b005a042c489880506d214c408b87ef11c200c4461402d8a3a1eac43f400d889e14ac2bf84cd070a0032015c01d11aa13b4077885b19ae05aa013c01d11aa000c010841515c5007601382a50b7e00ac01382a509d628ac015802108fa113c02f891b0006107c275801d01f2081c47e80350072234431988e0804f00ac010847d089e017c48d8003083e13ac0548b81003a00c401688d1006600d447088fd0e86167c3be8a8f00b2244465c88e9121623c447286650602244c37985f917ae302448a83e70e0a15346308835004d00b601584eb005a15545ad802b004213ac01685550006025420f801d00623adc558402d804211f4227805f123600ac00184eb01520074018842b155e100c47e803911c217e43258b770d123412015c021089e11f402f891b000613b4015802d11a62c4c47f801d0072238c02082a50da600fc4794041804211f4227805f1236000c276802b005a234c58988ff003a00e4471864b006201ca016c02b004211f4227805f123613b4001801d006600d4471881f11fd00ae490802108fa113c02f891b0006007401588d3006600d447188ff060223cc0f983da805724841ff8921004211f4227805f1236000c189835f05490076010847d089e017c48d85c7005605b401684eb0006010428d80470aaa1484291891911fe1d6c26383f3082a28dc4ae801b003a234c0c78177054a065c10582e704c61aea023c041005a008400184eb0056014448c851f032223fc55788d28083008423e844f00be246c016802509d6000c015816d00822484028891902f6064c0c88187008e027c15288d311b623cc06981a316261b4c0798925027e23fc471840f18a6188c2ba849d11ee1194475869d073a015c1f083730821015e010844f09d6240c3c287d10f8e247c4918b8d0e7e02d2028c021005a13ac015816d0a6a015c0cb805b054a063c0c288d300a2236a02dc02100ae065c016853509d600ac0b687d3147e170446d84cf0306234a02bc02d0a6a0084275802b02f205bc15288db0fa628fa023c02d09d60104490802b0322234c0c982a5007e0bf4471403f89d6008423e844f00be246c001864b055e00fc1db82168083008423e844f00be246c01684eb000600ac18088f3008224640c98191054a234c36983fe808300b42758021060223cc001802b008205e40bb82a511a62a7c1ff40418042065c001809f088a01f2016c02d054a16fc0158021000613b401682a50326242c3378a2a805b0084227802b0082234402388f1000613b402b8913155e100c0164057805601044688ab1008f0084001809509da107c0b680f91e7e0f1c470817b121619bc1684041804211f4227805f123613b400180a9005605b40bb809f078e23c4020891108560172020c02108fa113c02f891b005605b40018177013e13b41e388f101ea067c07e8387004a08f448b870d014623a40f582d9106a209434e837704460b0447a80a9030623641b9816304f20bf412388e10436074c47282cd054604ca015c041005613ac001810700b623f402385550602015c4784047804211f4227805f123613ac015810700b623f428d8003083e02a45c086f3155e081c60488d111e2145c17e82f9005a238415283e70bf21df402381cf146a10ac48a890b1886239425289110a9a19840f088e880b70084227800309d610bc291851f0806244c485802d0cde23c2020c02b004a008423e844f00be246c2e389031212000c083851b0082247c02d88ff0a4612d428f861b1242246437880790e761cdc3c280770fa61ee444f82a50e5229ec187830511c623bc0f981d31ada083c01f826511a6090476e88db11ce036c4164079804211f4227805f1236242437880251206192c2f085e30bba238c17e8309061e23cc47782a513c61d8446787151246236c49280710cc21a3c362889f100e0b2c19e834b059e0aec47b405b80b6297454783ff0aa9016e015802108fa113c02f891b1212009448181070082247c28d800307e6257446984bd092a365400d801d008e125c26388e312320c5417e830f0c3a0a2c49088f3054a2b1c6f98923124a01c42a68bd5100a21e408585a911b615ec0d1819901f9010628d80211212000c02088ff145e0baa020c02108fa113c02f891b1212148c28f892102822462015c05b0aaa01f4015805b0aaa01ec48c83ff0082008423e844f00be246c012802b1206016c2aa80030ffa27143fd8857010a01e447f864d09050216010847d089e017c48d87a70f3a247c73c892280f7008423e844f00be246c012802b1206016c2aa80030ff6171c03d88e30efa2a7c47f88d30602) (ReplayFast.packedGroup 6 0x113c02f891b003a0cbc001804301aa045429b89190a362c240b6836f0dfa240c1b981a9070214b4416836b11f6234c49188e711ee1eac742838b00a1003600e8025004211f4227805f1236240405488d5001a244400d88f9003e242c3d6802711a2000c27680ef0056245437c802f03a6010c62188e90082244c30c8157113e201c0858e9311b10106010847d089e017c48d801d11aa000c017804309da03bc62180a903a600ac48a86f9004e007c00d800d0a6204544f680cd056e15b403f867d06fe150411d402f8042113c012801d11aa000c27680ef083e007c485801b11f2009c4688195001a2444146890109721eb405488e10c3a00bc489853115d6245c34786cd113e201c3f0810b11b2356419b403f872e0532017c8e100360c4447c402b804211f4227805f123602a44808025004e234400f890b003623e40068911051a1eb425c86611a7e227c403810b11b2007446a800309da03bc53d8a67108a15340ca887b0b5200ac472837d03b203340a7851b05aa0454379804302d500ae0ca828d09721eb40338823090a02ec0a380310a59009e0018021089e0034488801b11f2007c48587ad003a23540548901004a025401e84ed083e03bc01380cd11b200ac0178a5b1e7e045c47488e10a361a4c13b861d09e100be015801d11aa00f427680ef11e2045c00d88f9003a235429882fb122500ae010844f003e242c00d88f9003a23540548027019a23640c6803d09da03bc04a841f005e078c0128901001a244425c87ad187e042479c88fd005623c41c7803f122e162c575851912261c1428e842d05b100fe1c787ad0d1e15ec3868e511af500ae0128021089e003448884ed083e007446a803d004e042479c88fd0c3630fc00f890b003623e405480cd11b2063407780950f5a240452d8f3f11d223843498277067213c444f851d100e21ec489806315d60ea2013c021089e007446a84ed01de107c012803d12020034488801f121612e400d88f90f5a009c46c81150a3614c4117891310f21864533815705f6161452d88f0804f007446a84ed007a0324054401f8006007446a80a9003e03340d6801b005623e200fc003003a2354276801f0c6a234200fc021089e11f402f891b12020034488801d11aa13b42d788fd096a03bc51488d9003623e4056828d0312019403f8027003e317447480470342045a00fc021089e11f402f891b1202019400d88f903120034488828d015a12d405488e1006e007a013c021089e11f402f891b1202019400d88f903120034488828d015a007446a80a90062010c00fc2410fd626a412482df0256239448a833d0686076433e82b911e9006e010847d089e017c48d800d1222007446a80a912020094276800301de009c4898619003e16bc0dc86350a5615fc75d88fd022e234461088e1096a00dc00d88d905160234032817101761fac3f989a9114204b4214854b0b42245200fc021089e00344888025004e244c30c801d11aa13b400180ef083e02a4480890b0f4e00fc61080cd19aa1414284852f0782006c00f804311fa234427384a311c21a34145845905fe227c4788a7b008100fe010844f004e244c00689110f4e240425c801d11aa13b400180ef11b2153c01f851b0a0a21fc468840902ea16b443a89a9025a018403480e311c900fe00e88d509da000c077803f11a206d4677403f8042113c0138913001a24443d3801d11aa13b400180ef083e2404085887f0c02200c28e8575150223f45f68cc9008a1c146168a330af6126c48b802f0e42078c47882ff05b223841d08c5d0b09009e010847d089e017c48d801d11aa13b400180ef083e003448880a91202009467184c30a6223444708c2115d612f4145861d11b2245c347802712161e5457d810a804f009c010847d089e017c48d80a9003a2354276800301de14c461086f3037219bc6b587d30896356c2f185dd0ae601d42d940278042113c00e88d509da000c077841f0a622bac48b80a91842236467188d1001a24444808cd7040630b4485857b0f2a1802006c021003a2354006802711f21d34001402780420034268844f003a235448084ed00060ff420f809511fa095448b8027122600fc02b86351215015e25981e4807f00842278003001a025400e88d5007a13440548c3f018e0ab40604027804211f4227805f123613b4001841f001a134404a8255122e007446a83fd080600f407780a9004a33c429886f314163404605890b022e1cdc45184670f0a23940b68c3f0e0a245447483550af6292a006c4ed0042113c4688901003a2354006803f121606b446c8065037223e40d084cd02da009c47e84b70afe000c27188e904ea011e1c98089040a02da01fc00d02da0084227847d00be246c48088d1004e23f425b8403003a2354054803f11f2000c276841f01de011c28d851d12261bcc5058c0b1a022bac39b88a311ca1e1448b871b122a019c14088f10a9a19b41c88823108a1fbc42f84311db9011e010847d089e017c48d8003007e23e4006816d004e100c468801d11aa02a4480804711c2074c3238ad10a22010c5508d6d122a239447488f10f4a312c1c68051938a211c4114047804211f4227805f123613b401f88f9001a05b401388fd11a2007446a8901004a188c01b828706223b2c48988790a62312c4518914807f008423e844f00be)))) (q (q (ReplayFast.packedGroup 6 0x7427587a7004e24ec012892704f205fc044802986521b3a013c26d04361b3c18f883d112d00961bc800300020074275806d055208cc5d081cd0a190086000896c803f1f042c483e4803b000c561801b8002002c22686dc801b000c1578aa4800f001c00140018002000e010844f08fa017c48d801d001a13ac001832f003623bc00f88fb004a247c6f78555004e238c5958102804f008423e844f00be246c00684eb003e23ec00e832f004a247c6f7855500360c92012c00d09d6007c47d801b11de008400e832f0006009401488e2804b0034275802711a6008423e844f00be246c015858504f200943498903097a007c47d801d065e000c0218a251632108447f85550c3e00bc48c817f0a3a1e9c43f8a6b08b2236c491889f019e06ac2b3813d14f60184650402f804211f4227805f123600342758003003e23ec00e832f16320b6c2aa402b801a13ac00f88fb004211f4227805f1236007419780030056238c021859e805700342758021003e23ec00d88ef003a0cbc001802980522464523805480530034275802711a60a2c010844f120612f400d88ef00aa0034275802711a6007c47d802108fa113c02f891b1206007419780030c92363c0d988ff11b600dc08580651799009e00684eb004211f4227805f1236000c00e832f003e23ec01488e3003623bc52682f111e5007e00e800d065e000c275802b124214f401788d3007a007c0738c3f022d007e00684eb005e234c0158921004211f4227805f1236010448c801f0f321eb43d28925123e1ec4491401f801a13ac02089190302008423e844f00be246c001801d065e00bc469803d0056248432488ff0a7a006c4778903004a0bbc18185f111e6238c46d80270d82007c48f8585100a186c533815680830034275801b11de0104022402f801a13ac00d88ef005e011618188e2805f003400e832f09d600ac490853d003623bc0018043005e033c08a80ed008900be0178041001a13ac0158921003a0cbc056853d079a006c4778003037e3dbc022c2ef11e50106010847d089e017c48d800d09d600ac490801d065e192c6c087850006010c6c4807711b6227c403801e805f010400684eb00060074197801b11de039c017891903420c0c584804311c50106006802108fa113c02f891b003a0cbc275802b124214f400185c704ca0a1c14688e3123e010c3258a7c805f0654010847d089e017c48d800d0006007419780e709d6240c01589210c9223fc25b853d0de2006c477802f11c6010c3258737022a1cec067878511b60d3c085860102be21fc40289a908660bbc533884311e60f446848715124a1dac1ca84590b0a0a6c48f402f801a13ac00d80e080570034275801b0185009e00684eb004211f4227805f1236007419780030c8a23fc48180430c8e34247568b270a2209942c288d311ce12dc0338046803f0034275801b11de00842278903069e05cc165401b801a13ac00f85550036238c0ef802108fa113c02f891b001a13ac00f85550036238c00e832f01aa000c6e680271b1a13bc01588db06e6050c2eb808080570034275802108fa113c02f891b003a0cbc06a8003004e363429d88ff0a36373447387571232009400d88e3003e15543108b9b0042113c00684eb120600741978003149a03b4469809304fa042c0c58ecb1009009e00684eb004211f4227805f123600741978dcd11ce000c3ab89191206007c2aa801b11c605b40da81ab11a6236c25d810b100a1fbc08982ff11fe1cbc479401f804211f4227805f12360074006832f01aa1bf400184eb0a7a1e4c00f85e30bda1cec4d985b5004e23ec6c78ac70ae1009e00684eb004211f4227805f1236007419780d5003e17b44d980030f261bf429e85e30e7616d448c854b0f0a1cdc0ec88e70036238c13d8c630042113c00684eb120611f402f891b00060074197864911fe12cc3c9816d01da204c38a896511a624940188edd02be1fcc46d89c519ce03fa00fc02108fa113c02f891b003a003419784eb003e190c48f8027005623ec3d1879712460e0c492402b804e0034275802108fa113c02f891b003e190c48f801d065e14f406a86fd00e22c6c61d4027804211f4227805f12360074006832f01aa1bf416a833d004a13ac48180030f2605b400f85e1136604d446d82cb100a299c42b8643123e006c47183390b0a009c47d8c3b07ae0f643ae40278042113c00684eb120611f402f891b00060074197864911fe12d401286230512031436780bf0bfa117c46980370871007e010847d089e017c48d801d001a0cbc06a86fd05aa0cf4001879302da13ac32488ff0a7a006c47189030e761e141ec88fb003e2594018803d11a612dc143802711ce0df446d811b0595009e19e802108fa113c02f891b003a003419780030f2605b4275864911fe240c76e87eb0fde26a4422824907a2236c07f836b071623da00fc00d09d6006c471801d065e000c0768c628037008423e844f00be246c00e800d065e000c27581d3003620ec490401b804211f4227805f12360074006832f01aa0dbc27580030dfa2bd400d80ed11e60b041b082fb11f5006e010847d089e017c48d801d001a0cbc06a836f067a13ac0018a2511fe010c4818b09022a05b428d8537123212cc00d88db0a9e0b2c40489c50b5a02143d588fa80370034275802108fa) (ReplayFast.packedGroup 6 0x2e045618b7f198a259c32e853100560344614896b0ad6153459689b700c2019449d8e7b125d00160008003000e007c00e84eb12d200bc49586990a622e042268ac316fe1c5c482841d0fa615fc55981b9163a2f9c4a382f115823bd40688c29000a00242b98ce107c204ec166832d024100be0018001003a2e0400f84eb12d200ac2268ac316fe1c5c482841d005e249c019803912c21b444fd87d31796259c7b4865d0c520a2c1f48041116a07545db8735004205dc30486e306122b046148aab12d6252c3c4873f0d9e2f5444f88bb08c604da020c001003a13ac40c40398002007427588190006000400e84eb005e249c2268ac316fe2414015804112a6297408c8967051627e420e84530e2e22d4010803917fe3b345e7878503c624fc34b83a701122872020c3e9174900e60018001003a13ac0178927089a2b0c5bf8717120a10740cf80f7014e38c44fc893f1ed209c4080402f80060004015801d09d611344828ac304a6308c4b08f690a3e00e402688570ff6041c0b6817b05fa02641e389468057000c000844d15862dfc00e84eb120a00ac4938b2f04a6259c25c89608057000c0008ac316fe007427584bd0976259c3688960804b12e432e80690a9e217445287850ee9007e0008003003e00745c0844d15862dfc275890512ce009401082e3128e0104009c001003a13ac2c586a70f7e1c7477487790e82252c3c08387149e24fc213841d141a0ac42748a7f002639dc0f18961124e19dc0bf808912760524135821b048900960018001003a2e0400f84eb12ce11345618b7f120a00944a382ff1eaa29fc4b087910056249c11b802e8057000400e84eb005600be180892a8057000c000801d09d611344828ac316fe29fc4b082b1141a105c56a8f690356147443f892e804b000400e8b81003e13ac4b3844d120a00ac49b80250f22258412b899e8057000c1588c34804b000400e84eb133e0004001801d170211345618b7f0e46007c2758967120a105c12b80f107a63da44b08e31126e0fa428e84b3127e0c2c56081db124e3ea443f8851125e27f40d58cd506e617940028125192a1f2c2b5401f8002000c00e8b81089a13ac4828ac316fe107400f802b12560094391829514720f4c4b08f69126e0c2c5b48ac103b6249a012c00300020074275802b125600943c7894705ea0bfc5608f5503b6013c569892719aa06e449782ab12c100ae000801d09d60fec0018001158600742758b7f0056148c4a9847f0b2900ae0018001004a00745618625089a2dfc2758905062a3d5423f81f51ed200ac49f86b50762305414b8261124e021c0bb8035064602aa015c003000212d456183e90f1e19743128b7f003a13ac34b8027196e225c018803509aa249c49d8e33038e250a013c00100062b0c32e84eb0d8a1b1c25c84b504e625844a985271ea90096000801d09d6009449580030002113400e84eb120a067c5618b7f083a009c05383fa804f000c000801d0a12142c5618b7f09d60c0418a89471eaa07d405740258002000c226801d09d624143c78ac30cba18945bf80eb177a30b449f8697005e116444b80250a3614ac29789611ed212e41f48a1700623bd44a186e706162f4c7aa8ee7127500967628002803f000c00e8b81089a2b0c5bf84eb120a008401284b9097a12d400086b1003a1c742758961124e254c3e0888b003e36f404188dc804b000c000801d17021134275890515862dfc01086b10b161c7432e8625083a009428d851900560f943c08a4f0ef229240418387075e24fc39e894b008624ec39680268087000c000801d09d6251c773804185fe24da017c00100060074275827904da249c18e893a8057001c0018001003a2e0422684eb120a162c5618b7f083a1c7428d86b10c4a1b0c3c287c10f6a2584341896b0a3a14843728953125628e40f68947005624fc1dc87830e7a1d143758265005e24ec142892709962982017c21d06c608e4001402b80060004226801d09d624141d0802b12760c744938279011205fc19489a68057000c000844d003a13ac4828ac316fe1ac42c5871d0cba09b43758a150e7a0d243c183af1295009600e84eb00420094003801d170213ac01086c30f821ed43c2868300060004226801d09d624145618b7f00421ac42c5871d0cba18942e2896b12c21b942a6802b047e0ee43c1873d0e8a1bac5b68265117622f445c8a6710f622a436285ad16861a8c0b6889107ba21c41b0870f05ea250a015c00300022b0c372844d003a13ac4828b7f0d62162c38e8625127e00bc493827914d61bac0bf802a805f000c0008ac30dca113400e84eb120a2dfc358858b0e3a189401e802f1256076c11b850c807b0004001801d09d624fc139826d1eaa291449d402f94d61bac0bd802b8e7a01243c140258006000400e8b81089a13ac4828ac316fe1ac42c5871d0cba0f943c08a4f0ef23ba41c383af0e7a088c4a5893f004a2584017893b04360c7c41f87e10056249c2678dbd172e38844958087125e05bc0a4402f8006000400e84eb1586197422689050b162dfc358871d07ca3ba43c083870ef21cf452783af0446252c49f802512c2189420e8379023a249c052802b0946204426388571ed20fa47d48f551dce09e45c8892a8057000400e84eb011205240bb8171125624bc5148560804b000c0008ac30c4a)) (q (ReplayFast.packedGroup 6 0xf441aa8c010f8a012200dc04d00be12d4313865d003a13ac002851f03261eb453586cf0092227c43d83130ade013c182803701062b0200ac01d09d6000423e800509320054028800d002f0c4c0274015803a13ac0018063000213440258b39000a011c00a8265050600e40228acc802b013402f801d09d6000c0318001099e008c227802b00ea00dc2a78005031a0094268804b0c4e1eb432e84a507d21b3c42e889f00c2201c02d812f069e2b02003c6410a5e1122002c005003d000e026800309d6006a001c08f130e0014026800b000601bc0168047000210747a2804b003e00940038b65142628a4009801502da05f40c480eb006e015c0884015897a00240238015009e1c5c539854306b21b8c01d4015800a0bec00f4009800a007c02387850f52334c0274007800a0134005806f004a189c1f4801f051a12f4000857f008e1074028818f006a03a406c851b009e1c5c5398519000e1e143cb87a317321cc4010804900321ac42c0871302aa1d4c59f4007800a007c0c7828d097a013432e80010016011c367800d113e1ad453d803305f22cec07b801280070014016804d0016011c000841d1e8a012c011801f051a000c027800700a2003424c8009004a189c5ed400d800a0134539801f0016011c0008edb05f2004a003c005009a000c0278a73008e002c38b8023003e0654016804b0f5a3d1425d8001083a02b45b285310e6e07b4371803b00ca37fc455846900d60034045808d002e005400981bf157e07c415b82ef1582020c1be82cd000e15ac55c403b800a2d9400f828d009a197402383e90c4e00ec36788810026227c0e0838f0fc2223c0a481f100f9000e0028023003e0654016804b0f5a0a340268f450cba12ec00580470002107405686250d9e227c403887b021600dc189805116ca014c015802500060fa428e803909ca38a4301860d0d6a0b4c15b8ac1007a0842029cb65008e1904002801f0002013400580470a5e11a4018c2fb002500b60268a0d0002011c00586a71db602b40168031000a007c03f801280631fe426686a7083a2d94042807100a500b60268a0d0002011c00586a71db610747a28023002600c40438059004a00ac0398051005a146c28e804f0e2e07b431d807c805b001400f804700ce00dc016887f009e1e146694067800a2d9402683e9003e065425d8047000600e4140866b00ce2eb40248091009e18ac1698ac100da03fc12f807d811200ca039c00505f2007a02cc6a7083a13245d1807c8063001400f81951e8a12ec039809300b200c45b28051020e1fec3fe87ef138a38a40594093800a007c0268a0d0002011c00586a71db6004c3c287ab009e334c03f4073800a007c0ca84bb0002013402386a7141a002c20e851b00fa009428f851d07d20144027871700e6024431d82a7009200cc01c854d04110166002801f1e8a01345068001008e002c3538edb002621fc01b805900ff0be40284059800a007c0ca84bb009a2834000804700161a9c76d801300fe015c012802b00b20fa401c806716f2012404882fb009d024602387c319a50016002808f889e0002001c4bf0005023623a80028117114c0014085877e000a041c0d70005003e0078002810318dc001407f882e000a03ecba7000501ee31c800280f308040014077966a000a03ac221000501ce4f4800280e326ec001406f8a4e000a036cad300050006000806e80d72b9c001406580023da2031c0011ef1017e00086dc80bb2dcc001405b9c06000a02cce090005001e003868280af032c001405580d6000a029c00101490146000892a809f00044b4404d800e00046fd404b8002259a024c00112d5011e00385c8808b0734001404383ae000a020c0d1000500f60e880028073000449d4037800224ba019c001127d00be00089268057001c2004015802a000a00bc017000500960008952804700044b0401f8002253a00cc0010105004e00089468023000c078852f18b500360018a2319860054660400980062974601400580060004003801d170211342758ac3120a2dfc00f8969005600147aa8ee114e637e44b08b9d127e24ac0048927001a24bc0088f6907d22b3c28f87f506ca27f431389670026025c01085e5033100460038003000200742758b81003e25a401580051eaa11345618b7f1dc225845398b9d12560024493800d125e1c5c482841d196611fc02988ab160230ac3e38011002a020c2b58334801b000c00084eb14e611344828ac316fe1074032810b0a9e200c40487dd159e254c08c80531156259c1f3865d10c500260018007000200742758b81089a2b0c5bf801f12d200147aa8ee112c229cc6fc8717120a2cbc611804b176a00644b38f69001a0704343893b0c4e0fa4497803d004900160018001003a2e0400f84eb12d200ac2268ac316fe2414017892b198a259c34c865d000a249c1298c23063a08844b08f69127624bc1f4806902b900160018001003e00742758969005e24ac34c8531170211345618b7f0e2e241420e8005006e254c5e580230eb22ffc4b08021125e1e1415540058006000400e84eb003e25a45c08ac316fe00bc4958cc512ce0a2c31486990a6200ac002896102fe00cc614800912d6118464689a68067000400e84eb12862a5c1788609128e03c467a40098006000400f801d09d625a434c896102fe) (q (ReplayFast.packedGroup 5 0x1e026800b09d60004004805116fe001400c8001009a002c5bf800909d60144006800f089e3d1403d8025000a107425980110622013c38b86db000e0bdc00980f103f614640198575072604344f2814c80230004026800b16fe00242758051001a113c002802f00f2006a007c4eb000a14c400d400d800201340058b7f001213ac028800d089e3d14002841d009618a432e800f00c612f400b8023032a004428d852f09c90046026800b09d600042278f4500962dfc0048051001e018c25e865d000a0a24314801700461eb4367889f0fc2065420e8011009e1c5c00382f7002603c428c8aeb0aea00fc0104011809a002c2758001089e3d145bf800900a2003c03180170046012c0028b69061601945608b310022005200bc4eb002e0012007c4eb000a003c56b801b8622013a007c4eb089e3d14026804b0cba18a40028289004a12d400784cf00461eb4367889f100e21ec00d8075006d006e002818d045e0b2c28e833d06a60d5c1a7804f0072012456086ef0082010c16a400f89d6113c7a2804d0cba18a40028289001e15d42bf849f004601dc50c8036801f1074006843f09d6113c7a2804d0cba18a400282890946298404380330726003c00cc023002f284c00ac2f70025003e3d681810051003622784eb1e8a001420e804d0d1a127424c84a10d4e1ac430586b50096008401986290f2e009c44f885910f60bdc0098ab301e2008c28c84b90a3614bc1178025006e0fa47d48077005d0026026800b09d60c3c0024007883a1c5c29881ec8007000c023801d09d600140318001167210740048ad70996013c003831300a1002600180631672013402f801d09d600140238025002a003403a8037001e005c025865d0c4e12d400486cf113e201c00c8039008a1c0200cc4eb06a601a41658131031a05cc2a5832b0045005e00e84eb0006018c000844f001a00140238079141a1a9c0278edb0061003e00a801d09d60004001806316720014023801700962834007803304d22f8c01c40178002000c031801d09d60064002400d802a00040018063003a13ac002800d002e012c00cc28304ee00e4019809b00b9005e00e84eb000a000c03180510002113c00b8046801b007427580050006018c0288001089e011c006804b002f020400b400d803a13ac002801500a20094026805f0c4e12d400d8023002e0074000857f09d6001400180631672014400f8047083a1c5c5398529001a14643c28b990032039200fc00102da06140bc803701320154060400d809a017c32e86cf14ce21145398047003a1c5c27580010006018c5d4803308fa001400684a10d6201740108039072a) (ReplayFast.packedGroup 1 0x5f089a000c0008f5700160132000c001009a002c275800500120144006800702da003c01182310035003e003804d001613ac00281950021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34911 : (runProg 6 (evenMask 217) (s34911,get4 s34911 0) p34911).2 = 0 := by rfl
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.shareC 4 1 8 0 (by decide))
  have Z3919 := (m.shareC 8 0 44 0 (by decide))
  have Z3923 := (m.shareC 8 0 52 0 (by decide))
  have Z3927 := (m.shareC 8 0 56 0 (by decide))
  have Z3969 := (m.outerC [1, 2, 41] (by decide))
  have Z3970 := (m.outerC [1, 2, 42] (by decide))
  have Z3991 := (m.outerC [1, 7, 41] (by decide))
  have Z3992 := (m.outerC [1, 7, 42] (by decide))
  have Z4012 := (m.outerC [1, 11, 41] (by decide))
  have Z4013 := (m.outerC [1, 11, 42] (by decide))
  have Z4032 := (m.outerC [1, 13, 41] (by decide))
  have Z4033 := (m.outerC [1, 13, 42] (by decide))
  have Z4051 := (m.outerC [1, 14, 41] (by decide))
  have Z4052 := (m.outerC [1, 14, 42] (by decide))
  have Z4069 := (m.outerC [1, 19, 41] (by decide))
  have Z4070 := (m.outerC [1, 19, 42] (by decide))
  have Z4086 := (m.outerC [1, 21, 41] (by decide))
  have Z4087 := (m.outerC [1, 21, 42] (by decide))
  have Z4102 := (m.outerC [1, 22, 41] (by decide))
  have Z4103 := (m.outerC [1, 22, 42] (by decide))
  have Z4117 := (m.outerC [1, 25, 41] (by decide))
  have Z4118 := (m.outerC [1, 25, 42] (by decide))
  have Z4131 := (m.outerC [1, 26, 41] (by decide))
  have Z4132 := (m.outerC [1, 26, 42] (by decide))
  have Z4144 := (m.outerC [1, 28, 41] (by decide))
  have Z4145 := (m.outerC [1, 28, 42] (by decide))
  have Z4156 := (m.outerC [1, 31, 41] (by decide))
  have Z4157 := (m.outerC [1, 31, 42] (by decide))
  have Z4167 := (m.outerC [1, 35, 41] (by decide))
  have Z4168 := (m.outerC [1, 35, 42] (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4195 := (m.outerC [1, 41, 42] (by decide))
  have Z4196 := (m.outerC [1, 41, 47] (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4199 := (m.outerC [1, 41, 55] (by decide))
  have Z4200 := (m.outerC [1, 41, 59] (by decide))
  have Z4201 := (m.outerC [1, 41, 61] (by decide))
  have Z4202 := (m.outerC [1, 41, 62] (by decide))
  have Z4203 := (m.outerC [1, 42, 47] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4206 := (m.outerC [1, 42, 55] (by decide))
  have Z4207 := (m.outerC [1, 42, 59] (by decide))
  have Z4208 := (m.outerC [1, 42, 61] (by decide))
  have Z4209 := (m.outerC [1, 42, 62] (by decide))
  have Z4244 := (m.outerC [2, 7, 41] (by decide))
  have Z4245 := (m.outerC [2, 7, 42] (by decide))
  have Z4265 := (m.outerC [2, 11, 41] (by decide))
  have Z4266 := (m.outerC [2, 11, 42] (by decide))
  have Z4285 := (m.outerC [2, 13, 41] (by decide))
  have Z4286 := (m.outerC [2, 13, 42] (by decide))
  have Z4304 := (m.outerC [2, 14, 41] (by decide))
  have Z4305 := (m.outerC [2, 14, 42] (by decide))
  have Z4322 := (m.outerC [2, 19, 41] (by decide))
  have Z4323 := (m.outerC [2, 19, 42] (by decide))
  have Z4339 := (m.outerC [2, 21, 41] (by decide))
  have Z4340 := (m.outerC [2, 21, 42] (by decide))
  have Z4355 := (m.outerC [2, 22, 41] (by decide))
  have Z4356 := (m.outerC [2, 22, 42] (by decide))
  have Z4370 := (m.outerC [2, 25, 41] (by decide))
  have Z4371 := (m.outerC [2, 25, 42] (by decide))
  have Z4384 := (m.outerC [2, 26, 41] (by decide))
  have Z4385 := (m.outerC [2, 26, 42] (by decide))
  have Z4397 := (m.outerC [2, 28, 41] (by decide))
  have Z4398 := (m.outerC [2, 28, 42] (by decide))
  have Z4409 := (m.outerC [2, 31, 41] (by decide))
  have Z4410 := (m.outerC [2, 31, 42] (by decide))
  have Z4420 := (m.outerC [2, 35, 41] (by decide))
  have Z4421 := (m.outerC [2, 35, 42] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4448 := (m.outerC [2, 41, 42] (by decide))
  have Z4449 := (m.outerC [2, 41, 47] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4452 := (m.outerC [2, 41, 55] (by decide))
  have Z4453 := (m.outerC [2, 41, 59] (by decide))
  have Z4454 := (m.outerC [2, 41, 61] (by decide))
  have Z4455 := (m.outerC [2, 41, 62] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4459 := (m.outerC [2, 42, 55] (by decide))
  have Z4460 := (m.outerC [2, 42, 59] (by decide))
  have Z4461 := (m.outerC [2, 42, 61] (by decide))
  have Z4462 := (m.outerC [2, 42, 62] (by decide))
  intro h9 h28 h73 h81 h109 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u92 := (R u28 Z1413 28)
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
  have u69 := (R u9 Z3897 9)
  have u45 := (R u9 Z3919 9)
  have u53 := (R u9 Z3923 9)
  have u57 := (R u9 Z3927 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have good : Claims4 f s34911 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u81 81),(R Z1778 u97 97),Z2600⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1215,(R u37 Z1979 37),Z2780⟩,⟨⟨(R Z564 u73 73),(R (R Z4177 u2 2) u42 42),(R Z564 u73 73),(R Z564 u73 73)⟩,(R u28 Z1423 28),(R u105 Z2153 105),(R Z2994 u121 121)⟩,⟨Z787,Z1564,Z2414,Z3262⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1829,Z2637⟩,⟨⟨Z345,Z3832,Z345,Z345⟩,Z1237,(R u101 Z2019 101),Z2807⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R Z4207 u2 2) u43 43),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1498,Z2242,Z3044⟩,⟨Z810,Z1589,Z2442,Z3278⟩⟩,⟨⟨⟨Z174,Z3614,Z174,Z174⟩,Z1162,Z1884,Z2664⟩,⟨⟨Z401,Z3880,Z401,Z401⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2048,(R Z2839 u117 117)⟩,⟨⟨Z722,(R (R Z4356 u3 3) u43 43),Z722,Z722⟩,Z1521,Z2267,Z3135⟩,⟨Z883,Z1611,Z2486,Z3300⟩⟩,⟨⟨⟨Z247,Z3677,Z247,Z247⟩,Z1199,(R u37 Z1931 37),Z2748⟩,⟨⟨(R Z507 u73 73),(R (R Z4069 u2 2) u42 42),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1402,Z2074,Z2892⟩,⟨⟨Z771,(R (R Z4449 u3 3) u42 42),Z771,Z771⟩,Z1546,Z2371,Z3206⟩,⟨(R Z934 u81 81),(R Z1674 u92 92),(R u113 Z2551 113),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R Z1782 u97 97),(R u113 Z2605 113)⟩,⟨⟨Z308,Z3784,Z308,Z308⟩,Z1219,(R u37 Z1989 37),(R Z2784 u117 117)⟩,⟨⟨Z604,(R (R (R Z4195 u2 2) u42 42) u43 43),Z604,Z604⟩,(R u28 Z1427 28),(R u105 Z2199 105),Z3006⟩,⟨Z791,Z1574,Z2418,Z3266⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1118,(R Z1833 u97 97),Z2641⟩,⟨⟨(R Z350 u69 69),Z3860,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1241,Z2036,Z2820⟩,⟨⟨Z687,(R (R Z4245 u3 3) u43 43),Z687,Z687⟩,Z1502,Z2255,(R Z3051 u121 121)⟩,⟨Z814,Z1599,Z2459,Z3282⟩⟩,⟨⟨⟨Z178,Z3620,Z178,Z178⟩,Z1171,Z1888,Z2668⟩,⟨⟨Z405,Z3885,Z405,Z405⟩,Z1352,Z2062,Z2863⟩,⟨⟨(R (R Z745 u11 11) u13 13),(R (R Z4385 u3 3) u43 43),(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,Z1528,Z2275,Z3158⟩,⟨Z901,Z1618,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3304⟩⟩,⟨⟨⟨Z267,Z3686,Z267,Z267⟩,Z1203,Z1950,Z2752⟩,⟨⟨Z544,(R (R Z4102 u2 2) u42 42),Z544,Z544⟩,(R Z1409 u92 92),Z2082,Z2964⟩,⟨⟨Z775,(R (R Z4453 u3 3) u42 42),Z775,Z775⟩,Z1550,Z2375,Z3210⟩,⟨Z945,Z1743,(R u113 Z2556 113),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3464,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,Z1815,(R u113 Z2616 113)⟩,⟨⟨Z331,Z3821,Z331,Z331⟩,Z1229,(R u37 Z1993 37),Z2793⟩,⟨⟨Z613,(R (R Z4199 u2 2) u42 42),Z613,Z613⟩,(R u28 Z1431 28),(R u105 Z2209 105),Z3030⟩,⟨Z795,Z1579,Z2428,Z3270⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,Z1137,Z1852,Z2645⟩,⟨⟨Z374,Z3866,Z374,Z374⟩,Z1245,Z2040,Z2830⟩,⟨⟨(R (R Z696 u10 10) u13 13),(R (R Z4286 u3 3) u43 43),(R (R Z696 u10 10) u13 13),(R (R Z696 u10 10) u13 13)⟩,Z1508,Z2259,Z3099⟩,⟨Z818,Z1603,Z2471,Z3292⟩⟩,⟨⟨⟨Z182,Z3652,Z182,Z182⟩,Z1180,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2673⟩,⟨⟨Z499,(R (R Z3991 u2 2) u42 42),Z499,Z499⟩,(R Z1356 u92 92),Z2066,Z2875⟩,⟨⟨(R (R Z750 u11 11) u13 13),(R (R Z4410 u3 3) u43 43),(R (R Z750 u11 11) u13 13),(R (R Z750 u11 11) u13 13)⟩,Z1532,Z2345,Z3184⟩,⟨Z923,Z1649,(R u49 Z2528 49),Z3308⟩⟩,⟨⟨⟨Z288,Z3743,Z288,Z288⟩,Z1207,(R u101 Z1954 101),Z2772⟩,⟨⟨Z548,(R (R Z4131 u2 2) u42 42),Z548,Z548⟩,(R u28 Z1415 28),(R u105 Z2145 105),Z2986⟩,⟨⟨Z779,(R (R Z4457 u3 3) u43 43),Z779,Z779⟩,Z1556,(R Z2379 u109 109),Z3243⟩,⟨Z969,Z1770,Z2575,Z3397⟩⟩⟩,⟨⟨⟨⟨Z87,Z3510,Z87,Z87⟩,Z1042,Z1819,Z2633⟩,⟨⟨Z335,Z3828,Z335,Z335⟩,Z1233,(R u101 Z2006 101),Z2797⟩,⟨⟨(R Z617 u92 92),(R (R Z4203 u2 2) u43 43),(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1487 u13 13) u25 25),Z2221,Z3034⟩,⟨Z806,Z1584,(R Z2432 u109 109),Z3274⟩⟩,⟨⟨⟨Z161,Z3579,Z161,Z161⟩,Z1145,Z1860,Z2660⟩,⟨⟨Z378,Z3876,Z378,Z378⟩,Z1252,Z2044,(R Z2834 u117 117)⟩,⟨⟨Z717,(R (R Z4323 u3 3) u43 43),Z717,Z717⟩,Z1514,Z2263,(R Z3103 u92 92)⟩,⟨Z822,Z1607,Z2482,Z3296⟩⟩,⟨⟨⟨Z186,Z3658,Z186,Z186⟩,Z1194,(R u37 Z1927 37),Z2734⟩,⟨⟨Z503,(R (R Z4032 u2 2) u42 42),Z503,Z503⟩,(R (R Z1386 u11 11) u25 25),Z2070,Z2888⟩,⟨⟨Z758,(R (R Z4431 u3 3) u43 43),Z758,Z758⟩,Z1536,Z2367,Z3198⟩,⟨Z927,Z1667,(R u49 Z2532 49),Z3314⟩⟩,⟨⟨⟨Z292,Z3761,Z292,Z292⟩,Z1211,(R u101 Z1960 101),Z2776⟩,⟨⟨Z558,(R (R Z4156 u2 2) u42 42),Z558,Z558⟩,(R u28 Z1419 28),(R u105 Z2149 105),Z2990⟩,⟨⟨Z783,(R (R Z4461 u3 3) u43 43),Z783,Z783⟩,Z1560,Z2391,Z3258⟩,⟨Z979,Z1774,(R u49 Z2579 49),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3454,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,(R Z984 u81 81),(R Z1779 u97 97),(R u113 Z2602 113)⟩,⟨⟨(R Z297 u69 69),Z3780,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1216,(R u37 Z1980 37),(R Z2781 u117 117)⟩,⟨⟨Z565,(R (R Z4178 u2 2) u43 43),Z565,Z565⟩,(R u28 Z1424 28),Z2169,(R Z2997 u121 121)⟩,⟨Z788,Z1566,Z2415,Z3263⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1830,Z2638⟩,⟨⟨Z346,Z3853,Z346,Z346⟩,Z1238,Z2028,(R Z2813 u53 53)⟩,⟨⟨Z671,(R (R Z4208 u2 2) u43 43),Z671,Z671⟩,Z1499,Z2243,Z3045⟩,⟨Z811,Z1590,Z2456,Z3279⟩⟩,⟨⟨⟨Z175,Z3615,Z175,Z175⟩,Z1168,Z1885,Z2665⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,(R (R Z1332 u10 10) u25 25),Z2049,Z2840⟩,⟨⟨Z723,(R (R Z4370 u3 3) u42 42),Z723,Z723⟩,Z1522,Z2268,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨Z894,Z1615,Z2487,Z3301⟩⟩,⟨⟨⟨Z261,Z3679,Z261,Z261⟩,Z1200,(R u37 Z1932 37),Z2749⟩,⟨⟨(R Z509 u73 73),(R (R Z4070 u2 2) u43 43),(R Z509 u73 73),(R Z509 u73 73)⟩,Z1405,Z2075,Z2946⟩,⟨⟨Z772,(R (R Z4450 u3 3) u42 42),Z772,Z772⟩,Z1547,Z2372,Z3207⟩,⟨Z936,(R Z1676 u92 92),(R u113 Z2552 113),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1012,Z1784,(R u113 Z2612 113)⟩,⟨⟨Z309,Z3787,Z309,Z309⟩,Z1220,(R u37 Z1990 37),(R Z2785 u117 117)⟩,⟨⟨Z606,(R (R Z4196 u2 2) u42 42),Z606,Z606⟩,(R u28 Z1428 28),(R u105 Z2200 105),Z3008⟩,⟨Z792,Z1575,Z2425,Z3267⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1119,(R Z1834 u97 97),Z2642⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1242,Z2037,Z2821⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R (R Z4265 u3 3) u42 42),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,Z1503,Z2256,Z3052⟩,⟨Z815,Z1600,Z2460,Z3283⟩⟩,⟨⟨⟨Z179,Z3633,Z179,Z179⟩,Z1172,Z1889,Z2669⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,Z1353,Z2063,Z2864⟩,⟨⟨(R (R Z746 u11 11) u13 13),(R (R Z4397 u3 3) u42 42),(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,Z1529,Z2329,Z3179⟩,⟨Z920,Z1622,Z2522,Z3305⟩⟩,⟨⟨⟨Z284,Z3688,Z284,Z284⟩,Z1204,(R u101 Z1951 101),Z2753⟩,⟨⟨Z545,(R (R Z4103 u2 2) u43 43),Z545,Z545⟩,(R Z1410 u92 92),(R u105 Z2101 105),Z2983⟩,⟨⟨Z776,(R (R Z4454 u3 3) u42 42),Z776,Z776⟩,Z1551,(R Z2376 u109 109),Z3231⟩,⟨Z954,(R (R (R Z1756 u2 2) u33 33) u42 42),(R u113 Z2557 113),Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),Z1816,(R u113 Z2617 113)⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,Z1230,Z2002,Z2794⟩,⟨⟨(R Z614 u92 92),(R (R Z4200 u2 2) u42 42),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u28 Z1432 28),(R u105 Z2210 105),Z3031⟩,⟨Z796,Z1580,(R Z2429 u109 109),Z3271⟩⟩,⟨⟨⟨Z158,Z3575,Z158,Z158⟩,Z1142,Z1857,Z2646⟩,⟨⟨Z375,Z3868,Z375,Z375⟩,Z1246,Z2041,Z2831⟩,⟨⟨Z702,(R (R Z4304 u3 3) u42 42),Z702,Z702⟩,Z1509,Z2260,(R Z3100 u92 92)⟩,⟨Z819,Z1604,Z2475,Z3293⟩⟩,⟨⟨⟨Z183,Z3653,Z183,Z183⟩,Z1181,Z1924,Z2674⟩,⟨⟨Z500,(R (R Z3992 u2 2) u43 43),Z500,Z500⟩,(R Z1357 u92 92),Z2067,Z2881⟩,⟨⟨Z752,(R (R Z4420 u3 3) u42 42),Z752,Z752⟩,Z1533,Z2349,Z3190⟩,⟨Z924,Z1659,(R u49 Z2529 49),Z3309⟩⟩,⟨⟨⟨Z289,Z3758,Z289,Z289⟩,Z1208,(R u101 Z1957 101),Z2773⟩,⟨⟨Z555,(R (R Z4132 u2 2) u43 43),Z555,Z555⟩,(R u28 Z1416 28),(R u105 Z2146 105),Z2987⟩,⟨⟨Z780,(R (R Z4458 u3 3) u43 43),Z780,Z780⟩,Z1557,(R Z2380 u109 109),Z3246⟩,⟨Z970,Z1771,(R u49 Z2576 49),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3528,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1044,Z1820,Z2634⟩,⟨⟨Z336,Z3829,Z336,Z336⟩,Z1234,(R u101 Z2007 101),Z2804⟩,⟨⟨Z647,(R (R Z4204 u2 2) u43 43),Z647,Z647⟩,(R (R Z1489 u13 13) u25 25),Z2223,Z3035⟩,⟨Z807,Z1586,(R Z2434 u109 109),Z3275⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3589,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1146,Z1861,Z2661⟩,⟨⟨Z379,Z3877,Z379,Z379⟩,Z1281,Z2045,(R Z2835 u117 117)⟩,⟨⟨Z718,(R (R Z4339 u3 3) u42 42),Z718,Z718⟩,Z1518,Z2264,(R Z3104 u92 92)⟩,⟨Z823,Z1608,Z2483,Z3297⟩⟩,⟨⟨⟨Z187,Z3660,Z187,Z187⟩,Z1195,(R u37 Z1928 37),Z2745⟩,⟨⟨Z504,(R (R Z4033 u2 2) u43 43),Z504,Z504⟩,Z1398,Z2071,Z2889⟩,⟨⟨Z759,(R (R Z4439 u3 3) u42 42),Z759,Z759⟩,Z1537,Z2368,Z3199⟩,⟨Z928,Z1671,Z2548,Z3331⟩⟩,⟨⟨⟨Z293,Z3762,Z293,Z293⟩,Z1212,Z1976,Z2777⟩,⟨⟨(R Z559 u73 73),(R (R Z4157 u2 2) u43 43),(R Z559 u73 73),(R Z559 u73 73)⟩,(R u28 Z1420 28),(R u105 Z2150 105),Z2991⟩,⟨⟨Z784,(R (R Z4462 u3 3) u43 43),Z784,Z784⟩,Z1561,Z2392,Z3259⟩,⟨Z980,Z1775,(R u49 Z2586 49),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3455,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u81 81),(R Z1780 u97 97),(R u113 Z2603 113)⟩,⟨⟨(R Z298 u69 69),Z3782,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,(R u37 Z1981 37),(R Z2782 u117 117)⟩,⟨⟨(R u28 Z582 28),(R (R Z4186 u2 2) u42 42),(R u28 Z582 28),(R u28 Z582 28)⟩,(R u28 Z1425 28),(R u105 Z2197 105),Z2999⟩,⟨Z789,Z1569,Z2416,Z3264⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1095,(R Z1831 u97 97),Z2639⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1239,Z2030,Z2818⟩,⟨⟨Z685,(R (R Z4209 u2 2) u43 43),Z685,Z685⟩,Z1500,(R (R Z2246 u42 42) u43 43),(R Z3046 u121 121)⟩,⟨Z812,Z1591,Z2457,Z3280⟩⟩,⟨⟨⟨Z176,Z3617,Z176,Z176⟩,Z1169,Z1886,Z2666⟩,⟨⟨Z403,Z3883,Z403,Z403⟩,Z1342,Z2050,Z2861⟩,⟨⟨Z724,(R (R Z4371 u3 3) u43 43),Z724,Z724⟩,Z1523,Z2269,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z896,Z1616,(R u49 Z2490 49),Z3302⟩⟩,⟨⟨⟨Z262,Z3680,Z262,Z262⟩,Z1201,(R u37 Z1933 37),Z2750⟩,⟨⟨(R Z510 u73 73),(R (R Z4086 u2 2) u42 42),(R Z510 u73 73),(R Z510 u73 73)⟩,(R Z1407 u92 92),Z2076,Z2957⟩,⟨⟨Z773,(R (R Z4451 u3 3) u42 42),Z773,Z773⟩,Z1548,Z2373,Z3208⟩,⟨Z941,(R Z1677 u92 92),(R u113 Z2553 113),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1036 u92 92),Z1790,(R u113 Z2614 113)⟩,⟨⟨Z310,Z3789,Z310,Z310⟩,Z1221,(R u37 Z1991 37),Z2787⟩,⟨⟨Z609,(R (R Z4197 u2 2) u42 42),Z609,Z609⟩,(R u28 Z1429 28),(R u105 Z2207 105),Z3017⟩,⟨Z793,Z1577,Z2426,Z3268⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1121,(R Z1836 u97 97),Z2643⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,Z1243,Z2038,Z2822⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R (R Z4266 u3 3) u43 43),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,Z1504,Z2257,(R u28 Z3071 28)⟩,⟨Z816,Z1601,Z2461,Z3284⟩⟩,⟨⟨⟨Z180,Z3642,Z180,Z180⟩,Z1173,(R u37 Z1892 37),Z2670⟩,⟨⟨Z497,(R (R (R Z3969 u2 2) u3 3) u42 42),Z497,Z497⟩,(R Z1354 u92 92),Z2064,Z2865⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R Z4398 u3 3) u43 43),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,Z1530,Z2343,Z3181⟩,⟨Z921,Z1625,(R u49 Z2523 49),Z3306⟩⟩,⟨⟨⟨Z285,Z3725,Z285,Z285⟩,Z1205,(R u101 Z1952 101),Z2754⟩,⟨⟨Z546,(R (R Z4117 u2 2) u42 42),Z546,Z546⟩,(R Z1411 u92 92),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2984⟩,⟨⟨Z777,(R (R Z4455 u3 3) u42 42),Z777,Z777⟩,Z1552,(R Z2377 u109 109),Z3235⟩,⟨Z967,Z1768,(R u113 Z2558 113),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),Z1817,Z2626⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,Z1231,(R u101 Z2004 101),Z2795⟩,⟨⟨(R Z615 u92 92),(R (R Z4201 u2 2) u42 42),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u28 Z1433 28),(R u105 Z2211 105),Z3032⟩,⟨Z797,Z1581,(R Z2430 u109 109),Z3272⟩⟩,⟨⟨⟨Z159,Z3577,Z159,Z159⟩,Z1143,Z1858,Z2647⟩,⟨⟨Z376,Z3874,Z376,Z376⟩,Z1247,Z2042,Z2832⟩,⟨⟨Z713,(R (R Z4305 u3 3) u43 43),Z713,Z713⟩,Z1510,Z2261,(R Z3101 u92 92)⟩,⟨Z820,Z1605,Z2477,Z3294⟩⟩,⟨⟨⟨Z184,Z3654,Z184,Z184⟩,Z1182,(R u37 Z1925 37),Z2679⟩,⟨⟨Z501,(R (R Z4012 u2 2) u42 42),Z501,Z501⟩,(R Z1359 u92 92),Z2068,Z2886⟩,⟨⟨Z756,(R (R Z4421 u3 3) u43 43),Z756,Z756⟩,Z1534,(R (R Z2352 u42 42) u45 45),Z3195⟩,⟨Z925,Z1660,(R u49 Z2530 49),Z3310⟩⟩,⟨⟨⟨Z290,Z3759,Z290,Z290⟩,Z1209,(R u101 Z1958 101),Z2774⟩,⟨⟨Z556,(R (R Z4144 u2 2) u42 42),Z556,Z556⟩,(R u28 Z1417 28),(R u105 Z2147 105),Z2988⟩,⟨⟨Z781,(R (R Z4459 u3 3) u43 43),Z781,Z781⟩,Z1558,Z2382,Z3247⟩,⟨Z971,Z1772,(R u49 Z2577 49),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1070,Z1827,Z2635⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,Z1235,(R u101 Z2017 101),Z2805⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R (R Z4205 u2 2) u43 43),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,(R (R Z1491 u13 13) u25 25),Z2240,Z3042⟩,⟨Z808,Z1587,Z2435,Z3276⟩⟩,⟨⟨⟨Z172,Z3591,Z172,Z172⟩,Z1147,Z1862,Z2662⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2046,(R Z2836 u117 117)⟩,⟨⟨Z719,(R (R Z4340 u3 3) u43 43),Z719,Z719⟩,Z1519,Z2265,Z3105⟩,⟨Z826,Z1609,Z2484,Z3298⟩⟩,⟨⟨⟨Z192,Z3672,Z192,Z192⟩,Z1197,(R u37 Z1929 37),Z2746⟩,⟨⟨Z505,(R (R Z4051 u2 2) u42 42),Z505,Z505⟩,Z1400,Z2072,Z2890⟩,⟨⟨Z761,(R (R Z4440 u3 3) u43 43),Z761,Z761⟩,Z1538,Z2369,Z3200⟩,⟨Z929,(R Z1672 u92 92),(R u113 Z2549 113),Z3333⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3763,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1213,Z1977,Z2778⟩,⟨⟨(R Z560 u73 73),(R (R Z4167 u2 2) u42 42),(R Z560 u73 73),(R Z560 u73 73)⟩,(R u28 Z1421 28),(R u105 Z2151 105),Z2992⟩,⟨Z785,Z1562,Z2402,Z3260⟩,⟨Z981,Z1776,(R u49 Z2587 49),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R Z1781 u97 97),(R u113 Z2604 113)⟩,⟨⟨Z300,Z3783,Z300,Z300⟩,Z1218,(R u37 Z1988 37),(R Z2783 u117 117)⟩,⟨⟨(R (R Z587 u10 10) u11 11),(R (R Z4187 u2 2) u43 43),(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,(R u28 Z1426 28),(R u105 Z2198 105),Z3004⟩,⟨Z790,Z1572,Z2417,Z3265⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1117,(R Z1832 u97 97),Z2640⟩,⟨⟨(R Z349 u69 69),Z3855,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1240,Z2035,Z2819⟩,⟨⟨Z686,(R (R Z4244 u3 3) u42 42),Z686,Z686⟩,Z1501,Z2254,(R Z3048 u121 121)⟩,⟨Z813,Z1592,Z2458,Z3281⟩⟩,⟨⟨⟨Z177,Z3619,Z177,Z177⟩,Z1170,Z1887,Z2667⟩,⟨⟨Z404,Z3884,Z404,Z404⟩,Z1343,Z2061,Z2862⟩,⟨⟨Z744,(R (R Z4384 u3 3) u42 42),Z744,Z744⟩,Z1525,Z2274,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z898,Z1617,(R u113 Z2506 113),Z3303⟩⟩,⟨⟨⟨Z263,Z3684,Z263,Z263⟩,Z1202,(R u37 Z1934 37),Z2751⟩,⟨⟨Z543,(R (R Z4087 u2 2) u43 43),Z543,Z543⟩,(R Z1408 u92 92),Z2081,Z2961⟩,⟨⟨Z774,(R (R Z4452 u3 3) u42 42),Z774,Z774⟩,Z1549,Z2374,Z3209⟩,⟨Z943,Z1731,(R u113 Z2555 113),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),(R (R (R Z1810 u3 3) u33 33) u43 43),(R u113 Z2615 113)⟩,⟨⟨Z320,Z3791,Z320,Z320⟩,Z1228,(R u37 Z1992 37),Z2792⟩,⟨⟨(R Z612 u92 92),(R (R Z4198 u2 2) u42 42),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 Z1430 28),(R u105 Z2208 105),(R (R Z3025 u43 43) u57 57)⟩,⟨Z794,Z1578,Z2427,Z3269⟩⟩,⟨⟨⟨Z139,Z3570,Z139,Z139⟩,Z1136,Z1837,Z2644⟩,⟨⟨Z365,Z3864,Z365,Z365⟩,Z1244,Z2039,Z2823⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z4285 u3 3) u42 42),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1505,Z2258,Z3073⟩,⟨Z817,Z1602,Z2469,Z3291⟩⟩,⟨⟨⟨Z181,Z3644,Z181,Z181⟩,Z1178,(R u101 Z1908 101),Z2672⟩,⟨⟨Z498,(R (R (R Z3970 u2 2) u3 3) u43 43),Z498,Z498⟩,(R Z1355 u92 92),Z2065,Z2866⟩,⟨⟨(R Z749 u11 11),(R (R Z4409 u3 3) u42 42),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1531,Z2344,Z3182⟩,⟨Z922,(R u28 Z1636 28),(R u49 Z2525 49),Z3307⟩⟩,⟨⟨⟨Z286,Z3726,Z286,Z286⟩,Z1206,(R u101 Z1953 101),Z2771⟩,⟨⟨Z547,(R (R Z4118 u2 2) u43 43),Z547,Z547⟩,(R u28 Z1414 28),(R u105 Z2144 105),Z2985⟩,⟨⟨Z778,(R (R Z4456 u3 3) u43 43),Z778,Z778⟩,Z1555,(R Z2378 u109 109),Z3236⟩,⟨Z968,Z1769,Z2574,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3508,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),Z1818,Z2628⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,Z1232,(R u101 Z2005 101),Z2796⟩,⟨⟨(R Z616 u92 92),(R (R Z4202 u2 2) u42 42),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1475,(R u105 Z2212 105),Z3033⟩,⟨Z804,Z1582,(R Z2431 u109 109),Z3273⟩⟩,⟨⟨⟨Z160,Z3578,Z160,Z160⟩,Z1144,Z1859,Z2659⟩,⟨⟨Z377,Z3875,Z377,Z377⟩,Z1251,Z2043,Z2833⟩,⟨⟨Z716,(R (R Z4322 u3 3) u42 42),Z716,Z716⟩,Z1511,Z2262,(R Z3102 u92 92)⟩,⟨Z821,Z1606,Z2481,Z3295⟩⟩,⟨⟨⟨Z185,Z3656,Z185,Z185⟩,Z1184,(R u37 Z1926 37),Z2680⟩,⟨⟨Z502,(R (R Z4013 u2 2) u43 43),Z502,Z502⟩,Z1360,Z2069,Z2887⟩,⟨⟨Z757,(R (R Z4430 u3 3) u42 42),Z757,Z757⟩,Z1535,Z2366,Z3196⟩,⟨Z926,Z1665,(R u49 Z2531 49),Z3312⟩⟩,⟨⟨⟨Z291,Z3760,Z291,Z291⟩,Z1210,(R u101 Z1959 101),Z2775⟩,⟨⟨Z557,(R (R Z4145 u2 2) u43 43),Z557,Z557⟩,(R u28 Z1418 28),(R u105 Z2148 105),Z2989⟩,⟨⟨Z782,(R (R Z4460 u3 3) u43 43),Z782,Z782⟩,Z1559,Z2390,Z3252⟩,⟨Z972,Z1773,(R u49 Z2578 49),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3533,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1828,Z2636⟩,⟨⟨Z344,Z3831,Z344,Z344⟩,Z1236,(R u101 Z2018 101),Z2806⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R Z4206 u2 2) u43 43),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(R (R Z1492 u13 13) u25 25),Z2241,Z3043⟩,⟨Z809,Z1588,Z2436,Z3277⟩⟩,⟨⟨⟨Z173,Z3595,Z173,Z173⟩,Z1148,Z1863,Z2663⟩,⟨⟨Z400,Z3879,Z400,Z400⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2047,(R Z2837 u117 117)⟩,⟨⟨Z720,(R (R Z4355 u3 3) u42 42),Z720,Z720⟩,Z1520,Z2266,Z3109⟩,⟨Z827,Z1610,Z2485,Z3299⟩⟩,⟨⟨⟨Z193,Z3675,Z193,Z193⟩,Z1198,(R u37 Z1930 37),Z2747⟩,⟨⟨(R Z506 u73 73),(R (R Z4052 u2 2) u43 43),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1401,Z2073,Z2891⟩,⟨⟨Z763,(R (R (R Z4448 u3 3) u42 42) u43 43),Z763,Z763⟩,Z1539,Z2370,Z3205⟩,⟨(R Z932 u81 81),(R Z1673 u92 92),(R u113 Z2550 113),Z3335⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3764,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1214,(R u37 Z1978 37),Z2779⟩,⟨⟨(R Z561 u73 73),(R (R Z4168 u2 2) u43 43),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u28 Z1422 28),(R u105 Z2152 105),(R Z2993 u121 121)⟩,⟨Z786,Z1563,Z2413,Z3261⟩,⟨Z982,Z1777,(R u49 Z2589 49),Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34911 ok34911)
