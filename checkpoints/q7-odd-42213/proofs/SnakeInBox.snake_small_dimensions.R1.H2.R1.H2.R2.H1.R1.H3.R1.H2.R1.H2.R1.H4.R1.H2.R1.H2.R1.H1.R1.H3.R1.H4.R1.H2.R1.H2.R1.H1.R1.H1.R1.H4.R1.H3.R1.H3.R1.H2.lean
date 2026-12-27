import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2676430 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138551351017536) (lf 548869) (lf 548869)) (lf 11879686313) (lf 123709622509769) (lf 3277077)) (node (lf 783713206245908614) (lf 106115557138605) (lf 123710025162959) (lf 3342673)) (node (lf 10551960982613777399830) (lf 8412670172895966150788) (lf 1941613) (lf 98965710602256)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 16712130775) (lf 15033172003))) (node (node (node (lf 565253) (lf 16643981379) (lf 565253) (lf 565253)) (lf 12282388627) (lf 16846135515) (lf 3375401)) (node (lf 434181) (lf 4362592287) (lf 15101272273) (lf 3375457)) (node (lf 15101075613) (lf 127008023044231) (lf 131407143362735) (lf 100066027552796)) (node (lf 483375) (lf 15101206735) (lf 16980599003) (lf 11274838056))) (node (node (node (lf 10134560903) (lf 126458065109076) (lf 10134560903) (lf 10134560903)) (lf 11437512780695877238806) (lf 105181121531399715726983196) (lf 3408183)) (node (lf 47832446984211) (lf 1441187619047702576) (lf 13208400242012121219142) (lf 3539303)) (node (lf 29139809902597) (lf 647235) (lf 679987) (lf 92369580261406)) (node (lf 12684992677) (lf 102157552558725185994768402) (lf 909375) (lf 116560312827956))) (node (node (node (lf 110510650499207) (lf 138553498501216) (lf 110510650499207) (lf 110510650499207)) (lf 12685107379) (lf 139103053652125) (lf 3227975)) (node (lf 32437673631771) (lf 55530505183301) (lf 1876137) (lf 3449251)) (node (lf 1368103) (lf 7315529805) (lf 8389566549) (lf 11275624488)) (node (lf 11745419407) (lf 52232641470535) (lf 3187075) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (lf 12953460905) (lf 136904298930389) (lf 3490073)) (node (lf 221203) (lf 139101174472861) (lf 122609976598687) (lf 3473749)) (node (lf 12819095707) (lf 47833655336967) (lf 16980484301) (lf 116557896908816)) (node (lf 1384489) (lf 16040845519) (lf 16577650871) (lf 15435874339))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (lf 11363716799950764785700) (lf 1810525) (lf 3522857)) (node (lf 10182981059645553131524) (lf 4228309023) (lf 15504023779) (lf 3514795)) (node (lf 1335331) (lf 40136939708425) (lf 1941681) (lf 109961632350236)) (node (lf 1925293) (lf 15101206733) (lf 68727732019293) (lf 117659019165736))) (node (node (node (lf 13355901063) (lf 138552693194836) (lf 13355901063) (lf 13355901063)) (lf 855784546461073558) (lf 139103322218715) (lf 3391803)) (node (lf 100615985488019) (lf 12953559217) (lf 9076870067985174806694) (lf 3211631)) (node (lf 55528894275589) (lf 1679555) (lf 2023603) (lf 10603749406)) (node (lf 15906218125) (lf 14698602707) (lf 1024121) (lf 126455917625396))) (node (node (node (lf 1155085) (lf 138553766936676) (lf 1155085) (lf 1155085)) (lf 35738222026805) (lf 6510338139) (lf 3424585)) (node (lf 10404369013426501148690) (lf 55531042021381) (lf 2040009) (lf 3187075)) (node (lf 56627600613383) (lf 100344827939109294114897932) (lf 2023543) (lf 12215148598)) (node (lf 8781505959783715618958) (lf 12618104419007622332438) (lf 3260675) (lf 138550679928886)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 3691421747) (lf 1117015867454570696) (lf 3522845)) (node (lf 14161207443) (lf 139100905906333) (lf 1004422578034032798) (lf 3424599)) (node (lf 10671595665) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 15771762704)) (node (lf 1333091880732508196) (lf 53331750412361) (lf 16712122584) (lf 1925283))) (node (node (node (lf 2617319431) (lf 126457259802696) (lf 2617319431) (lf 2617319431)) (lf 12148162724) (lf 68725718605853) (lf 3326251)) (node (lf 5838659603) (lf 106115691372703) (lf 13134604257418382426148) (lf 3457381)) (node (lf 811043) (lf 1477224663142137864) (lf 958547) (lf 125354795368476)) (node (lf 1053944579064430754) (lf 15101206673) (lf 139105067049149) (lf 15771959336))) (node (node (node (lf 4899020807) (lf 15772336214) (lf 4899020807) (lf 4899020807)) (lf 1107989974220062870) (lf 123709890928845) (lf 3440961)) (node (lf 118208171532423) (lf 581699) (lf 15504023721) (lf 3482023)) (node (lf 99517413531813) (lf 1794255) (lf 1859763) (lf 117658348077086)) (node (lf 7449485359) (lf 12544308438262509879364) (lf 991297) (lf 138550545711156))) (node (node (node (lf 1171471) (lf 16643981419) (lf 1171471) (lf 1171471)) (lf 35738221912093) (lf 6510338127) (lf 3162443)) (node (lf 981886983818403986) (lf 125908377215173) (lf 1117019166727536808) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 8121147447) (lf 1335363)) (node (lf 35737416605737) (lf 8191327264458147414166) (lf 3416479) (lf 116561118134336)))) (node (node (node (node (lf 1089541) (lf 15436636262) (lf 1089541) (lf 1089541)) (lf 12282405043) (lf 6241869851) (lf 3522847)) (node (lf 696339) (lf 4362592315) (lf 1585320401457348688) (lf 3391835)) (node (lf 15100797073) (lf 127008023060679) (lf 13503516619794991923246) (lf 10469269532)) (node (lf 1333091880732491784) (lf 12396576851988690042896) (lf 8389615675) (lf 16912769148))) (node (node (node (lf 2617434119) (lf 138551887888456) (lf 2617434119) (lf 2617434119)) (lf 34638307581975) (lf 53332555702301) (lf 3391797)) (node (lf 3691175943) (lf 864796144299262110) (lf 15906676901) (lf 3408231)) (node (lf 1859747) (lf 7969930299079227113608) (lf 1007699) (lf 136349911810076)) (node (lf 7315267629) (lf 5704933395) (lf 139104999932092) (lf 105565196386356))) (node (node (node (lf 4899086345) (lf 126458870415456) (lf 4899086345) (lf 4899086345)) (lf 4228341787) (lf 123709890863261) (lf 3178821)) (node (lf 963857191810515078) (lf 1630403) (lf 16711999689) (lf 3539315)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 8121131109) (lf 15771877406)) (node (lf 7449468943) (lf 118761551708356) (lf 8389402689) (lf 109963377180726))) (node (node (node (lf 113809185431687) (lf 138555109113976) (lf 113809185431687) (lf 113809185431687)) (lf 139101174472891) (lf 6376054863) (lf 3342667)) (node (lf 10478164998020038606860) (lf 125908377182341) (lf 1941739) (lf 85771570872336)) (node (lf 100616656707719) (lf 5436465223) (lf 7986798679) (lf 14227767331)) (node (lf 11879702697) (lf 9076798001593970114710) (lf 3383707) (lf 126456722931776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766673) (lf 136904298930391) (lf 3375385)) (node (lf 1187857) (lf 106115557138589) (lf 123710025162911) (lf 3277139)) (node (lf 10551960982613777367054) (lf 1630279) (lf 68726792429645) (lf 100065222246416)) (node (lf 8486322024707362447522) (lf 14966989007) (lf 16712130743) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (lf 6863008549520194945170) (lf 14698569883) (lf 3408169)) (node (lf 696325) (lf 4228341815) (lf 1013431976714764496) (lf 3408225)) (node (lf 15101075601) (lf 8486430125394151096454) (lf 1076488969238724782) (lf 105563585773596)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 16980598971) (lf 13087604776))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 11437512784544503480342) (lf 105181121531399715726917660) (lf 3473719)) (node (lf 47830836371463) (lf 106115691421873) (lf 13208400242012121219110) (lf 3178861)) (node (lf 55528894308389) (lf 745551) (lf 111830139851395718072385586) (lf 98966650126366)) (node (lf 11611185293) (lf 14430150867) (lf 778303) (lf 117659824472116))) (node (node (node (lf 110510650499205) (lf 126459138850916) (lf 110510650499205) (lf 110510650499205)) (lf 12685107355) (lf 9298167940976811278492) (lf 3342663)) (node (lf 50029859676187) (lf 55531042054213) (lf 16711983305) (lf 3473785)) (node (lf 30239724216359) (lf 6241755205) (lf 8389566517) (lf 12080021539)) (node (lf 16040452263) (lf 12618104422856248672326) (lf 3195139) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (lf 12953460881) (lf 136903762026697) (lf 3522841)) (node (lf 679955) (lf 103915996946589) (lf 1008928926708973726) (lf 3490133)) (node (lf 10671546511) (lf 56629748359175) (lf 16980484269) (lf 117657408552976)) (node (lf 26940786663461) (lf 14966972559) (lf 1117028512710705334) (lf 15436374118))) (node (node (node (lf 882795696314450053) (lf 117661166649416) (lf 882795696314450053) (lf 882795696314450053)) (lf 103915996995749) (lf 53332555817045) (lf 3162411)) (node (lf 1237015) (lf 106115691405495) (lf 8634112179769926238370) (lf 3539297)) (node (lf 303139) (lf 1477224663142154308) (lf 130857723101360) (lf 116558702215196)) (node (lf 1532079) (lf 14027432081) (lf 8389501021) (lf 123156577386536))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 1107989974220161190) (lf 123709890977949) (lf 3195197)) (node (lf 118208171532435) (lf 106115624304816) (lf 1892581) (lf 3244399)) (node (lf 88253503491431971867082756) (lf 1794253) (lf 2056419) (lf 13087522846)) (node (lf 1433647) (lf 14430134419) (lf 1024097) (lf 12080472116))) (node (node (node (lf 42333143965709) (lf 15772467302) (lf 42333143965709) (lf 42333143965709)) (lf 35738222026781) (lf 53332690001999) (lf 3457353)) (node (lf 120407194837147) (lf 97926090784102505085681668) (lf 2039977) (lf 3219847)) (node (lf 56628540203047) (lf 14832771277) (lf 991351) (lf 12885426211)) (node (lf 1450033) (lf 12618104422856248573974) (lf 3293443) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 15301640259) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 1117015867454554312) (lf 3359007)) (node (lf 14161240211) (lf 7084401006900703232156) (lf 1843297) (lf 3473751)) (node (lf 12953313437) (lf 98531217785703672605851654) (lf 1957999) (lf 136349106503696)) (node (lf 10920688686960707141640) (lf 44535388905489) (lf 2056315) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 13422649416) (lf 4764803079) (lf 4764803079)) (lf 103366241173668) (lf 53332555767885) (lf 3178801)) (node (lf 2080563207) (lf 106115691307167) (lf 13134604253569890156580) (lf 3506533)) (node (lf 1351843) (lf 14564270279) (lf 958515) (lf 126454307012636)) (node (lf 1417261) (lf 1728595) (lf 139104127525053) (lf 136350717116456))) (node (node (node (lf 22541129293829) (lf 136353804124246) (lf 22541129293829) (lf 22541129293829)) (lf 9076653868811560468630) (lf 139103322218709) (lf 3506497)) (node (lf 118209782210711) (lf 680003) (lf 2040039) (lf 3359091)) (node (lf 99517145063557) (lf 1925327) (lf 1728691) (lf 123155906297886)) (node (lf 4228243495) (lf 121510599237843) (lf 794689) (lf 105565330604086))) (node (node (node (lf 17043571204103) (lf 16644923512) (lf 17043571204103) (lf 17043571204103)) (lf 68723570810925) (lf 6510338079) (lf 3244363)) (node (lf 981886983952621714) (lf 117111478853765) (lf 893035) (lf 3441023)) (node (lf 100617059377319) (lf 15906611405) (lf 974951) (lf 1597603)) (node (lf 26941055115281) (lf 9076798002144061571222) (lf 3482023) (lf 117660629778496)))) (node (node (node (node (lf 73733) (lf 1925187) (lf 73733) (lf 73733)) (lf 12550840499) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 237573) (lf 35738356211743) (lf 15101321437) (lf 3277149)) (node (lf 15101075615) (lf 118210990497927) (lf 16040911055) (lf 10940022812)) (node (lf 11879653543) (lf 12396644407632502292496) (lf 1007707) (lf 98967321215016))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 11437260579116744491030) (lf 68725718556749) (lf 3473717)) (node (lf 5838659591) (lf 860289795624386718) (lf 15369543845) (lf 3424615)) (node (lf 1351717) (lf 647245) (lf 1007667) (lf 138548935098396)) (node (lf 7315234853) (lf 6107619411) (lf 1139548160517701820) (lf 12080144436))) (node (node (node (lf 40134926016521) (lf 15033262176) (lf 40134926016521) (lf 40134926016521)) (lf 8254906427) (lf 139103322218653) (lf 3227973)) (node (lf 188425) (lf 1728707) (lf 16711999657) (lf 3252619)) (node (lf 125906229436549) (lf 1679437) (lf 8121131093) (lf 136350046027806)) (node (lf 11879702695) (lf 120960574963908) (lf 8120967233) (lf 116560447045686))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 6376054815) (lf 3391821)) (node (lf 12684861595) (lf 7822338331541218279556) (lf 1958123) (lf 9663963152)) (node (lf 127005875314855) (lf 6375989319) (lf 7986798647) (lf 14228414548)) (node (lf 106114751783057) (lf 123709622509781) (lf 3490055) (lf 12885778496))))) (node (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (lf 12953460909) (lf 136903762043081) (lf 3408153)) (node (lf 7674638247921714299016) (lf 139101174472885) (lf 123710025097375) (lf 3375445)) (node (lf 86441664369572064459407374) (lf 47834058006599) (lf 13429788191944845393964) (lf 13087408144)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 16577781975) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 16912449603) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 16846119067) (lf 3424553)) (node (lf 696373) (lf 34638307647519) (lf 1859683) (lf 3440993)) (node (lf 105563720745104) (lf 8486466154191170060422) (lf 1958125) (lf 10469531676)) (node (lf 1433773) (lf 123709085556937) (lf 1135045110511911098) (lf 109962437656616))) (node (node (node (lf 10134610055) (lf 15772319828) (lf 10134610055) (lf 10134610055)) (lf 93696104730988573316399126) (lf 105181121531399715324264476) (lf 3506487)) (node (lf 47832447049751) (lf 12953575613) (lf 13208400238163494748198) (lf 3244397)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 2056439) (lf 100066161770526)) (node (lf 15906218149) (lf 14698586323) (lf 7449862207) (lf 123157382692916))) (node (node (node (lf 756683911430455428) (lf 15772450916) (lf 756683911430455428) (lf 756683911430455428)) (lf 16845856923) (lf 9298154428528259072156) (lf 3375433)) (node (lf 10404224882845128286226) (lf 55530236715013) (lf 16711983273) (lf 3506553)) (node (lf 30239321546759) (lf 7315497029) (lf 7852564565) (lf 12080930868)) (node (lf 12819226767) (lf 12617996332616565440534) (lf 3227907) (lf 15772074038)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 7084346957107568115856) (lf 136904298930377) (lf 3244315)) (node (lf 3422740499) (lf 139100905971885) (lf 1008928926708908190) (lf 3359063)) (node (lf 14966579351) (lf 56630687948871) (lf 15906480301) (lf 123154966773776)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 2039929) (lf 1925155))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 103366241173668) (lf 53332555816989) (lf 3244331)) (node (lf 2080563219) (lf 106115691405471) (lf 1876069) (lf 3375461)) (node (lf 319523) (lf 1477220814650114056) (lf 974965) (lf 117658213859356)) (node (lf 1925295) (lf 15101206729) (lf 8389500989) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 1107989974220161174) (lf 139103053766869) (lf 3375425)) (node (lf 118209782145171) (lf 1597507) (lf 16711999717) (lf 3285391)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 2056403) (lf 109961766567966)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 1024065) (lf 15772057652))) (node (node (node (lf 112709673787525) (lf 136354877866086) (lf 112709673787525) (lf 112709673787525)) (lf 68723570860085) (lf 6510338135) (lf 3490121)) (node (lf 120407194820755) (lf 117111747322053) (lf 1646761) (lf 3416479)) (node (lf 56628540137479) (lf 14832738501) (lf 8121147495) (lf 12886237248)) (node (lf 35737416622121) (lf 122609976533143) (lf 3326211) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 15302418532) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 1794139) (lf 3440927)) (node (lf 237587) (lf 9298010295745849426076) (lf 6510338129) (lf 3490135)) (node (lf 15100797085) (lf 98531217821735768159698950) (lf 7449927759) (lf 138548129792016)) (node (lf 1333088032240467976) (lf 53331750395921) (lf 1024123) (lf 16644333688))) (node (node (node (lf 2617368583) (lf 15772221512) (lf 2617368583) (lf 2617368583)) (lf 12617949348) (lf 68725987057749) (lf 3244337)) (node (lf 3691241495) (lf 105015911309471) (lf 13134604257418382180388) (lf 3539301)) (node (lf 1368227) (lf 13490512009) (lf 974931) (lf 10469859356)) (node (lf 3288703013) (lf 5839167571) (lf 139105000063196) (lf 138549740404776))) (node (node (node (lf 2751537157) (lf 138552827412566) (lf 2751537157) (lf 2751537157)) (lf 4228358203) (lf 123709890928797) (lf 3522881)) (node (lf 118209782145159) (lf 811075) (lf 1892553) (lf 3391859)) (node (lf 125906229469349) (lf 1794243) (lf 1126035161941164210) (lf 125354929586206)) (node (lf 7449468967) (lf 990910679573217476) (lf 8389599329) (lf 12214362166))) (node (node (node (lf 9961593105863934074886) (lf 16912449643) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 95509714830349899919622172) (lf 6376087639) (lf 3260747)) (node (lf 1286173) (lf 125908377247941) (lf 909419) (lf 3539327)) (node (lf 96218610196615) (lf 15906480269) (lf 974935) (lf 13422362659)) (node (lf 35737416572945) (lf 9076770979996205891734) (lf 3514795) (lf 123158187999296)))) (node (node (node (node (lf 4630585349) (lf 1597547) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 14967087323) (lf 3309861)) (node (lf 434205) (lf 4362592311) (lf 15101321433) (lf 3293533)) (node (lf 12953297041) (lf 127008023109831) (lf 16040911023) (lf 92369446043676)) (node (lf 11879653541) (lf 123709085573321) (lf 1007675) (lf 100066832859176))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 11437512784544503578662) (lf 68725718556701) (lf 3522869)) (node (lf 5838921751) (lf 1581121) (lf 1062975421309026468) (lf 3457383)) (node (lf 29140078370853) (lf 630851) (lf 811091) (lf 10603487262)) (node (lf 7315365933) (lf 5839151123) (lf 139104060407996) (lf 13087703092))) (node (node (node (lf 4899282953) (lf 15772418144) (lf 4899282953) (lf 4899282953)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3293509)) (node (lf 18790662152) (lf 1859779) (lf 2040037) (lf 3375481)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 8121131061) (lf 138549069316126)) (node (lf 12819243183) (lf 120960776315076) (lf 1729450434685042752) (lf 117659958689846))) (node (node (lf 113811198713999) (lf 139100906021045) (lf 123710025195735) (lf 3178833)) (node (lf 990895282651873420) (lf 8412634141899923931268) (lf 1925347) (lf 10939924496)) (node (lf 127005875364007) (lf 7449731143) (lf 7986667575) (lf 14362001443)) (node (lf 12953460911) (lf 119311441764553) (lf 3211535) (lf 15772155968))))) (node (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (lf 106114751733905) (lf 123709622493385) (lf 3473689)) (node (lf 188435) (lf 139101174472877) (lf 122610245099679) (lf 3391829)) (node (lf 10671579279) (lf 56630687899719) (lf 16980484325) (lf 109960827043856)) (node (lf 8486322024707295297670) (lf 16040714439) (lf 16577781943) (lf 15302156388))) (node (node (node (lf 13221601413) (lf 16913031292) (lf 13221601413) (lf 13221601413)) (lf 3557187621) (lf 9224371956933029675162) (lf 3457321)) (node (lf 3557007365) (lf 4228309039) (lf 6913040483) (lf 3473761)) (node (lf 123155906789520) (lf 1646665) (lf 1941713) (lf 13087506460)) (node (lf 1532077) (lf 14027432137) (lf 2072701) (lf 116559507521576))) (node (node (node (lf 11208417415) (lf 136353669906516) (lf 11208417415) (lf 11208417415)) (lf 105015642841239) (lf 123709890978005) (lf 3522871)) (node (lf 47832446984199) (lf 12953575601) (lf 15504007367) (lf 3342701)) (node (lf 55528894341157) (lf 1695949) (lf 2023635) (lf 105563719991326)) (node (lf 15906349229) (lf 14295916691) (lf 14093861976347205419070) (lf 125356405981236))) (node (node (node (lf 900799099506311300) (lf 136354743648356) (lf 900799099506311300) (lf 900799099506311300)) (lf 1548349) (lf 1826911) (lf 3408201)) (node (lf 10404369013426366930962) (lf 55531042086981) (lf 15369576617) (lf 3539321)) (node (lf 56628540153895) (lf 7315628109) (lf 7852564533) (lf 12214255651)) (node (lf 16040583343) (lf 12618104422856248672278) (lf 3252619) (lf 136351656640566)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 1008925627905638600) (lf 3277083)) (node (lf 5570256915) (lf 139100905971869) (lf 1008928926440472734) (lf 3408215)) (node (lf 8191210140077751713934) (lf 56630687883271) (lf 139104127590573) (lf 126453501706256)) (node (lf 26940786663433) (lf 1712209) (lf 206716307161204) (lf 1335403))) (node (node (node (lf 1006706695) (lf 125357748158536) (lf 1006706695) (lf 1006706695)) (lf 12617949362) (lf 68725718605909) (lf 3309867)) (node (lf 3691175955) (lf 106115691372719) (lf 13134604257418382426180) (lf 3391845)) (node (lf 417827) (lf 1477224663142154248) (lf 958563) (lf 123155772080156)) (node (lf 1532067) (lf 14027399313) (lf 139105067180221) (lf 126455112319016))) (node (node (node (lf 2751537159) (lf 126458199326806) (lf 2751537159) (lf 2751537159)) (lf 1107986125593821334) (lf 139103053766813) (lf 3408193)) (node (lf 100615985488007) (lf 565315) (lf 15504023753) (lf 3309935)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 2056371) (lf 116558836432926)) (node (lf 4228259887) (lf 1744981) (lf 991329) (lf 136351522422836))) (node (node (node (lf 918828892453707908) (lf 138553901154406) (lf 918828892453707908) (lf 918828892453707908)) (lf 35738221977645) (lf 53332690001951) (lf 3539273)) (node (lf 837756402579759250) (lf 112713432342661) (lf 16711753897) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 8121147479) (lf 1597475)) (node (lf 26941189333009) (lf 9076798002144061571270) (lf 3350935) (lf 109964048269376)))) (node (node (node (node (lf 873787397950718084) (lf 15435874371) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405331) (lf 6376104027) (lf 3490079)) (node (lf 434195) (lf 1564735) (lf 6510321745) (lf 3539287)) (node (lf 12953313425) (lf 118211393167559) (lf 7449927727) (lf 86871887822876)) (node (lf 1333091880732508168) (lf 53331750363153) (lf 8389615707) (lf 16912449571))) (node (node (node (lf 4764852231) (lf 136352864600136) (lf 4764852231) (lf 4764852231)) (lf 1499191) (lf 53332555767837) (lf 3375413)) (node (lf 5838725143) (lf 105015642808479) (lf 15906676933) (lf 3359079)) (node (lf 1466531) (lf 14564270277) (lf 974899) (lf 15771861020)) (node (lf 4094042157) (lf 6107603027) (lf 139105000063164) (lf 100067638165556))) (node (node (node (lf 2751602697) (lf 125359358771296) (lf 2751602697) (lf 2751602697)) (lf 4094124083) (lf 139103322218701) (lf 3547567)) (node (lf 819742003734659206) (lf 1614019) (lf 1892521) (lf 3473779)) (node (lf 99517413499013) (lf 1925339) (lf 8389599349) (lf 126454441230366)) (node (lf 7449600047) (lf 120960776315090) (lf 8389599297) (lf 13087719478))) (node (node (node (lf 96216999387271) (lf 16913358972) (lf 96216999387271) (lf 96216999387271)) (lf 106115557187765) (lf 52232909938719) (lf 3293515)) (node (lf 6241361947) (lf 117111747289221) (lf 876643) (lf 3211649)) (node (lf 127005338443943) (lf 1695823) (lf 974903) (lf 13423108168)) (node (lf 11215908654132681342992) (lf 9076798002144061472918) (lf 3547567) (lf 125357211287616)))) (node (node (node (node (lf 303109) (lf 1925315) (lf 303109) (lf 303109)) (lf 12550856883) (lf 14832853203) (lf 3309863)) (node (lf 696349) (lf 4362592303) (lf 15101305049) (lf 3318163)) (node (lf 15100780689) (lf 118211393151111) (lf 16040714415) (lf 98966515908636)) (node (lf 792726454291169416) (lf 14027448521) (lf 8255135803) (lf 105564391079976))) (node (node (node (lf 79187223900077411688054791) (lf 125358553464916) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11437512784544503578646) (lf 68725718491165) (lf 3359031)) (node (lf 47830836371475) (lf 4362592305) (lf 1892455) (lf 3506535)) (node (lf 55528357437477) (lf 745549) (lf 811059) (lf 10940039198)) (node (lf 12685025453) (lf 6107586579) (lf 909407) (lf 109963242962996))) (node (node (node (lf 92918464454791) (lf 136354475212896) (lf 92918464454791) (lf 92918464454791)) (lf 12819341499) (lf 139103053717661) (lf 3342661)) (node (lf 17044376608787) (lf 1613893) (lf 1876169) (lf 3408249)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 8389566565) (lf 11274616867)) (node (lf 12819226791) (lf 1761367) (lf 3162371) (lf 123157516910646))) (node (node (lf 113811198828687) (lf 139100906021021) (lf 123710025195679) (lf 3293521)) (node (lf 1302559) (lf 8412670170696942895236) (lf 2056427) (lf 92368640737296)) (node (lf 127005875298439) (lf 5302181903) (lf 16712130791) (lf 14362632278)) (node (lf 11879702673) (lf 136903762043093) (lf 3293455) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94243dc30707c5 0x932124c2490a92 0xed41f342518432 0x21fe37686ae90fb) (w 0xf961f5853507c9 0x37430185f90d1a 0xf9229ac46f07d7 0x1bc4346488188de)) (q (w 0xf94442c6651107 0x902443c307065a 0x1914444c4c50a7e 0x1a542f985f50d7a) (w 0xc1c0b383e50d26 0x1bc431f45f38afa 0x8f2445c6030beb 0x5340d182a702c6))) (q (q (w 0x17842f3861b0c5a 0x15dc00185df0bca 0x1bc03c8084829b 0xf141eb407986b2) (w 0xf9c4418602911b 0xf9a447c05901ba 0xf5a448c5370a82 0x22562da88938a9a)) (q (w 0x225e0628211047d 0xfda377c6f10ddd 0xc5c1f8c3f10a8e 0xbcc1ec43f78902) (w 0x220605b88809133 0x226e3e885070f8d 0x16d244ec2850b6d 0x46c3ae489f8a8a)))) (q (q (q (w 0x228e43088011143 0xab615682b30361 0x1a12452c4a70981 0x1ffa453c68d0de2) (w 0x22a642f875b0236 0x1b4e2fc86d30a85 0x22ae35e86d10d25 0x932456c6ed0d0d)) (q (w 0xbb41ea48af8b12 0x22c618d83f085db 0x8ba326c5f50c99 0x18fc11e48b38a92) (w 0x22de28385bc916b 0x19da45cc54f0b6d 0x68c1a2862f0d3e 0x22ee2c085908cef))) (q (q (w 0x164245ec8371056 0x172c43c48bf8b06 0x230e10e822e9183 0x16e2462c2090595) (w 0x17bc31848c7850a 0xf0c1eb46318346 0x232e29f84b29193 0xf5a466c28f0b71)) (q (w 0x1bb431c48cf88be 0x1e5441180168c73 0x234628485bc9047 0x1b4434448d388c2) (w 0xa3c11748d58d62 0x23660b9824891af 0x128a46dc6f10d6d 0x18bc0d148dd88ae))))) (q (q (q (q (w 0x237e2e887f48c5f 0x148a470c45b1199 0x1d2c00b48e3870e 0x1624127474b8e7e) (w 0x239e10c88d691cb 0x189631286e10ca1 0x1792328c6e10cd1 0xc31686698db6)) (q (w 0x9f414681b091d3 0xc334867291d7 0x8441144669868a 0x23be10c823091db) (w 0x23c634386ed0ccd 0x3ae075844f084d 0x6c2479c2110479 0x17b213fc27f0522))) (q (q (w 0x14f425745ed8bde 0x17c434386af07a2 0xad40e081b08bdf 0x8641288231045e) (w 0x1a1e35486948be3 0x50c0c846af8c8a 0x23de2d0855491eb 0x1fba47cc1430965)) (q (w 0xf9247dc7f705c6 0x15f444b48fd8d5e 0x23fe3578240912f 0x240605e821107ca) (w 0x19b229ac0b70a69 0x17dc305466d8d52 0x240e17183d08c17 0xa482c09f0e3d)))) (q (q (q (w 0x22d22f2c5e70bca 0x76c16545e78bf2 0x23c419645f983be 0x23c602b80dc916b) (w 0x241e23684730ea1 0x1f1a484c05d0659 0x8b2485c7bf05c6 0x8643e6490d8432)) (q (w 0x18a62fb8628921f 0x18f2323c5f70c8d 0x23a40d145f78bee 0x18b631681a28c7b) (w 0xd12474c53f0479 0x9dc0d846738ce6 0xa2c13d81b09223 0xa2e43f866684f7))) (q (q (w 0x1ca2489c5d30fdd 0x21fc3114915813e 0x7060e0822e922f 0x19aa48cc5d30f71) (w 0x246e303866b8da2 0x8ca482c0a51209 0x16437f491d841e 0x2d4121491f80ba)) (q (w 0x174c3cf49218aee 0x249644580dc9247 0x177e2f085df0005 0x189a2f0c2a91241) (w 0x249e30386278da2 0x2002494c8ff07d1 0x2e406e492b8ba6 0x90c29b823a925b)))))) (q (q (q (q (q (w 0x90e05b87448477 0x240229bc5d30fe1 0x172c42449018afa 0x24c60a18194925f) (w 0x1d0248dc91b01b9 0x1992499c74d00ba 0x1acc25a49358de2 0x1bc431049378d52)) (q (w 0x24a231fc63f1273 0xf0c1f949298afa 0x91435783e89277 0xa04488493d8afa) (w 0x24604883cc9223 0x1ab21e6c3c307b1 0x14fc258493f8de2 0xaa4062893c9283))) (q (q (w 0x2d449289209287 0x1740cb4925853a 0x251e2068590928b 0x13f440f80910aa9) (w 0x362048c4ff06ae 0xf9240fc013001e 0x13024a4c30708f6 0x1d124a5c3e90a7a)) (q (w 0x27c390494d8236 0x16442a383d4929f 0x22ea4a8c40908a6 0x86411749538806) (w 0x10041d6833892ab 0x2566204859092af 0x256e003800501b1 0x64a4aec48107dd)))) (q (q (q (w 0xfec1e641938c52 0xf2423e83ee92bf 0x3341e583f492c3 0x33441149638b12) (w 0x17402b870692cb 0xa1443b891092cf 0x25ae45583e892d3 0x25b6024804b049d)) (q (w 0x1312145c28b0659 0x2214196496f8a7a 0x171c29d8244910b 0x1b8436886f30c86) (w 0x1312122c6bb0d7a 0x1a5429f86a90d7e 0x1a562bc83e9127a 0x1aca35dc4e91069))) (q (q (w 0x14042db46f38d52 0x1af636886bc927b 0x20a249cc9390d6d 0x11ec3ae497189d2) (w 0x24dc345497390aa 0x584055824e8d17 0x25d62bf8590926f 0x7a2358c6d10d61)) (q (w 0x153c117407b80f6 0x10a44bbc5b90da3 0x24f425a497987a2 0x8d4117813b0a9e) (w 0x25f60be824a92f7 0x6c24bfc8830db9 0xfec49d49818556 0x260e16f84b29277))))) (q (q (q (q (w 0x21224c2c0230469 0x16da4c3c5570ab6 0x172442a49898a0e 0x26362e488489317) (w 0x12cc49fc93f0d19 0x129c18382e307d2 0x26462e48838931f 0x21ba4c9c5c910d1)) (q (w 0x17243f449958b92 0x26661ba806e932f 0xcc22f6c5ed0005 0x5fc127499b80b6) (w 0x26762e4887682ff 0x1ffa12fc25f0571 0x56c11842b98b9a 0xf4407b8100933f))) (q (q (w 0x1bc437086850c2a 0xb8c1f3868d0d22 0x92a07bc565076a 0x77c127461583c6) (w 0x2002346c21904a2 0x129c26146918b92 0x26862c3897c8dc3 0x97e128868d04bd)) (q (w 0x12f20e0c1c10461 0x195c32a49a38a0e 0x269625384c48cab 0x17c412f49a7860e) (w 0x97e10c822f0d1a 0x5724d3c579134d 0x26a611883d905e2 0x1822250c4a10a55)))) (q (q (q (w 0x24d419646f38de6 0x11c12546b78d6e 0x26ae2e48798926b 0x1f424d6c45307ad) (w 0x9e40d849af8b92 0x6ac14a49b1850e 0xac412449b3834a 0x186632b8618936b)) (q (w 0x26de3ab80c50fc5 0x26e641c82e310d1 0x4cc01281c302b9 0x60e09a81828387) (w 0x1692111c1370445 0x13ec29145a589fe 0xc8e16c83228a47 0xc02255c2dd0955))) (q (q (w 0xb5c17d430185ae 0xbf616b82fc85f7 0xfda17fc2d705fd 0x4d40c043f78802) (w 0x61e09a81868303 0xc920c2c1350309 0x13e4288432585b2 0x576099815c8a23)) (q (w 0x238a0afc13302bd 0x160c12848e389f6 0x141627985049377 0x5c20b7c12d02dd) (w 0xb4c1e04171825a 0xc4616883108783 0xc4a18ac2d10629 0x4ac0a5431385a2))))))) (q (q (q (q (q (q (w 0xbae16782ea8297 0x53a28cc4f50a31 0x15e443d414f8256 0x23e62b388f890f7) (w 0x9124a4c0b71291 0x1a342f842458aee 0x1e600880788be3 0x5324c7c579131d)) (q (w 0x17ac001414d8256 0x178e2f180028bd7 0xfa001c5e90005 0x18ac0d1403f8bf6) (w 0x976324825c8347 0xd122f4c6710689 0x19e41a245fb8cea 0xda633d8368868b))) (q (q (w 0x106a1e0c6830781 0x1b542a1441b8d32 0x192636c85428c57 0x184a2a1c6d70a85) (w 0x1bb412e46138de2 0xda6376836884bb 0x18aa20dc6ed0835 0x1aa4304462b8dda)) (q (w 0x185e35486168c13 0x184201fc6a9007d 0x1ba40d146118cae 0x17a637485e88347) (w 0x178a325c6eb0c95 0x1b6c32d45e38dd6 0x196e36d86608caf 0x17ea001c6cd0005)))) (q (q (q (w 0x1a7c2ff45fb8d9a 0x197634f865c8bff 0x1a72330c69f0cfd 0x1a7c2f546718d3e) (w 0xd3e1a780168bd7 0x5a16dc2db002d 0x1dbc00b42d785ae 0x19e640e80168ceb)) (q (w 0x5a166c2cd002d 0xb7400b42d985b2 0xd261a4801685bb 0x5a1aac355002d) (w 0x205400b467b8f46 0x1a0e40280168cff 0x5a34cc809002d 0x209c00b469d8fda))) (q (q (w 0x1aa640680168d3f 0x5a366c7d7002d 0x204400b46d59032 0x1b663de80168daf) (w 0x5a36dc705002d 0x541ac40178e4e 0x1ba63b98358802b 0xd62005c00b06b1)) (q (w 0x1e4437440118022 0x12ae09c84aa86b3 0x19e233ac1290ce9 0x1dc416646798f1e) (w 0xb7609c82dc859b 0x19fa33dc7610cf5 0x1ddc341467f8f0e 0x1a663bd86988d07))))) (q (q (q (q (w 0x1a7a34ec76d0d39 0x1dfc354469f8f32 0x1b363b486cc8d53 0x1b5a36ac78b0da9) (w 0x1d9436c46d78f06 0x1b6e37e86da8db3 0x1e200bc71b002d 0x50c25a4079800a)) (q (w 0x50c46582288dd3 0xf1c17982da8dd7 0x1bb622983d707ba 0x8c40e0802302b9) (w 0x18e443f86ea8de3 0x5441146eb8ace 0x1bf6439800b0022 0x225a382c647047d))) (q (q (w 0x156441f47278552 0xd9433b476f8ab6 0x12c425984f30372 0x1efc18387c88ee7) (w 0xef418485e48eef 0xda23c8c3e707ca 0x10fc170806b0726 0x54c118406b8a06)) (q (w 0x15bc43e43698432 0x155c2ac88688727 0x1e8e1d084a2887f 0x1ef62ac855d0f8d) (w 0x1f5e31d86b10961 0xbaa3f6c2df07b5 0xedc33446598cb2 0x250411f48058772)))) (q (q (q (w 0x8d409d84b29013 0x21fc2b283d10a7a 0xffc2c8480d915a 0x8ba40ac5811023) (w 0x7ec0d848198436 0x2bc2f241fb8406 0x14fc10a87728407 0x209e2a683f4903b)) (q (w 0x18f2465c1670dc1 0x65411e8145042a 0x121c1e480ea937b 0x47439040eb8b42) (w 0x2e42f649bf8e06 0x37405180991383 0x15402785ec9387 0x271e04c89c3138b))) (q (q (w 0x17b410a80af047d 0x4fc0b281630c62 0x27260cc8197028a 0x272e0578217047d) (w 0x27164e589c51391 0x86406982b10499 0x34e3f3875b0b12 0x8fa4e4c6270dc5)) (q (w 0x4ec11949cd8a82 0x27462d185b8939f 0x1ba300c0030c01 0xa417e437186e2) (w 0xff41b7823313a7 0x16f41eb83db0a9e 0x27561e1845f0b72 0x129c4ebc1670989)))))) (q (q (q (q (q (w 0xbb622e82ec93b3 0x276e24484870df9 0xf5a4eec0950bd5 0xfbc18b86fd089a) (w 0x277e1e182ed13b6 0x2c00880150d39 0x278e0c5881c93c3 0x279602e82e30661)) (q (w 0x1e124f3c1650481 0x27a609581310962 0x372101c0b90405 0x2d411f49eb80ba) (w 0x22c606888b093db 0x25406e809b1381 0x277e1fe89de9383 0xf6c1fc845d13b5))) (q (q (w 0xcc406e82df0156 0xf0c4ef883700ba 0x27c61fe83d693df 0x27ce06580d11045) (w 0x6524b2c0d512c9 0x182c02780dd0072 0x27c39149f58c52 0x17a4361850493ef)) (q (w 0x68c31949f989e6 0x17a433e463383ee 0xc641f745e98732 0x6e428243198b0a) (w 0xbac2f6865e8cfb 0xfca4fdc2cf0042 0x1ea4fec3c307fa 0x4ec48e407b856e)))) (q (q (q (w 0x27fe43f84b10c56 0x280606a80cd0d3d 0x280e0e781cd0475 0x2816096812b0329) (w 0x140e28182e70bdd 0x1312054c6010151 0x73437046018076 0x1ac437141cd83a2)) (q (w 0x15b4253858f0962 0xa0c39d4a078ab2 0xa144aa4a09850a 0xe601c86009417) (w 0x163c06e860b0dcd 0x28361b0867c8c03 0x14fc29d828513fd 0x247411e49ff8a82))) (q (q (w 0x179431a81f7039e 0x4ec0da818b028a 0x18d625384ae83ef 0x243248ec05d0329) (w 0xcfc1cc4a0f850a 0xf0c4f843438686 0xbac18a832e8733 0x8cc2a785b893e3)) (q (w 0x27c2509c2851423 0x19cc32f86630856 0x12ba32fc5e50bda 0x1b1433e49f186ce) (w 0x285e1e183da942b 0xcba4d2c56d1349 0xa416b4a1980ba 0x28761cb83309437))))) (q (q (q (q (w 0x27d250fc50b02b9 0x13c49649cf939e 0x7e00f8194925b 0x2c00a80110cfd) (w 0x28862c4825093eb 0x25a6142879912d1 0x286a511c11301e5 0x1ff44f04a1b8266)) (q (w 0xd741b085ee93c3 0x13cc27b84ae86bb 0x13de05a824086c3 0x28962c786bd0dc5) (w 0x19ca513c01505b1 0x7c43174a298cb6 0x443544a2b83da 0x28b642880150016))) (q (q (w 0x211a517c2af0595 0xe6621484350732 0x226410e81c11351 0xc6c06a83f49353) (w 0x22d41e84a318b12 0xfcc1f883b30606 0x211c209856505c6 0xedc1e848b5906e)) (q (w 0x118422786fc9467 0x17f62fe8074946b 0x28de4f989db07e1 0x28e62e785d30ffd) (w 0x65a51dc57b1195 0x19ac1984a3d9272 0xc742644a3f8c0e 0xc0c172832c9483)))) (q (q (q (w 0x2bc05c83f90bca 0x245c0ca4a438156 0x291625381670966 0x19da523c28312a9) (w 0x290c0f98241042a 0x17d4313866b032e 0xd144e086030c0e 0x1ce438984390ce6)) (q (w 0x7a4089811702c2 0x72c0fe807f0a3e 0x168415681b10dfa 0x142c2a2854d0b46) (w 0x10a42de85b90a12 0x21cc43887930f2a 0x16e20f9c05d1042 0xc7437e85a1089a))) (q (q (w 0xd6c46d88cb10da 0x270419783450cca 0x27541fc87390606 0x21c43c988b50786) (w 0x20dc02e88671042 0x19de49c81948873 0x21b409d81671196 0x10e42a485850466)) (q (w 0x10e641b805d10ce 0xcc417282e10cd1 0x2e421c86070cd6 0x21c43c980ab015e) (w 0x20dc02e88671042 0x62c299881c8873 0x17d411d823f1406 0x374302860310fe)))))))) (q (q (q (q (q (q (q (w 0x124c2e185bf0872 0x7cc02e88210f26 0x11cc3ad80d30aee 0xa14233847108d2) (w 0x28e441b85cb10f2 0x19a62e7886710a6 0xe5c40ec1170e25 0x1d6c51c88370cd2)) (q (w 0xd12334c5cf08e6 0x19ac4e2833105c2 0x180c30385f50c4e 0x170c2df843901ba) (w 0x208443887930926 0x119c41b805d10ce 0x12542bb846908e2 0x34c2bb81f30cd2))) (q (q (w 0x11c423484730eb6 0x219c41b885308ce 0x28e42e58879050a 0xb9432f44398b9e) (w 0xcbc01b816706c6 0x40c2f089cb0662 0x181c30985f50cd6 0xaa405a80dd0c06)) (q (w 0x1ce21b1c57700ba 0x276c0f9842d0226 0x168428486fd06ee 0x7ce21485b90b7a) (w 0x7cc3ad849706c5 0x14242d086fd06ee 0x1e4c21485bd0b72 0x15dc429882110e2)))) (q (q (q (w 0xd8e0b3819483e7 0x1614119886d0276 0x211c3ad89ef0a92 0xcbc4f280b50606) (w 0x182c314865101ba 0x17424c86ab0d4a 0x17fc3678518892b 0x58c29d80750b8e)) (q (w 0x178411f803502ce 0x184c2fa86ef0206 0xaa405a80dd0c06 0x45c3ad44978aee) (w 0xe4438984970a77 0x1f9c0f98495072e 0x21e414284391416 0x219c41b805d0b96))) (q (q (w 0x7ce51c85cf10a6 0x2072069c47301a5 0x28c423439180ae 0x2bc05c89fd0bca) (w 0x10e641087930156 0xc440a286770989 0x129c05780b90bda 0xa8c317449582ce)) (q (w 0xc5c1cf838c892f 0x6c437e851f00fe 0x142428585a30b42 0x21cc3ca85bd0b72) (w 0x8fc0b189e28ca3 0x17d4313823b138a 0x1814301860710fe 0x19cc1a28439138e))))) (q (q (q (q (w 0x159441088710f26 0x140409d868a8873 0xecc2db823307a2 0x197e2b2854d0aa6) (w 0x22b42fa89cd07a1 0x2ac06e86050c06 0x1bf418b865f07f2 0xb9c04f873901d6)) (q (w 0x211c2b2843906b6 0x11a423885c313be 0x194421480d30aee 0x119c239875b050a) (w 0xd1432d84948873 0x14cc4ff44958ce6 0x1b0435c8647047a 0x15dc2e185bf1196))) (q (q (w 0x16dc436850102ce 0xa1421c85450b0a 0x214c06985cb10f2 0x21e4142865081a7) (w 0x34a1ccc4290732 0x219c239875b0722 0x34e0f98a390b9e 0x129c465837d0989)) (q (w 0x18f21bec1670af6 0x8ec10a8217054a 0x12c2152c0b509ee 0x14cc09f81910372) (w 0x18a443f84f7054a 0xa9636086b90c8e 0x21e21c8c09f0e71 0x10e63f385cb1416)))) (q (q (q (w 0xc661fe83c30631 0x15242db8a1f0465 0x1bf418b83ef0a8a 0xa1417683d7089a) (w 0xff444c85cb10f2 0x1ce232fc1890786 0xc4221bc437023a 0x271c1be84c50cc6)) (q (w 0x1aac350860b11b6 0x1312334c167094e 0x17a4188835d0d72 0xd0c33184a70aca) (w 0xa9429d43438d02 0x2084438879306fa 0x17b21aec167094e 0x12641ae83430132))) (q (q (w 0x21b40b384370cd2 0x197c1aec84709aa 0x219c41088710f26 0x34c21c8577064e) (w 0x28e4027805510a6 0x7cc2e780570e26 0x2ac18183f0886f 0xfbc18b86fc8a77)) (q (w 0x17822f4c5450b42 0x1d6c32fc0dd1116 0xc5c1f88a370156 0x17a42dc844d0dfa) (w 0x172c43c828505da 0x226418c886d02ce 0x197a18cc3c307fa 0x85407245e9816a)))))) (q (q (q (q (q (w 0x1af42cd841b0a86 0x131440284950d72 0xddc1a18311072a 0x183c07584610dfa) (w 0x27c00186630e72 0x24b404c80a31386 0x2084438879301ba 0x129c2b2857710a6)) (q (w 0x3960b385e90eb6 0x272c11d80b91379 0x65428b85c1027e 0x17d446d86271196) (w 0x126407286030c0e 0x15dc41088710f26 0x182c49640e582ce 0x194407286ab0cd2))) (q (q (w 0x59c2f4875b0732 0x21e414284d510da 0x1e4c18c88470b96 0x15dc19388531042) (w 0x173c4338439086e 0x3ae06981f31472 0x14ac042850b00dd 0x113424683890716)) (q (w 0xbb446783d713b6 0xff444c85cb10f2 0x82c42984930786 0x21c43c9835d075e) (w 0x15dc19388671042 0x13406980eb0872 0x1c4c51c804f00aa 0xc660f985cf00ae)))) (q (q (q (w 0xf0c1fe82ed1181 0x1aac4e786688687 0x16f42a7842901ca 0x21e414285090b6e) (w 0x276c1a188470b96 0x21b40b385e90eb6 0x20843c9831909aa 0x10e42bb832710ce)) (q (w 0x28e40f980d301d6 0x125a069c5cf10a6 0x7bc0a289bd0bd6 0x191c3148197032a) (w 0x17448940e58aee 0xf641b682fc81d7 0xc6600381f387ae 0x272a1a1c5a30b6d))) (q (q (w 0xafc0cb435d9116 0x16da15fc6070c4e 0xe560d888eb0a16 0xfcc1f7804901ad) (w 0xb7c19643998632 0x374303866b07b2 0xfcc1f780ab0606 0xebe2c083c307fe)) (q (w 0x1c8c2e588e71001 0x1f4c40a87f1013e 0x1f4a21bc0d30ba6 0x117446844398ba6) (w 0x123632386c088c3 0x125606e888b0475 0x11a623884690ce5 0x80c2f2835d01b9))))) (q (q (q (q (w 0x1fbc1d787f086bb 0xebe07580d30ba6 0x18b4305820301b9 0x11c60a2813f0d82) (w 0x19ac2578a0d13c9 0x8f4320864310fe 0xd74362862d042a 0x129c2bd8a45028a)) (q (w 0x125405c82e30aca 0x150e2f38620892f 0x125c3168197042a 0x29140a2835d027e) (w 0x125405c856505c6 0x189416044978af6 0x179e1478a108b37 0x4c450289170965))) (q (q (w 0x11c4465460f8256 0x170426987f9148a 0x1fac3b582a3054e 0x11c62bb85650ff6) (w 0x18a407281f7032d 0x145c46586c10c8e 0x1fe45228497027e 0x125405780b909a6)) (q (w 0x172c400828f08e2 0x1fec3f5876b0aee 0x27c39187f70aca 0x59c26987f883ef) (w 0x1fbc47d81f708e3 0x3ac06983af0ba6 0xffc1eb41f7886e 0x20543f843af8786)))) (q (q (q (w 0x234a24bc0d30ba6 0x12244f04625851e 0x11c42f44651890e 0x200431286510e8e) (w 0x174c04f87230b96 0x34c21b81f7092e 0x28f426240eb81d6 0x7de253857b02ce)) (q (w 0x65c21bc92701b9 0x172c505883888e3 0x271c33144978fb2 0x131432283110c12) (w 0x24cc15285e106fa 0x125c2bd8167022e 0x62402a804f12ce 0x25c440188330eea))) (q (q (w 0x134c41884a7102a 0x1d340898914854b 0xa9424b81670bd2 0x205441789711062) (w 0xa9606980eb09a6 0x1f6c2e58a0b1091 0x7f40d84497902a 0x21fc4bd4205840a)) (q (w 0x26fc1cb83310cce 0x172c50489550fd2 0x1741718565013e 0x172c50588688ca3) (w 0x125e24b86510fc2 0x194609b81330459 0x197e522813b0469 0x1262334c5650eae))))))) (q (q (q (q (q (q (w 0xd742348673085a 0xcc41be82e505c2 0xe5c33786ab0d82 0x1c2439581b301ca) (w 0x44c15680af0172 0xa5c3a78495022e 0x8140b382cb0bd2 0x211442188071082)) (q (w 0x15dc02e883f0ef2 0x174171866886bb 0x2bc05c80e488d3 0x59c4f284950cde) (w 0x1cd439281b3072e 0x44c15686f90e66 0x1594307809f022e 0x39614b805d05c6))) (q (q (w 0x4744f283970e1d 0x59c30387330cd6 0x11a405a85e901ba 0x27c10282cb01ca) (w 0x197c43540e580ba 0x174171856501ca 0x27c39840e58ca2 0x59c2f487550226)) (q (w 0x19441ae80e510c6 0x2822072c05d1032 0x21a20d9c09f0b96 0x6cc497435d8b96) (w 0xa9424b80e5050a 0x34c07584d3102a 0x3ae10282ca81cb 0x6ce3a681170e0d)))) (q (q (q (w 0x289a152c20b0e21 0x275a234c3170636 0xf0c44c44978af6 0x12ae27e84aa8cbf) (w 0x8ea334c5cb1001 0x99c49e46778156 0x108621085a48d03 0x22ea1e5c3cb05b5)) (q (w 0x34c0728405880a 0x1a2e15b897c81cb 0x1a8607285d30fe5 0x103a075c81901d5) (w 0x18fc0ca46a589d2 0x8d4107813b047a 0x213c02e8167045e 0x15dc27484d31056))) (q (q (w 0x3ac14b8a0b0fba 0x21442e58855050a 0x34c35080e50efe 0x39602c8a1c81a7) (w 0x3ae05a829b047d 0xbf214dc30307dd 0x5b4120463f86de 0x18b42f582030d43)) (q (w 0xcac40142038c5e 0x92a362c2d1059e 0x15ec10146cf82e6 0x1bbe178815c8407) (w 0x1c3e0b080ab0491 0x1eca419c5c90f69 0x126c2dc488b8ba2 0x11ec2ba80f6916b))))) (q (q (q (q (w 0x232e22983dc81ef 0x1ed2489c5070b69 0x161c0bf49338b9a 0x24f6171832c82ff) (w 0x1eaa4bec501095d 0xe1419149bd8b9e 0x12ec0ae438587e6 0xbcc37749bf8052)) (q (w 0x8c40e0815c8ddf 0x25be4b7887a9383 0x1852481c5651205 0xf0c1fa461583ce) (w 0x271637783dc9387 0x8642c189351375 0x26ee1c7852a926b 0xb2a4e3c0470309))) (q (q (w 0x2ec2f649cb8a52 0x19cc1a287910162 0xf9445584c0939f 0x276e2a785b493ab) (w 0x26ea4efc8ab0989 0x261404249bb8a26 0x22ca4f1c1e502ba 0x20543d349ef850a)) (q (w 0x27fe406866693fb 0x280e20382f107a9 0x23224e2c4071389 0x271411848c987f6) (w 0x220c46d894a938b 0x9240ed81849297 0x287620488be941b 0x164250fc4530b79)))) (q (q (q (w 0x3544e14a278806 0x12041ce84a2946f 0x290e05e83e8947b 0x26061658a2f1301) (w 0x1552524c5f50db9 0x2943dd44a98952 0x293620785909497 0x8d4117821d1435)) (q (w 0x294627587a0949f 0x294e16782d10659 0x295616982d11485 0x17244124a578afa) (w 0x296e36e858e94b3 0x10042514a5d9106 0x173c4074a5f875a 0x5400582cc94c3))) (q (q (w 0x201a532c3a114c7 0x155c2ad882508a6 0x29662298a5894cf 0x275a534c2890b79) (w 0x16e24ebc2d505a2 0xea45324a6b8512 0x297652e8a4294cb 0x29b643f86df0b1d)) (q (w 0x16ea178c2f107b1 0x297440545bb88be 0x1c1434b4a5d87f6 0x29be08a80f28e0b) (w 0x29c62c083ff07e5 0xf62539c21113d9 0x275a53ac3d706da 0x206c5324a778af6)))))) (q (q (q (q (q (w 0x29e6269881694cb 0x29ca53dc05d0d6d 0x4843924a738552 0xfbc02483f28e4b) (w 0x16041e183ff14fb 0x2a0630b864494ff 0x2942541c04707e9 0x295c34986bd14ee)) (q (w 0x2a1602c80dc94af 0x2a1e1e183fd05d9 0x2a262a2854d14f9 0x2a060808a81047d) (w 0x1c92458c4831161 0xb4452e8807013e 0x1fac3ea857105a6 0xa1445b47258ba2))) (q (q (w 0x299c41288130f76 0x1c942ab85590aba 0x2992392c5d10fd6 0x1745294a5d8022) (w 0x1afc3368a539006 0x138440b87a114ee 0x29963ea84cb09be 0x275e2b88a2513ad)) (q (w 0x205c4eb84ed0f41 0x2994409855909aa 0x15c42c749d78faa 0x198402c839a94cf) (w 0x124c19e83410c3a 0xcf4529814a867b 0x12bc362832d0376 0x1b9443f866d0966)))) (q (q (q (w 0x275c4018a670dbe 0xb4453288130ab2 0x1f5416a82cf0002 0x445314001844a) (w 0xb5628383428297 0xcf61d0881b14b9 0x163a0a5c81b0295 0x292c40343418ab6)) (q (w 0x26b441243438002 0xd0c39283c50b92 0x7a40b089428737 0x12141c582c50e92) (w 0x52c0fe851f0946 0x202c28489b1067a 0x15341e185b50b72 0x174441287eb135a))) (q (q (w 0x206c3b882d10b92 0x1c941cd821105a6 0xd0c3ea80010f76 0x16d2000c34314b2) (w 0x29dc40b414b8a9a 0x2954405433d89a6 0x29dc35f868712a6 0x205c2bd84eb0f42)) (q (w 0x441087d512ea 0x202c52b8a788687 0x20841a187d50806 0xa3c45b40018002) (w 0x17435b833c8687 0x200c3ea82cf05a2 0x2982167ca5109d2 0x616788210002))))) (q (q (q (q (w 0xfba167c18909e1 0xf241f9433d8646 0x89e113862a8737 0x8ca30ec45307a9) (w 0x22441204661851e 0x2c00a86988d6f 0xf2a362c8450022 0x16141f883f30642)) (q (w 0xf2e2c3824a8643 0x269c183818d0659 0xd9c20b834487e7 0x1c8c46687b886cf) (w 0x1c8a392c09f014a 0x7540b74749851e 0x8fa0b7c4c1098a 0x420eac5330a5a))) (q (q (w 0x163a3d0c39d074a 0x224411f47d58aba 0x17d405e857d1017 0x15dc3b348139106) (w 0x1e34094825e902f 0x254c3c0481b8b06 0x54c3af80d31123 0x3540668675133e)) (q (w 0x19d610c88ef0efa 0x1de44a1c3b5131d 0x4ac27489590eea 0x269c45583e4931f) (w 0x13a43ba49d7860e 0x1e0423689d71497 0x206a4c7c12d131e 0x8ba40dc0dd0156)))) (q (q (q (w 0x4a4125817311d6 0x29462c182190f1a 0x1de43be80f70ee9 0x16442048953081a) (w 0x294e2e9878081ef 0x1e14473871901ee 0x1dac055873d09ba 0x160c157868d056e)) (q (w 0x23ac4aa40f7852e 0x3de094878d01ee 0x160c2c8840d14a5 0x2814493881a94ab) (w 0x3dc528875f00ba 0x282c3b58a550eea 0x3dc2e6879681ef 0x174171860e9037))) (q (q (w 0x136c266875f0f0a 0xc1c4b584c48c1f 0xed430787890af2 0x1df43bc87750ac2) (w 0x16444a98959081a 0x1e5c2c18131025a 0x183e0558a5301ee 0x249e02e84371409)) (q (w 0x160c3c2855f131d 0x1e2405580f70f2e 0x4a43c6891102fa 0x138c493877481ef) (w 0x174183853489c7 0x19d427180f6924f 0x8bc307876b0156 0x244411740f78432))))))))) (q (q (q (q (q (q (q (q (w 0x4a407b824b055e 0x1dac2c182190f1a 0xabc36740f78c1e 0x3dc3af89551222) (w 0x1e34094860f0ed6 0x1daa07bc5830432 0x1a343c689111036 0x8bc094858301ee)) (q (w 0xc1c26240f78432 0x138e098812d0af2 0x183e095812d1239 0x3dc33ac5c90f25) (w 0x197e1fe865e8d9f 0x1e4a40dc2e30965 0x25ae07b891d8b9e 0x283c0a8819d1301))) (q (q (w 0x1e5c3c68129050a 0x12e450f41298d9e 0x156c2ac87790f0a 0x4b402b8194833b) (w 0x12e609186fb0256 0x1bee31386e30b1d 0x4a43af819d0972 0x1e4c1428a0f0ad6)) (q (w 0x1e04367879701ee 0x17443c9412992d6 0x4a43b580f7033b 0x4a62e7878081ef) (w 0x130a25cc5c90f2d 0x292a367c6430d7a 0x154c118478d89c6 0x2606524824092d7)))) (q (q (q (w 0x263e097812d0b1e 0x263c05a811b0e79 0x1cf607b87670ae2 0x1de43c28507143d) (w 0xa1439e855b0ab2 0x1e4a39ec5d10ed6 0x9024c7c73d09d2 0x1df42be8a05817a)) (q (w 0x65431085f512a6 0x4b44c7877500ba 0x3dc3b3812b025e 0x25424c7c73d0f26) (w 0xed4259877905be 0x21fc3438a430a62 0x269c18386b90d7e 0x1e143c4877d0af6))) (q (q (w 0x139426d89530eea 0x1e4c4c7875f09de 0x4c4095812d0e7a 0xf9a39ec0f70ece) (w 0x1e343c448ff91fe 0x65402e877509b2 0x90432186270d7a 0x4ac097812d017a)) (q (w 0x1d9c2be84eb0ebe 0x1374069478d81ee 0x13ac3af873d0f02 0x1cf4094478d8f1a) (w 0xbc239ec78d0f26 0x205a178c3c307fa 0x172c3cb478d81ee 0x281240bc8910e7a))))) (q (q (q (q (w 0x1d9c097812d0f1a 0x191c40b877d01ee 0x134c3c484e30d82 0x13a43ba88170efa) (w 0x1e4c39e84b881ef 0xf1c4d440f781ee 0x1cf626e87848973 0x8a42d684dd13d1)) (q (w 0x158c43f86390256 0x19d409780f70ec6 0x138c26987888b5b 0x16b435c84e90eea) (w 0x28122d6c5c90f26 0x1d8a3c6c12f025a 0x16e240bc0f7014a 0x117c38c489188b6))) (q (q (w 0x2406183890092a3 0x16ec4c7c54d07b5 0x140416f871908be 0x27a4259809d04ce) (w 0x1ae42fb887f0452 0x1e242b389a70d82 0x139426d87750f0a 0x4ac097812d09de)) (q (w 0x1de407b87630262 0x4b62d68797102e 0x27413389510b79 0x136e25882290a02) (w 0x1e2426687850ace 0x18e443f88db09c6 0x1dd430786230c42 0x4b43af85910816)))) (q (q (q (w 0x1d8c098812b025e 0x1de42d6879701ee 0x136a096c583102e 0x1e34320863910fe) (w 0x4c4095812f0ace 0x205c3bc80f70ec6 0x16b43cb812d0ece 0x4b60ce812b8e7a)) (q (w 0x1d8c090809d0e31 0x4b43b5812901ee 0x4a62ba812b0f26 0x1df440b88150ef1) (w 0x4b648e812b8252 0x1e02097c5c10985 0x15ac3ea412d825a 0xf0c1fd89ac8263))) (q (q (w 0x1df40528779033b 0x4b407b87630252 0x4a614488d281ef 0x19d207bc0f70f2d) (w 0x29c207bc0f70256 0x1004458412b8786 0x136e2c3868a825b 0x299a271c56f0681)) (q (w 0x162451b44ef8ab2 0xd9e27983668b5b 0x1bb22ddc44d1119 0x159c374460f880e) (w 0x12e600984b88ceb 0x28f2345c57d1485 0x15942f746e98802 0x140e2b085028bdf)))))) (q (q (q (q (q (w 0x1ada376c5791295 0x7044e246b78afa 0x122c1a8848e8e33 0xc661e383188917) (w 0x140a247c5651285 0x544507443b8876 0x10ac21983448a07 0x10ce25388f88857)) (q (w 0x1cf607b809b13b9 0x23321a1c45b0685 0x117c368c28f0da2 0x15b453684328ebf) (w 0x21c01c863c8ec7 0x64411481cf04aa 0x18a42fb88f30482 0x59c2bd82110c8e))) (q (q (w 0x6dc114463d81ee 0x18a42fb863d0322 0x64231ec1670422 0x15ec0e681d70a86) (w 0x17aa0e6ca3b02ce 0x9040108039010e 0x188443f85f50966 0x410885670c46)) (q (w 0x50c2bd84a7046e 0x18f2010c0f702ce 0x150e11b80010036 0xbac2cb83b90c91) (w 0xca41b2867d0bd6 0x12cc2588773003a 0x64401985430d6a 0x19743618021032a)))) (q (q (q (w 0x42b3862f0346 0x59c262837d046e 0x8440e684a70af6 0x3dc51d84f50286) (w 0x167c1df8648803b 0xbac40286488043 0x19cc4fc86570b32 0x19620d1c0f706ca)) (q (w 0x8432485df076e 0x6e400e81a30b3e 0x12cc258832906ca 0x42b385430d6a) (w 0x28ec27a837d046e 0x13140ca80330322 0x3dc253857b02ce 0x5a402781948043))) (q (q (w 0x3f40038a6e8347 0x235a0e6c1c302ba 0x1c9439182eb8a9e 0x116c3914329813e) (w 0xca604f8329076f 0xee62d0844f1199 0x1f4c0b389a701a5 0x1ae447387f70f3e)) (q (w 0x1fdc3f788fb101a 0x134c26e84e90ff2 0x1fd43f8828f09d6 0x1b44214845b08be) (w 0x1ac41f984b2877f 0x1a1434488db0cd6 0x159425383b51206 0x1fc41df89f689eb))))) (q (q (q (q (w 0xdbe1b785bc877f 0xcba2ccc8150fe5 0x119c33684a3071e 0x2f44d385f30d7e) (w 0x167e02e830702ce 0x114c2cf88bf0fa5 0x160c2f8459f8812 0x1d1c05580bd0fa6)) (q (w 0x1fd4236853507d6 0x1fdc3fe876d0b3e 0x13741df8599060e 0x1fbc02e84d30ff2) (w 0xefe275879f09d2 0x16662fa88830d6d 0x95612a82570479 0x7440e788e90985))) (q (q (w 0x15bc2bc886c839f 0x95e18384c083a3 0x1f7c42c8a3b0f55 0x167e25382568983) (w 0x27d231ec46d07cd 0xa342de464990ca 0x101c25146578a16 0x2c41f34659875a)) (q (w 0x15e418383e88cbb 0x269c24682408cfb 0x85c12046858afa 0x6d40a742178182) (w 0x13bc2cc86dc829f 0x25fc2714689817a 0x172c42a43938726 0x1ac62e5883889c7)))) (q (q (q (w 0xf6a35bc5cb10dd 0x15c43ee46c385fa 0x172443046d18ade 0x2c00a86da8e4b) (w 0x18723b3c7110022 0x12c1f8476b87f6 0x10c1f84047808e 0x31411d47758082)) (q (w 0x11dc1f347798552 0x198c189477d816e 0x1e1605b80dc8f03 0x177a3b9c0f70ee5) (w 0x3dc00145df81ee 0x178e07b85e28007 0x17922f6c0f70bd9 0x3dc2f545e581ee))) (q (q (w 0x18be07b862e8bd7 0x18b2318c0f70c61 0x3dc3c8462d81ee 0x1e3607b8a2a8f13) (w 0x2a2319c0f70c65 0x3dc4fd40a981ee 0x80e07b82028f23 0x5c207bc0f7139d)) (q (w 0x4020b8c5eb0c3e 0x1ea2043c0870112 0x3f2044c84d0286 0x96003802501e6) (w 0x5400580110dad 0x17b41a240f390ba 0x90429f84c28f27 0x1b9c36e864711b6))))))) (q (q (q (q (q (q (w 0xdb61b6836e8f2f 0x1caa1b7c0a51051 0x12ba402c0a5013a 0x108c078428b8516) (w 0xc8c1f840938126 0x6ac14943218642 0xbcc1ee4423834a 0x15f405e823e902f)) (q (w 0x13fc2db48b18422 0x66c0c048cd89f2 0x19cc32d83128303 0x211424788348cb7) (w 0x235e0b388f28ce7 0x2482474c5cf01e5 0x15c152491d82ce 0x250e4a9885c9243))) (q (q (w 0x157443b889d0f99 0x13fe27c84ff0aae 0x1f9412480ab01b9 0x18a40cb816102ce) (w 0x15b42c786e70c16 0x114c4ce489d80b6 0x20d427f889c9297 0x1ec416381eb09be)) (q (w 0xd5c1a9820b0ece 0x227626e8873069a 0x5840b3824b0fc9 0x29fc1e1833c92a3) (w 0x2274432433d8b02 0x1a260b38688913b 0x65a4bfc1850495 0x8644a8499d82ce)))) (q (q (q (w 0x26743f249518b12 0x65c0a187cd12a2 0x24843d849518332 0x248437d89509243) (w 0x15cc3d882c703d6 0xd341a98357145a 0x7237dc89d0ab2 0x235c11482a3037a)) (q (w 0x17d431c85730422 0x21fc258862111b6 0x7625381430c46 0x20540dec0a51089) (w 0x92c4e3824c92a3 0xd5c4a88a2c9353 0x1bec439834d06a6 0x254c06980f292a3))) (q (q (w 0xd4c1ab8a2d095a 0x25443e649c5869a 0x21cc44e87b1138a 0x8644bf46fb8df6) (w 0x21da49ac583126a 0x25a446649518b96 0x7da4bfc1ad10ee 0x1aec18389c580ba)) (q (w 0x12fc49a87e50df6 0x7ac3d881ad058e 0x17143704935913a 0x17d446d85990476) (w 0x2f402b81970c42 0x25a24e7c1670ae6 0x92a4eec8b30b92 0x94610c8251138e))))) (q (q (q (q (w 0x1d9a4e3c5c50475 0xd340f5820b139e 0x1bec44e835706a6 0x27724e7c7b10fca) (w 0x21cc4e78251035a 0x12fc16381ad126a 0x18a4490819884a3 0x15cc0f5858f0dce)) (q (w 0x1ec444e81430ace 0x19ca490c2510f9a 0x172c42e8959081a 0x27439b46738286) (w 0x21dc46687378512 0x19ce05585830ce6 0x1d9c360805b0325 0x7ac35d820b134e))) (q (q (w 0x22741ab8353069a 0x9240b086fb0f62 0x21cc2c185910ce6 0x50c37d82c71242) (w 0x22743d882510f9a 0x19ce00e81908327 0x50c0c987e502ce 0x7ac12887cd0ace)) (q (w 0x64e10487b1113a 0x5840a1890f0795 0x21aa128c1970332 0x1d6237dc19309a6) (w 0x2f42cc48778236 0x1641038710913b 0x81e50c832f0f62 0x20d4373860b1509)))) (q (q (q (w 0x2f443e8845080e 0x15ac2c786dd1106 0x13fc15286fb10e6 0x21da487c6fb10e6) (w 0x21de3f2890f08f6 0x5840cd89450f61 0x161420084c9106a 0x13f40f58877145a)) (q (w 0x13fc2c786e70c52 0x13ec0c9886b0ad6 0xd4c1ab86fb10e6 0x17b43c04877869a) (w 0x21cc43b88e88f03 0xd341a983570df6 0x20d41cb82a490ef 0x214405e80dc854b))) (q (q (w 0x2424171884507f6 0x1d9c3d8864900b2 0xd3410582090996 0x64c435835706a6) (w 0x20d410382a510ba 0x182c43b83030666 0x163c372866d0dce 0x21cc2b584ff0fca)) (q (w 0xf8c42842a58df6 0x128c1d983c308ce 0xb8c422894b07aa 0x1ec4324890905be) (w 0x81c1c782090996 0x19b436e8883106a 0x15ac27f858f0dca 0x1bec439819310d6)))))) (q (q (q (q (q (w 0xa941a6835306ae 0x64c435830309aa 0x1d640b085e0840f 0x13ec2c284830992) (w 0x1354435433389fa 0x1643b348778326 0xd4c1a6812301ba 0x182c05e876786ae)) (q (w 0x15ac27f858f0dce 0x21dc41a86fb10e6 0x11c0c048778fca 0x28b42c283330992) (w 0x13f40d6820710ee 0x1f942c786e70c8e 0x64c435856b09fe 0xd5c37d887309f6))) (q (q (w 0x23a4152834d06a6 0xd4c1ab86fb10e6 0x173c4394047869a 0x19244b382508303) (w 0x1ec410584cb09aa 0x64c43582c703d6 0x11c1a6835306ae 0x15ac2c789c90412)) (q (w 0x11e37d887309fe 0x64e12085410d15 0x1ff2103c0c107cd 0x21ca105c0470ba2) (w 0x1ff426982518ba2 0x174c3fe42a5808e 0x21741a6c0470667 0x2f44e6868a86a7)))) (q (q (q (w 0x1b7444186e70c8e 0x1bee1e1876a86af 0x93a3b5c98307b5 0x2462c182190122) (w 0x59c0a185670ce5 0xc442f686628ce7 0x23a6171843290ef 0x23a2487c30712dd)) (q (w 0xed43e683e3127e 0x15e44ac88450122 0xfaa490c851060e 0x4643ac4935816e) (w 0xf7c2c1892108f6 0x24844e287e49243 0x219410687b103d6 0x6a435d830709ba))) (q (q (w 0xa9443581ad008e 0x289c42e41a986a6 0x6a44288581069a 0x1740cc41a989d6) (w 0x1ff40d48250841b 0x12c2d64047808e 0x2a0a0c1c1850306 0x236c487404b8096)) (q (w 0x66c02341859106 0x23a448b88f48337 0x7ac26e86bb10ca 0x11c0b082a510d6) (w 0x66c3d8820b10e6 0x60e1ff81828353 0x6a43e680d31285 0x269c4288183108a))))) (q (q (q (q (w 0x21944a2862111b6 0x21ac0f584dd0d76 0x1ec4105887302c2 0x6b40cd82a5008e) (w 0xa1439b87cc808f 0x12820c1c951119a 0x164402384f909f6 0xcba0cdc18310ba)) (q (w 0x131402d86bf0cda 0xe3c1d881670e22 0x13ac29583070f62 0x11c27c84fb0d76) (w 0x21440c1885d094e 0x160c2c0886b0fca 0x60e0cd85690afe 0x60e0c184dd10c9))) (q (q (w 0xcca0cdc4eb0f61 0x2443e641a98306 0x21fc0cb88e902c2 0xcac33786670c52) (w 0x160c4ac884505c6 0x16c0fa81f70fca 0x6a442e83b10e22 0x60c3fe8851060e)) (q (w 0x134c43586bb0336 0x14ac1c784dd10ca 0x24602384f909f6 0x24604881a91285) (w 0x60e0a185670451 0x60642e80910301 0x1d6424183fb07e1 0x2ac05e80b510a2)))) (q (q (q (w 0x2114373860b0ece 0x2864181886513ca 0x15ac2c786e50cda 0xe3c048887309fe) (w 0x13e427d852b0f62 0x17244bf419b808e 0x58449887cd0353 0x66c3f285870992)) (q (w 0x19b450c83030302 0x163c37386e50c52 0x219441a87b100ba 0x13f426584d509ae) (w 0x24443984ff0ad6 0x13ec295838f0ffa 0x21ca0cdc04709f2 0x6f20d4c0910352))) (q (q (w 0xc1c16f885112be 0x1b94336832f0662 0x1640d487cd0faa 0xeb41d888350e22) (w 0xe3c0cd886b0302 0x11c27c84fb0a56 0x24443987fd0ad6 0x6061098228808f)) (q (w 0x6620cdc42f1465 0x12ca0d4c13f03e2 0x9420d6c14505d2 0xcc2023c0470122) (w 0x5942f2409180ba 0xc40c941bd8c5a 0x18ba0c9c0bd0066 0x29a20f8c29f0532)))))))) (q (q (q (q (q (q (q (w 0x75c261420b88b6 0x150c0ca41d383a6 0x65a109c143094e 0x9461898033007a) (w 0xa7e17389f107a1 0x110a152c45b0bcd 0x1d22173c5fb0d36 0xa144bb42e9850a)) (q (w 0x112c22c89e08627 0x1fa44da875c8657 0x44c09087528667 0x6540a78196869b) (w 0x65e2e887b8829f 0x1d021a9c0a50f35 0x4d40d843b18236 0x93412782ab055e))) (q (q (w 0x6c00f43d1808e 0x10be2e88690803f 0x532221c51d0991 0x12f20a6c211027a) (w 0x50c0a6444b8a1e 0x9d40db8190829b 0x1f4a0dbc29d0472 0x1fd211cc7210512)) (q (w 0x9b40c04275876e 0x8f412d86d28303 0xede14488b684b7 0x116609b81350495) (w 0x1e20d8c0470361 0x11c1564079808e 0x128602385f0855b 0x9ea13fc04704fd)))) (q (q (q (w 0x11c488427b808e 0x13e602389b08987 0x97a27dc04711d5 0x11c005425f808e) (w 0x7ee02381fa8017 0x52008c0470021 0x11c1ca4015808e 0x8160238204872b)) (q (w 0x1e82234c04708d1 0x85412d4047808e 0x1f7c523872e84b7 0x13fe067824889fb) (w 0x143e00580150d99 0x2c2a1c0150d3d 0x179e1d2839d008e 0x2c00a80110da9))) (q (q (w 0x17ee453867c8be3 0xd34397811b0e2d 0x4dc09982308d23 0x1aee09089048d37) (w 0x19ee00580150cf5 0x1eda369c4a70961 0x442a14711814a 0x9bc31745438016)) (q (w 0x129c259426984d2 0x4d440f824e84df 0x7e410081b0849f 0x45409087468e6f) (w 0xadc15a81b08e93 0xe4e05e8392856b 0x19ea20dc5970835 0x4428745978022))))) (q (q (q (q (w 0x19ee15581b08a1f 0x8243acc2cb145e 0x1c8a3b3c503050a 0x1e863e9880111ce) (w 0xf2a3d8c5010961 0x27c348417b82f6 0x1fd419488008797 0x25343ef43298796)) (q (w 0x1f7c50588608797 0x13fe0bc84fe8f9b 0x172423d85cf0651 0x1f9608d87428653) (w 0x173c19487c50f72 0x282c390432988f6 0x1f3404f81210e76 0xca42e785c90726))) (q (q (w 0x27c2e487a08ffb 0xad446c43938726 0xe4a146c28d09f6 0x1ee2194c3290ffa) (w 0x173c19487c50d76 0xe4e157867a8653 0x57a33dc5cf0f89 0x17b20afc19f09c2)) (q (w 0xa7a3d0c0990146 0xa7e43f88ad094e 0xca605285d10651 0x1ff6183888507c5) (w 0x1d9240fc4d70ff1 0x208a41ac13311de 0x269a422c0cf0192 0x21e2428c67d1156)))) (q (q (q (w 0x27c397485d8b9a 0xe94177833890cb 0x21ae04f871685df 0x8640e083d104bd) (w 0x229e4ef868a90e7 0x1bf2455c4850df9 0x23362de85a10a12 0x240a474c51f0a55)) (q (w 0x25e22fdc3b50bf6 0x23562b2897b11aa 0x1cca475c7a10689 0x23d604f88d5051e) (w 0x1ca4175c2eb11c1 0xbac398490f813e 0x5440d842eb813e 0x244611782350436))) (q (q (w 0x1f243bb88850cf9 0xa243dc49178f7e 0x221434549218e3e 0x24fe51f80dc910b) (w 0xe4215cc1210571 0x252e3ff89438242 0x2536194885f0b9a 0x2ac05b828d0eb5)) (q (w 0x239c1c8428d8f2a 0x1f9c4a6832910f2 0xf2a4a8c4eb0652 0x1d9c3ff496f816e) (w 0x1e542e588790ba6 0x254427583290fce 0x1ce414788d48ecf 0xca41da82e3013e)))))) (q (q (q (q (q (w 0x25ee270886692a3 0xca443c883712a2 0x174c4a6c94d09da 0x1594171897892a3) (w 0x13b4142883712f6 0x11b443e868f115a 0x25443ff80bd076a 0xca44a685cb10f2)) (q (w 0x1d9e27587670afa 0x253619484eb0f9d 0x25324a8c1210e3d 0xc344ea47678ece) (w 0x1e4a4a6c57508f2 0x25b416c43098612 0x324067869e92db 0x25e615b82528193))) (q (q (w 0x1f8a4bdc0a50ecd 0x1fd24bfc5790afa 0x1e4a4c1c5cd0b96 0x21f24d8c30f061a) (w 0x48442f47058e0a 0x8242858758936b 0x39e07381048eb3 0x82082c40f117d)) (q (w 0x5040a649c591b6 0x53626988588283 0xa8c0a081b70451 0x191c31485f711ae) (w 0xe5c4cd41418422 0x1ab431489c4836f 0x129c0a184b10d6a 0x17d412d499b8422)))) (q (q (q (w 0x235617188d484b7 0xc9c3e3890b09e9 0x27261df87b8938b 0xf7c1e786a50b21) (w 0x1efa4e6c4930d4b 0x2f42f989cf89d2 0x277609189668be7 0x1a924efc11b0ea9)) (q (w 0x2f442849e9928e 0x1f243db87bf02ce 0xa1446a890e93e3 0x82a46ac3b513e2) (w 0x226e2d389051136 0x27c6189849f0b21 0x293426988d51136 0x2941ef83cf13d2))) (q (q (w 0x1e6c4f887aa9137 0x1f1244dc0a51136 0x282c4a848d59416 0x29444d88d5013e) (w 0x1eda44dc4eb139a 0x27bc23687c90be6 0x29444d85830afe 0x1e6c142822e8be7)) (q (w 0x152427580a50be6 0x224448245f39136 0x224414489049123 0x22462a289ef0f8a) (w 0x1c1623d82a90e09 0x2942f988911135 0x92c2fc89a88be7 0x17cc05289c89123))))) (q (q (q (q (w 0x95e2bc82568be7 0x16dc165850b0559 0x1d6c06287049137 0x8bc3f38113041e) (w 0x1c162ba83911416 0x1f3a46ac4d5106d 0x27361428951814a 0x9024f4c5f312a1)) (q (w 0x1b3e299852f0d9e 0x1c164f485f30e09 0x1c12281c5030725 0x215a382c5f3139a) (w 0x27a641689cd89be 0x19a4f8c1210e61 0x2f44b740678082 0x1166158845892df))) (q (q (w 0x812382c3290e09 0xca43ff49f585aa 0x174c194c5f30e0a 0x113e22785b88be7) (w 0x2352382c50b0361 0x2944e748d589a6 0x1e841b349f992a2 0x1ff414580bb08f2)) (q (w 0x1ddc48b89c5094e 0x1742ba84d30f92 0xc9c48587bb076a 0x27e405287c70aca) (w 0x13743d6436789ba 0xd4e1b383528f5b 0x25421b3c5f310bd 0x1f5c114435386a6)))) (q (q (q (w 0xf9a3ebc2670a02 0x13c06e46af8d5e 0x245e0be89788ffb 0x245a09ec13d0451) (w 0x9c1b849178b0e 0x85e2be821686e3 0x1d8a4a8c55d14cd 0xeec3be47638ab2)) (q (w 0x167e2bc859e8efb 0x235a19ec3ff0679 0xb443c048d78af6 0x6b62b281ac8f03) (w 0x2442127c137049d 0x1a6c25049118ca2 0x6162bc81848943 0x196a1abc57d06ad))) (q (q (w 0xb444d8465b85a2 0x1b3e2bd86ce92f3 0x275212fc69b04bd 0x5ac0e749b18af2) (w 0x64e2be819282d7 0x820e7c57d11fd 0xa3c46140218286 0x10242a383d691ff)) (q (w 0x13d24e2c95908a6 0x159c00e44f585c6 0x5ae2bd816a803b 0xb9a4cdc5671335) (w 0x168c38242e7882e 0x9fc20bc5b90b7a 0x234c2d0850e84ff 0x134c3e447058b72))))))) (q (q (q (q (q (q (w 0x236c313802093ab 0x15142a7825293f3 0x22ae23f88aa93f7 0xf9a502c48d0989) (w 0xa7c343897908ea 0x1a5411d86410c8a 0x14fc494429f82ce 0x1a5605e857d114e)) (q (w 0x215c42c816710a1 0x20b41da84dd12ea 0x17cc3d587df017a 0xf7c274840f117e) (w 0x1c6a1b3c367079e 0x144c51d45f3813e 0x9f613e8818914f 0x20c443182e311e9))) (q (q (w 0x160c4a3890e91eb 0x243c42882ea921f 0x136c125816111ea 0x2ac0d8895b056a) (w 0x21cc13e81c102ba 0x8644778835128e 0xd9c1da83df0b06 0x732175c353044a)) (q (w 0x16f450885a3038a 0x116c470828f0772 0x734175894e839b 0x1c72175c36706a6) (w 0x159414f4835813e 0x2f439a87310e66 0xed4051809f0132 0x1abc3bc429f8afa)))) (q (q (q (w 0x1abe2be847b018a 0xa7441a84d3053d 0xca41b381cd05d6 0xd9a14fc4dd06a6) (w 0xa7c1c88353039a 0x2941a187ce85d7 0xa7c1b383438722 0x1cca14fc97b05d6)) (q (w 0x174419442eb813e 0x27440d8429f853e 0x152c2dc432989f6 0xd9e2ff861e86a7) (w 0x1a622ffc45f14d1 0x24007871b08be 0x117437e461f8026 0x9c43174735889a))) (q (q (w 0x1164127426b84d6 0x14240a582ec84e3 0xbb63c4862c8297 0x1c8a22cc5210991) (w 0x101c4d645218e92 0x4400a82d68e93 0x1de617c82f506b2 0x214609a817d04fd)) (q (w 0xcc419782e10611 0x23d601987808613 0x1ff2487c1210e55 0xc406e47fd8176) (w 0x8dc000818902e2 0x2f42ba82410c16 0x191c45882a70422 0x180c06e40318dce))))) (q (q (q (q (w 0xfa423588f4928f 0xbcc208446b87ce 0x90e05e824291eb 0x30e2f280c30f11) (w 0x23ca103c3bd040d 0x279a153c2a702c6 0x25040c14979818e 0x16d442b85010286)) (q (w 0x1fb437549419226 0x215c0a184b08dd7 0x824bdc5010a0e 0x190c31386bd014e) (w 0xe0c29549d18422 0x59c4c087d493cf 0x27439c49818422 0x61438783e4941f))) (q (q (w 0x61633586650d26 0x16e2387c289141d 0x1c3c507845f1126 0xc1421683088e1f) (w 0x6dc197849905ca 0x178a184c05b072e 0x76428c86c9014e 0xdfc01b85390b8e)) (q (w 0x1bd408183e507ce 0x191c06f86170d0e 0x31444b8a810c8a 0x1c3a01bc2110552) (w 0xf6a053ca390b9e 0xa242dc854d066e 0x274208873908be 0x225a19bc49307be)))) (q (q (q (w 0xdfe15480c511fa 0xda216c4ed0821 0x14f43b5403788da 0x173c19b46c98766) (w 0x1e02053ca39014e 0x1514221433780ba 0x231c32b83530652 0x220c4054443850a)) (q (w 0x163c37386dd0c8e 0x1e5c2c7470f8ade 0x2f447846cf8d9e 0x1e060a8822c8ed7) (w 0x231444d82ad0a9e 0xf5a3cbc2850412 0x16441b442d885a 0x14542fe480b8e26))) (q (q (w 0x171c2f181030a2e 0x13c02b86170dea 0x191c29c83bd00aa 0x247435785e90c8a) (w 0x145e05b82a902ce 0x145c29cca0b0fcd 0x178e3d9875b1042 0x180c06e805d11a9)) (q (w 0x2dc23782a91026 0x1ecc2f1886d0a72 0x231a237c75b08de 0x14e61428735119a) (w 0x208c021c04300f1 0x79410e8153071a 0x8bc11a81a503ce 0x178e1a883471222)))))) (q (q (q (q (q (w 0x69e0d281a70575 0x49c29c83a30bc5 0xa142378209118a 0xf7c2ba8a390916) (w 0x173c3e7875f0926 0x23c440e42bb814e 0x2f40b385990c06 0x1264214844288df)) (q (w 0x182c2cc86ab02c2 0xe044b380dd0c06 0x2f41c7839f0746 0x1aac1de83088887) (w 0x181c305888f0cd6 0x17408b80dd0e26 0x14ac28388d510ce 0x16da184c8711042))) (q (q (w 0xc2410285a30a52 0x11bc436851b0886 0x1ecc50587e7017a 0x1e5c142853908da) (w 0x1ce415d85751472 0x173c3ca87cf0ebe 0x18dc0c140a7814e 0xc2631f83da8577)) (q (w 0x14aa221c0070c7d 0x1c720dfc50b037e 0x27438b446f813a 0x146e04e87328917) (w 0xaea294c813128d 0x59c05e87310b32 0xaee108846f013a 0x1e9429cc30706fd)))) (q (q (q (w 0xdc39945e38e82 0x15a62b485fd8eae 0x14e63aa8539105d 0x146a31fc9cb0b6d) (w 0x241c13382890576 0x18a400f42bb87be 0x50c4cd86d30d6a 0x14e400fc1670ace)) (q (w 0x14042b484e90bc6 0xaec2dc85b708be 0x15fc2a283df120e 0x8e229cc5830002) (w 0x2743904569813a 0x15a42dc845f0e6b 0xaf42a285830a72 0x15a62fa87268a73))) (q (q (w 0x18dc0c180370e61 0x11bc24584bf0ad2 0x15f413382890576 0xde11b80010422) (w 0x241c04e85170e2d 0x8dc000857d07be 0x42be85fc8577 0x1742944569846e)) (q (w 0x2f404e87290552 0x13641ef89070916 0xaee23782bb0ad2 0x13663d784e90bc5) (w 0x241c00f85170ea9 0x8dc000857d07be 0x25c05083368a2f 0x204c30180dd125a))))) (q (q (q (q (w 0x17c41bf82a906ee 0x136428b8757136e 0x29a42dc85010b42 0xaec22f84d30252) (w 0xf7c4838237006e 0x58405589d6806f 0x1ca215dc24b049a 0x122c493809d09d2)) (q (w 0x134c28d433788de 0x224219bc3370917 0x1d843ce84d98726 0x1d1449387d88a2f) (w 0x93e12784d88a53 0x13a412785290fc5 0x16e4285854f0a2e 0x117c269828914d2))) (q (q (w 0xf7c29c8037066e 0x14c2f2403789ba 0x6e4151862d0c66 0x65410b8979054e) (w 0x19cc4e8801f11e6 0x8442be8167003a 0x14e0a182370002 0x1af40ca80550041)) (q (w 0x1cc4321801d0286 0x15f40b3809d0482 0x11bc24580bd0422 0x160c39a42178226) (w 0x19bc2fb8182849f 0xe5c31f832f04ce 0xaec37c820f0a9e 0xac408b830700ba)))) (q (q (w 0x274390872908da 0x93e237824f09d2 0x93c19bc09d0e61 0xdc089848b042e) (w 0x38c3c9403789ba 0x186408080870152 0x170428a82e105ca 0x26c4443869702d2)) (w 0x129c02e894913ae 0x13a44ea87bf0eee 0x29c14f80b709a6 0x21e23687bb0f96))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,10957829906074121445417),(15,3984960646211910934569),(16,7261835529744121302002566739337220),(18,544759510679549850211432243333),(24,933457870500583079801027444740),(27,626472923369855692258920816693),(28,13208400238163494363143),(31,129659876868988179732037639),(33,4422080338314966267830386014953607),(35,1013429776953188487),(37,9076770979996205637767),(41,2150190464163756820273866257801245),(51,900802948266795140),(53,126035128835749417312296977),(60,4422080338314117699579800034803847),(61,71937838568131166416920721),(67,5131977046585996751113959894229023),(68,8412679160296561352741),(72,1477224663142137897),(73,116010960257179),(83,1139547059461562455),(97,65969876167093161302309371872375095300),(100,9297983259302731743356),(105,1026920227353051177),(114,1477234008990973969),(115,389329884951174371177438964367626783047694),(117,11437512786193771020319),(121,1008926177124515936),(123,465525886210949823445525536671426889138180),(130,9187487472685860585655),(148,139101979811997),(149,1121518367436087446),(150,1013428127148531847),(151,13208400238163494690854),(152,25233924149),(158,93091568025196665124528169),(160,2654518747380580135311442595955909468134328378608847044614),(165,9335043411976606294217),(166,136904230879328),(167,732948758531360015135107252228),(174,1026915284316102788),(175,54408155911284314405404804),(181,13209264929289064030255),(183,7261830582517509964676751480389638),(184,252559716987521837668862312452),(189,1040435979809603753),(191,1040432131183132807),(192,11363757363134139375652),(193,11363649245956354228265),(194,814621976578184169191622910022),(195,1035927981531652230),(201,12618969110134265028615),(203,105565196853300),(205,12544348983853698424900),(206,139103322169557),(209,1333122117302255623),(211,105015575683230),(212,10920927390935567114248),(214,13134536697925339521029),(216,102266259734690),(217,900826033178263568),(219,12101501001654058950673),(222,17613609726801645310645872814238875652),(223,1139541561568633005),(224,12148162733),(225,125355601207437),(230,9335079445719279796381),(231,28412966863738020437475350),(232,136354877857879),(233,13208400238163494690863),(234,1396180210076278806),(248,1819512527936544812),(249,8412688192243150422148),(251,31133566412661804285370376),(253,869296994543485073),(257,421967749342159459622661963987299036446724),(258,106115355779234),(259,12618104422856248451091),(261,1139540463197888669),(262,1333105625097642020),(265,589428548463757270514220623110592853778470),(273,837769598330101906),(275,1032478869355459468289500422181),(284,9334903781686459678748),(285,1396149973036613654),(289,100066162040855),(290,108505151017481638055821334),(292,104465886920854),(296,807226369888206533188024401961),(298,11437512783995016241190),(299,13208364209366475923529),(301,1022574140041488761575365337126),(302,126035017979635242799349786),(303,1107991073731813526),(308,14905446628856040955950),(309,14905446628856040898589),(311,13134604254669603110948),(312,1108003169030824099),(314,9335047902374241239068),(317,851279847053607069),(318,16980074677),(319,1139531663682060445),(325,287234733838021514553998213128),(326,5132063705111855466241660082118679),(333,9076798002144061571143),(335,16979255381),(338,1139534412930908317),(339,11437512780696078639145),(342,869299742987010207),(346,860288145685758111),(348,1117016413183123576),(349,4989943235028163120981304092057673),(351,10367362938037915140104),(358,80273342496835),(359,1117019166727536681),(362,139103590383803),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(371,2515281263158860604190494181310492),(372,1139514621720789020),(373,126454307012693),(374,3813588059840100946233873277528458817108623364),(375,68010047270111171421732997),(376,125908511531209),(381,954875284611965060),(382,1026932878649892996),(383,1026937276696404100),(384,1026937276964839556),(388,71637267518373420261245060),(392,12027664488512367419398),(393,139102986444981),(394,12027736550504854511622),(396,1026939476592099475),(400,4503229787095005882048728666259588),(401,1035941177416278150),(402,1035945575462789254),(404,9335043392732535292066),(405,8302030241949530955840),(409,76169447826614099730939934),(411,125354795368501),(414,75264118773201901591314632),(416,206716307161173),(417,9335169519913802858581),(418,15053020595190753755202),(420,923326993851793540),(422,106113408958494),(423,932334193106534532),(425,139103456428220),(426,986377388634980484),(427,1697904892972613687),(428,119860593524899),(430,138553766740065),(432,1603345246199783492),(433,10920936392636995239944),(435,2416911),(436,100617462030469),(438,139101979844796),(439,116561654906933),(440,108313439338637),(446,13208332683068297371689),(447,3468379737511575330847),(450,4990042280206309504225034221305990),(456,136349911810133),(457,869299743725289634),(458,9335178503470605254818),(460,40878385809486463042676092985440387230),(461,9076798003793396162710),(471,136903963369685),(472,1013416030305058846),(475,1139536614571647133),(476,139102919237789),(479,1139547607808778304),(480,14757800630218742456338),(485,869294790083526686),(486,118761685950660),(488,9076667379610442629270),(498,1540282755446259734),(501,423386198426435592),(504,999917878962077846),(505,7261914757906635710466344683380773),(507,1013428127551529110),(514,16711868617),(523,1139531664621682850),(525,126035128804232467466305562),(528,138555311235258),(529,864795044384989340),(533,123314344747336099095494722),(534,74961665948361610772496553),(535,16913006713),(537,13134545706772720951337),(539,19931512840),(540,105565330874422),(541,1878069770868924493),(543,138553766912117),(545,1067478469435760787),(549,9335083949869669654692),(551,1139548159376588957),(556,74357461319989076585472166),(560,139102516781244),(564,65894390187793823386845316),(565,465525886129827611764275708054290032566276),(567,92369446150184),(568,216195324652470280),(582,2941239),(583,31133566489239492302766102),(586,279253416017051656),(587,13208332681418425950249),(592,1107986125795090582),(596,9224480049372071608498),(597,15436906723),(604,7969952817076222886035),(608,886434589627921210525738639456),(609,869298644079460514),(621,1040432131183337631),(625,138552827191382),(631,206716307021879),(634,31133566511758590756855849),(635,11437512780695877238815),(636,1139516821281816738),(637,1139514621721690274),(638,8265010639262206836764),(639,855784545857036423),(641,76471679394125893476884642),(642,1639378441399271468),(647,981897982156128310),(648,1135037413527748780),(652,1648378493358686254),(653,126454307012661),(656,1013415473569841180),(657,131407076245678),(666,436896997308620808),(667,116561118240852),(669,999917878961037335),(673,1135026966690889852),(715,981897982156013608),(716,15237433991081509568534),(717,1337604827618181168),(719,13208364209366677250121),(722,138555311210682),(726,7969961830873688367239),(733,139102919524565),(751,1751936540138848260),(752,170427993604127),(754,1787965337157812228),(755,9298172442926567202940),(756,30239120154632),(757,1823994134176776196),(758,1842008532686258180),(759,15385071001765033975876),(761,10940022869),(762,3383607),(763,3547445),(764,106115489980583),(765,31133566511758590756855830),(767,1139540462392582301),(768,545000433882677256),(772,3514649),(773,3547417),(775,9335065928324670046342),(776,3547421),(777,3383583),(778,1108016912255041711),(779,3514655),(780,3547423),(782,9335065929974743187652),(783,1139532212699037724),(786,139101979713693),(787,3481897),(788,3547433),(789,126035018231867610875183154),(790,1783483730447679532),(791,1819512527466643500),(792,1842030525603495980),(793,32038895664264827462058000),(794,13134604257418516668484),(796,3416373),(798,12618104424505516113942),(803,3547447),(804,1026940575633997924),(805,3219773),(806,2629943),(808,12617949347),(810,3547457),(811,139102986346669),(812,1013431976714739913),(813,262474119257666047147497807878),(814,12618104422856248672275),(815,118211795820677),(816,1139510223473770653),(820,138551350796352),(821,3481929),(822,3514697),(824,3318109),(825,3800484172986658979881),(826,13134568224770857803817),(827,1396198901773951014),(828,80273342496875),(829,123157382897716),(830,12618036865013211799574),(831,1026900988382969956),(832,139104999022653),(833,900800198816596040),(834,255046176679795867854066466838),(835,3514711),(836,36573806527536961952342057),(837,1540278906820018231),(838,1107986125795221654),(840,106109314777116),(842,3800421137436423675942),(844,954843394345042004),(845,1482915),(846,864771401797632064),(847,1134987379439861884),(848,93696104915636158038458375),(850,1121531562178568277),(852,963850593599782998),(855,391858251249270815),(856,138551887667272),(859,138553900974177),(861,123708011610197),(862,3481959),(865,68916889244808478203641988),(866,981901280825409620),(868,107602515472424927834562596),(870,819735405523927094),(871,36574359970396515539927062),(872,117659958976631),(873,13134604257418516668452),(874,1035908187637710950),(875,1008886589873487968),(876,810728206269186100),(877,657604719426961424),(880,13208400242012121243686),(884,1013430876867518665),(885,1032508491543344740721859403817),(886,15237506057473788264470),(887,7859218307238809895077),(888,1026920232789541001),(889,2924825),(893,1139534415213011140),(894,1117012568181407864),(898,76472675585862617049309238),(903,36574286111353831040671766),(904,100067638419510),(908,68010194880092556976603304),(914,138553498476640),(923,102266461036706),(926,222655534047238),(932,1139534415078768841),(933,711649014467035166),(940,76473302716614328085455010),(943,139102516584605),(945,4464575992129231691817),(947,92914571714612),(949,1261055728110870545),(951,125358553636981),(953,484581366350121286672230124211884259655716),(954,999917878961578119),(955,8486403092793753395252),(956,1031444175731146949),(958,1540295949854367775),(960,846776247694762153),(962,153937466613768),(964,8052963399303364416785811996065796),(966,14905446628855839596585),(968,3099395317541934088198),(969,262470492037476332790507159556),(971,9334921795542260662431),(976,224855832674310),(977,1013431976714764495),(982,136900472766504),(984,13135149197371340767268),(990,125356406153333),(998,8265010639264086229046),(1002,206716307161141),(1003,586840704646346584073297084452),(1010,1013416031110463518),(1014,120960574963781),(1022,153937466695687),(1026,14228357173),(1028,59156933651594800467121024524813107222),(1029,1117002668415320073),(1030,126037453485803870320500804),(1032,136905708200149),(1033,1860038328989499447),(1034,16711868629),(1035,990910679573143685),(1036,12617998517),(1037,107598678045244541303857188),(1039,105564458500160),(1041,1116972980930379896),(1043,9261373529272213880982),(1049,138549740380200),(1050,92369446412328),(1058,9150409306713055330424),(1064,9335092953769517047965),(1070,138555109081153),(1074,123155772080213),(1077,86871888273438),(1081,1107986125795115158),(1083,212949263467218831024366600196),(1085,12618036868861838114889),(1086,12618104422856248696854),(1087,3416421),(1088,1540284404713701407),(1089,3383639),(1090,26297162171447533185196040),(1092,886458764233247921232484286486),(1093,136350716665896),(1094,120960977666261),(1095,35666780058375670506635281),(1096,609136019684333936175377432744),(1098,1139540462862532821),(1100,972894631594893445),(1101,76473782331960244063977631),(1102,1860038328989442086),(1103,139104798736604),(1104,1135030814108516382),(1105,1134975282261262366),(1106,13208400242012121243718),(1107,13208945173718607781929),(1108,1116958684728524830),(1109,9150598493085333971064),(1110,3416405),(1111,968378385771675798),(1112,1396163717401862197),(1113,16577429685),(1114,1139548159779528892),(1115,139103590645948),(1116,139104060145843),(1117,16711876823),(1118,972887478728573000),(1119,16711876791),(1120,138555109081185),(1121,12617949331),(1122,106115624304809),(1123,1139548159443738805),(1124,123709823836373),(1125,1139534415280120004),(1127,1139529467276443805),(1128,139102986543292),(1129,139101979771037),(1131,11437445230550093045801),(1132,855784546259771542),(1133,3383655),(1134,9335065933273479381197),(1135,123158188204128),(1136,1139548159779184797),(1137,131407076188334),(1138,968374537145335958),(1139,139100503318685),(1140,1062963875161702575),(1141,32039855016569795229794310),(1142,11363716799950899028004),(1143,12282405028),(1144,153934379532305),(1146,74961665934850811890278533),(1147,9335160511064878760114),(1148,13134536697924198768681),(1149,8412616123095850721344),(1151,139100368904339),(1152,31133308234815862091456550),(1153,12544240884268099321929),(1154,12080873557),(1156,1477220814650114089),(1157,8412616116498780954676),(1158,103366375415972),(1159,1013426477343604764),(1160,103366241140905),(1161,139105000005852),(1162,109961632456776),(1163,8523220018653901873302),(1164,105565196656692),(1165,22078996488),(1166,11437445230550092947487),(1167,92368641007625),(1168,9334903780586948034588),(1169,105564391350312),(1170,292764214899236872),(1171,3800466176181677662239),(1172,26297162157928486757777430),(1173,138551351017569),(1175,138552692973652),(1176,10920927384338228887560),(1177,138549739921448),(1178,423386198426509320),(1179,1107986125592780823),(1180,2941225),(1181,9076811516241478590614),(1182,12101519022649973981192),(1183,360328106927636488),(1184,484613270905322758684430533232766210187305),(1185,1117016415599001685),(1186,1333105625097642022),(1188,1540287703248609311),(1189,1117016410699767872),(1190,4058747620859629395990),(1191,100066027806774),(1192,206716306645045),(1193,16711950551),(1194,12617965749),(1195,8302003217603390636168),(1196,136905708282069),(1197,117658348609669),(1198,74357239914028594649227462),(1199,123709488275652),(1200,9076811514592278274246),(1201,972895730301067411),(1202,9150553435095270719608),(1203,109960826789897),(1204,869298644079460476),(1205,14161453220),(1206,74356280534697629862477956),(1207,869294790083797015),(1208,136903425425480),(1209,1135024764445753439),(1210,16711999704),(1211,139102986404021),(1212,93696104843578564000686087),(1213,7221164288196992549327560182767657),(1214,13135149197371340767300),(1215,126456051982423),(1216,36574359938844929735073814),(1217,15033958525),(1218,103366240837765),(1219,138552693170293),(1220,139105000005820),(1221,138552827387990),(1222,138552693170260),(1223,138003474981060),(1224,138551887863880),(1225,138553766912100),(1226,138553901129830),(1227,138550679904310),(1228,1067447680156934276),(1230,10920936392637465042952),(1231,125906229543045),(1232,1040435979809603759),(1233,1139536614974324900),(1234,13208413748962578186278),(1235,13208332683068834390054),(1236,74357424264358147099312296),(1237,16912769145),(1238,1139534415280120018),(1239,138550545686580),(1240,33249260510085932839911446),(1241,1135011022027219100),(1242,1116998820997038176),(1244,9298185943824139460677),(1245,129754184147025),(1246,123156577591336),(1247,108313439436965),(1248,1026920232789540996),(1249,9076770979996407218326),(1250,139104932864213),(1251,11437481277489053745174),(1252,1139547607807819828),(1254,123158792011872),(1255,136901277843508),(1257,1026932878649893029),(1258,136901278089268),(1259,31133566520765789206003734),(1260,108203214751036998244818985),(1261,139104060407987),(1262,1013419880273485833),(1263,1026944423051427870),(1264,981897982156210240),(1265,2542568099300901199494519804879232591740412044),(1266,12101519022650443767849),(1267,1071986468653228208),(1268,123152013983816),(1269,153936527171606),(1270,11437512784544503578655),(1271,139104798384309),(1272,1026944423051427868),(1273,9150553421901131186296),(1274,9335083931727190958242),(1275,105563585945664),(1276,8621046651157975999391358970568708),(1277,1130507972356915350),(1278,1121514515990216744),(1279,99441085454282028476964932),(1280,9298127387684947132540),(1281,8449622216635707965641),(1282,11474406295234796896294),(1283,544994935452770340),(1284,869298644079050780),(1285,139101174423733),(1286,69520245214845237038596230),(1287,136349911810101),(1289,1139531664957284516),(1290,1783493629475127345),(1291,120960709206212),(1292,1477224663142154281),(1293,108312969494662),(1294,136904298897591),(1295,1139540463198052540),(1296,968378385771700374),(1297,8043649713130565755026),(1298,197370458325108),(1300,12064648055249806393410),(1302,981902380337037398),(1303,869298094457880751),(1304,7969961829224622252167),(1306,9335169515514481582200),(1308,16644571233),(1309,13208364209366676987945),(1310,8302025743849005637833),(1312,74357719596934553157623974),(1314,287233222680611878381157646344),(1315,106115154485405),(1316,3088695),(1318,9187586557375355191496),(1319,108314513285254),(1325,226507516461172),(1327,1013431976714756297),(1332,1139540462862344349),(1333,1139548159443738781),(1337,1396180759362314271),(1338,118761551708365),(1341,1616832403098599465),(1342,9076798002144061571207),(1344,292182261315754679271159971862),(1346,153936527015953),(1347,1139528917520589001),(1348,1130525566757953671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676430,get4 s2676430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c47881170e01 0x275405e81670b32 0xe5c0c28a188153 0x45c3df87770e02) (w 0x134c27489d50562 0x21c3a180a90f6e 0xdc3cd87c708da 0x60a01bc0a709ba)) (q (w 0x21e108801f0d02 0x1fe2054c5d30fed 0x24043f741698ba6 0x5a40b385d308da) (w 0x248c05384d309d2 0x249c3f74185806e 0x16e210bc5d30e8e 0x27ec10789db0fae))) (q (q (w 0x24c2127c56704a6 0x1c8a129c9a71272 0x2ac1f5448b813a 0x117c13f82b7049e) (w 0x17412981610916 0x11b43b687ef060e 0x160c27482170ba6 0x85e2538143014e)) (q (w 0x248c10b84dd0151 0xdc05381850872 0x2a426981688153 0xdc48c8037014e) (w 0x2a622f8a6a806f 0xda0b4c91b065d 0x281201bc0a709d6 0x61649482410a7a)))) (q (q (q (w 0x85e06e82bf0929 0x61634a85410309 0x1642127c48d1475 0x278c09342b793de) (w 0x226c1ca850b0a4e 0x8d42a781c30b6e 0x9f410282cb045e 0x70e14286510ebe)) (q (w 0x174c13ec3bf09ba 0x13ac01b80a70926 0x15344a04037814e 0x21fc37385f70dd6) (w 0xb7c33a40a78dbe 0xafe2a6850107b6 0x29c13385b90b7a 0x16d2053c6df10fe))) (q (q (w 0x60c2a6853f0f62 0x50c43f84530dd6 0x287c15f85b8865f 0x21fc229832f04ce) (w 0x15d4053858e857f 0x29e01b88570f56 0x117c197c09d0e5d 0x1f1442f87bd014e)) (q (w 0x48423740a7806e 0x1b7c2fb82be877f 0xcdc21cc58f0dce 0x11be2ba87bd0242) (w 0x11bc245c121141d 0x1d244ee43bf877e 0x2dc1f380dd0766 0x1b9c305874308f6))))) (q (q (q (q (w 0x15d42c786dd1106 0x1f3c3cd87bd0236 0x1f12053c0a7077e 0x11be39783bf813a) (w 0x1c6a246c5070bfe 0x14ac28f84f9013a 0x23a226cc2c90742 0x9e613c84f9040a)) (q (w 0xe8413c84d90ec9 0x15342d083db0ef2 0x12342298a1f0b6a 0xdc05385070bfe) (w 0xdc46f885e814f 0x10e43fb448d814e 0x29c2e884398f3e 0x65c3de856f091a))) (q (q (w 0x18e415f44d9814e 0x283c3e742bf8ace 0x7d408f87128a2f 0x4543ad82a10582) (w 0x99c15f864f0a2e 0x29c3ff87cf0f66 0x14742784517891a 0x1740cc81eb0a56)) (q (w 0x283a294c7b3106e 0x145c43342918522 0x10e43dc44d989b2 0x1e1221cc7bd0ba2) (w 0x1d2428bc83700ba 0x27439c81150eb6 0x219c15f87b30c0a 0x153421c87b30f9e)))) (q (q (q (w 0x29c26c85b90aea 0x242215fc48d08a6 0x1b9433683db05be 0x1fbc2ae83070b1e) (w 0x17443dc879f0ff2 0x244c2a68a030996 0x193446b443988a6 0x92c15087e70582)) (q (w 0x7ac0ed81dd0eb6 0x147c1d0852b022a 0xa4c1ed81b10ef2 0x1f3c3d9879504ce) (w 0x1f3c43682910ffe 0x15342d185a10872 0x132c4ed85750a8a 0xafc2838913116e))) (q (q (w 0x29e053848d08a6 0x1a220edc167134d 0x1eac42c84c10b7e 0x135441641dd8fbe) (w 0x77405e80dd00ba 0x182c46d8a0b0fbe 0x1eac2c786e70dba 0x1fd442b85590ade)) (q (w 0xdc42f80a70ba2 0x2164183816883bb 0x14ac05e84cb071e 0x6c4517851f0fbe) (w 0x17411981590f06 0x153c2d0845d01e6 0x26244fa82d5116e 0x12b43c1828513d2)))))) (q (q (q (q (q (w 0x1eac0ee88df0a0e 0x5a6053803710be 0x31423d82a90e1d 0x8ce229831283bb) (w 0x54148c11b0e95 0x29a15fc0110016 0x43a119c1690466 0x1fba21cc07f090a)) (q (w 0x1b9c305874913d6 0x170c404448d8b1e 0x8c41f385010276 0x15342a983b30b6a) (w 0x1b9c3238453091a 0x1b7444186df10fe 0x156405e856f0b1e 0x1e7c05387d30ba2))) (q (q (w 0x16d2246c1690ba2 0x13242a584a512fa 0x1fe40be851d0b0e 0x1fbc48483070606) (w 0x26b41ed840705be 0x1fc3a3417d88a6 0x119c23d8303071a 0x10e21f4c3e707d2)) (q (w 0x2ac05b8747056a 0x27841d0851f07d2 0xf1404985b50a12 0x1db4229854d0766) (w 0x19b4246817d0356 0x1b74372887f1106 0xca42ac858f0dbe 0x17443cf876d0fee)))) (q (q (q (w 0x114c32b875f0ade 0x5f611980a702d2 0x14fc10a818b0ee5 0x75423c84750582) (w 0x17d44098653047e 0x1814301860910fe 0x20dc02e80dd092a 0xa7405e8821080e)) (q (w 0x1c644e9823087d3 0x225446585530a12 0x21223ac453135a 0x1860ff806100ee) (w 0x25dc13383e908e9 0x72c43387b30fce 0x114c32b87950652 0x18b203bc7ff0aea))) (q (q (w 0x4043c481a901c2 0x181c30988830c4e 0xa8405b85170c06 0x174438882108f6) (w 0xa6417643e9906e 0x1c4c0fa82c10b86 0x189c32981190352 0x180c30386091106)) (q (w 0x174438882101ba 0x62c29886c88533 0x7c42df82c110f6 0x236c0d489a70b3e) (w 0x1954314887f1106 0x242433786670cca 0x245c2f5886d060e 0xa6405580b10176))))) (q (q (q (q (w 0x8d413383e90eb6 0x208417e80190052 0x8643ff81cb10e2 0x20dc02e886705be) (w 0x189c29440b18f66 0x145c1f48607028a 0x2ee43387b30396 0x1d6c422891709e1)) (q (w 0x14241d482f70176 0x26b41ed84070162 0x1e54194875f0e72 0x1ffc2ba84530cae) (w 0x8cc0be80770432 0x212058c0a702d2 0xe2c0f5804d06e2 0xb043c288cb024a))) (q (q (w 0x195430584070cb2 0xf9c04d869707d2 0x1d6c23d82a1016e 0xe8439c87ff08a6) (w 0x33c26d83248177 0x1fc32c8439071a 0xf7c05d88ab056a 0x15d40e588670f66)) (q (w 0xecc11980770432 0x99c0d5875f0126 0x1bf428f83a10b72 0xf142a685b50a12) (w 0x5f43ca83290162 0x29c0b484530cae 0x51417284b280ef 0xf6c4df82308127)))) (q (q (q (w 0x141c4ed86570a9a 0x114c05380771226 0x13e420b407782d2 0x1534054832e814f) (w 0xc4c3e283df085a 0xf9449b89a68163 0x2ee183888311b6 0x33e01b845f08dd)) (q (w 0x1d4c28181dd0fbd 0x33c1428797118a 0x15643c180770162 0x237c01b885f10ae) (w 0x3ca058c03710be 0x2c2067c44d08ba 0x162a058c07709c2 0x1294111855509ae))) (q (q (w 0xb7c17e84af000e 0xf142da850107b6 0x6ac229834b0b42 0x14241d4852a82d3) (w 0x8242768169057e 0x168429285b482d3 0x80c018417d88a6 0xd8445880970546)) (q (w 0x5240a383db05be 0x16d4133854d0452 0x5f415f8509143e 0x191c2fb887f02d2) (w 0x8444a886e70dbe 0x29c0e583df03ba 0x8dc00087bd08a6 0x51e0ee87e48063))))))) (q (q (q (q (q (q (w 0x51c0ee803113bd 0x8e438240318f7a 0x114c15e809d0e42 0x256c033815e8293) (w 0xe4c0b988d909da 0x694104811b0246 0xc40a487b680cf 0xf7c22980a700ce)) (q (w 0x772018c0770162 0x192428782bf0ab2 0x287c51785a10a12 0x8240188285118e) (w 0x1dc0588453014e 0x1d3412b87568063 0x7a41f3807f0a7a 0xa5c2e185c102c2))) (q (q (w 0x220c46d88b10482 0x1b9c36e80bd0c8e 0x51c0ee89510422 0x82426b84ed0ade) (w 0x51e22980a70a3e 0x1b7444189490795 0x1edc3ec87e30faa 0xf7c3de8067028e)) (q (w 0x13b426b856f006e 0xc41898453014e 0xc6058807708a6 0x19e0ee811b0e7d) (w 0x151c27683090b69 0x2422982710a8a 0x51c0338768828f 0xc41ef87870ab2)))) (q (q (q (w 0xdfa018c0b100ee 0x122c3e7406788f6 0x2c422980310626 0x3bc00386c28063) (w 0x129c0b8824081df 0xf6c16f84af0a7e 0x37404d80950326 0x1b9c3058647017a)) (q (w 0x1b7444186df10fe 0x51e2ac856f0b1e 0x1d1c0a4c949103d 0x3ec149415f88fe) (w 0x142c0af842704c6 0x16841e285b50b72 0x1f5436e888308a6 0x3ee2b787ef0f72))) (q (q (w 0x135c289859f0ff1 0x16d42d187370a56 0x3ec4f085090752 0x1fbc3ea86dd11b6) (w 0x1fdc3b6856f08a6 0x114c44640fb8f72 0x57c0a589e082bf 0x3ee22980fb080e)) (q (w 0x7743e983690d85 0x1a720afc7f70ab2 0x1f4c1b482b509fe 0x11fc21380ed028e) (w 0x16d4280815f0e8e 0x6241a585a1078a 0x72c3af87230fd6 0x114c32b876d0652))))) (q (q (q (q (w 0x28942cf40ed8fee 0x14ac26b85130ff2 0x3b44f085090752 0x1fdc2ac856f0fde) (w 0x195c3b6832903f2 0x1744276845301f6 0xe34021832481db 0x1b7444181488087)) (q (w 0x148207dc56f0faa 0x1fbc3dc80fb013a 0x38c06f879281f7 0x40417282e1006a) (w 0x21fc2e084af0206 0x1a3c4eb89b10c32 0x11ec4a480b70d2e 0x163a06fc307094e))) (q (q (w 0xa5c15a87d306ae 0xe34192817503d2 0x37c3a3848500fe 0x140426b87f9060e) (w 0x1c8c0fc851f0a56 0x3ec3af86570652 0x15bc22983df0fde 0x1fec3b683a106ee)) (q (w 0x17443fb85590fd6 0x16ea076c4ed01da 0x3ee1ef8491093a 0x2ac05e89fb0fcd) (w 0xc1c0f381e31362 0x135c4368523094e 0x168c39b852b0a26 0x22ac28483a90b6a)))) (q (q (q (w 0x1e54229846701f6 0x21b2080c83710ce 0x1641f5830709ae 0x27439c811f0e26) (w 0xa4a0a3c47b016e 0x16d42dc82630a16 0x114c2d083c5084e 0x6fc26b85228293)) (q (w 0x16d421185a30362 0x1bf428483a9143e 0x4543ca84530292 0x1f3c08081470eb6) (w 0xc1c4d84101906e 0x3ee07d80b08293 0x26c405e828d0fcd 0x144c43684a7060e))) (q (q (w 0xea450f852b09ae 0x119c07d88ab0a12 0xca40fc883710ce 0x3b408086570f2a) (w 0x1dc05884530062 0xf14077842681f7 0x522077c6fd0b42 0x135c289886d094e)) (q (w 0x3bc28483a90a56 0x219c3ad847b016e 0x7e40d5875f106e 0x114c32b87950652) (w 0x2f414e849481df 0x1640b081730fce 0x41c084871303d2 0x7e441b81078232)))))) (q (q (q (q (q (w 0x149432b87950652 0x16841e284270b6a 0x1fb4196410988a6 0x95c02c86bf0cda) (w 0x21b438984a7060e 0x135c2a685130232 0x14241d485b50a56 0x3ec07781090dfa)) (q (w 0x40432b832903f2 0x219c3ca8453106e 0x1dc05880ed0ffe 0x3be03b84ed0062) (w 0xc1c43d85bf1149 0x1d6c08a8a0e81f7 0x3b441b87cf028e 0x40603b80b10062))) (q (q (w 0xd403a836702dd 0x1af404180eb0206 0x1a4c09286470c32 0x25244eb85330d2e) (w 0x1d6c15080b701be 0x20840c48467090a 0x1ffc39c837710e2 0x21b418384a703a2)) (q (w 0x1f4021403589ae 0x1bb2021c351068e 0x3741f586030b7e 0xad43f380bd00eb) (w 0xe3419280490872 0x49402c807f020e 0xc1c01a80430e26 0x14ac26b850110da)))) (q (q (q (w 0xca40e581f90a3e 0x20dc080875f0cae 0x219c3ca845307be 0xc403b80ed0ffe) (w 0x13b405880ef0742 0xc603b84e100ee 0x59c01ac0bd0309 0x59c18380348087)) (q (w 0x101c1d284a28093 0x31c060814080ef 0x59c02986c10d0a 0x159c2ba821103b6) (w 0x1f6144832e80a7 0x7f40d283930596 0x532041c783014e 0x1f1404187df00a6))) (q (q (w 0x203c2d387ab0386 0x13ac15e885710b6 0x169c2ee86f70c96 0xaf401b80310b1a) (w 0x20e51180fc80a7 0x14e01b80531059 0x2c640986030f09 0x85c060c1670299)) (q (w 0xc43d580bd00ba 0x14c27580370fea 0x14e01b882d0062 0x236c0c1854101f5) (w 0x1ad435685f71106 0x16d42dc897b04ce 0x129c2b38575006e 0x167c0f589ba818f))))) (q (q (q (q (w 0x199c35c81991432 0x99c2d786eb0c46 0x1534183814300ba 0x14043f6828a81bf) (w 0x31c2a680df0b7a 0x159c02e84a7060e 0x1eac41687c5029a 0xdc018885709d6)) (q (w 0x2ac1838074818f 0xca4269868d10b2 0x1eac02e80c70cae 0x14c3ef84eb0b06) (w 0xdc41687830062 0x2f4060849480a7 0xdc02e8031053a 0x13ac13e83be8183))) (q (q (w 0x1eaa063c0370062 0xdc01880c109d6 0x8bc2d885548183 0x86426983d30956) (w 0x160c04e87c5117e 0xc406380c10fbe 0x14c01b845f0e5e 0xc201bc037105a)) (q (w 0x10a01bc03709ba 0x13a401b40438af2 0x148c29540378062 0xc44e2803680a7) (w 0x1b042fb80868063 0x1f6c42087c103b6 0x15142c1857f13de 0xa7c3d38847107e)))) (q (q (q (w 0xf7c52640378062 0x20f42e78037108e 0x14dc14f80311052 0x13ac14f8031107a) (w 0xa7c41e85cf108e 0x46c3a740378062 0xdc060c1dd010f 0xc414f88470ede)) (q (w 0x37e04e890e818f 0x1f02075c29f0062 0x1f6c07580ed9416 0xc414f8037018e) (w 0x30614f80c0818f 0x31c077c5d10fe1 0x31e018829f108e 0x3ee1ab85c10dd9))) (q (q (w 0x2102080c57d0091 0x4043d3410789a6 0x2c2084c29f0062 0x195c19440b188f6) (w 0x20a408481068283 0x426018829f018e 0x1d3a0a3c47b1269 0x1cac1838147022a)) (q (w 0x1e9c0a4c05d013a 0xa7c0188829006e 0xa7c01880c7020e 0x1a340558074806f) (w 0x21044aa830709f6 0x17401b87c109a6 0x1e9c08487db0b06 0xa7c01888290ef6)))))))) (q (q (q (q (q (q (q (w 0xde06384eb018e 0x173c423807589ba 0x31e14f8031107a 0x1e9c414856f0091) (w 0x3b2024c031053e 0x210402487db013a 0x141c105872b0996 0xc442380c7006e)) (q (w 0xc442380ef053e 0xda024c075053e 0x84a01bc04909c2 0x20f2024c62902ce) (w 0x1d614f80310b9e 0xc9c03a8971108d 0x1d6018829f006e 0x306018876f0182))) (q (q (w 0x304063c4e9108d 0x306018829f006e 0x1f6c07680eb00e9 0x137c018829f0182) (w 0xa7c01880ef006e 0xa7c0188037018e 0xb4416983e28063 0x1d61748920806f)) (q (w 0x30a060c6510ec9 0x242205fc789017e 0xec43cf40c3860e 0x101c229814a818f) (w 0x3b639e826a81d7 0xf92077c3bd0cb9 0x1b72084c6ed0b8a 0x6ac0a040fb81f6)))) (q (q (q (w 0xbe425e414b835e 0xfec1f7414d82b6 0x58c0de415f8786 0x5a626f883882c7) (w 0x15dc539416f90d2 0x112429385b482eb 0x5f622484a30b42 0x20ea0c1c5d10fe5)) (q (w 0x2743e041858062 0x4dc09c85548317 0x142c14385bc8327 0x1f0414f87c28357) (w 0x6fe04e872c837b 0x16441441c38f86 0xc5c1f741d18e12 0x282c06f87c083b7))) (q (q (w 0x4840ce81c281bf 0x37e505803101be 0x70e3bf819d0ef5 0x12aa0c5c18b0e55) (w 0x7761f78555098e 0x24120f1c2e30c69 0x37e06f81211416 0x1cb20f3c3870a55)) (q (w 0x76a0f8c121013e 0x1b120edc4810802 0xc8a109ca2d053e 0x5f210bc3810022) (w 0x5d4148417d88fa 0x35a111c0df0d9a 0x151445a42298906 0x37c24180d707ea))))) (q (q (q (q (w 0x46c06b4233850a 0x1b6411983f10473 0x88e06f84010446 0x156c11185f514b5) (w 0x187436286cd0aee 0x88e06f840102fa 0x16041f7822907e9 0xb5c1a782230dfa)) (q (w 0x10040be846901be 0xce426f83008447 0x120422982338eea 0x88c0238011147a) (w 0x88e200817d08d2 0x3c1ac823907ed 0x4424082328473 0x88c1e182db008e))) (q (q (w 0x5f406f823908d2 0x24140c540478802 0xce41b6818b850a 0x4841d28a870082) (w 0x209a020c31b0802 0x14242da82238a8a 0x10418d840108ae 0x284c05286d88083)) (q (w 0x1041a486990266 0x1060238457150e 0x10040be80150016 0x8ce00280d6808f) (w 0x37211cc0311181 0xc3c01a42578036 0x4f201ac57d02da 0x154c53a413d84e6)))) (q (q (q (w 0x15242a983ee82db 0xb6416d83ee84c7 0x9c62e6869c84d7 0x1f6a139c5d10d39) (w 0x66213ec7dd053e 0x16e0fa805b0b36 0x412143c21f0409 0x4161ef83270926)) (q (w 0xa3606e80ab0941 0x236c05d85bf0b3d 0x1f0410c828d0c06 0xc1c0a3874f0292) (w 0x160c02e84d31082 0x2ee082883d107e 0x2ee05d84eb0f4d 0x67a082c4c31221))) (q (q (w 0xc43e141498412 0x1db40208798833f 0x173c2e885c90f06 0x642146c0090026) (w 0x18a409f86d30372 0x64636f887f0dce 0x8f4019808d10ed 0x5ac0e9899d0476)) (q (w 0x18a432381670ae2 0x2400982708067 0x24139408d801e 0x1a720b5c013001e) (w 0x3c00480130bae 0x4e409989a283a7 0x1d9414280c08273 0xa462e7882284e3)))))) (q (q (q (q (q (w 0xcf40c983510b49 0xa4e1e181af0b02 0x2942f986610ec9 0xc42099c133026e) (w 0xa663c787711452 0x84431b89f90c75 0xa4c23e85a4856b 0x16041e18193035e)) (q (w 0x6be34d87648327 0xd62149c4551191 0x1a7a15fc451088e 0x130c11742c18b92) (w 0x120453e42d38432 0xba623e8a7c85cb 0xbb63ff803110b9 0x662184c03110f1))) (q (q (w 0xa41ee430f886e 0xf4410f81b08623 0xe1c1c483f0843f 0xc9602e83628637) (w 0xca62c2831d12b9 0x25c050826d02c5 0x17dc12088ed027a 0x25e10885570c8e)) (q (w 0xe6a09ec37b0cb5 0x22fc3f4426d88fa 0x11a418b800a867b 0xd8e2e687b886c3) (w 0x1efa1b3c0310fa1 0x134c27487c909ea 0xfc42fa867686db 0x1f021b8c3030c42)))) (q (q (q (w 0x1f0c2c089051022 0x11cc3a1437b86ce 0x16f421484990226 0x21fc35381e30a02) (w 0xe5c0db86670cd6 0x1ee403a811d0e02 0x134c3e4837b01ea 0x242c3e884eb0f36)) (q (w 0x1f042b289cf064e 0x1f1c1b387c307fe 0x13120dbc5d309ba 0x16421bdc4a714f6) (w 0xd9c3e18581036e 0xf3c4a981bc836f 0x6f60db87c50fa2 0x1f140de89c50f81))) (q (q (w 0x24720dbc7d1036e 0x10f41b641bd849e 0x4844ac871f0f82 0x1efc08087b70b06) (w 0x1374274879b0f8e 0x1f0c3e481b709d6 0x67c4d7424f92a6 0x93e269824e833f)) (q (w 0x93c3e285cb036d 0xa1c165424f8f9e 0xd9e0c684b2850f 0xdb60fe84f913e9) (w 0x1a82127c24f06c5 0x26b44d740398072 0x6dc2c6824e86c7 0xdfe33d87ce849f))))) (q (q (q (q (w 0xf0c1b1838b849e 0xdfa1b1c24f0f9e 0xd8e1b183ff07f6 0x2b605680b30bc9) (w 0x2ce222833f0881 0x23da19fc5c91045 0x3540bf437f8792 0xe6e0ac844a82ff)) (q (w 0xef6423829f10a5 0xefe22384510b2d 0x1bf21e2c7a10cc5 0x33a1f1c44708a2) (w 0xa043c040cf88a6 0x1de228807687d3 0xba2103c57d040d 0x15f44bc42e98792))) (q (q (w 0x108e2b6858e882f 0x206a0f1c56503c5 0x84401044278aca 0x10b634d88728043) (w 0x260221bc5151299 0x15ec36744398af6 0xde01b80be8883 0x5ea01cc57b0071)) (q (w 0x27c39d40bf8726 0x1724217817b8242 0xe841c64445853e 0x37405c87a08897) (w 0x11a402887a088d3 0x11a61c9824a80a3 0x23b40ca801b0569 0x6e0a18167003a)))) (q (q (q (w 0x15f4345813d07cd 0x1744436413d817a 0x254c018884e856b 0xfbc1d2832288df) (w 0x15141a384a31512 0x12043d143a58a9a 0x1fe423782b488eb 0x1e441b342b58242)) (q (w 0x150429e808b0482 0x17402780bd027a 0x22e01887b4809f 0x1ed209ec97510dd) (w 0x27c173436789d6 0x209443a88691206 0x40409e42e7876a 0x21fc213446f86ce))) (q (q (w 0x58c0d4813f0c46 0x8fc11d853f042a 0x21f41af82e682c7 0x19ac343890313ca) (w 0x19043218645115a 0x28c04c830502c6 0x133443489b9110a 0x40402e83b510de)) (q (w 0x11bc2048849017a 0x124c4128875053a 0x266193857d06ce 0x264051c81510a9) (w 0x11c20b1c4e91072 0x2ac24a41a980ae 0xc0c3ae848307e2 0x26e40b3837b124a))))))) (q (q (q (q (q (q (w 0x25d426e886f10d2 0x15dc201836700ba 0x20e404c8855053a 0x2660b1884909d2) (w 0x21520b1c3c50629 0xb9e1b3810112a6 0x190c02a86bd0041 0x50c00e8241032a)) (q (w 0x189c0508020862b 0x20e2010c6430d7a 0x4f609e82e709d2 0x4f4204817b1091) (w 0x21ba04cc0991002 0x2ac06c848f09b6 0x14504827b04be 0x8bc39d813b000e))) (q (q (w 0x1e6404f88ef1382 0x6dc10c88550b06 0x134c43740d990d2 0x20e40c480d8827b) (w 0x1024424840306ce 0x1d7206cc0990fd2 0x5ee05580b70942 0x1e1438a807b0eb9)) (q (w 0x18540f581f502c2 0x9ec0cc81951002 0x8bc39d813b1412 0x180c310809f11de) (w 0x21bc0bd867d1106 0x6dc10c80d90996 0x2643f485830f32 0xed41b3883900ba)))) (q (q (q (w 0x1024424840310aa 0x1ee2048849014a 0x1ec04cc0990679 0x1ec206809880f7) (w 0x191c46d888880f7 0x212204cc6e70dba 0x3662ad843f05e2 0x137c21f80fb0b1d)) (q (w 0x21e405e85790606 0xd5a07dc85500f6 0x1b7444180bd0212 0x15e421f81098b1e) (w 0x1d720bdc07b10f2 0x75c31741998552 0x4fc1f0823b04b6 0x12cc34481671476))) (q (q (w 0xce427682df0f6a 0x1cec300873d009a 0x209443a865908aa 0x11144248407017a) (w 0x191c01a8869094e 0x236c36f887f0dce 0x15e421f858f0dba 0xeb40bd807b10f2)) (q (w 0x4fe27687b4806b 0x21a401a84670d12 0x3ec26f807b10f2 0x11b40e7403590aa) (w 0x1ed207dc5310a66 0x10fc07d816709ce 0x138421f40fb90c2 0x1ec222887882f7))))) (q (q (q (q (w 0x73e2e78860836f 0x17e20ebc879036e 0x45c38a41eb9366 0x8ee301875d0ed6) (w 0x96e43784d303ad 0x1abc2cc823b1001 0x21841da846d0ba6 0x1ed405e8167036e)) (q (w 0x6dc352423b84b6 0x75c11d87e90b06 0x23920dbc1d709d6 0x14b431e41d78432) (w 0x17343f9423b8a62 0x9ee09087f284b7 0x12b406981211095 0x27c39680a50f86))) (q (q (w 0x73439642e78fe6 0x6242e68855013e 0x2943e180d31096 0x14420e6c2e7095a) (w 0x1e42173c1c906ea 0xbdc1ee433d8ffa 0xd7e30a89a886af 0x1f3a0e4c1c91331)) (q (w 0xe2c35d824f032e 0x1f3c0cf83630f82 0x1643004197849e 0x1b744e3889c833f) (w 0x93e05e86e70c8e 0x8121b1c35906c1 0x16da1b3c2851032 0x173c425427984f2)))) (q (q (q (w 0xe2e261819686eb 0xf1648e8a490845 0x1ea2237c98f0151 0x1804415805709da) (w 0x22dc4268559033e 0x1cb404e8197050a 0x1b44091870b0242 0x1f7408d8751016a)) (q (w 0x7c441d845301be 0xdd64c581f186ea 0xa140cb41838306 0x7360e6883a850b) (w 0x5ea082c7990209 0x1c40f4417b8062 0x2314104810312d2 0x1a5c28985c10c32))) (q (q (w 0x1d744b989491362 0xe4c12480ab0192 0xf7c10c836907d2 0x13b441c83070f32) (w 0x21bc2708869094e 0x4243f440718062 0x20e4183817b00e2 0xc42b7886f09da)) (q (w 0x42608d886080e3 0xc41ef897308da 0x7a621f858e82f7 0x4121b4c4d100e1) (w 0xfa405f417782ee 0xc408240bf8432 0xf412b817087d3 0x20941f2889d040e)))))) (q (q (q (q (q (w 0x220c05e84bf0312 0x182c1f481cb02f6 0x1fa40f486e70dba 0x15bc0bb8369017e) (w 0x110201ec0310f32 0x21bc2b781e9049e 0x1c401880bd02c2 0x41205fc4e1007a)) (q (w 0x1c405f87e902e6 0xcca01ec031007a 0x1c63f4875d0192 0x2fe3f4879905a5) (w 0xd143c883bb0cf9 0x68c13785ed06ca 0x1b74314887f1106 0x163c21b86e70dbe))) (q (q (w 0x21a421f84a7140e 0x4162b7882510ea 0x18040b7c05d02dd 0x1e120b8c4ad0ade) (w 0xf9c34b860b02de 0x1c423d81710a62 0x4ec08284ad133e 0x2ac04a809b0462)) (q (w 0x1cec10c83cf0492 0x1c62b787e9148e 0x11ec38a888f1071 0x2184451812309be) (w 0x14c42b782bd0b9e 0x173c084416f887e 0x4260b780b70eba 0x17406d81690209)))) (q (q (q (w 0x163c3738629032a 0x26c118813b0212 0x291c39d83cf012a 0x21bc03881610ade) (w 0x1fa415782191342 0x2702038c0bf0f6a 0xf7c10c895b09ba 0x20e420588be817f)) (q (w 0x160c10c846d0576 0x267c434807b10c2 0x1a3443780bf0192 0x160c10c82af1342) (w 0x1c43cc82d310f2 0x257c43040718fd2 0x267c11880d30052 0x10b442a82191402))) (q (q (w 0x1fa403888550b12 0x7542c740718f6a 0x180c30485f50dca 0xb1411740bf8ae2) (w 0x2184241893a8193 0x8d40ac80db81a6 0x1e6415982ad0986 0x36441c410587be)) (q (w 0x37436e805d0b1e 0x2d44f680bf0bea 0x34408240d98ae2 0x36614b80d90eba) (w 0xab426181590469 0xf9c3cc89730566 0x1b742c78531087e 0x8fc32285f50d0e))))) (q (q (q (q (w 0x15c406c8855017a 0x41442a40d9852e 0x27b405580bd0eba 0x8d2082c297047e) (w 0x163c21f815b058a 0x1a7c08285f50dba 0x1524107821d01b2 0x1c42b887b50192)) (q (w 0xf6c24f81ce8193 0x163c21f82f907b2 0x21bc26580da81b3 0x2f40b3875d10aa) (w 0x8fc11e89ed0156 0xcb4240829a81b7 0xf6422382df0016 0x1741fd816d07ae))) (q (q (w 0x197c069883910c2 0x4162a9854907be 0x24244b4830308b1 0x226416f8a4f1072) (w 0x111c005849f07b2 0x1c5408b875c8213 0x20e402e8a850f0a 0x42608483d7080e)) (q (w 0x42422882f707b5 0xac11582ca8213 0xbdc036841100c6 0x7ec2a9858d14ea) (w 0xb2a036c21b0f32 0x3a20b4c79903f6 0x3e412c82511102 0xc9c031802b00d2)))) (q (q (q (w 0x20e2031c3d90822 0xcec03189eb05e6 0x63c027860d0cc6 0x180420a85e50bda) (w 0xa0c1158463012a 0x10a40b482671412 0x16344128875079e 0x184431480190436)) (q (w 0x1b7444186df10fe 0x9040b3841701b6 0x23c438a820f0c8e 0x364373860b10c2) (w 0x2f42b885490aa6 0x23d41ed404f90aa 0x1c54036804f07ae 0x59c437810911e2))) (q (q (w 0x215405e824102c2 0x1634434843f020a 0x1b9c3058647041e 0x1a7c06c86e50cda) (w 0x15242a88553043a 0x2bc101404f8ae2 0x267412081b50546 0x21bc02e8167064a)) (q (w 0x72c26f84cb1072 0x13c0ad823512d2 0x1b9c323862901b6 0x87434f801901b2) (w 0x21d42a4820f0aa6 0x34a027c571104a 0x1634430841107be 0x179c2314063893e))))))))) (q (q (q (q (q (q (q (q (w 0x1802034c33906d6 0xc0c034883900ba 0x13bc36e88830d16 0x107c1e98855017a) (w 0x1a62b883b30786 0x12cc25883650679 0x14f4253846a80db 0x2f404a860100da)) (q (w 0xff4203885510c2 0x21fc4418063064e 0x1b9c36f86dd0c16 0x10fc03483d909de) (w 0x267c011802910d2 0x28242b883cf0032 0x8c409d822f0506 0x15c431e4019809e))) (q (q (w 0x22741f08023817a 0x3ec2c786dd1106 0x21bc021c1670086 0x218442a80bd099e) (w 0x1ed425c840705e2 0x4bc11e40638ae2 0x1b8c2c785330a5e 0x188431385f511b6)) (q (w 0x1a62b88167064a 0x9dc2c284210951 0x170c05f40d9845e 0x14c4301888307ce) (w 0x215405e860101ba 0x174034886f01b2 0x27041e380631072 0x4ec2b880190d3e)))) (q (q (q (w 0x1c4064804f0462 0x12ec1ed40198f6a 0x8c44cf869f078e 0x1ed403880c9009e) (w 0x2f442a40638032 0x27040148a170c02 0x8c42b88063087e 0x1ed403880c9009e)) (q (w 0x220c01140638032 0x267c43484ef0dba 0xecc1e3885505b6 0x1bbc43083db142e) (w 0x18c02e88390e32 0x13c0e082310f32 0x643da80710192 0xba417280108033))) (q (q (w 0x15c09187148047 0x1426f89c0809f 0x4ec11840638a92 0x21bc031883900d2) (w 0x1c43da85490b0a 0x29d401140638032 0xf0c00c83fb00c6 0x220c11d4063839e)) (q (w 0x1744f586010c06 0x10a034c0bd0ae2 0x1a441c80bd0ae2 0x634036404390c2) (w 0x11ac107853d0482 0x182c43f88831382 0x1b7402a80950c8e 0x13bc30086e70dbe))))) (q (q (q (q (w 0x21bc2678869087e 0x218403488390086 0x10e05e85710f6a 0x1b9c305804f01b9) (w 0x21bc267886909de 0x10c05e87b5006a 0x64002806310aa 0x2fa01ac3cf00e2)) (q (w 0x17445087850552 0xf3c02180351072 0x2f400c80050f6a 0x66038806310aa) (w 0x6439d8121039d 0x854151825c8033 0x40409e40358b3a 0x6443c87b51072))) (q (q (w 0x6443c84e900e2 0x10e00c88790146 0xd5a027c0311055 0x34c3d2405588a2) (w 0x103c1ef84eb09ba 0x6dc4244063905a 0x15c319406990aa 0x28e0b3831480db)) (q (w 0x6e4153825500d9 0x8400d819509e6 0x50c00f8673003a 0x235a00dc1670ae6) (w 0x180c3b5401d8042 0x8623680bd0b32 0x20bc00dc5670035 0x1b626984dd1062)))) (q (q (q (w 0x1dca064c1df030d 0x21fc44181810efa 0x180c18681ef0c72 0x23c429a830f0c0a) (w 0x1d343838967016e 0x158c4018113023a 0x3660a184a70af2 0x20bc06c809d0e51)) (q (w 0x20b4415883109ba 0x1e94204881509a6 0x1f6206cc36f09d6 0x1e9415e88bf00da) (w 0x13a036c0d909d6 0x1b441c836f102a 0x1b6269884e809f 0x13a06cc5cb1095))) (q (q (w 0xc4358404f89d2 0x20b206dc409105a 0x1d340d9811b0042 0x17a44ee882c8043) (w 0x59c41c80210b96 0x1f6427587a5056e 0x862698831117e 0x20a420781211229)) (q (w 0x13a41ef802101b6 0x18a010c04f032e 0x20ac45e8953102a 0x65c01084e90b1a) (w 0x15ec0514021809e 0x50c04b404f8422 0x293c1e640638ae2 0x9240f5821e812f)))))) (q (q (q (q (q (w 0x28e1c985891442 0x26cc14a82611351 0x3a6143889081b7 0xbbc026856b0c01) (w 0x120423e83ed0016 0x48405180ab0802 0x1442051c0df0012 0x86406d40f986e6)) (q (w 0xb2429584d506be 0x119206dc3ad01be 0xd4424086e902be 0x3ee29188e3068e) (w 0x41618b84810719 0x128c123842103b9 0x2c1e4847d04da 0x3ec295850d020a))) (q (q (w 0xaac1c982af0102 0x140748123058e 0x24090811b0b12 0x13b41d684d501be) (w 0x3ec29540818802 0xe4c15782c3038e 0x4262c483ad01be 0x14ac06d81a501f5)) (q (w 0x36e2c483ad01be 0x71c07c80a314bd 0x36a051c0df087e 0x36e09081090592) (w 0x3a406d84df0145 0x13b426a80090b12 0x42426f80808147 0x135400481210146)))) (q (q (q (w 0x28e2e480688103 0x28a06dc0df0102 0x46c24840a381be 0xd2c06d807780ee) (w 0x205a06dc081068e 0x3e6203800b088e 0x1d7207dc2c71419 0x71401541098b92)) (q (w 0x137c19a82e70a22 0x46c4ad80fb0a56 0x37c00283ad070e 0xbcc07c84d509da) (w 0x182c3c281088057 0x15ac026858f0dce 0x46c06f843f0306 0xbcc015833909be))) (q (q (w 0x36c05183ad080e 0x17242a1402b8102 0x1c404e8196809b 0x8dc2e4873b09da) (w 0x1c6051812101be 0xc5c055826d06b1 0x19436d895711e2 0x108c373860b0246)) (q (w 0x4c00787610f16 0x37c21f84010b12 0x9b41b040818602 0x162420080cd12c6) (w 0xba41fb801081b7 0x3e62c4840101aa 0x3e406f80db0581 0xafc23e8a5e81f3))))) (q (q (q (q (w 0x3ee1e181db06b2 0x137c27684d50101 0x1c42c480f901f6 0x37c4d540718056) (w 0x154c06a88ae8103 0x14a07cc4011462 0xe4c15782050a1a 0xeb407c80538556)) (q (w 0xd1c02940f9868e 0xd2411080cd049a 0x16241d684bf01f2 0x13544ca40538102) (w 0x28a029c05301be 0xd1c1a5805300ee 0x2642015c02b00e2 0x65a015c02b01be))) (q (q (w 0x110c0414053872a 0x1534212826507b6 0xf400c407181fa 0x1c9200cc85500d2) (w 0x282c015803d8b9e 0xc40f84069832e 0x206018884a80ef 0x5f2041c0311099)) (q (w 0x1ec43040a38806 0x2ee05d882881f3 0x3ee395829f0e59 0x268207ec0a50fe1) (w 0x172c3ae4109855e 0x4f60698196825f 0x3e20adc03110c1 0x2ec41d415f8b9a)))) (q (q (q (w 0x16e150805a8177 0x14420b4c5cd00f5 0x25c0cb416d838e 0x1e9417187a6812f) (w 0x5c619589f682df 0x25aa069c0d30f51 0x212a0bbc3d70622 0x73442640d381a6)) (q (w 0x6060e880dc82f7 0x25820c3c0210fdd 0x11f42cb418d8b02 0x68e04f87a6831f) (w 0x1ed401888150f51 0x39421489fe834b 0x4740cb86ff0626 0x68c38e8289014a))) (q (q (w 0xc9c0d287a702de 0x1eb43da87ab0042 0xfaa072c7ab0b96 0x11ec0628123123e) (w 0x1e741d887a9060e 0x134c3d78a1d102a 0x20d2062c0e50042 0x3143d380e50242)) (q (w 0x3963bc83d4818b 0x5be2c083c303b5 0x68e0ac82810459 0x22a0d2c22f032d) (w 0x3143d987a90b92 0x1e9c07588328117 0x48406287b3106a 0x6cc0c786588367))))))) (q (q (q (q (q (q (w 0x48441a87a7077e 0x114c419418f8116 0x3143d988350f4e 0x22c0c781210dd2) (w 0x189405281968117 0x11d42cb418f906a 0x28e0518403031e 0x27f4051845b1069)) (q (w 0x28e062879f1266 0x1e7c3d480311265 0x2372051c0a3018a 0x28c445418f8752) (w 0xaa405f8a848367 0x31c37f81b5816a 0x22c3ce87a50246 0x1e7c2e487b501be))) (q (q (w 0x22e05187b30366 0x26f2051c0510689 0x31449140c78116 0x22c3d580c70f66) (w 0x31610e81968117 0x65a063c157032d 0x8b40cb415182a2 0x6ce118819682af)) (q (w 0x65a0dcc281032d 0x54c0cb41c5846a 0x71e10c819682a7 0x65a0e6c21b032d) (w 0x5640cb415582aa 0x73e147819682b3 0x65a0e8c8e7032d 0x23bc0cb41d5921a)))) (q (q (q (w 0x77e4c2819683bb 0x65a0e0c1c1032d 0x97c0cb41e989f6 0x7be4aa819683d7) (w 0x65a0f8c80d032d 0x282c0cb41fb8de2 0x81e31281968407 0x65a10cc4b9032d)) (q (w 0x23840cb421b9426 0x87e4638196843b 0x65a110c99f032d 0x195c0cb422b9166) (w 0x8be1dc8196845b 0x65a118c75f032d 0x1f340cb4235854a 0x90646181968477))) (q (q (w 0x65a123c4fd032d 0x23fc0cb424d8626 0x94615b8196849f 0x65a0a6c14d032d) (w 0x5040cb414b8296 0x9564e081968283 0x65a12bc2d3032d 0x75c0cb42598736)) (q (w 0x6600c819683af 0x65a12ec367032d 0x89438840438086 0x5de0bb8196844b) (w 0x65a069c0d3032d 0x60c42941978346 0x41e08388468347 0x2260c484dd0111))))) (q (q (q (q (w 0x13dc3a88113037d 0x8419286210bea 0x213c0b382110af6 0x1ea2044c08909a6) (w 0x213a12fc08909d6 0x392130c107053e 0xf8a072c3fb0786 0xdac37e42658902)) (q (w 0xd8c1fa4267883a 0x76c01180d704da 0x10041eb42778802 0x13c09f42818786) (w 0x283c4cb83370b92 0x4fc2768218827f 0x4c06d816f0156 0xfdc178840108aa))) (q (q (w 0x114c2288447002a 0x173443740db8502 0x21bc2e4886c827f 0x5bc22980db0433) (w 0x111c00a84010652 0x36e1e1828108a2 0x13a414084530431 0x5be1e184010652)) (q (w 0x1ed40278043085d 0x10e4cb89930b92 0x1d6c3d982a90379 0x13b402187e710ce) (w 0x137c274828108a6 0x76c2c483f70156 0xd3a021c16f0786 0x26aa0b7c3c31132)))) (q (q (q (w 0x10c096816f08a6 0x1e54200828101b6 0x1004021812d02de 0x1e52021c4e901b6) (w 0x112c022816f051a 0x13a406d80430a26 0xc5c200848107ee 0x10c02683e28087)) (q (w 0x114c223845109d2 0x115c1b040438502 0x14fc24b40458892 0x1b7432388db047a) (w 0xa140d2404d8dce 0x154c062827681b7 0xa7c0db412d8a92 0x1d604f807482df))) (q (q (w 0x1320dbc5490365 0x412026c1670af6 0xeb452f81710216 0xfc405584410a26) (w 0x59c2f087470906 0xd0437386470802 0x6f62bd80430fe2 0x1d1c0b8848314bd)) (q (w 0xc0c18b8099016a 0x10c3f88341037a 0x6ca04cc1670af6 0xfc413180ab0872) (w 0x6f62e9884a82e3 0x1ea4044837510a5 0x25640bd41db8fba 0x68c3d484dd01a6)))))) (q (q (q (q (q (w 0xc40c140d383b6 0x86601888528347 0x230442f423d8346 0x8e44294277807a) (w 0x31e06381568503 0x100c0c682e90645 0xe9410b418d8b02 0x85e2a683ef0946)) (q (w 0x63626983510319 0xa0e19883791279 0x2342143c1cf0b79 0x126c1f7428d88ae) (w 0x16dc2de85450a9a 0xce42768064851f 0x48c0208301001a 0x1004023839d062e))) (q (q (w 0x1c11942958086 0x19425b8338800f 0x10414a800d09ce 0xfdc091811b000e) (w 0x14240238317073a 0x9e2006c401046e 0xa3c02085b10026 0xfdc374811b000e)) (q (w 0x100411b8317073a 0x62c2de4041801a 0x82c020804708ae 0x1dc006c043001a) (w 0xef4018825e8083 0x1034128800d0082 0x1060068041077a 0x15142c8800d0431)))) (q (q (q (w 0x1042038453043e 0x862020c00d00ee 0x34275804780ee 0x8dc01881da80cb) (w 0x360328041001a 0xf5c1e18031037d 0x862020c4530242 0x1dc020840907f6)) (q (w 0x219a020c04107f6 0x294423406592a6 0x3ea0c5c04100ef 0x1044a98121013a) (w 0x104043418b8316 0x1f54373864702ea 0x106052818b0ae2 0x1da0c5c47d0df9))) (q (q (w 0x271442941db833a 0x48c0c0420b8062 0x2fc15480868303 0x6144a988470302) (w 0x2d40434181801a 0x102402340878302 0x87c2a6819d135a 0x11e043804108a6)) (q (w 0x15142408329042d 0x8a411140878a9a 0x541ac82d904d6 0x21c28480230016) (w 0x87c2de85450a9a 0x104142800d046e 0x21e24d802382fa 0x541ac80d70641))))) (q (q (q (q (w 0xd3a0c0c0110016 0x31406d40c18182 0x98c0d241858082 0xa140c280c1063e) (w 0x115c04381810082 0x8dc006817d0046 0x77c06481488183 0x141c27888c502a6)) (q (w 0xc6c18e825d0a56 0x24002800707e2 0x21c0c083a10182 0x254c142800d046e) (w 0x8c22b817d0082 0x127c126400d8236 0x3ea006c00d0082 0xf3c0068121013e))) (q (q (w 0x13ac11e400d808e 0x134c08082608047 0x22c10583bd02f6 0x5ea011c1a30046) (w 0x13ac04584dd138a 0x13ac0694047837a 0x16e416585450726 0x1dfc05381fd0356)) (q (w 0x6fa043c0470fe6 0x1fcc04382850512 0x6fc1424087808e 0x34a060c0470fe6) (w 0x3040df822b0406 0x11e27580470fe6 0x117c060c4dd02f5 0x21c275808b008e)))) (q (q (q (w 0x21e462808a808f 0x22a064c1550115 0x236c02440d389ca 0x122424380f28093) (w 0x5262ac89cc81f7 0x1d641c9810901d1 0xa1a074c1ab014e 0x1b5a0aac45b0a16)) (q (w 0x12409e41818b9e 0x13bc36b86e70dba 0x15641ef86790802 0x2943c840498cfe) (w 0x1d8c05780b906ca 0x7e09e801f0872 0x3cc00685d10131 0x1014411867f003e))) (q (q (w 0x2be04583df064e 0xd2405cc1330d31 0x98c0fd4185950e 0x255c0c280af0902) (w 0xa7400e804902fa 0x7c36b800d0132 0xf7c19384051046 0x126045867f0daa)) (q (w 0xd0402483030099 0x26414e80430d32 0x1b5400f86d7001a 0x19fc2b8832707be) (w 0x12604584051046 0xb5c36b80430171 0x22c33f8049003e 0x135436a832707be)))))))) (q (q (q (q (q (q (w 0x7e26f84051046 0x12623e848106b1 0xa6431882150071 0x26940d683450066) (w 0x10ec253819106fa 0x236c0cd84df0cfe 0x1b7432388ad10fe 0x19e41a086e70dbe)) (q (w 0x59c19382df059a 0xf7c26a86d50af6 0x10c34c856105ae 0xcc27487948067) (w 0xbfa019c2d70116 0xe626984dd0326 0xbfc1e183fb03e5 0xbd40248170809b))) (q (q (w 0x12650d808b07f6 0xbec0cd835b0145 0x132c36a80490d32 0xcb41bc8303009a) (w 0x182c456866d0122 0x163c37386df0dca 0xe441185710aae 0x19e4019868300ba)) (q (w 0xb5c16f808b059a 0x134c19f40338b4e 0x22c34181010f16 0x4dc12a404985ae) (w 0x13bc373806309be 0xb3433c84df0cfe 0x12405e82d70116 0x84046404d8d52)))) (q (q (q (w 0x124193804d0f2a 0x1a7a024c2d70d52 0xb5a00fc01f0066 0x4cc3cc404d83a6) (w 0x10c34c804d00c7 0x1a43b4404d85ae 0x22c026801f0ec6 0x1b5419382df09da)) (q (w 0x7e33f82d709aa 0xb5c00f84050f29 0x2ac0eb401f89be 0xcc3008769013a) (w 0x22c02e81350aae 0x7c34182d709c2 0x208c26586d50ada 0x70c3cc403389ba))) (q (q (w 0xf7c09080170066 0xb5c0b582d7079e 0x23aa019c4dd1046 0x1b32026c0630336) (w 0x132031c0df001a 0x24419683790616 0x1b7c37288ad0cda 0xbec2ad834106b6)) (q (w 0x1742b680330d32 0x1384265808b0daa 0xb3433c84dd1046 0x7c34182d705be) (w 0x169c01c833e8067 0x208a01cc01f05ae 0x1db445d804d8ba2 0xfec01c879900c6))))) (q (q (q (q (w 0xb5c00f803305fe 0x7c2758048803f 0xc434f86cd067e 0x1e52019c01f0d52) (w 0x1a7c01985c9143a 0xb5c00f86a90062 0x111426e87948067 0x7c35480330d32)) (q (w 0x13a417f403985ae 0x11143ca80390093 0x7c35480330d32 0x124148401f85ae) (w 0x602019c01f0dae 0x20543ca4039803e 0x1aa401982d70072 0xc42ea869e8067))) (q (q (w 0x1b5c01088230093 0x1a61938033003e 0xb5c03485d30ed9 0x6ba034c01f0dae) (w 0x30c333887f0866 0xb5c16f84d30daa 0x208a046c0330cfe 0xc434f808d0baa)) (q (w 0x7c36b80690d06 0x12436b40698066 0x22a00fc033003e 0x1e54034803389d6) (w 0x7e26e82d7003e 0x7e00f80391045 0xf3c04e861f142d 0xf7c37d86d7027a)))) (q (q (q (w 0x1aa201cc01f0272 0x22c01c80498062 0x5ac4a987948073 0x4e4052813d0dae) (w 0x1a640b786a9003e 0xe634f808b0072 0xe40b584eb0f29 0x1a604e82708073)) (q (w 0x1a400b845f08dd 0xe434f877b003e 0x1a4052827080d3 0x60201cc69f0072) (w 0x122034c69f00c6 0xd3c03486fd102a 0x1a7c01c834906aa 0x1a62ed88228093))) (q (q (w 0x1a2046c0310d3d 0x1a7437d86d7102a 0x1aa434f801f0092 0x13b40454049811a) (w 0x236052869880d3 0x4f436b40918092 0x1a640b7809992a6 0x12410984eb0116)) (q (w 0xe41a7834906aa 0x11a051c69f0122 0x4c01c40af8062 0x2e62e782388073) (w 0x3ea061c38304cd 0xe7408240fb8906 0x4ce22d8286820b 0x58a09ac1c708d1)))))) (q (q (q (q (w 0x16a4113413785a2 0x129c2bc85fb03c6 0x19ac1f9808b0ece 0x21fc13786930d7a) (w 0x15841da867d0d1e 0x22a09cc2e302de 0x54404541638402 0x5ae104808a82a3)) (q (w 0x22a0b8c4e10115 0x7e4045418189ae 0x17e02f808a830b 0x22a0a9c1530115) (w 0x5e4045417382e6 0x5760c4815c8117 0x9ca0bcc0a30521 0x1a7c0bc86d7001a))) (q (q (w 0x1320bcc0a31046 0x80c34e404d8146 0x1a7c0bc86cd009a 0x43406b404d8122) (w 0x15141fa826b145e 0xb544c484130362 0xb64142806306da 0xd3c1aa821305b6)) (q (w 0x96401c83490092 0xb7400f84dd09be 0x208c13980910d3e 0x1724024c04d09ba) (w 0x1374031c823009b 0x1262e580488123 0x5a051c1010065 0x11541ee4017813a)))) (q (q (q (w 0x18a00bc01f002e 0x1b5a00bc0170812 0x23400b801f8092 0x4e449b837a802f) (w 0x160c26e867f05c6 0x5c08086cd038e 0x13a434183070af2 0x12601984d30daa)) (q (w 0x1b5427480a30d05 0x256400f406389a6 0x1a6403186cd0b06 0x208a00fc8230092) (w 0x26435440498066 0x244024801f002e 0x7e02680179046 0x12607c801910f1))) (q (q (w 0x1362d08289089d 0x18e0b181850361 0x62a046c2bd1471 0xff446740998902) (w 0x100c23a40d78786 0x20ec241874e821b 0x58e0f084c88273 0x270a0bcc39f01e5)) (q (w 0xbe41e64185870a 0x14ac45380688313 0x6461c489e68317 0x5e4b685ad002d) (w 0x6120c9c8151079 0x83c0d241858786 0x163c3738647047e 0x66e05a82850ae2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1805979735667294212),(3,100066162565253),(5,119860593524869),(6,139103321989175),(8,119860593524871),(10,119860593524883),(11,40878142403239150797521697701683560568),(12,9298122889581065871412),(13,3800484177934595563561),(14,3800484176835083935785),(15,9798992004),(16,16711688264),(17,9335079445721493610551),(18,544759510679549850211432243333),(21,1013416031312355400),(24,2072663),(25,2039848),(26,1878034033922203674),(27,983027758704023976658424029188),(28,89619191332988),(30,16913268857),(31,129659876868988179732037639),(32,1139534413735321653),(33,123709488275657),(34,76472860120872193237770402),(35,139104932773974),(36,9298122889581065666612),(37,9076770979996205637767),(38,139102919336093),(39,3800484172986658922518),(40,15090697706924220629047),(41,9335178503470135394356),(42,1013428677710028933),(45,22065294554935084726870033),(47,79723788034088),(48,7674750854405274304647),(49,102266460979240),(50,1026944424527986788),(51,391851654179627039),(52,1646632),(53,126035128835749417312296977),(54,136903559790678),(56,41709335863394957651673433414693003404),(58,1139514615278338100),(59,136353669906485),(60,4422080338314117699579800034803847),(61,138555177050236),(62,9335061413729120550965),(64,139103255052384),(65,139103523487844),(67,106115624304680),(68,75263528346716224587472937),(69,100616522227752),(70,16643792961),(72,125903880372356),(73,107598678045244540498288645),(75,7969961830873016877108),(76,9150598493086072537208),(81,1121452937903153207),(83,1139531664957227170),(84,1139548158973976733),(86,1787965338030366724),(87,16980582614),(88,391847256132935688),(89,12839492374438441811996),(92,16643792983),(93,75264044950195159594098772),(95,1265578019905789974),(96,1121513969187209257),(97,1117015317967151224),(98,12013690932),(99,846774598091448372),(100,125905154768936),(103,1139532216055480416),(105,16711983144),(107,1139528917520556189),(108,123159664631894),(109,139101174382644),(111,139103321989303),(114,69219305198682468769243342),(115,389329884951174371177438964367626783047694),(116,5132058767860173273211210206429346),(117,1139534415078727881),(118,32038969482772916761501702),(119,1540295950055694355),(121,1008926177124515936),(123,465525886210949823445525536671426889138180),(124,138555176222816),(125,1004420928095117408),(126,116561117970485),(128,463918595274367017),(130,8781663607213298098318),(131,116556286443604),(132,1040437629077045423),(134,1121520017039089871),(148,139101979811997),(149,1121518367436087446),(150,557138004968402315688916795444),(151,138549069094942),(152,25233924149),(153,1139540463197593652),(154,74356059173765447081541684),(155,3763523147339181645830),(156,8302039252440206442526),(158,1026874047126208553),(159,138553900974145),(160,1139531663682060340),(163,47833453682696),(164,1008916825570713696),(165,139102986395700),(166,8707894651364685422644),(167,732948758531360015135107252228),(168,95118829191208),(169,90718635196456),(170,1139534412393979956),(171,103366039732276),(172,125905692565556),(173,123153624596567),(174,1026915284114505769),(175,138555175993409),(177,74357719596934552016511119),(180,138555177050177),(181,12953460776),(182,1135037413527748797),(183,8322211925),(184,1876008),(185,100617059360808),(186,170427993727007),(187,990910679572586548),(188,8265123244653302849632),(189,1026938377012428841),(190,1139534415481471191),(191,1040449723704950919),(192,1892392),(193,14362288214),(194,609136020532996767301737037958),(195,136902620020800),(196,1031443076353794181),(197,886436402426440394901291835447),(198,1121520016971981000),(199,1139534415682797773),(200,129757339050160),(201,1121519466946756692),(203,1031430429486719028),(204,1134993975837974583),(205,626455995013833342439674773535),(206,139103322169557),(207,4464643554370314747921),(210,12617924660),(211,105015575683230),(212,216195324652470289),(216,102266259734690),(217,11946721332),(218,544975690777485329),(219,16577232948),(220,106115557072948),(224,11946795060),(226,12617809972),(227,12282388532),(228,130302598029444),(230,12550823988),(231,139100905775156),(232,139100503121972),(234,103366375276596),(235,968374536339898420),(237,9335169517714108514357),(238,12282265652),(241,13134568225872584286281),(243,1062963875161890992),(244,1139514621251829812),(245,1107991073731559476),(247,12617965620),(248,126037453125510951858634804),(249,8412688192243150422148),(251,31133566412661804285370376),(257,139101174423604),(258,106115355779234),(259,139101979516980),(262,1333105625097642020),(269,1139531664957145140),(270,1139548159778988084),(271,1139548159443738676),(272,125906027847732),(274,100061262823477),(278,139102986281012),(279,139102919041076),(280,139102516387892),(282,1139534411790000180),(285,8265010607926125445172),(288,12617670708),(289,100066162040855),(290,108505151017481638055821334),(291,8265010592530144067612),(292,104465886920854),(295,139098758209588),(297,255046176679795866753950859272),(299,869295345074716724),(301,117660630098006),(305,999917878962077875),(306,74961702855364405498650744),(308,14905446628856040955950),(310,9076811514592278274198),(314,9335047902374241239068),(315,16913465568),(317,1013427574439329856),(318,1139528367697477686),(319,1139531663682060445),(320,136353804124257),(321,99135643833551885590626312),(322,139101174472756),(325,287234733838021514553998213128),(326,139103322087612),(329,123709488275613),(342,869299742987010207),(346,1139537164662710374),(348,1117016413183123576),(349,4989943235028163120981304092057673),(359,1117019166727536681),(362,139103590383803),(373,126454307012693),(374,136352327729239),(382,1026932878649892996),(388,136347764326487),(396,1026939476592099475),(402,10920936402533539455012),(404,8523409190731657134287),(407,123155772080181),(416,206716307161173),(417,9335169519913802858581),(422,106113408958494),(425,139103456428220),(430,138553766740065),(438,1139536612759576738),(440,735403486688466248008510922790),(445,292184982837775925727040184358),(447,9335160511064878801074),(453,869298643609600052),(456,136349911810133),(457,869299743725289634),(460,40878385809486463042676092985440387230),(471,136903963369685),(475,1139536614571647133),(478,1139547059529613432),(480,14757800630218742456338),(482,36574286151872483321782303),(485,869294790083526686),(486,118761685950660),(488,9076667379610442629270),(497,9150598491986426708088),(501,423386198426435592),(507,1013428127551529110),(514,16711868617),(525,126035128804232467466305562),(531,13134536697925339783204),(533,123314344747336099095494722),(535,16913006713),(543,138553766912117),(549,8781663611061588770958),(560,139102516781244),(570,1013430876934693071),(581,1117016415599001653),(586,279253416017051656),(597,15436906723),(625,138552827191382),(634,31133566511758590756855849),(642,1639378441399271468),(647,981897982156128310),(652,1648378493358686254),(653,126454307012661),(656,1013415473569841180),(669,999917878961037335),(751,1751936540138848260),(752,170427993604127),(756,30239120154632),(757,1823994134176776196),(759,15385071001765033975876),(767,1139540462392582301),(768,545000433882677256),(772,3514649),(773,3547417),(775,9335065928324670046342),(778,1108016912255041711),(779,3514655),(787,3481897),(788,3547433),(789,126035018231867610875183154),(803,3547447),(812,1013431976714739913),(820,138551350796352),(821,3481929),(822,3514697),(824,3318109),(835,3514711),(840,106109314777116),(859,138553900974177),(862,3481959),(873,13134604257418516668452),(875,1008886589873487968),(880,13208400242012121243686),(884,1013430876867518665),(889,2924825),(894,1117012568181407864),(958,1540295949854367775),(966,14905446628855839596585),(976,224855832674310),(984,13135149197371340767268),(1026,14228357173),(1029,1117002668415320073),(1034,16711868629),(1064,9335092953769517047965),(1070,138555109081153),(1074,123155772080213),(1077,86871888273438),(1087,3416421),(1089,3383639),(1100,972894631594893445),(1103,139104798736604),(1105,1134975282261262366),(1108,1116958684728524830),(1109,9150598493085333971064),(1115,139103590645948),(1116,139104060145843),(1117,16711876823),(1119,16711876791),(1120,138555109081185),(1124,123709823836373),(1127,1139529467276443805),(1129,139101979771037),(1133,3383655),(1135,123158188204128),(1140,1062963875161702575),(1144,153934379532305),(1148,13134536697924198768681),(1149,8412616123095850721344),(1162,109961632456776),(1166,11437445230550092947487),(1170,292764214899236872),(1171,3800466176181677662239),(1173,138551351017569),(1175,138552692973652),(1181,9076811516241478590614),(1182,12101519022649973981192),(1183,360328106927636488),(1185,1117016415599001685),(1186,1333105625097642022),(1188,1540287703248609311),(1189,1117016410699767872),(1191,100066027806774),(1193,16711950551),(1196,136905708282069),(1202,9150553435095270719608),(1203,109960826789897),(1207,869294790083797015),(1208,136903425425480),(1215,126456051982423),(1217,15033958525),(1219,138552693170293),(1220,139105000005820),(1222,138552693170260),(1224,138551887863880),(1227,138550679904310),(1235,13208332683068834390054),(1242,1116998820997038176),(1250,139104932864213),(1252,1139547607807819828),(1260,108203214751036998244818985),(1261,139104060407987),(1264,981897982156210240),(1268,123152013983816),(1269,153936527171606),(1272,1026944423051427868),(1273,9150553421901131186296),(1280,9298127387684947132540),(1283,544994935452770340),(1287,136349911810101),(1290,1783493629475127345),(1291,120960709206212),(1292,1477224663142154281),(1294,136904298897591),(1303,869298094457880751),(1306,9335169515514481582200),(1308,16644571233),(1312,74357719596934553157623974),(1314,287233222680611878381157646344),(1327,1013431976714756297),(1332,1139540462862344349),(1344,292182261315754679271159971862),(1346,153936527015953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x55c06e805d0191 0x215c4f489890a9e 0x2d405f819b0ab2 0x216205fc2850552) (w 0x168c26a82050316 0xc9c4f487830b6e 0x4ec0ab418b850a 0x16841d381788337)) (q (w 0x5e614285b70316 0x135442c819b140d 0x1404142832713d2 0x163c36e88db02f2) (w 0xb2a0c5c5710292 0x62c0e6819b840a 0x236c0bc850b055a 0x15c40a4858f0dba))) (q (q (w 0xa1405f87530f06 0x3c403f810e8293 0x87c029844d019e 0x8c42a781cd018a) (w 0x1c3454280ab01b6 0x1e0c28582ad022e 0x15c42c786e70c16 0x16dc2d1819a80a7)) (q (w 0x79a03fc783050a 0x31c36b40c58702 0x3141fc80d10196 0x33c102807f055a) (w 0x16f42a2854f0b46 0xa143c180530b6e 0x242029c0810786 0xfe40a680d10196)))) (q (q (q (w 0x33c06285450a96 0x141c45b836d1312 0x1e0c029855910ae 0x20b405f8753050a) (w 0x14e04083c30292 0x204029846101f5 0x14e05f8753050a 0x31203fc12910c9)) (q (w 0x168c1f780f3040a 0x16dc2a2854d0b42 0x4ec10d40918f06 0xb8c2f784b50852) (w 0x244280850710ae 0x1b7c43f807f01f6 0x20f4209855b0682 0x1d4c0a4882d00a6))) (q (q (w 0x2042c68285017e 0x44c19740538ae2 0x1b9c32381750ea6 0x3a2029c0530262) (w 0x17fc22f80a90a9e 0x16243c1809d0e5e 0x1f63ef807d0102 0x1f403fc0a51079)) (q (w 0x169c029823b00a6 0xe2c0b9813480a7 0x14c01e407d8372 0x3c01c403d91be) (w 0x9c03840398012 0x14e14281c4804f 0xf2038c2850b6d 0x5400f403d8b9e))))) (q (q (q (q (w 0x1124005c00b0022 0x37c3ed401188ae 0x22da00ac7f1001a 0x174401e801500ea) (w 0xd6c1bf89e08103 0x6ec282889f13b6 0x78c21386c70a02 0x1b7c305887f00a2)) (q (w 0x169c3e9858f0dce 0x14625387eb0ab6 0xdfc4f080750519 0x60c0288589038e) (w 0xf42e880150062 0x14ac167806280a3 0x21fc36f834080c7 0x147c031850103c6))) (q (q (w 0x12ac3fb80510742 0x2940a0814b0102 0xe42c687ef0ff2 0xf42e880150b4e) (w 0xc0c22540518ad6 0xb2c02c81e5127a 0x48c35987030cda 0x1404240851f03c6)) (q (w 0xa342de87e10a1e 0xa142d081fd116e 0x1f8c112821f0282 0x14400680df0fb2) (w 0xc40c185a70072 0x14601e85d1002a 0x166249809f04e9 0x144031c5d1002a)))) (q (q (q (w 0x3141f74081807a 0x3406f894e8123 0x14422d8081017f 0x14601e85d1002a) (w 0x24f4300803b026d 0x163c372866d0506 0x1fdc47d818100ba 0x156c3f7856b0996)) (q (w 0x12fc01e85d1002a 0xe3201dc03100a2 0x12041d0831d02c6 0x168428e828d0a1e) (w 0x87c0a082850a96 0xec00680df044a 0x174400a85a70072 0x60c0288585007a))) (q (q (w 0x2fc02c403b8062 0x174400a803b08b6 0x29400a403b807a 0xa3403a85d1007a) (w 0x5f42e8801513c2 0xc40c184010dd2 0x253a01dc03d0076 0xec00680df0242)) (q (w 0xee01e85d1002a 0x2fc01d80630079 0x174400a803b08b6 0xc40c1819d007a) (w 0x24c07b4015807a 0x14600a842e8077 0x21bc3f483c50eb9 0x18e052884880b3)))))) (q (q (q (q (q (w 0x1d643781010fd1 0x2642040c0151319 0x544cb4093802a 0x17240cc8058817f) (w 0x6d438a4059930e 0x172404980150eba 0x14401e811b0246 0x27439d40c7817e)) (q (w 0x14400a803d0242 0x27c04040cb8b92 0x5401e81210e76 0x5441c9408180a2) (w 0x5ac03e82cb03aa 0x67c110843e819f 0x3460e380ab1402 0x3440eb804b0309))) (q (q (w 0x1c5404083c307f6 0xf400c85890246 0x31c2b58093002a 0x12e2e480510196) (w 0x5fc1fd838b012d 0x12c0e380190212 0x1cec04f88490072 0x144065803d0242)) (q (w 0x6d405f4019802a 0x48c45187150032 0x14415e80150926 0x662e48093007a) (w 0x46c02c403980d2 0xf400a802b017e 0xe40288019064e 0x122015c01909aa)))) (q (q (q (w 0x32c01580430b92 0x124c00a80510032 0x3540eb4015807a 0x3c00f40198116) (w 0x2a004c0130012 0x1c0f9400f889a 0x215c0ce883e8027 0x63c02d81388057)) (q (w 0x43408f800b0e12 0x20a4134818d0806 0xf7c1d78843107a 0xac0a181cb080a) (w 0xae004827f09ba 0xca01cc2b510b1 0x169c05986710056 0x57c07a85d30852))) (q (q (w 0x2012015c0a50ba6 0xae0158429075e 0xac42f819d108d 0x294015885d0ba6) (w 0x5f423a800a8057 0x743ed403d831e 0xa5c0528107107e 0x16e42a782cb01d2)) (q (w 0xffc2c0828914d2 0x2426e80a703fa 0xcc21483ff100a 0x22ec1ff802b01fa) (w 0x1261ff892e803b 0xffc024843500c5 0x22ec1ff801d00fe 0x1261db87fe803b))))) (q (q (q (q (w 0x12fc167404b8852 0x21b44288a4080a3 0x4a437e851f00a2 0xd4c0268589014e) (w 0x12c00480d70512 0x283c01587ff0852 0x1824478404b803a 0x1c4c0ba80b50c8a)) (q (w 0x283c089811d0eb6 0xac3ff804b0fce 0xa24074404b803a 0x2a42a785450bfe) (w 0xbc001404d8012 0x28408180dd0782 0x182430b8419011e 0x19043228a810c56))) (q (q (w 0x5d405a82a9094e 0x6043ad886d08e6 0x164c1e788210226 0x15dc10885670152) (w 0x124433804d0fce 0xac3ff842907be 0x740258a0f10be 0x217c460801d00ee)) (q (w 0x37c3f34003803a 0x1204072401d801a 0x2324423402f88fa 0x21e42148739087a) (w 0xac3ff8003003a 0xac3ff80030242 0xbf2001c00312a6 0x29a450b80a9004e)))) (q (q (q (w 0x4a422f8289116e 0x217c46087ff141e 0x3140c883ee804f 0x262451a85450a9a) (w 0xa24283836d116e 0x9c03b402b8012 0x2302013c85f011a 0x283c013807701ae)) (q (w 0x240d8402790be 0x12e00482ac8093 0x183a026c00903d1 0x2405340518012) (w 0x16e004814080b3 0xdb2031c00904ad 0x2402240778012 0x5e0048016808b))) (q (q (w 0x1f2040c009019d 0x122c3ff40098012 0xbc01e407d804e 0x9a045c3fb08a6) (w 0x9e03e885d03b6 0x120401784510015 0x1f640a8026805f 0x2102047c033004d)) (q (w 0x20fa049c4d3014a 0xb8450a4097814a 0x83447c86d3015a 0x182c314887f13d6) (w 0xe5c24c86ab0d46 0x4743a7870908e6 0x50c05088050226 0x29440384a70ace))))))) (q (q (q (q (q (q (w 0x24c01080970b96 0x23c00184dd00fa 0x6c42b4003804e 0x126c009812a8037) (w 0xffc1e1811b075e 0x216400d87de8027 0x134c1ff88bf0026 0x6e4a9807e8027)) (q (w 0x9c00184dd0026 0x205407e4003811e 0xe2e980270006 0x6a009c0390a35) (w 0x1014013800300fa 0x6e1408003804e 0xc013c30910a5 0x6840ec80e680fb))) (q (q (w 0xdc30686cb0a32 0x2843be80ef0b8e 0x191c30b86870dea 0xaa40ba83050c8a) (w 0x165405b8067013a 0x6c4da403788f6 0x6e04e87390ffe 0x6e00d85cd00f9)) (q (w 0x19e1de84530cb1 0x1f623b80e30835 0x2ba03fc4530779 0x138a047c01b0006) (w 0x24e00d8003008e 0x1fca04bc04710a9 0x22600d80030112 0x1f8a050ca1d0fb9)))) (q (q (q (w 0x6a053c4d3143a 0x173404b40a98066 0x212c04480a0815b 0x6c001883b0126) (w 0xc00d80ad0152 0xc060801a8113 0x2260548089079e 0x57a049c4dd0175)) (q (w 0x2bc03a40a1811e 0x2a400d84d30006 0x1fda056c5cb0112 0x1f4c05e804f09be) (w 0x2b401087ef0ff2 0x2a4044801b09a6 0x1fe402087e2809f 0x10600d84d310b2))) (q (q (w 0x4043ef89c504f9 0x22400d80030082 0x27434840418152 0x25fc3fc87e3006e) (w 0x224027804100ea 0xde054801b09a6 0x1741f5847b0795 0x2a44b78101060e)) (q (w 0xdc08087d30112 0xde02780890152 0x10601084e90fdd 0x4fa01bc01b006e) (w 0x134c01b85d30026 0x27143ed40138036 0x17343ef816f01f2 0x6c2e980130202))))) (q (q (q (q (w 0x4e05480370112 0x20b2027c5d3006d 0x3e44b889c509d2 0x4c02785cd02de) (w 0x4e00d8089006e 0x29c42c808f0d6d 0x6c2698013046e 0x924158812e806f)) (q (w 0x249c23683eb0156 0x1741298161060e 0x4c00d84dd06ba 0x23c33480890152) (w 0x11ec1f5404f806e 0x1cbc0a3834c811f 0xc1c054805d013a 0xdc0098a1d0112))) (q (q (w 0x1482053c01b009e 0xc1c02e809d028e 0x22402780a70fea 0x2a01bc0370152) (w 0x28400d404f8756 0x10401b80898ba6 0x2842e980378036 0x24a01bc01b006e)) (q (w 0x4c00d8327014a 0x3f2001c0370006 0xdc00d80030042 0xf2001c0150112) (w 0x242009c3fb08a6 0x6e005816d0902 0x1cca007c45d001d 0x20a201bc86f0072)))) (q (q (q (w 0x14a01cc82b02de 0x205443c403d8006 0x34c51c4041802a 0xc064803c80a7) (w 0x217a01ec04100a6 0x34c01e80538116 0x14a01ec041002a 0x137402080151472)) (q (w 0xfe44f9875a80a7 0x14ac0b380c30bd2 0x124517851f0fce 0x3140a6815702b2) (w 0x21b400785450a96 0x22dc16a80711172 0xf0c28384cb00ee 0x137c41b805d050a))) (q (q (w 0x104029803d0006 0x9a01ec815002a 0x9e26e803d002a 0x172c013403d8b9a) (w 0xeec218807c8083 0xc0db893a8093 0x1c6020885e80a7 0xfec49d826d005d)) (q (w 0x217c2ec8026805f 0x1ce4149807080ef 0xc2c01f4071802a 0x53c30d85df00e6) (w 0x191431380950136 0x1c4c05a85e10c86 0x408d81230eb6 0xc0b3805d046e)))))) (q (q (q (q (q (w 0x12b441b85cd0ffe 0x1c426f8171004e 0x54429804110be 0xca41f183d6807f) (w 0x217c1fd803f10da 0x5442983c30082 0x10615480b0807f 0x9c2e685cb1152)) (q (w 0x20dc0b8803f00ba 0x7a01fc01509be 0xbc0c480cd01aa 0x214c03b858907f6) (w 0xbe00a803f0fce 0x65c1e8822112c9 0x214c2c4802f0ffe 0xfc00a87e7038e))) (q (q (w 0x51c3ad402f8006 0x172c42f803f8236 0xc1c0b8805d004e 0x21b426f8837005e) (w 0x5401e87ff0996 0x104c015402789ba 0x230401383bd09be 0x54249808d0ffe)) (q (w 0x5401388470722 0xc0ab402b89ba 0xf600181b2805f 0x712038c0030349) (w 0xc0e340738006 0x1f6001828480ef 0x742044c003039d 0xc0ee408b8006)))) (q (q (q (w 0x24600181c0811b 0x7ba026c0030099 0xc0f840938006 0x27600182028137) (w 0x87a050c003040d 0xc11640a58006 0x2a6001822e814f 0x2722056c0030461)) (q (w 0xc10e40b18006 0x2f600182348167 0x90205fc003048d 0xc12740c18006) (w 0x316001814a8187 0x18a02dc00300b5 0xc0f540638006 0x326001813c818f))) (q (q (w 0x4b2065c00302ed 0xc09940cf8006 0x34e001815481a3 0x54206ac00302a5) (w 0xc04040d78006 0x6600180188103 0x217a001c0030011 0x24943a94009802a)) (q (w 0x5426e885e81b7 0xd0c43c402b8056 0x13740138015108e 0x211c4a5802b0b9a) (w 0xac26e8027002a 0xae07c8878804f 0x214a01ac0e10069 0xe8c027406d80da))))) (q (q (q (q (w 0x250c423404f810a 0x37e51c8008810b 0x31a070c0d50079 0x64070801f019a) (w 0x21a00cc58900ee 0x354039408780fa 0xc038401f803e 0x7a001c0770b12)) (q (w 0x22e401740738182 0x21c02580d70a16 0x1e84215404b80fa 0x2c1bb88711042) (w 0x2e054807d11a6 0x2c24c809b0d45 0x4743898397005a 0x211c43382e300fa))) (q (q (w 0x11cc00f8027015a 0x44c034875b106e 0x1f400a885f0186 0x1e2005c0df04ee) (w 0x3c22e844d0746 0x16840e4804e801f 0x16405285bd03ca 0x69c002805f001e)) (q (w 0x5ac03e800300e6 0x211a001c04b010e 0x49c00180058722 0x54429800b0096) (w 0x217c064827701be 0xcc001c027002a 0x3e06c80968017 0x7e00580270191)))) (q (q (q (w 0xf0c1ff88cf02bd 0xba016c003003e 0x6a405583f90aa6 0xc0c088870d03ea) (w 0x36c1bd813b01f6 0x20b402e82e3148a 0x218404484050142 0x15cc2c081670b9a)) (q (w 0x159400184d310b2 0x7c42b802d107a 0x2182016c0270016 0xb43ef85cd0116) (w 0x64a016c01f0fea 0x7c016800310ca 0xbe0b385e8805b 0x3d40898753017e))) (q (q (w 0x8402e84d310b2 0x7c001802d0016 0x7c40a883d10ca 0xe001800f0006) (w 0xf7c057400b8172 0x172c005892b0006 0x7e048815c801f 0xf7c05780750065)) (q (w 0x84001823709a6 0xb62e5800f0016 0x9c434809d0fc1 0xaec16280928097) (w 0x21bc03a80770b06 0x11b41ef804b015e 0x2c010803309a6 0x172c0168003001e)))))))) (q (q (q (q (q (q (w 0x9c04188688017 0x2c0ad8002801f 0x22025c983005b 0x28c00140098016) (w 0x8400584d310b2 0x92a027c04b0012 0x269c3a981610562 0x215c44188db1292)) (q (w 0x9c03b80030016 0x4ec3d8852a80b3 0x18c04681fd0c2a 0x19943568a19071e) (w 0x1dc2c1803300b2 0x129c183804f0fbe 0x24269802110b2 0xb42af80030096))) (q (q (w 0xe013800b10ae 0xc426801500c9 0x940ae4009804e 0xf7c007400b817a) (w 0x1f82007c5cd0012 0x218c50e80330202 0x27c2012c02709a6 0x84012883f013e)) (q (w 0xc004800f0fee 0x26013801510ce 0x442d983a111d1 0x3e02681ff009a) (w 0x7da012c9530005 0xf0c1cc402d86e2 0x1bcc542404b804e 0x47c436871303c6)))) (q (q (q (w 0x20dc06885010302 0x124c015895300d2 0x2d40ce88470722 0x13e249802b12a6) (w 0x120c08a80130009 0xac4a9804f0eb6 0x26452f404f8926 0x16622d808911a6)) (q (w 0xac14680cf00e1 0x914370405f8926 0x21b429581670a26 0x119c04c84d50a12) (w 0x13400781ff14be 0xeb402c812500be 0x342bb823709d2 0x3e00184930056))) (q (q (w 0x224059854f00e1 0x3b401a878c80b3 0x7b418580950bd6 0xc944a289d9028a) (w 0x190432186270d7a 0x20a4395891d02ce 0x42bb81071086 0xda000c29d046e)) (q (w 0x1ca4269805d005e 0x27c00184930e72 0x2d4007819d0002 0xa74027805901fe) (w 0x600184930056 0x42c026851f0209 0x1141fb826300e2 0x1d6c2418a5f0022))))) (q (q (q (q (w 0x124c01584e90802 0x674435874e801f 0x2512008c4930056 0x46438481f5005a) (w 0x20a4201816700ba 0xb62418847020e 0x59c24a853b06f5 0x259c48a82e305d6)) (q (w 0xe4426984030232 0x442418013005a 0x13c02c8001001e 0xac2bb8009053a) (w 0x60018493002a 0x4007c0b10ffd 0x124c00a802b001a 0x643f340018006))) (q (q (w 0x3615e800312a6 0x34c05480c50015 0x2e013845b0112 0x100c45f894f0fb5) (w 0x2c0ce8011800a 0xc00684930056 0x45400980108017 0x124c015800b0906)) (q (w 0x254c00e400b8006 0xac000800b001e 0x60018493002a 0xac000804710a5) (w 0x600a80030926 0x17343ff80430109 0x1734000400b8006 0x3e4648002801b)))) (q (q (q (w 0x12c2a480e103e5 0xf0c1fd800f04ca 0x9c001811b046e 0x3e0018121000a) (w 0x994014800700a5 0xfec1eb83cd03e6 0x9c00182370786 0xcb41bc8136800f)) (q (w 0x24fc0b286070cd6 0x1742f480dd005e 0x1c42382e3016a 0x343ff800f0eb6) (w 0x24000800b106e 0x343ff811b002a 0x1e01280150006 0x5400082b90005))) (q (q (w 0xc02180048017 0xb24223801a801f 0x5c03880cb00aa 0x141e183fb0632) (w 0x2c00785cd0ffe 0xc3f380770b12 0x1c00085a7002a 0x160018953004e)) (q (w 0x14001800d04f5 0x25640bd8032800f 0x96a005c0270b06 0x27c41d400d8236) (w 0xf2007c0030812 0x190c31381950276 0x59c48e805d0a92 0x8400780330b22)))))) (q (q (q (q (w 0x1d4415485cd0fe6 0x2c3ee806d0002 0x1cb4001801510a6 0x40068005000e) (w 0xaa000c0050006 0x173400184930062 0x202a002c001002a 0x1d6c03480410246)) (q (w 0xfa003c0030236 0x1a441b880b060e 0x48c040858710da 0x143ff80070fce) (w 0x1e0008003002a 0x22ac092806f00c1 0x3ac02880670196 0x2b441b83ad080e))) (q (q (w 0xef4011805b014e 0xaf442e802700fe 0x543f383df0006 0x15c020400b8002) (w 0x1f9c00081230e26 0x1c00587ff0eb6 0x1ffc08d80150006 0x2e00a80030016)) (q (w 0x2264013801f0079 0x1ce404f8847080e 0x220c1f383b30242 0x48c38988f10c06) (w 0x2c03b82ed0006 0x2dc2ba847b000e 0x2e00080150eb6 0x20dc182806b0075)))) (q (q (q (w 0x220c1f3853d0016 0x1814301887f0092 0x1c4c02b88f1007e 0x21e439c81230abe) (w 0x2dc176801d0242 0x24001875b08f6 0x21c400380010aea 0x2003c0151042)) (q (w 0x46c3ff885d0062 0x1e00a8003000e 0x8c13e400b8066 0x27140b4400d804e) (w 0x1a007c003000e 0x3401c401189d2 0x3c00885cd00f6 0x1c00083df0006))) (q (q (w 0x46c0208756801b 0x134c00181010ff2 0x23c3a2400f80ba 0x1f8c183811b0486) (w 0x61c02e800f0fa6 0x1c26980010022 0x36006800b0006 0xc1c27a85ab0515)) (q (w 0x1594000816f094e 0x2602e800905c6 0x243fc812105d5 0x256405d8005030e) (w 0x2c006858309d2 0xf7c001800709a6 0x270002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h63 h64 h80 h92 h116 h120 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676430 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4077,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u120 Z1221 120),Z2254,Z3417⟩,⟨(R Z347 u69 69),Z1537,Z2413,Z3696⟩,⟨(R Z747 u16 16),Z1763,Z2753,Z3901⟩,⟨Z983,(R u101 Z1985 101),(R u121 Z3028 121),Z3999⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4097,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3508⟩,⟨(R u12 (R u10 Z473 10) 12),(R u63 Z1563 63),(R u80 Z2479 80),Z3758⟩,⟨(R u80 Z819 80),Z1811,Z2851,Z3945⟩,⟨(R u21 Z1050 21),(R u120 Z2045 120),(R u121 Z3137 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4117,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1365 u28 28),Z2352,Z3574⟩,⟨Z528,(R (R Z1627 u16 16) u28 28),(R Z2615 u52 52),Z3792⟩,⟨Z897,(R u37 Z1878 37),(R u57 Z2928 57),Z3963⟩,⟨(R u85 Z1107 85),Z2086,(R u64 (R u63 Z3220 63) 64),Z4039⟩⟩,⟨⟨⟨Z174,Z4139,Z174,Z174⟩,(R u85 Z1478 85),Z2375,Z3645⟩,⟨Z621,Z1724,(R u120 (R u116 Z2686 116) 120),Z3861⟩,⟨Z936,(R u37 Z1908 37),(R u57 Z2952 57),Z3982⟩,⟨(R u85 Z1167 85),Z2181,Z3318,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 Z1226 120),Z2261,Z3437⟩,⟨(R u10 (R u1 Z411 1) 10),Z1542,Z2426,Z3712⟩,⟨(R u80 Z753 80),Z1774,(R u120 Z2793 120),Z3907⟩,⟨Z989,(R u101 Z1998 101),(R u121 Z3041 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1310 u28 28),Z2329,Z3515⟩,⟨(R u10 Z484 10),(R u63 Z1572 63),(R u121 Z2516 121),Z3763⟩,⟨Z830,Z1822,(R u120 (R u116 Z2898 116) 120),Z3949⟩,⟨(R u85 Z1064 85),(R u120 Z2051 120),Z3166,Z4024⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1388 u92 92),Z2358,Z3591⟩,⟨Z550,(R u80 Z1646 80),Z2646,Z3820⟩,⟨Z903,(R u101 Z1890 101),(R u121 Z2938 121),Z3967⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u64 (R u63 Z3265 63) 64),Z4043⟩⟩,⟨⟨⟨Z247,Z4146,Z247,Z247⟩,Z1501,(R u63 Z2385 63),Z3654⟩,⟨(R Z644 u5 5),Z1732,(R u120 (R u116 Z2690 116) 120),Z3866⟩,⟨Z946,Z1931,Z2999,Z3986⟩,⟨Z1180,(R Z2194 u44 44),Z3323,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1239 57),(R Z2274 u76 76),Z3458⟩,⟨(R u65 Z447 65),Z1546,(R Z2434 u127 127),Z3719⟩,⟨(R u80 Z805 80),Z1787,Z2804,Z3913⟩,⟨(R (R Z1011 u28 28) u52 52),Z2016,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4008⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4107,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2339,Z3525⟩,⟨(R u12 Z516 12),Z1585,(R Z2563 u52 52),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1844 u44 44) u52 52),(R u57 Z2917 57),Z3953⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2057 120),Z3194,Z4029⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4128,(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1392 u92 92),Z2366,Z3616⟩,⟨Z556,(R u37 (R u1 Z1672 1) 37),(R u116 Z2677 116),Z3830⟩,⟨Z920,(R u101 Z1895 101),(R u121 Z2943 121),Z3971⟩,⟨(R u21 Z1133 21),(R Z2138 u44 44),(R u64 (R u63 Z3271 63) 64),Z4048⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,Z1514,(R u63 Z2390 63),Z3661⟩,⟨(R Z669 u69 69),Z1752,(R u116 Z2697 116),Z3881⟩,⟨Z959,(R u101 Z1938 101),(R u57 Z3003 57),Z3991⟩,⟨Z1193,Z2218,Z3331,Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,(R u121 Z1265 121),(R u37 Z2285 37),Z3467⟩,⟨(R u12 (R u10 Z463 10) 12),(R u63 Z1557 63),(R (R Z2457 u16 16) u44 44),Z3735⟩,⟨(R u80 Z812 80),Z1799,(R Z2829 u56 56),Z3941⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2034 u56 56),(R u57 Z3112 57),Z4014⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1358,Z2344,Z3564⟩,⟨(R u12 Z520 12),(R Z1603 u127 127),(R u116 Z2580 116),Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),Z1866,(R u57 Z2924 57),Z3958⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R (R Z3207 u122 122) u128 128),Z4035⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4134,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1461 21),Z2370,Z3632⟩,⟨(R Z560 u76 76),(R u101 (R u65 Z1698 65) 101),(R u116 Z2681 116),Z3841⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u57 Z2948 57),Z3976⟩,⟨(R u21 Z1145 21),(R (R Z2167 u74 74) u122 122),(R u64 Z3280 64),Z4053⟩⟩,⟨⟨⟨Z333,Z4165,Z333,Z333⟩,Z1530,(R u63 Z2399 63),Z3670⟩,⟨(R Z695 u16 16),Z1758,(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨Z970,(R u37 Z1959 37),(R u57 Z3013 57),Z3995⟩,⟨(R u120 Z1215 120),Z2222,Z3341,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4079,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1222,Z2255,Z3432⟩,⟨Z353,Z1538,Z2415,Z3703⟩,⟨(R Z749 u16 16),Z1765,Z2770,Z3902⟩,⟨Z984,(R u101 Z1986 101),(R u121 Z3029 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1282,(R u101 Z2320 101),Z3509⟩,⟨(R u12 (R u10 Z474 10) 12),(R u63 Z1566 63),(R Z2482 u128 128),Z3759⟩,⟨(R u80 Z823 80),Z1814,(R Z2858 u127 127),Z3946⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2047 120),(R u121 Z3138 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1366 u28 28),Z2353,Z3577⟩,⟨Z530,Z1634,(R Z2616 u52 52),Z3810⟩,⟨Z898,(R u37 Z1879 37),(R u57 Z2929 57),Z3964⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R u64 (R u63 Z3221 63) 64),Z4040⟩⟩,⟨⟨⟨Z180,Z4141,Z180,Z180⟩,(R u85 Z1481 85),Z2379,Z3651⟩,⟨Z622,Z1726,(R u116 Z2687 116),Z3862⟩,⟨Z941,(R u37 Z1910 37),(R u57 Z2953 57),Z3983⟩,⟨(R u85 Z1168 85),(R Z2191 u44 44),Z3319,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1228 120),Z2263,Z3439⟩,⟨(R u10 (R u1 Z415 1) 10),Z1543,(R Z2431 u127 127),Z3713⟩,⟨(R u80 Z755 80),Z1775,(R u120 Z2794 120),Z3908⟩,⟨Z990,(R u101 Z1999 101),(R Z3050 u127 127),Z4004⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4104,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1319,Z2330,Z3517⟩,⟨Z512,Z1580,Z2537,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1839 u44 44) u52 52),(R (R u120 Z2909 120) u128 128),Z3950⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),(R u64 Z3172 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1389 u92 92),Z2359,Z3599⟩,⟨Z551,(R (R Z1654 u92 92) u128 128),(R u120 (R u116 Z2674 116) 120),Z3821⟩,⟨Z904,(R u101 Z1891 101),(R u121 Z2939 121),Z3968⟩,⟨Z1129,(R u121 Z2106 121),(R u64 (R u63 Z3267 63) 64),Z4044⟩⟩,⟨⟨⟨Z262,Z4149,Z262,Z262⟩,Z1503,Z2387,Z3656⟩,⟨Z648,Z1734,(R u120 (R u116 Z2691 116) 120),Z3868⟩,⟨Z954,(R u101 Z1933 101),(R u63 (R u57 Z3000 57) 63),Z3987⟩,⟨Z1182,(R Z2195 u44 44),Z3325,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),(R Z2275 u76 76),Z3460⟩,⟨(R u65 Z450 65),Z1547,Z2435,Z3721⟩,⟨(R u80 Z806 80),Z1788,Z2806,Z3915⟩,⟨(R Z1012 u52 52),Z2024,Z3105,Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1339 u74 74) u122 122),Z2340,Z3545⟩,⟨(R u12 Z517 12),Z1587,(R Z2565 u52 52),Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),(R u116 Z1852 116),(R u57 Z2918 57),Z3954⟩,⟨Z1076,Z2064,Z3204,Z4031⟩⟩,⟨⟨⟨Z153,Z4130,Z153,Z153⟩,Z1393,Z2367,Z3618⟩,⟨Z557,(R u37 (R u1 Z1677 1) 37),(R u120 (R u116 Z2678 116) 120),Z3833⟩,⟨Z923,(R u101 Z1896 101),(R u121 Z2944 121),Z3972⟩,⟨(R u21 Z1140 21),Z2144,(R u64 (R u63 Z3274 63) 64),Z4050⟩⟩,⟨⟨⟨Z305,Z4157,Z305,Z305⟩,Z1518,(R u63 Z2392 63),Z3665⟩,⟨(R Z670 u69 69),Z1753,(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨Z967,(R u101 Z1939 101),(R u63 (R u57 Z3010 57) 63),Z3992⟩,⟨Z1194,Z2219,Z3335,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4092,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u121 Z1268 121),Z2299,Z3488⟩,⟨(R u12 (R u10 Z470 10) 12),Z1559,(R u80 Z2465 80),Z3746⟩,⟨(R u80 Z813 80),Z1800,(R u120 Z2838 120),Z3942⟩,⟨(R u116 Z1022 116),(R Z2035 u56 56),(R u63 (R u57 Z3117 57) 63),Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1362 u28 28),Z2346,Z3568⟩,⟨(R u12 Z521 12),(R Z1605 u127 127),(R u116 Z2583 116),Z3787⟩,⟨Z883,(R u37 Z1873 37),(R u57 Z2925 57),Z3959⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),(R Z3209 u122 122),Z4036⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,(R u21 Z1462 21),Z2371,Z3635⟩,⟨(R u12 (R u10 Z567 10) 12),(R u101 (R u65 Z1703 65) 101),(R u116 Z2682 116),Z3854⟩,⟨Z929,Z1905,(R u57 Z2949 57),Z3978⟩,⟨(R u85 Z1156 85),(R (R Z2168 u74 74) u122 122),(R u64 Z3283 64),Z4054⟩⟩,⟨⟨Z334,Z1532,(R u63 Z2401 63),Z3672⟩,⟨(R u80 Z700 80),Z1760,(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨Z971,(R u37 Z1969 37),(R u57 Z3014 57),Z3996⟩,⟨Z1216,Z2250,Z3347,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1223 120),Z2257,Z3433⟩,⟨Z402,Z1539,Z2417,Z3707⟩,⟨Z750,Z1770,(R Z2777 u56 56),Z3905⟩,⟨Z985,(R u101 Z1995 101),(R u121 Z3039 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1288,(R u101 Z2322 101),Z3510⟩,⟨(R u12 (R u10 Z475 10) 12),Z1570,Z2488,Z3760⟩,⟨(R u80 (R Z824 u76 76) 80),Z1815,(R u120 (R u116 Z2886 116) 120),Z3947⟩,⟨(R u85 Z1060 85),Z2048,(R Z3155 u127 127),Z4022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1367,Z2355,Z3578⟩,⟨Z531,(R u80 Z1635 80),(R Z2618 u52 52),Z3813⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z3965⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u63 Z3231 63),Z4041⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4143,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1493 85),Z2380,Z3652⟩,⟨(R Z639 u5 5),Z1728,(R u116 Z2688 116),Z3863⟩,⟨Z944,(R u37 Z1911 37),(R u57 Z2954 57),Z3984⟩,⟨(R u85 Z1169 85),(R Z2192 u44 44),Z3321,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1229,Z2266,Z3445⟩,⟨(R u1 Z420 1),Z1544,(R Z2432 u127 127),Z3716⟩,⟨(R u80 Z757 80),Z1782,(R u120 Z2795 120),Z3909⟩,⟨Z992,Z2009,Z3052,Z4006⟩⟩,⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R (R Z1336 u92 92) u122 122),Z2333,Z3521⟩,⟨(R u12 Z513 12),Z1582,Z2541,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1842 u44 44) u52 52),(R u57 Z2914 57),Z3951⟩,⟨(R u85 Z1068 85),(R u120 Z2054 120),(R u64 Z3173 64),Z4026⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,(R Z1390 u92 92),Z2361,Z3614⟩,⟨Z554,Z1659,(R u116 Z2675 116),Z3823⟩,⟨Z906,(R u101 Z1892 101),(R u121 Z2940 121),Z3969⟩,⟨(R u21 Z1130 21),Z2112,(R u64 (R u63 Z3268 63) 64),Z4045⟩⟩,⟨⟨⟨Z286,Z4151,Z286,Z286⟩,Z1507,(R u63 Z2388 63),Z3658⟩,⟨Z657,Z1749,(R u120 (R u116 Z2692 116) 120),Z3875⟩,⟨Z956,(R u101 Z1936 101),(R u57 Z3001 57),Z3988⟩,⟨Z1187,Z2214,Z3327,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),Z2276,Z3463⟩,⟨(R u12 (R u10 Z460 10) 12),Z1551,(R u64 Z2443 64),Z3722⟩,⟨(R u80 Z807 80),Z1791,(R u63 Z2823 63),Z3916⟩,⟨(R (R Z1013 u28 28) u52 52),Z2026,(R u63 (R u57 Z3106 57) 63),Z4012⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2341,Z3547⟩,⟨(R u12 Z518 12),Z1591,(R Z2567 u52 52),Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),(R u116 Z1854 116),(R u57 Z2921 57),Z3955⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R (R Z3205 u122 122) u128 128),Z4032⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4131,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1449 21),Z2368,Z3619⟩,⟨Z558,(R u37 (R u1 Z1678 1) 37),(R u120 (R u116 Z2679 116) 120),Z3835⟩,⟨Z924,(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z3973⟩,⟨(R u21 Z1142 21),(R Z2164 u122 122),(R u64 Z3276 64),Z4051⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4158,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1524,(R u63 Z2394 63),Z3666⟩,⟨Z671,Z1755,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨Z968,(R u101 Z1941 101),(R u63 (R u57 Z3011 57) 63),Z3993⟩,⟨Z1199,Z2220,Z3337,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3495⟩,⟨(R u12 (R u10 Z471 10) 12),(R u63 Z1560 63),(R u80 Z2468 80),Z3747⟩,⟨(R u80 Z817 80),Z1808,(R u120 Z2839 120),Z3943⟩,⟨(R u116 Z1028 116),Z2042,(R u63 (R u57 Z3118 57) 63),Z4018⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1363 u28 28),Z2348,Z3570⟩,⟨(R u12 Z522 12),Z1606,(R Z2592 u122 122),Z3789⟩,⟨Z894,(R u37 Z1874 37),(R u57 Z2926 57),Z3961⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),(R (R Z3210 u122 122) u128 128),Z4037⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4136,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1470,Z2372,Z3639⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u120 (R u116 Z2684 116) 120),Z3858⟩,⟨Z932,(R u37 Z1906 37),(R u57 Z2950 57),Z3979⟩,⟨(R u85 Z1157 85),(R (R Z2169 u74 74) u122 122),(R u64 (R Z3290 u56 56) 64),Z4055⟩⟩,⟨⟨Z336,Z1533,Z2409,Z3689⟩,⟨(R Z722 u74 74),Z1761,(R u101 (R u85 Z2745 85) 101),Z3899⟩,⟨Z980,(R u37 Z1970 37),(R u57 Z3015 57),Z3997⟩,⟨(R u120 Z1217 120),Z2251,Z3384,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1225,Z2260,Z3436⟩,⟨(R u10 (R u1 Z408 1) 10),Z1541,Z2421,Z3708⟩,⟨(R u80 Z752 80),Z1773,(R u120 Z2790 120),Z3906⟩,⟨Z988,(R u101 Z1996 101),(R u121 Z3040 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u10 Z1296 10),Z2325,Z3512⟩,⟨(R u10 Z476 10),(R u63 Z1571 63),(R u57 Z2490 57),Z3761⟩,⟨(R u80 (R Z825 u76 76) 80),Z1818,(R u120 (R u116 Z2897 116) 120),Z3948⟩,⟨(R u85 Z1062 85),(R u120 Z2049 120),Z3158,Z4023⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1379,Z2356,Z3579⟩,⟨Z532,(R u80 Z1640 80),(R u116 Z2623 116),Z3817⟩,⟨Z901,(R u101 Z1889 101),(R u121 Z2937 121),Z3966⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R u63 Z3237 63),Z4042⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4145,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1500,Z2382,Z3653⟩,⟨(R Z643 u5 5),Z1729,(R u116 Z2689 116),Z3864⟩,⟨Z945,(R u37 Z1913 37),(R u57 Z2955 57),Z3985⟩,⟨(R u85 Z1170 85),(R Z2193 u44 44),Z3322,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R Z2271 u76 76),Z3446⟩,⟨(R u1 Z424 1),Z1545,(R Z2433 u127 127),Z3718⟩,⟨Z776,Z1785,Z2797,Z3911⟩,⟨Z995,Z2011,(R (R (R Z3076 u28 28) u44 44) u52 52),Z4007⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4106,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2335,Z3524⟩,⟨(R u12 Z515 12),Z1584,(R Z2562 u52 52),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1843 u44 44) u52 52),(R u57 Z2916 57),Z3952⟩,⟨(R u85 Z1069 85),(R u120 Z2056 120),Z3193,Z4027⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4126,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1391 u92 92),Z2365,Z3615⟩,⟨Z555,(R u37 (R u1 Z1666 1) 37),(R u116 Z2676 116),Z3824⟩,⟨Z908,(R u101 Z1894 101),(R u121 Z2941 121),Z3970⟩,⟨(R u21 Z1131 21),Z2117,(R u64 (R u63 Z3270 63) 64),Z4047⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4152,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1511,Z2389,Z3660⟩,⟨(R Z665 u69 69),Z1751,(R u116 Z2693 116),Z3880⟩,⟨Z957,(R u101 Z1937 101),(R u57 Z3002 57),Z3990⟩,⟨Z1188,Z2217,Z3328,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4089,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3465⟩,⟨(R u12 (R u10 Z462 10) 12),Z1553,(R u64 Z2449 64),Z3724⟩,⟨(R u80 Z811 80),Z1796,(R u63 Z2824 63),Z3940⟩,⟨(R (R Z1014 u28 28) u52 52),Z2029,(R u57 Z3111 57),Z4013⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4111,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1341,Z2342,Z3563⟩,⟨(R u12 Z519 12),Z1596,(R u116 Z2579 116),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R u116 Z1858 116),(R u57 Z2922 57),Z3956⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R (R Z3206 u122 122) u128 128),Z4034⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4133,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1452 21),Z2369,Z3620⟩,⟨(R Z559 u76 76),(R u101 (R u65 Z1692 65) 101),(R u120 (R u116 Z2680 116) 120),Z3839⟩,⟨Z926,(R u101 Z1901 101),(R u57 Z2947 57),Z3974⟩,⟨(R u21 Z1144 21),(R (R Z2166 u74 74) u122 122),(R u64 Z3277 64),Z4052⟩⟩,⟨⟨⟨Z332,Z4159,Z332,Z332⟩,Z1527,Z2395,Z3668⟩,⟨(R u10 Z678 10),Z1756,(R u37 (R u21 Z2719 21) 37),Z3888⟩,⟨Z969,Z1958,(R u63 (R u57 Z3012 57) 63),Z3994⟩,⟨(R Z1206 u56 56),Z2221,Z3339,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4094,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3505⟩,⟨(R u12 (R u10 Z472 10) 12),(R u63 Z1562 63),(R u80 Z2474 80),Z3756⟩,⟨(R u80 Z818 80),Z1809,(R u120 Z2842 120),Z3944⟩,⟨(R Z1036 u92 92),(R u120 Z2043 120),(R u57 Z3124 57),Z4019⟩⟩,⟨⟨⟨Z113,Z4116,Z113,Z113⟩,(R Z1364 u28 28),Z2349,Z3572⟩,⟨Z525,(R u64 Z1615 64),Z2594,Z3791⟩,⟨Z896,(R u37 Z1875 37),(R u57 Z2927 57),Z3962⟩,⟨(R u85 Z1104 85),(R u57 Z2083 57),(R u64 (R u63 Z3219 63) 64),Z4038⟩⟩,⟨⟨⟨Z173,Z4138,Z173,Z173⟩,(R u85 Z1475 85),Z2374,Z3641⟩,⟨Z619,Z1712,(R u120 (R u116 Z2685 116) 120),Z3859⟩,⟨Z934,(R u37 Z1907 37),(R u57 Z2951 57),Z3981⟩,⟨(R u85 Z1166 85),Z2170,Z3317,Z4056⟩⟩,⟨⟨Z346,Z1536,Z2412,Z3694⟩,⟨Z724,Z1762,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨Z982,(R u37 Z1971 37),(R u121 Z3027 121),Z3998⟩,⟨(R u120 Z1218 120),Z2252,Z3388,Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
