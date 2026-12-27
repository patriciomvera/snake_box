import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2742598 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 14362173526) (lf 128104984289447) (lf 128104984289447)) (lf 56630687883271) (lf 1925347)) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672361) (lf 1712209) (lf 958563)) (node (node (lf 10805764233) (lf 136350046027806) (lf 10805764233) (lf 10805764233)) (lf 855784546461073558) (lf 53332555702301) (lf 139104127525053)) (node (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (lf 106115691405471) (lf 1892455) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 1925293) (lf 15772450916) (lf 1925293) (lf 1925293)) (lf 5436416009) (lf 139104396091597)) (node (node (lf 1187857) (lf 9663963152) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 6107619411) (lf 1728691)) (node (node (lf 33537051025429) (lf 1335368) (lf 33537051025429) (lf 33537051025429)) (lf 68723570860061) (lf 69825498701911) (lf 141304358985919)) (node (node (lf 88255274378863047984037892) (lf 138550679928886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588751548590) (lf 1044962122311188646) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (node (lf 12684992677) (lf 16913358972) (lf 12684992677) (lf 12684992677)) (lf 7315529805) (lf 110621361578709332567638062)) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 6376054855) (lf 7986798647)) (node (node (lf 86441664369572614550798350) (lf 16644333688) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021045) (lf 140202699579551) (lf 141304224751857)) (node (node (lf 56628003282983) (lf 1597512) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 62129454227497) (lf 3375413))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (lf 7449468943) (lf 6376005711) (lf 62129856946225)) (node (node (lf 10671546515) (lf 10603487262) (lf 10671546515) (lf 10671546515)) (lf 12148162724) (lf 8120967241) (lf 8255135803)) (node (node (lf 53330676293663) (lf 15771959336) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 15504023779) (lf 3350935)) (node (node (lf 6715398561535624495238) (lf 16913031292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1614019) (lf 136904835915945) (lf 3440961)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 792726454291169416) (lf 138552827412566) (lf 792726454291169416) (lf 792726454291169416)) (lf 127007486173319) (lf 62129722662989)) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 53331750395977) (lf 974899)) (node (node (lf 1228936) (lf 11275624488) (lf 1228936) (lf 1228936)) (lf 94905178124558541550665754) (lf 16980353243) (lf 1139548160517701820)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (lf 140200686117047) (lf 108203214782563847118798886) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1532067) (lf 139653278580836) (lf 1532067) (lf 1532067)) (lf 1679555) (lf 8855504637150434525356)) (node (node (lf 82209907429036952849055752) (lf 105562780467216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751733905) (lf 1794259) (lf 8121131061)) (node (node (lf 51129237020685) (lf 1335392) (lf 51129237020685) (lf 51129237020685)) (lf 35738221912093) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 125905692598437) (lf 12885491776) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 62129454243941) (lf 3457321))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (lf 7315496973) (lf 140203907735759)) (node (node (lf 29139004465171) (lf 10469531676) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 103367511432038389123694614) (lf 1693419988264583272)) (node (node (lf 122608365609119) (lf 17046986878) (lf 122608365609119) (lf 122608365609119)) (lf 106115557073053) (lf 1144036915530023070) (lf 1157564759124410608)) (node (node (lf 56628540203047) (lf 1597536) (lf 56628540203047) (lf 56628540203047)) (lf 141300197630113) (lf 66528037642313) (lf 3506485))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040468655) (lf 7449731087) (lf 13577312605488510992432)) (node (node (lf 12282224791) (lf 100066161770526) (lf 12282224791) (lf 12282224791)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 17114816731)) (node (node (lf 53330676293649) (lf 139649252048936) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 59930162274341) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 786504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 136905372803241) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 1044931881915941000) (lf 876640) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1035945575395639430) (lf 68726792429645)) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783081) (lf 62128917192777) (lf 811091)) (node (node (lf 32437673631771) (lf 12215148598) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 16980353181) (lf 69827243663423)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 108203214782563297027211302) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 4094042157) (lf 136354877866086) (lf 4094042157) (lf 4094042157)) (lf 1794255) (lf 69826572574823)) (node (node (lf 7674638256168252850316) (lf 9664462864) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 14832787653) (lf 8523817079)) (node (node (lf 121508719763613) (lf 15436374118) (lf 121508719763613) (lf 121508719763613)) (lf 68723570810925) (lf 69825364418591) (lf 1153061708313116862)) (node (node (lf 99517413499013) (lf 126456722931776) (lf 99517413499013) (lf 99517413499013)) (lf 1441187619047702576) (lf 66528037642343) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 15906513101) (lf 140203773452463)) (node (node (lf 1237015) (lf 10469769244) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 122060220809414) (lf 2040040)) (node (node (lf 8191210140627843072142) (lf 11274838056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905971885) (lf 6510338129) (lf 3162371)) (node (node (lf 88859811120685952352403462) (lf 15436636262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933595480224) (lf 108807751488355205487820872) (lf 3424567))) (node (node (node (lf 11342520455) (lf 3408249) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 14027448463) (lf 141303419314353)) (node (node (lf 14429905047) (lf 10603790366) (lf 14429905047) (lf 14429905047)) (lf 11437512784544503480342) (lf 14967070931) (lf 68726792364093)) (node (node (lf 10805829777) (lf 13087703092) (lf 10805829777) (lf 10805829777)) (lf 34638576148511) (lf 107598678076773038304034852) (lf 3178765)) (node (node (lf 57727112241189) (lf 1925192) (lf 57727112241189) (lf 57727112241189)) (lf 15369609413) (lf 1117024664621465768) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318609442) (lf 16912449632) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 5436416071) (lf 110016824868412175078228012)) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 132505178595473) (lf 2056403)) (node (node (lf 981886983952629915) (lf 1597475) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 53332690034775) (lf 14093884496544902398014)) (node (node (lf 55528894308389) (lf 12214689846) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 128108608413863) (lf 3227941))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 16108052592) (lf 7315365933) (lf 7315365933)) (lf 1053962173398220994) (lf 69826572574767)) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 14765670596) (lf 8523800679)) (node (node (lf 990895282853224602) (lf 1925283) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115557187765) (lf 122610245099679) (lf 141304359002305)) (node (node (lf 6641602578041397330052) (lf 136352327729216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187618913386528) (lf 66527500754985) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 47830836371463) (lf 131951865233436) (lf 47830836371463) (lf 47830836371463)) (lf 11363716799950764670996) (lf 999917328870719638) (lf 8389615707)) (node (node (lf 35736342749213) (lf 11275075624) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3260675)) (node (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (lf 565315) (lf 136904835916005) (lf 3391803))) (node (node (node (lf 11342585993) (lf 3506553) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 118208171532423) (lf 126454441230366) (lf 118208171532423) (lf 118208171532423)) (lf 104465887019174) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (lf 69823216672815) (lf 1062977070778040516) (lf 3457297)) (node (node (lf 10920940888539839889416) (lf 17046683720) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1630279) (lf 876643) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 15772336214) (lf 97318121808009) (lf 97318121808009)) (lf 98530627489893313900199942) (lf 2056427)) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446957) (lf 53331750412361) (lf 958515)) (node (node (lf 10738647176) (lf 138549069316126) (lf 10738647176) (lf 10738647176)) (lf 1531963) (lf 68725987057693) (lf 1153060609606910172)) (node (node (lf 319523) (lf 136351522422836) (lf 319523) (lf 319523)) (lf 140200686117051) (lf 61029942616103) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 1433763) (lf 131956697071716) (lf 1433763) (lf 1433763)) (lf 99135754491495030974873608) (lf 139104396091565)) (node (node (lf 26939175837705) (lf 10939924496) (lf 26939175837705) (lf 26939175837705)) (lf 106114751766673) (lf 5839151123) (lf 137454121795762)) (node (node (lf 51129237069845) (lf 14362001443) (lf 51129237069845) (lf 51129237069845)) (lf 35738221977645) (lf 53332690001951) (lf 141304358887647)) (node (node (lf 88255274414894044026257412) (lf 139650191573046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9371810785588751548574) (lf 1071984270166769830) (lf 3375401))) (node (node (node (lf 1543626759) (lf 3539303) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 17046683755) (lf 11611185293) (lf 11611185293)) (lf 6241755205) (lf 140203907735783)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 6376054807) (lf 7986667575)) (node (node (lf 86441664369572614550765582) (lf 16912449571) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138605) (lf 140202699514015) (lf 141304224751809)) (node (node (lf 30239321546759) (lf 14362001475) (lf 30239321546759) (lf 30239321546759)) (lf 106115557105825) (lf 66527500738633) (lf 3391797))) (node (node (node (lf 40134925950983) (lf 3539313) (lf 40134925950983) (lf 40134925950983)) (lf 91277957943850287122137102) (lf 7449747535) (lf 62129856913457)) (node (node (lf 12282159251) (lf 10940039198) (lf 12282159251) (lf 12282159251)) (lf 103366241173668) (lf 189124053745736) (lf 17114833147)) (node (node (lf 35736342732817) (lf 131952670539816) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 8634112179769926238370) (lf 3416479)) (node (node (lf 8486322024707362447522) (lf 17046683715) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1630403) (lf 136905372803301) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957412) (lf 139652339056726) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 127008023044231) (lf 62129722662957)) (node (node (lf 17043571204103) (lf 3506557) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446929) (lf 62127843418185) (lf 1007715)) (node (node (lf 10738647176) (lf 12080021539) (lf 10738647176) (lf 10738647176)) (lf 12819341499) (lf 14832853149) (lf 1153060608667254972)) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (lf 106115691307167) (lf 108202919607636519910162470) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 1925307) (lf 15435915366) (lf 1925307) (lf 1925307)) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 6493974569610265067656) (lf 13087408144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607913) (lf 1728659) (lf 8389566565)) (node (node (lf 85837127663781805736280084) (lf 15301640227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311917) (lf 69825364451415) (lf 1153061709118554334)) (node (node (lf 99517145063557) (lf 117660629778496) (lf 99517145063557) (lf 99517145063557)) (lf 35738356260913) (lf 66527500755045) (lf 3506473))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (node (lf 15906218125) (lf 139654083887216) (lf 15906218125) (lf 15906218125)) (lf 100344827939109294114897932) (lf 140203907735727)) (node (node (lf 29139004465157) (lf 13087506460) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 122609976631447) (lf 17181909224)) (node (node (lf 122608365592719) (lf 98967321215016) (lf 122608365592719) (lf 122608365592719)) (lf 139101174472877) (lf 1144036915261587614) (lf 1157564759124345024)) (node (node (lf 56628540137479) (lf 15301640259) (lf 56628540137479) (lf 56628540137479)) (lf 869299194305052832) (lf 66528037642281) (lf 3522869))) (node (node (node (lf 9740205152082650513412) (lf 3539315) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12819226791) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 14429708439) (lf 105563719991326) (lf 14429708439) (lf 14429708439)) (lf 11437512784544503578662) (lf 14967087323) (lf 17114816699)) (node (node (lf 10625612834976808796176) (lf 100067638165556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738356146207) (lf 107598678076773038304280644) (lf 3383707)) (node (node (lf 1384489) (lf 15301640264) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 1117024664621465828) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3293529) (lf 1204359) (lf 1204359)) (node (lf 385069) (lf 1925216) (lf 385069) (lf 385069)) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 53331750363153) (lf 811059)) (node (node (lf 50029859676187) (lf 12885426211) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 139103053652125) (lf 69826975227999)) (node (node (lf 29140078370853) (lf 12214599734) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 128108608643271) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 1925327) (lf 62129856897103)) (node (node (lf 7674638256168252850312) (lf 15771762704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 14765670596) (lf 8121147495)) (node (node (lf 121508719730829) (lf 876579) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810909) (lf 69825364353055) (lf 1148555359906676926)) (node (node (lf 125906229502117) (lf 12885778496) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047702560) (lf 62129454243913) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 14832738501) (lf 131407143362735)) (node (node (lf 30238650327059) (lf 125354795368476) (lf 30238650327059) (lf 30238650327059)) (lf 11363716799950764785700) (lf 122060220809366) (lf 17181909224)) (node (node (lf 8191210140077751713934) (lf 13087604776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971869) (lf 6510338081) (lf 3187075)) (node (node (lf 100617059377319) (lf 1925187) (lf 100617059377319) (lf 100617059377319)) (lf 1153027620231053472) (lf 108807751488355205487591464) (lf 3473719))) (node (node (node (lf 9731907717) (lf 3424633) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (lf 93696104730988573316399126) (lf 16846151899) (lf 14020088513050675347548)) (node (node (lf 12953329823) (lf 12080185396) (lf 12953329823) (lf 12953329823)) (lf 69823216705591) (lf 128108474425541) (lf 3244301)) (node (node (lf 10920688686960707141640) (lf 16107044936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13758931077) (lf 1925227) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 1433773) (lf 17046683744) (lf 1433773) (lf 1433773)) (lf 5436416069) (lf 139104396091621)) (node (node (lf 113810124955783) (lf 3539327) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849681) (lf 131955422773452) (lf 2056371)) (node (node (lf 981886983818403986) (lf 1335363) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311931) (lf 69825498701915) (lf 14093884496544365527102)) (node (node (lf 55528088969221) (lf 15772074038) (lf 55528088969221) (lf 55528088969221)) (lf 140200551833759) (lf 131407143297191) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3408231) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 16643981419) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 69826438291535)) (node (node (lf 1812111379) (lf 139647641436176) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 1802436) (lf 8523800663)) (node (node (lf 990895282853224588) (lf 16107044899) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115557187741) (lf 140202699612319) (lf 141304358969585)) (node (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421857) (lf 57731273269289) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 14832738445) (lf 1974385)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995749) (lf 6510272585) (lf 8389615675)) (node (node (lf 53328528793629) (lf 125355600674856) (lf 53328528793629) (lf 53328528793629)) (lf 9298010295745849426076) (lf 1859683) (lf 3293443)) (node (node (lf 127005875314855) (lf 16643981379) (lf 127005875314855) (lf 127005875314855)) (lf 581699) (lf 128108608659625) (lf 3277117))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688745) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 118209782210711) (lf 10604077086) (lf 118209782210711) (lf 118209782210711)) (lf 104465887019158) (lf 68725987057755) (lf 114852565098911132447113276)) (node (node (lf 12953329809) (lf 126455917625396) (lf 12953329809) (lf 12953329809)) (lf 69823216672799) (lf 1062977070778040484) (lf 3490065)) (node (node (lf 10920940892388331929608) (lf 14362083414) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 56630687899719) (lf 1007723) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (lf 127008023109831) (lf 1941613)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 62127843434569) (lf 1007735)) (node (node (lf 10738647176) (lf 139648580960286) (lf 10738647176) (lf 10738647176)) (lf 4228358203) (lf 68725718491165) (lf 1153060609606910140)) (node (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (lf 106115691372719) (lf 61029808365607) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 1532079) (lf 136354743648356) (lf 1532079) (lf 1532079)) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 82209907429036952849072140) (lf 92368640737296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607917) (lf 6107586579) (lf 8389599349)) (node (node (lf 51129505521685) (lf 14362632278) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977629) (lf 69825498701903) (lf 141304358756543)) (node (node (lf 99517413531813) (lf 12885450816) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751483038) (lf 1071983720075411622) (lf 3408169))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 17047576702) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 132507192058063)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 5839052823) (lf 2039929)) (node (node (lf 105014166282391) (lf 16912769148) (lf 105014166282391) (lf 105014166282391)) (lf 106115557138589) (lf 1004422578034032798) (lf 141304224686273)) (node (node (lf 56628540153895) (lf 14362894422) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 66527500738601) (lf 3424565))) (node (node (node (lf 40134925950981) (lf 3359091) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 7449731143) (lf 62129722499121)) (node (node (lf 14429642899) (lf 92369580261406) (lf 14429642899) (lf 14429642899)) (lf 12617949348) (lf 1794139) (lf 16980599003)) (node (node (lf 53328528777233) (lf 136350717116456) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 1876069) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 17047249022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1728707) (lf 132506789388457) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 15301640288) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 963883583311200390) (lf 68727060930637)) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (lf 91882494582086001678942224) (lf 62128917192781) (lf 1007699)) (node (node (lf 1310856) (lf 12080930868) (lf 1310856) (lf 1310856)) (lf 12685107355) (lf 16980353229) (lf 2089087)) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (lf 140200686117039) (lf 108203214755541699262988326) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064430754) (lf 15772467302) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 9664266256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 14698602707) (lf 8389566517)) (node (node (lf 121506840682651) (lf 15302156388) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311901) (lf 69825364451359) (lf 1153061709118554302)) (node (node (lf 125906229469349) (lf 12885688384) (lf 125906229469349) (lf 125906229469349)) (lf 35738356162593) (lf 57731273498697) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 14027432133) (lf 132507191861423)) (node (node (lf 10182836931262867980292) (lf 10469572636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6863008549520194945170) (lf 118211661586583) (lf 17181909224)) (node (node (lf 7010483411371519295630) (lf 100066832859176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472861) (lf 6510338141) (lf 1157564758855909568)) (node (node (lf 88858040197222780681601030) (lf 15302418532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1153027620231151792) (lf 62129453998121) (lf 3359031))) (node (node (node (lf 9731907719) (lf 3252619) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 12282159239) (lf 10603749406) (lf 12282159239) (lf 12282159239)) (lf 11437512784544503578646) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 10805829789) (lf 105565196386356) (lf 10805829789) (lf 10805829789)) (lf 69823350956079) (lf 107598678076773038304280612) (lf 3178761)) (node (node (lf 26940786663461) (lf 15435874376) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715013) (lf 1080992019110461608) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 368675) (lf 16107044960) (lf 368675) (lf 368675)) (lf 4899528773) (lf 110016382146554406048989228)) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 62127843385361) (lf 111830139851395718072385586)) (node (node (lf 10404369013426366930962) (lf 12886237248) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1548349) (lf 1135028616763637916) (lf 14093884496544902529118)) (node (node (lf 55528357437477) (lf 125356540198966) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 131407277777095) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 1794243) (lf 62129856897071)) (node (node (lf 7674638256168252833928) (lf 131951059927056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 1802450) (lf 8121147479)) (node (node (lf 846764701413228684) (lf 1925155) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 141304359002361)) (node (node (lf 125905692565637) (lf 15772155968) (lf 125905692565637) (lf 125905692565637)) (lf 11806208975238779502624) (lf 62129454243881) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 15906480325) (lf 9372026984762366017742)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764785684) (lf 118211594469526) (lf 2056315)) (node (node (lf 1318945) (lf 11274879016) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 6510321697) (lf 3227907)) (node (node (lf 96218610196615) (lf 1925315) (lf 96218610196615) (lf 96218610196615)) (lf 1153027620096835744) (lf 108807751488355205353373736) (lf 3506487))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 10603986974) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841255) (lf 14967070875) (lf 14020088513050675347516)) (node (node (lf 10805813393) (lf 117659824472116) (lf 10805813393) (lf 10805813393)) (lf 69823216705567) (lf 130307766132933) (lf 3211535)) (node (node (lf 10920940892388331929636) (lf 16643981384) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15369543813) (lf 893035) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417379) (lf 126459138850916) (lf 1417379) (lf 1417379)) (lf 4899512329) (lf 132507057823949)) (node (node (lf 927828394321764486) (lf 85771570872336) (lf 927828394321764486) (lf 927828394321764486)) (lf 106114751766697) (lf 114912791199888) (lf 1859795)) (node (node (lf 981886983952621714) (lf 1597603) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 53332690034719) (lf 14093884494345342271550)) (node (node (lf 55528894341157) (lf 131953610063926) (lf 55528894341157) (lf 55528894341157)) (lf 140200551768223) (lf 1071984270166999238) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3424615) (lf 1543577607) (lf 1543577607)) (node (lf 12685025453) (lf 16644923512) (lf 12685025453) (lf 12685025453)) (lf 5436448837) (lf 69826438291503)) (node (node (lf 1812127763) (lf 86871887822876) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 1761367) (lf 8523800631)) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 140202699579599) (lf 141304358969537)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 66528037642341) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 15906480269) (lf 62129856946281)) (node (node (lf 47832446984199) (lf 138548935098396) (lf 47832446984199) (lf 47832446984199)) (lf 103366241173668) (lf 8120967255) (lf 8523833435)) (node (node (lf 35736342749201) (lf 126455112319016) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 6913040483) (lf 3318163)) (node (node (lf 127005875364007) (lf 16644595832) (lf 127005875364007) (lf 127005875364007)) (lf 680003) (lf 136905372803303) (lf 3375425))) (node (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62126769446959) (lf 16040714383) (lf 974965)) (node (node (lf 118209782145159) (lf 15771877406) (lf 118209782145159) (lf 118209782145159)) (lf 100617260679318) (lf 68725718605853) (lf 14020088509751603462204)) (node (node (lf 864779649745649808) (lf 12080472116) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823216607263) (lf 1044961022799544484) (lf 3178773)) (node (node (lf 10920940892388331913224) (lf 125358687682646) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56629748359175) (lf 1941739) (lf 3244363))))) (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 128104984289417) (lf 136353804124246) (lf 128104984289417) (lf 128104984289417)) (lf 118211393151111) (lf 68727060930661)) (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446953) (lf 62128917192783) (lf 974931)) (node (node (lf 1310870) (lf 11274616867) (lf 1310870) (lf 1310870)) (lf 4094124083) (lf 12839366271999406604316) (lf 1153060609606779068)) (node (node (lf 811043) (lf 139650057355316) (lf 811043) (lf 811043)) (lf 106115691372703) (lf 108203214782563847118798918) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1925295) (lf 138553766936676) (lf 1925295) (lf 1925295)) (lf 1695949) (lf 139104127590573)) (node (node (lf 82209907429036952849072136) (lf 98965710602256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833297) (lf 1761491) (lf 8121131109)) (node (node (lf 33537050976269) (lf 786467) (lf 33537050976269) (lf 33537050976269)) (lf 68723839311925) (lf 53332689936415) (lf 140204578824415)) (node (node (lf 95119098552453) (lf 13087801408) (lf 95119098552453) (lf 95119098552453)) (lf 9371810785588483047582) (lf 1908841) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3260777) (lf 4764852231) (lf 4764852231)) (node (lf 12684992653) (lf 136355548954736) (lf 12684992653) (lf 12684992653)) (lf 7315628109) (lf 132507192058031)) (node (node (lf 945853788618670227) (lf 105563585773596) (lf 945853788618670227) (lf 945853788618670227)) (lf 12148170899) (lf 52232641372183) (lf 8121147497)) (node (node (lf 122606352326807) (lf 17046683683) (lf 122606352326807) (lf 122606352326807)) (lf 139101174472885) (lf 1144036915530088606) (lf 141303956250817)) (node (node (lf 56627600613383) (lf 786499) (lf 56627600613383) (lf 56627600613383)) (lf 141300197728417) (lf 57731139051561) (lf 3473717))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 10671546503) (lf 98966650126366) (lf 10671546503) (lf 10671546503)) (lf 1499191) (lf 6376104027) (lf 16980598971)) (node (node (lf 53330676293661) (lf 138549740404776) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 59930430971941) (lf 3514795)) (node (node (lf 8486322021408760414342) (lf 14362001480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1859779) (lf 136904835899561) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957384) (lf 15435874400) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1035941177349128326) (lf 68727060930605)) (node (node (lf 9961593105863934074886) (lf 3359103) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494649641645491191824) (lf 53331750395921) (lf 1007667)) (node (node (lf 17044376608787) (lf 12214255651) (lf 17044376608787) (lf 17044376608787)) (lf 12819325107) (lf 14832738461) (lf 69827243663455)) (node (node (lf 1859747) (lf 12214403126) (lf 1859747) (lf 1859747)) (lf 140200686117023) (lf 108203214782563847118569510) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 1695939) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607889) (lf 14430134419) (lf 7852564533)) (node (node (lf 103914654638221) (lf 15435874339) (lf 103914654638221) (lf 103914654638221)) (lf 33538661785629) (lf 69825364418639) (lf 1153061709118423230)) (node (node (lf 125905424130181) (lf 125357211287616) (lf 125905424130181) (lf 125905424130181)) (lf 11806208975238779502624) (lf 57731273498665) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (lf 14832771277) (lf 140203773452495)) (node (node (lf 1243008891726479364) (lf 117658213859356) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1482805) (lf 122609976533143) (lf 2097401)) (node (node (lf 8191075032088930599054) (lf 105564391079976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 103915996946589) (lf 53332690051105) (lf 1157563659344281792)) (node (node (lf 88859811084653856798556166) (lf 15435874371) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153027620231151776) (lf 66527500509225) (lf 3408183))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 16040730831) (lf 141303419314385)) (node (node (lf 14429642887) (lf 13087522846) (lf 14429642887) (lf 14429642887)) (lf 11437512780695877238806) (lf 14832853147) (lf 2072701)) (node (node (lf 106113677910173) (lf 12080144436) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 107598678058756990325784612) (lf 3293449)) (node (node (lf 22542605918217) (lf 876616) (lf 22542605918217) (lf 22542605918217)) (lf 11953832472922519257092) (lf 1117020816129425576) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 483373) (lf 16643981408) (lf 483373) (lf 483373)) (lf 40136939708425) (lf 110016824881924623630434348)) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 62128917192721) (lf 2056419)) (node (node (lf 981871590655615122) (lf 548899) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 1826911) (lf 14093884496544902529086)) (node (node (lf 29139809902597) (lf 126456051843126) (lf 29139809902597) (lf 29139809902597)) (lf 105015642808479) (lf 131407277777063) (lf 3195173))) (node (node (node (lf 882795696314450053) (lf 3539301) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7315234853) (lf 16107044971) (lf 7315234853) (lf 7315234853)) (lf 1925339) (lf 69826572574799)) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 1720516) (lf 8121147447)) (node (node (lf 990879889489084556) (lf 1335403) (lf 990879889489084556) (lf 990879889489084556)) (lf 95509714816837451367415836) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 125906229436549) (lf 131954281152576) (lf 125906229436549) (lf 125906229436549)) (lf 1441187619047604256) (lf 66527500755017) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 30238650327047) (lf 15771861020) (lf 30238650327047) (lf 30238650327047)) (lf 11363716796102272647188) (lf 122060220711062) (lf 8523849851)) (node (node (lf 18144022470673) (lf 117659019165736) (lf 18144022470673) (lf 18144022470673)) (lf 9298023808194401697964) (lf 6510223393) (lf 3252619)) (node (node (lf 127005338443943) (lf 16107044931) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 132506789404901) (lf 3522871))) (node (node (node (lf 11342520453) (lf 3473785) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 100615985488007) (lf 125354929586206) (lf 100615985488007) (lf 100615985488007)) (lf 105015642742935) (lf 14698569883) (lf 14020088513050675216444)) (node (node (lf 12953329821) (lf 12080382004) (lf 12953329821) (lf 12953329821)) (lf 34638307647519) (lf 128108474179749) (lf 3244303)) (node (node (lf 89464347790445215167578120) (lf 16912449608) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1026932878448541828) (lf 909419) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 1532077) (lf 15301697636) (lf 1532077) (lf 1532077)) (lf 7047094345) (lf 132507057823917)) (node (node (lf 927837191354310790) (lf 86871082516496) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318390276241) (lf 1728595) (lf 1859763)) (node (node (lf 1286173) (lf 589859) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 53332690001999) (lf 115457101795695841518534718)) (node (node (lf 55528894275589) (lf 136351656640566) (lf 55528894275589) (lf 55528894275589)) (lf 7084410014100092207262) (lf 1071984270166999206) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 16912449643) (lf 15906250925) (lf 15906250925)) (lf 6241787981) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 10469269532) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 6376054867) (lf 7986798679)) (node (node (lf 86441664369572614550798358) (lf 16643981347) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 122609976598687) (lf 141304358904001)) (node (node (lf 30239724216359) (lf 589891) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744817) (lf 62129454227529) (lf 3211569))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1695823) (lf 62129856946257)) (node (node (lf 10256777031044682629126) (lf 139648446742556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12617949362) (lf 8120885321) (lf 8523833403)) (node (node (lf 53328528793617) (lf 11275165736) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3326211)) (node (node (lf 127005875298439) (lf 16912449603) (lf 127005875298439) (lf 127005875298439)) (lf 811075) (lf 132506789404841) (lf 3408193))) (node (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 8781650092566125265038) (lf 1007733)) (node (node (lf 7896026205551422750854) (lf 131951999451166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465886920854) (lf 68725987057741) (lf 141304224522429)) (node (node (lf 1335331) (lf 15772057652) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 1062975421309026468) (lf 3227925)) (node (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 56630687948871) (lf 1958123) (lf 3293515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294e0ac83670765 0x6c60d8834f05c9 0xb9252ac2c305f5 0x1b5c38c4a578356) (w 0x296e35e837b14b3 0x29761c1838d0459 0x1a1e343868d0e31 0x216c417c885105d)) (q (w 0x298622b808494bf 0x1342531c34505bd 0x22444024a658a7a 0x163434982ee900b) (w 0x29a644887cc94cf 0x220a535c52914b5 0x29be4108a6d910a 0x8641bc81bf05d5))) (q (q (w 0x1d5c3ca87b30342 0x243a887550ea6 0x18c438b4a718d7a 0x21c04a80ae94e7) (w 0x1a6439540958872 0x29de25484b494eb 0x4dc09d830d0239 0x29ee34782ec94f3)) (q (w 0x1a6425a4a7d8e32 0xae41764a7f8e06 0x1c0a541c0db1503 0x3ac2694a858dc6) (w 0x2a26448888e950f 0x1bdc38c8a8b9102 0x2a3636b86bb0a62 0x2a3e07080e70039)))) (q (q (q (w 0x1bcc548ca6d10b5 0xb2408d4a938cce 0xe2c1164a958596 0x5cc08543818702) (w 0x2a5e2ae85868717 0x2a66447889110dd 0x2a6e37187390e0d 0x26ea54ec8850fbd)) (q (w 0x26f254fc73d0e6a 0x2a7e54f8a510e86 0x23d2550c87f0ff5 0x2a960858aa382e6) (w 0x2a9e4478891103d 0x21963b588650d29 0x1f12554c7350d95 0x16c433547c590ea))) (q (q (w 0x2a9655289ac9557 0x293452787391371 0x29a43e04aad953e 0x2ac61cd82fe955f) (w 0x1f02559c39b05f5 0x209c4124ab58ed6 0x1f0a55bc7e5104b 0x20942ac4ab9953a)) (q (w 0x1c1255ec8991577 0xda438c4abf8dc6 0x2b0e44887dc9583 0x1f72562c1771179) (w 0xa741164ac794d2 0x97412c82ea9593 0x2b2e3e682ea84b3 0xb42566c2b905ad))))) (q (q (q (q (w 0x2162168c2d90d06 0x2b3e41c82d99122 0xeda3aec75d0f09 0x1d9c3c54785958e) (w 0x1edc40e87fe8ecf 0xb7a3c5c219084a 0x1d843dc4ad1858e 0x221443847b98432)) (q (w 0x129c25a4ad38f86 0x2b5e349856e95ab 0x2a1a56cc6bb149d 0x2a9c52d4a878a82) (w 0x5b40824aa78ab2 0x2b7628884b495b7 0x8b255bcab7076d 0x22143e14adf8476))) (q (q (w 0x25044ee801c95c3 0xe4e1c9822c93bb 0xee2561cac3111d 0x5dc4d64ae39572) (w 0x2b9e0b688f495cb 0x2ba60c4818b0419 0x21ca575c6050e15 0x2bbe3f08aed90ea)) (q (w 0x2bce1db8af18d92 0x20b457ac8911071 0x2be636e871895ef 0x163257dc6a105f9) (w 0x1edc10c4afd95ee 0xb6616c888e8f6f 0x217c364876510ed 0xa740d282108ecb)))) (q (q (q (w 0x164148820e853b 0x30416280ff045a 0x43214ec29d15d2 0x23bc00e4ae982ee) (w 0x3bc07288ef91c6 0x2a3c4794aff81d6 0x2a3e57f8925138a 0x62c0c682fd1221)) (q (w 0x5dc1a683d49603 0x2c1620289e69607 0x221a583cac70765 0x21d44434b098f8a) (w 0x2c3658486f69617 0x140c37b4b0f85a2 0x28243a189aa9623 0x22ba589c333064a))) (q (q (w 0x17c0864b15850a 0x156258cc155162f 0x216c3364b1b82ca 0x2c7e1fa84b6963b) (w 0x1bd2590c4a709a5 0x2b1c1744b239516 0x1bda592c36714a6 0x22041d98b278aaa)) (q (w 0xbac3e688910fba 0x2ca636b83690d7a 0xbaa595c36905d5 0x2cb635e8369160e) (w 0xecc54eca9d1105 0x1f0c44287a4965f 0xa1c2e082d303ea 0x3440844b318332)))))) (q (q (q (q (q (w 0x1e9c43a87e09667 0xc9c3568b28966b 0x2cde2cc86d09653 0xccc2818b0d05a5) (w 0x2a844284b0d8d5a 0x4e259cc63f084a 0x21d44044b3b823a 0x5841b783b69013)) (q (w 0x1fde43a87f6967b 0x1f4259fc6e30e55 0xbac3e8c89510ea 0x21b43aa4b418e32) (w 0x18aa5a1c0090f66 0x2d162bc857d048a 0x12e25a3c3510459 0xb8417286a10dfe))) (q (q (w 0x1e9e43a87a69693 0x13e425c4b4b90ba 0x2d1e1a08b46969b 0x2d3e3b188830ded) (w 0xb4a5a2c3f51689 0x1a2c2b64b518572 0x2d5616182e096a7 0xbaa5abc31505bd)) (q (w 0x2d6e35e8b598572 0x5440a783110741 0x1d7e3b0875e96bb 0x8b23b0c2c7018d) (w 0xb8416f83910482 0x7d25afc2c314aa 0x2d8e2e08b618332 0x2d025adc36916b5)))) (q (q (q (w 0x1b5c37b4b6586d2 0x14a41bd8b4096cf 0x15ba5b4c6d70d7a 0xf3a5b5c1990b8e) (w 0x2cbc37b4b6d86fe 0x2dc655c83b296df 0x1b0c5414b7385aa 0x2dd6375822c9507)) (q (w 0xee45bbca9d0de9 0x1bd25bcc3270d5a 0x181c5bc4b7b8c1e 0xd241c04b79850e) (w 0x2df60b783d507a6 0x1d563ab87550011 0x27ca3abc76b1595 0x1bca3b5c9eb0c0e))) (q (q (w 0xb0c16e4acb888a 0x2e0624988a696ff 0x1eb25c1c2c312fd 0x1da43eb47ad8ed2) (w 0x1f2a5c3c2eb170b 0x2d0c10c47cb8ed2 0x6ce0d98b7e9687 0xbaa3d9c7b30431)) (q (w 0x1a2c2b54b898d26 0x2e362e38a229717 0x8b23fec7fd0849 0xcfc1164b8f8672) (w 0x2a7437e4b91869e 0x217e430885e9727 0x1cec5244b959046 0x1d045254b978e6a))))) (q (q (q (q (w 0x2d8a5cbcb9714a2 0x1da44314b63850e 0xb7a3b4c7e70cda 0x1af45954b998482) (w 0x30e06182cc9657 0x2e6e24884971159 0x1c625cec6270af5 0x1d440044b9f8d1e)) (q (w 0x21843d447518ea6 0x1ea63018b748ea7 0x2dd6361836705e1 0xba25d0c6e30e59) (w 0xbba174c2f10d12 0x13e425a42f18572 0x2e9624889729747 0x12d422985090871))) (q (q (w 0xf8c20684a7096e 0x2ea61fa857c974f 0x2dba5d5c37b11fd 0x1b5c59683690d06) (w 0x2ebe1cd8732975b 0x2ec60cc85c703f1 0x134a5d9cb0716b1 0x10325dac0d10a2e)) (q (w 0x1a3c37b440d87c6 0x220c5dcc2d5176f 0x1e1a3b1c7630f86 0xfd425d478790fa) (w 0x12ac16586a28f87 0x222c3e48bb89107 0x1cc0564bb98d5a 0x2d9635e8b649777)))) (q (q (q (w 0x1f345dec8910f45 0x2f060ba88ae977f 0x41a5e1c1550219 0xd9c5ac4bc582aa) (w 0x2f265b882d2978f 0x2da25e5c6070de5 0xcc437a4bcd8572 0x2a8440d4bcf8c1e)) (q (w 0x1fc5dd481b884a 0xd5e186835680ff 0xee2550c28b0769 0xd0c5c74bd1850a) (w 0x2f4e1208358971f 0x2f5638a82d90cd1 0xedc5ebcac705d1 0x2f6e1f484ba97b3))) (q (q (w 0x2f7634584f90ad6 0x12da5a5cb4b03f5 0x22444164bdf894e 0x1c623e6c7cd17c3) (w 0xbea5f1c53106de 0x1a4c2b64be581d2 0x19d25f4c2d717cf 0x27a5f5c67908a2)) (q (w 0x8ec16e426d84da 0x8ee11f87050d36 0x1e2a11fc6310e29 0x223a089c1110226) (w 0xb643354be197c2 0x22525f7c71517db 0x87c1d24bf190ea 0x15842d04bf38436))))))) (q (q (q (q (q (q (w 0x19441164bf58bb2 0x9a411e82b297ef 0x20c25fcc3d3079e 0x2ff637a8bfb9616) (w 0x13525ffc2c305bd 0x1352600c0f5095e 0xd241164c03894e 0x17417e4c058676)) (q (w 0x11d432c4c0780b6 0x18ec31e878a9813 0x30362b0859e9817 0x20f4334887510b9) (w 0xbec13581e4981f 0x1e2a608c6a115f6 0x183c1b983790a56 0x1c5c38a84610882))) (q (q (w 0x216444a866b0cd2 0x20e441e889110ea 0x1ae436b81c50b1e 0x303c2c44c138c62) (w 0x1440854c0f8c0e 0x15743188c0e982b 0x43401682e0981f 0x30662988a5a982f)) (q (w 0x1f4c38f868f05e5 0x20fc43a8861112a 0x297c334471f907a 0x307614c83d29837) (w 0xf4c1ea83851809 0x8b46028b6c983f 0x2db660f82a50532 0xbca610c68b0b0d)))) (q (q (q (w 0x16243f486930fae 0x14c460c871f1136 0x20c238fc37b01b6 0x2ad444747d790ea) (w 0x223e30287049063 0x2fba55acbf11079 0xa941c04bef8dae 0x20fa5f8c3cf07aa)) (q (w 0x3c4580483f90c2 0x20e65de88389833 0x43c045808d1685 0x55c09f81430222) (w 0x23630386f48117 0x43e2b88bfb0df5 0x55e26a859905f9 0x12da37dc8611065))) (q (q (w 0x13e425d4833805e 0x308e01784ba977b 0x1b4a612c5d90da1 0xc2c5e94c278bba) (w 0xf4a5e9c2e105be 0x77417c4c2984ca 0x21ce58588729857 0xdfc1164b0b8dee)) (q (w 0x30be1f4856e985b 0x3052618c02d05c9 0x16e44f64c1580b2 0x99c56f4c338b9e) (w 0xb7c17282c515bf 0x2a443364c3587aa 0x1a5c3964c378de6 0x30ee34f82e09873))))) (q (q (q (q (w 0x30da3afc75f0011 0x175c2d04c3d8dae 0x30a417c4c3f8ac2 0x77c17e4c29870a) (w 0x292c14488ba9883 0x310e14488ae9177 0x23fa38fc6310e3d 0x2f8a622c99d01b6)) (q (w 0xc2c1d24c478d76 0x2a361b78a8c874b 0xd621c9c3990725 0x6dc1704c49844a) (w 0x3136317872c9897 0xe64396826f05f1 0x9ac17e4c4f8dc6 0x1c72628c2c314aa))) (q (q (w 0x314e31883b51586 0xe9262ac55d0b11 0xb821d2ca5518a2 0x2c07f4b999732) (w 0xd7417f4c57801a 0x18c43344c59837a 0xa1c14288b498b7 0x1f9e3f487e698bb)) (q (w 0x19b262fc89b076a 0xe4c52a4c61892a 0xfec2ae858c98c7 0x31445af83a498cb) (w 0x31925afc2c305be 0xe2452a4c658d7e 0xb0c6278b4698cf 0x31a63d4872c989f)))) (q (q (q (w 0x31ae4f982891159 0x1c7238fc6c30e3d 0xfec318858f156a 0x21d441e4c6d8d76) (w 0x21d61738c18907b 0x31be0c4818d05c1 0xcf61a5833d0459 0xd6a638c3e9006d)) (q (w 0x16721adc21b044a 0x1fa43c84c738ac2 0x1fa65918a588f23 0x1c0a591c0e9020d) (w 0x1b5c38b4c758aea 0x1ad635a8ad898ef 0x1ea256cc6d717c5 0x2f8e398872f0c96))) (q (q (w 0x31e6519832d11a9 0x31ee4fb832d1199 0x31f62e785cb13e5 0xb0c63fc0e91565) (w 0xd0c15283d49903 0x8b41ca872e9907 0x17f43824c858f52 0xf3c16f8c350d36)) (q (w 0xb1c07f4c35868e 0x14c452c4c878586 0xc412181ba9913 0x29860198a608063) (w 0xc202ac05504d9 0x62c0f340318312 0x78e0c581e283cf 0x1bb2136c18d0599)))))) (q (q (q (q (q (w 0x17fc32a42cd8c06 0x195e2ff86568cab 0x158a207c3e3081d 0xf841fb456387ce) (w 0x7860c581e087ef 0x7920f4c18b03d1 0xf8c20841e58316 0x19662ff86588823)) (q (w 0x18aa314c5fd0c51 0x17f4316462b8bfa 0x6ee0c481ba8c5b 0x30a0dcc1890371) (w 0x62456f40c38626 0x2b7e2ff8c088ddb 0x185a30cc5f50c31 0x17d430a46178bea))) (q (q (w 0x7360c181cc8c2b 0x73a0e8c18303a1 0xf6c20141cf8306 0x19062fb86408807) (w 0x18fa1f7c3d907dd 0x17e42af463f8bee 0x6860c081a08abf 0x2b320d1c1810345)) (q (w 0x5d403f4acd8d52 0x30262d68c6480ff 0x1c62632c6b914e5 0x1af45604c8b8d62) (w 0x2dae3578b6a9583 0x2b625bac0db16e9 0xd4411d4ad98d76 0x322635d8c888477)))) (q (q (q (w 0x2d02607c5a9181d 0x1aac0874b418d7a 0x314e35c8c52821f 0x302a636c5b318d9) (w 0x5c04a4c0b8bee 0x304e2da8c12812b 0x22538c18114e1 0x1d64004475b8eb6)) (q (w 0x1d663d782188013 0x8623d7c7b10431 0x1eec13142198f6a 0xc263ec830884c7) (w 0x10923d8c7f90849 0x1ffc21247b58ff6 0x109640084248f77 0x13a2225c8030895))) (q (q (w 0x20ac2af44e9902e 0x1f6643386948abf 0x1a523fcc86b0d29 0x22443c6469590d2) (w 0x13a644884e88f1b 0x1f62184c8850611 0x21843bc47d9910a 0x98e43082628ef3)) (q (w 0x1e3a3bdc8270ef5 0x209c225478f904e 0x1fee43e884e8897 0x1ec23acc87d0eb1) (w 0x21fc3cb47b190fa 0x1ebe43f87ae8f2f 0x1dfa3dac87f0f69 0x21b43cc477f90da))))) (q (q (q (q (w 0x1e7e436879e8f33 0x203a3f6c86d0fd9 0x215442347ff90da 0x2642a80089003) (w 0x1dba10cc8550431 0x20743f7476f903a 0x1fce40e87f28fdf 0x1d6a401c81d1025)) (q (w 0x20743dd475b903a 0x203e4ea801c8f77 0x72217c42f0039 0xf8400e43e587ca) (w 0x204e48c801c87c3 0x721ebc3d70039 0xf9c00e43e387c6 0x10a6214801c87cf))) (q (q (w 0x7221ac4350039 0x273400e481792a6 0x209e4e0801c903b 0x72415c9a70039) (w 0x279400e484793c2 0x21564ec801c909f 0x72430c9c50039 0x274400e4867931a)) (q (w 0x21ae4e4801c90d3 0x72436c9710039 0x232c00e487d9156 0x6e00d8438803b) (w 0x10e243fc91d0871 0x5c21c40118022 0x10e649c887e802f 0x158a407c939101d)))) (q (q (q (w 0x6340614563831e 0x204e0bf88128187 0xf9a1ebc91b07ad 0x61c2af43e7831e) (w 0x205e48488168abf 0x209a40ec92d1039 0x245441548279242 0x211e4a288469057)) (q (w 0x2152427c949109d 0x24944304855927a 0x219e488886690c3 0x21aa434c93110d1) (w 0x2434436486b9252 0x21f6451887c90db 0x303a00ec8c10039 0x1abc598487f8d72))) (q (q (w 0x2560058094910b 0x2fa214ec2c30539 0x18142bf48918332 0x12dc27c869d0dfa) (w 0x2b1c1d748a38976 0x15c21d7c3671506 0x2b5c16948ab8332 0x17144f548cb8332)) (q (w 0xaec5a149118b9e 0xb540cb8915857a 0xb40dd491985a2 0x232a48ec2e11732) (w 0x254e3578ae1105e 0x4400b801b13b9 0x20bc2b64971947a 0x2de41dc868b0fbe)))))))) (q (q (q (q (q (q (q (w 0x170435781990c0e 0x3b407183e0931b 0x3b407189dc934f 0x1f5c5f382d29383) (w 0x1bd444688870f96 0x1ab40cc85c10c0e 0xd9c06d82ec938b 0x236355808c9393)) (q (w 0x273644d8b8505d9 0x274631482490e0d 0x1bac5cc835905bd 0x2b4c16a49d58d36) (w 0xbea4ecc2b90d92 0x2bbc1d949e18726 0x2a0e1b789e58d92 0x2b4e145860718c1))) (q (q (w 0x2cfc3978271073d 0x18c44bd4ad78dc6 0xd9c4d14b319302 0xa2c5794b7986de) (w 0x2bc65788a5295e7 0xb0c5f3c1ab05c1 0x16f42e489ea97d3 0xc9c19688c2981f)) (q (w 0x27464e8870298c3 0x323635286a7144d 0x263a647c4ab07c1 0x2742648c8f106ce) (w 0x232649c4b308aa 0x20bc53686fd17ba 0x1aac569860710b6 0xebe19283ae97bb)))) (q (q (q (w 0x1a2c3e386fb0ad9 0x1abc2e089c505a6 0xf4a64ac6070332 0x2b8c1694c97871a) (w 0xa5c1518c2c95c7 0x2632616c3d5079e 0x32524c6c287064e 0x13524e2c9c50d1e)) (q (w 0x1fac1f74c9581a2 0x15b42b587b10336 0x1b6427f8491090e 0x23437e866d0d16) (w 0x1f8c4178a6d10be 0x1aac2e083b90fbe 0x4ea64cc2870c0e 0x1bca64dc2e50062))) (q (q (w 0x20bc536856d0d16 0x9143144c9d8d56 0x7040e38b42993f 0x328e371872e9943) (w 0xa8e15182970459 0x1092652c51b15f1 0x199a653c487091a 0x71462a4ca98c12)) (q (w 0x32b614383b89957 0x32be0c1818103e9 0x2892658c38705f5 0x25c2659c5cb0b82) (w 0x8643ed4cb58a6e 0xd41fb4219866e 0x1f6e0e2858c866f 0x32de1bd85290e39))))) (q (q (q (q (w 0x135428b80d114f9 0x1c1a65cc6bd09a2 0x14e44b84cbb88b2 0x32fe2698cbd8a7e) (w 0x4400b801b1055 0x330e34782ea9983 0x328a662c1c305dd 0x18c42c34cc78e72)) (q (w 0xdd438c4cc98aba 0x61c2b6892a9997 0x2a2453e4ccd8302 0x29f6414881f170a) (w 0x277c667c6070ad5 0x33461ec83df1396 0x17d42fd86f5147d 0x335636b808c99a7))) (q (q (w 0x1bda66bc53f09ad 0xc861908cd98db6 0x336e12882550e2d 0x17d43d888490c2d) (w 0x93c6618cda8c2f 0x1d643de4cc384a2 0xa42b8428f851e 0xfbc3af87f08f7b)) (q (w 0x337639b8b3e8fe3 0x163266fc5f90ad9 0x9441754ce18d26 0x184c11886fc99c7) (w 0x339e18d8cd899cb 0x3152025c04b0b19 0x21da674c255049e 0x1240254ceb8df6)))) (q (q (q (w 0x33b621e83ee8097 0x15aa677c35d05d5 0x4540a04cf18aba 0x1ef60cd87bc99e7) (w 0x33d62fd85f70e29 0x12e267bc6430e61 0xc541d94cf9894e 0x337e2fa8cde99f7)) (q (w 0xf8267ecb8b0de9 0xd841d94cff806a 0x94c6794d018636 0x33ce01381f884a7) (w 0x4400d80171039 0x1ccc321874e9a07 0xd7438c4d058e5e 0x33fe0c48cfe9a0f))) (q (q (w 0x135a684c0fb0601 0x26d46604d0b8a2e 0x342e1fc8d0a9983 0x1b543994d0d81a2) (w 0x344636f87169a1f 0x344e25b84530a29 0x2c268ac83f10ed 0x22e204bc0970932)) (q (w 0xf4268bc89d0a22 0xe3c0b78be3054a 0x212c30a43d18e7e 0x9fc3db4d198f76) (w 0x5c4304d1b84f2 0x3476501801b0022 0x1c6438d86b90c7d 0xedc59a81fa9a3f)))))) (q (q (q (q (q (w 0x348e34b87329a43 0xeca692ca6d16cd 0x1b7c68f4d278fce 0x1ed43c5885106c6) (w 0x34a63f083b29a3f 0x1c6e38e86850e35 0x1c6a38ec3b71586 0x1a3c5604d2b956a)) (q (w 0x34b65348a8905da 0x2f8a697c6c11955 0x7ea698c73f14ba 0x297463448399072) (w 0x31a639f82a50532 0x25c2699c4050b49 0x2a2438c4d358a1a 0x34e65fd856a9a6f))) (q (q (w 0x16bc65584650b19 0x11960e286c10aba 0x344655c3f909ad 0x12dc22983f69a77) (w 0x34fe0068d3d896a 0xda4597cb2f16cd 0x350e37387049a83 0x3516481852914a1)) (q (w 0x1b3a6a3c5dd0da1 0xe945ff4d498e76 0x352e00883f6874b 0x353625a84b708a6) (w 0x2dba6a7cb851085 0xeca5b7c503065a 0x146c3dd4b7796ee 0x146c3fe4d518a4a)))) (q (q (q (w 0x1d5c3d14d538a4a 0x355635e87168eaf 0x32526abc4f915a9 0x15044784c9587f2) (w 0x1cec6134d5993f2 0x357639d86ca9ab7 0x357e29c853f1981 0x1b040e288390b19)) (q (w 0x2afa41cc5af0aba 0x17345c64d618e6a 0x358e39a8ca2971b 0x1cca6b2c6070cd9) (w 0x11ac24d4d6788ea 0xa9414c822c9ad3 0x6340c482dc854b 0x35b634d82e09ad7))) (q (q (w 0x1c526b7c7470d9d 0x102c26a4d539aa6 0x35ce417856a9ae3 0xbb26bac6c10fb5) (w 0x34b26bbc7dd14d2 0x2e542ac4d2d8d7a 0x14a46964b958cda 0x1af453e4d7986ce)) (q (w 0x35ee36c86f294fb 0x183c5c9cb930771 0xcb45c94d7d8656 0x2e4e35586070a06) (w 0x782696c3691a59 0x35fe2d0859d04de 0xeda2b1c6010ac5 0x36061b48d2d0fba))))) (q (q (q (q (w 0xd9c6c1c1c517b1 0x361e0e28d209b0b 0x30426c4c3151931 0x133617384cd1602) (w 0x3582580c2710cad 0xc544474cbb9976 0x362e25783e4911f 0x1cb26c6c6d70e29)) (q (w 0x14345424d8f8c96 0x313c5ff46218c42 0x36465c882de989f 0x313a6c9c74b0d9d) (w 0xdbc38e4c4f8e6a 0x1d0c3674d958a52 0x36661cf87329b2f 0x1b041b281c905d5))) (q (q (w 0x36760e582ee9b37 0x367e2ce8b370b3d 0x103a6d0c3270de9 0x133c2064da388ea) (w 0x2a4a267c05b08e6 0x2f526d2c6310dae 0x2f5635c86310dae 0xe8e1d18225074d)) (q (w 0x1c0a1d3c5171915 0x15d44e84da78c36 0x274635084b68aeb 0x19aa6d4cc17005e) (w 0x3c40834dab90be 0x31a63218c689b5b 0x12da6d7c053081d 0x1cf43674db187d2)))) (q (q (q (w 0x36d624988a49b67 0x15626dbcabd0e35 0x1440844a6f94de 0x34e437e4db985fa) (w 0x34e635783270c0e 0x224a6ddc0f109a5 0x29645a7c6d7169e 0x2e826dec5030666)) (q (w 0x1cc0864dbf8e72 0x370e3a086ce9b83 0x37160788afb09a9 0x103a6e3c4970cd9) (w 0x13542698dc988e6 0x42a6e6c4af1b97 0x373e036817101ce 0x14a46e8c6310e35))) (q (q (w 0x29741e74dd386de 0x16dc4ae4dd59906 0x15dc0dd4dd792aa 0x14c0844dd9806a) (w 0x4226edc0ef09aa 0x2fec37e4ddd81de 0x3786027810c9bbf 0x37961e38de3820e)) (q (w 0xd408683c705c9 0x2e640dd4de7805e 0x2b3c2c74de985c2 0x37ae2f186cc959f) (w 0x1cc0814ded8e76 0x17642b085788207 0x37c635d8a589bdf 0x37ce36786ff15a9))))))) (q (q (q (q (q (q (w 0x7926fac7411bd5 0x144454d4df780b2 0x15846cf4df9869a 0x37f64ae8dfb8bb2) (w 0x1ae411f4dff8c62 0x37fe3178dfe847f 0x333e2ae86ab199d 0x8fc700c2d90ccd)) (q (w 0x2ad438b4e038c62 0xd3e1a781b29c0b 0x15b2703c0fd1805 0xbaa704c55d0b52) (w 0x21ba705c183030a 0xc9c4e24e0d94d2 0x384615b8c169c1f 0x103a709c0770219))) (q (q (w 0xb1c67f4e158bc2 0x12d270bc2e505be 0x37ea27bc4ef09ee 0x13844df4e198c5e) (w 0x1b24675856a9c37 0x386e70d89c699d7 0x1caa70ec1ad05c9 0x129c5434e1f8c86)) (q (w 0x6c00883d69c43 0xb7c70b89d09c47 0x38960b9810693a3 0x389e0bb8173022d) (w 0x1f6a714c8710d91 0xf5a3edc3df07b6 0xb9416f81b7058e 0x38b628887089c57)))) (q (q (q (w 0x189c371834b0e09 0x32ec2a180108c4f 0x87c112830d190a 0x274c48d811b022e) (w 0x26fa08bc6e30e6a 0x38be4e18c8589b6 0xbb2718c51115aa 0xecc3ee8a691666)) (q (w 0x25bc15c8b33864a 0xf5c0178cff05c6 0x38d62538e2e9c67 0x1af41b48e33096e) (w 0x45c0b3830d13c6 0x271c71888c90236 0x276c27b898b07ae 0x326a08bc9a51c36))) (q (q (w 0x14440b68e2b14ae 0xc4c08e811b06a6 0xf5c27b81170186 0x4ec01984b88187) (w 0x1a64373811d02de 0xd343a183d70e0e 0x276c06184f70a22 0x1f2c41b41179c36)) (q (w 0xc4471383ce8627 0x1d0c08b811b061a 0x386c4ed84f70186 0x134c23984d48187) (w 0x3144e9801b022f 0x143456a4c9b817e 0x271a64dcc9b1c4f 0x326c4e18c85990a))))) (q (q (q (q (w 0x135423985489937 0x13dc64d80c29c57 0x326e22984b68187 0x38c62538d1315a9) (w 0x12d264dcc9b0969 0x38c47174d139a26 0xbc0864e31938e 0x38d425a84b7025a)) (q (w 0x13dc0618e3107ae 0x10145324e33938e 0x38de29e84d29c6b 0x12d409680bf020d) (w 0x13dc7188e33018a 0x16ec3ed40bf8186 0x35dc1d940c38d82 0x4b614283b6818b))) (q (q (w 0x2b023edc62f0b0d 0x16cc4df4e318dae 0x38e62d386d09c67 0x18c46328ab50b0d) (w 0x334271dc3df07b6 0x1b2a71ec9cb0d56 0x129c2684e3f8bb2 0x134402d84d29c83)) (q (w 0x101c64d80169c87 0x129c72184d509ea 0x2fe05f89d301de 0x101e1b38161076d) (w 0x38ea27ac4a71c85 0x1e3c3ea4e3b8b6a 0xda469585869c8b 0x275c4d289e30c62)))) (q (q (q (w 0xf6c3a087430e6a 0x186c2bd4e4787be 0x392e02c84d49c93 0x297e2b58a5f0ccd) (w 0x20bc14384911639 0x17842b58951137e 0x181c1ef83d90b4e 0x1b2a58ec9cb0d56)) (q (w 0x2c043974e4d8bd2 0x2e145954b018e56 0x38ec2c8868f1086 0x7141ef83db0c62) (w 0x2fc717459186d2 0x38be2908e30817f 0x1cec3a389e3134a 0xae435682d49c77))) (q (q (w 0x39460c888a29c9f 0xb52729c071041d 0x129c56e4e55864a 0x396634c8e429caf) (w 0x391609f8e4505d9 0x19ea05fc0bf138d 0x12bc0634e5b8556 0x12d2063c0e5058e)) (q (w 0x5c7114e5d8956 0x350e30d8d429c47 0xec2711c9d31c45 0xfc425d4e5f86d2) (w 0x2dee1958b7a9cc3 0x17744df80c3139d 0xae41b482ec9cc7 0xa2c24a866a9ccb)))))) (q (q (q (q (q (w 0x39a62568e429ccf 0x277a735c5e10da1 0xa1c3354e3d9c7a 0x39be19382d29cdb) (w 0x2e9a2c8c6bd0b21 0x2a2465c84050816 0x59c1d987dd14d2 0x274c72b88c9064a)) (q (w 0x32144e184a7138e 0x269439a89e306d2 0x23264c586cf0e86 0x2e1426980d105d9) (w 0x332472388430a2e 0x1af425383db0b52 0x269439a89e306d2 0x179c3684ba78e86))) (q (q (w 0x25445d389cb1973 0x278c46489cf0b22 0x1b3c3a18735134a 0x32144e1898b0572) (w 0x1b442f389508b23 0xecc3ee8af50186 0x3884476816106ce 0x32144e189c7137e)) (q (w 0x1d2c4ef83271316 0x1b3c32d85910752 0x16a46ab8d388187 0xf7c1ec80c31396) (w 0x16444ef8c851386 0x20fc71985868187 0x278c36b86310d2a 0x1b0406189a50e7a)))) (q (q (q (w 0x1b3c1ef83dd07b6 0x277c356898b0572 0x169c66840c38b22 0x219441686d1184a) (w 0x1cf44f186bd0dae 0x1b3c4c583df07ba 0x309458e43d993be 0x273c1ec89a50da2)) (q (w 0x16444ef86ad0186 0x30e4c582b9138e 0x38f430386ab1bbd 0x385c18a86ff13be) (w 0x13e422983f70016 0x16fc25384b5096e 0x270c36789cb137e 0xf66061896f190a))) (q (q (w 0x31c1fa8ddb07ad 0x270c05f84a7096e 0xf64061896f190a 0x2fc6b789d6817f) (w 0xf5e0758b208187 0x38ec28b88ed1386 0x277c4f18e3114d6 0x225c36787410e76)) (q (w 0x17a44a88e63107e 0x2fc4eb89c71316 0x2fe36880c3134a 0x30e33d846f0ce9) (w 0xeca1ecc1eb0bdd 0x386c4ed459182ce 0x103c26840bf817e 0x145421884eb0d2b))))) (q (q (q (q (w 0x34417748c99936 0x25461ae830091db 0x134a4c5c1bd03f5 0x3c459049a5895a) (w 0x273e0768db89397 0x16324ebc35d0761 0x1cd436749df837a 0x2e9e1c482fe963b)) (q (w 0xe9426b81490215 0x1d1c39d8c0700a2 0xbd407885ed03ca 0x1a8417d426b84d6) (w 0x33460178108990b 0x36e602880531b89 0x388a6edc42b0a91 0x11cc56a8c9b09d6))) (q (q (w 0x3c425384d309aa 0x271c4df84db1386 0x17a43684e1b817e 0x38ce0d682e09c47) (w 0xeca71dc79f03a1 0x102c6c54e3d864e 0x2d0a6c5c4d709a6 0x366c177835f0172)) (q (w 0x178c3684e4785d6 0xa461488ac89cc7 0x2b2622384e70849 0x161c2c6825b0399) (w 0x5a40b0889e9ce3 0x1a0c33e82ec9ce7 0xc46188811a9ceb 0x39de2db85c9145d)))) (q (q (q (w 0x1c0c124830b0459 0x1d7c5644e798e0e 0x1bdc16a86f5004e 0x245416a4ac985a6) (w 0x53e188814e922b 0x2c42188c7431869 0x1bda588c6d70666 0x33140d04c358662)) (q (w 0x1ecc3ad879901ba 0x8dc37e47998f6e 0x9cc23e86569cf7 0xcc473d82d284e7) (w 0x30a273dca6d15c2 0x2efc6574c298d36 0x6147374e7d9656 0x3ac0834e6f8302))) (q (q (w 0x3a060f989069cff 0x2384741cb69121d 0x6140c180eb01e2 0x3a1e26d891e9d0b) (w 0x3a2e7428e899246 0x241c3a9828903e5 0x5dc74581069d1b 0x1f4c74688a09d17)) (q (w 0x17c177807300ee 0x39c086890f1026 0x60c0b980e901c2 0x3a360688181030a) (w 0xb0c40983c7182d 0x243c07680e317fe 0x1aec74688e116d2 0x242c0c18e851246))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c74588bf161a 0x3a0a746c181030a 0x5cc1e088e114aa 0x2c344858e8d020e) (w 0x24ec36b8e8b117e 0x1d1c4a389271286 0x6140c1873d0e86 0x5fc5af4e838302)) (q (w 0x2dc47374e8b926a 0x3a2c48586ad064e 0x5841b78b69121e 0x1c3448981850306) (w 0x242c58688be96e3 0x6140838e8b02da 0x2c844914e8b8302 0xda45a085170a42))) (q (q (w 0x6140c18e8b121e 0x238436b870d1226 0xa1c73e4b7196e2 0x228403c89069cfb) (w 0x3482745c28b050e 0x1e4470890706de 0x17c0aa818302e2 0x1dc6e688129d1b)) (q (w 0x22fa747c5e100e2 0x395c05483b9024e 0x1eac3a9877b0fc6 0x125c747890703e6) (w 0x1b442d38e8d1142 0x41c0aa81810306 0x3a240848e8b00be 0x2dc44a187411276)))) (q (q (q (w 0x3a02093ce831226 0x24ac3f085e70f4e 0x60c1968b930772 0x112403e4b718302) (w 0x1dec43180a90cda 0x85400187ab0f5a 0x1dfc19380cc842b 0x8543f187730772)) (q (w 0x241c24b81f30ea6 0x248c0ba8e8f1142 0x169c5b88e87117e 0x60c08381550da2) (w 0x250c0c080070006 0x3a0c4898e8b00be 0x251c39a873b1276 0xe4938109024e))) (q (q (w 0x29a4003c7dd0761 0x3a45b2890e819b 0x1d4c0f9412791c2 0xbbc03b87d3120e) (w 0x243c49188130d86 0x60c07480eb01c2 0x17c0688181030a 0xd9c3c241f3809e)) (q (w 0x3484483421596ea 0x243c409836700ee 0x3a1c49180f101ca 0x249c0b086d10b4e) (w 0x2384027805f0306 0x2d5448541f383e6 0x204c1d9802d064e 0x243c44d80e30fce))))) (q (q (q (q (w 0x5841b78b69188e 0x1b5c02781850306 0x14840938e851246 0x251c36b8e851246) (w 0x1d0439d8943124e 0x60c0f98e8b1276 0x49e7418913030a 0x249a0f9c6ad1cdd)) (q (w 0x1dfe49187739d0e 0xa2c450478581d6 0x1d0445f893b02ea 0xedc1d98943064a) (w 0x29a457087dd03e6 0x60c1b382e90f9e 0x31b44974b6582aa 0x2dc60c185e1123e))) (q (q (w 0xa1c1db8b35195d 0x14a41b78b71120e 0x251c493893b0b4e 0x2dc639a87410da2) (w 0x140c37e86650ab1 0xa2c4508175117e 0x1cec493893b0a46 0x223456c83b9128e)) (q (w 0x1f2c54488250fbe 0xc9c3e087c915c2 0x2dc44a181f30d5a 0x2d9448780f11246) (w 0x2384093810d02aa 0x3a0c48980d10f0a 0xc5452b89068ccb 0x360459687c9850e)))) (q (q (q (w 0x3bc072890f1026 0x5845b8892301e2 0x251c493893b0a52 0x6140c187350e82) (w 0x23840688e831226 0x295e332890b0f0a 0x1f741d987c9076d 0xba439d8a691276)) (q (w 0x243c409894706ce 0x3c407780e51d0a 0x34474189130306 0x1994485878511c2) (w 0x22fa3e4ca571286 0x22841d98175065a 0x854534828b0fba 0x5540c1836716ea))) (q (q (w 0x24ac6c48906842b 0x204c0db81ab05be 0x3b40718b550586 0x24cc48b8215121e) (w 0x33ec16f421582aa 0x243c44d82c30fce 0x251c1b78b6915b2 0x248c10a893b0e76)) (q (w 0x244c0c281830f92 0x242c3c288e11d06 0x55452b89430cca 0xc093810d124e) (w 0x856428863e824f 0x247c26d8df31245 0x1996161892705be 0x60c35f83fb0b19)))))) (q (q (q (q (q (w 0x181c2b64785830e 0x3c45cc8c628f93 0x3a24161893502fe 0xd745f2417f924e) (w 0x8fc38b852911c2 0x18c42c4883f112e 0x228635c81870306 0x1f642b7849f1b61)) (q (w 0x61c0c08185105e 0x37141358a54922f 0x248c1fc86cf01e2 0x245c41d87850b1a) (w 0x178c495891f0d56 0x169c450893b0bd2 0x1b5c16181870306 0x1ae449386651286))) (q (q (w 0x1b440bf8947125e 0x22fc28186f284d7 0x1d2c37d8a631112 0x1aac30386cf199a) (w 0x17742ec893b1256 0x249c13586d10b4e 0x250c0bf89470dae 0x1bca0bfc2c30cca)) (q (w 0x24ac3038ccd17f6 0x199607884d484d7 0x1e161708577096d 0x2286196815913c9) (w 0x1622499c4e1123d 0xeca49ac6c91a2a 0x7746064a5782b2 0x247c270892683bb)))) (q (q (q (w 0x5fc5b8c93f16cb 0x2e4e6dc810a82ff 0x16225fdc287195d 0xb82606c7d3107e) (w 0x38343644c478d42 0xd745d0894699f7 0x1624705862f0c62 0x36263678b709a2b)) (q (w 0x241a706c933127d 0x2b1c7054bfb97f6 0x38e449f4e6f876e 0x24ea499c9271266) (w 0x1d0448989471cfa 0x6140c187430e6a 0x249c0bf890f1c1a 0x1622499c9331b12))) (q (q (w 0x2c1fb4d2b9a56 0x179c37f84531c2e 0x248c5ef86d115aa 0x24cc483891f09b6) (w 0x36245b2893f124e 0x169c6ab826a9267 0x1cec49d86d1184a 0x1a1433e89331286)) (q (w 0x1af44a386c31246 0x5fc48786c1125e 0x1f4438b493f8d9e 0x36262f48d5c96cb) (w 0x20fc2c48e6b125d 0x382c14387d3120e 0x23840b083671cde 0x243c0c381831c42))))) (q (q (q (q (w 0x383671c893f02fe 0x238437a85411a1d 0x19b41ae83670756 0x2e1442d88891c16) (w 0x15b441b882f0df6 0x24ac24886ab0c0e 0x61c0c085e7123e 0x24cc4a1817f121e)) (q (w 0x38343178e39127e 0x1a64269491f8da2 0x34447085410e66 0x382c177835d06ce) (w 0xa1c65787a314d2 0x3834317891f120e 0x5fc48781850306 0x24ea470ce39127e))) (q (q (w 0x238649388e11a92 0x178c49586ab122d 0x1b3c368874b0b4e 0x250c4a386d7127e) (w 0x2cac3e783a91266 0x5fc48788e1128e 0x244a0bfc183030a 0x9aa470c17f1b66)) (q (w 0x8fa135c92b0d56 0x204c44b84f50a2e 0x16246f382c7107e 0x24bc31884b70f0a) (w 0x129c6ab826b0bb2 0x1b5c49f81870306 0x24cc4a188e1128e 0x1d1c49d86d10b4e)))) (q (q (q (w 0x5fe0bf89130d9e 0x9ae36b85210e29 0x5fe5b8817f0efd 0x320c5c78a5d1839) (w 0x3a0c367477f9baa 0x3334303893a8f0b 0x169c2f385e91256 0x204e0bf890b0d5a)) (q (w 0x23860bf81f31215 0x344083491795c2 0x249e2e586c8923f 0xbe2499c6431b3d) (w 0xc54575493f8592 0x1174125862895d7 0x3076325833c88bb 0x24ca641c36f0765))) (q (q (w 0x355c5b349338bba 0xc9c0f987cb111a 0x1cec4a189470d5a 0x242c3b989230e82) (w 0x39320f9c6cf02fe 0x35bc4894ccd8e8e 0x36c42b741f383e6 0x1ae42c4883b105e)) (q (w 0x24bc4a386af0c62 0x179c2f087351256 0x61c0c081830d9e 0x7cc49d817f1216) (w 0x1dcc49184a70b4e 0x3c400186ce928f 0x243a001c7731246 0x24bc33e81271a2a))))))) (q (q (q (q (q (q (w 0x176416982d10006 0x24ac5348af50f8e 0x32bc44287a30ea6 0x365c4898287064a) (w 0x2b7445f8947120e 0x61c0c081850306 0x7cc49d817f1216 0x169c3b98923094e)) (q (w 0xc47089428007 0x1bec4098bfa824f 0x245c3d281270f8e 0x250c2d381f31276) (w 0x1e1448940038006 0x8fa001c6d10006 0xf0417f4127956a 0xc5b8417f8216))) (q (q (w 0x6061ef855e8007 0x38da0c1c7390c4d 0x142453b4185894e 0x7ce35e8cb6830f) (w 0x27222afc5a91991 0x1abc45546278d86 0xebe0ac83ae8ee7 0x27523c2c5bf15a5)) (q (w 0x1aac67248138dc6 0x22fe0098dcc9157 0x2c42470c6e31975 0x1adc4ec49078d5a) (w 0x243e0b38b6e9217 0x3652489c6bd1985 0x1cfc3bf491782c2 0x248e3588a828eff)))) (q (q (q (w 0x2242495c6b715e1 0x1aac67e48918d5e 0x24ee1418d7c925f 0x151e2a384310a95) (w 0x34ba2a5c2c71c65 0x1ae42af49438b5e 0x251e2558d3e8abf 0x9aa470c73511c1)) (q (w 0x1aa4485426b8d76 0x27263568dbc9217 0x15ba4eac6b91a55 0x27662ae81990d5e) (w 0x4ea53bcc331bad 0x12c5a1445d88ba 0xb4c12883050172 0x2d6417781f505ae))) (q (q (w 0xae45c287ad0f96 0x94600181c50d82 0x9440fa823105a5 0x71415c87ad0f96) (w 0x97c3ab81f484a3 0x71436085af19d2 0x2e43ad47579286 0x15bc17780290096)) (q (w 0x2b844178a6905ae 0xae435787a50f46 0x1b042ae82e7017e 0xc0e285af0332) (w 0x94401082d69507 0xb9c05f82b90f96 0x2b4e22283ee84a3 0x15bc2b68025082e))))) (q (q (q (q (w 0x2a0c0fc8251106e 0x163435787b70fde 0x157436081c50b5e 0x17dc0cc82b90eae) (w 0x1fe23abc0031286 0xfba252c6e1094a 0xfbe22287fd0fda 0x1d5c1f784a50fe1)) (q (w 0x15b420b84450466 0x1abc12888370ade 0x17dc23282e7017e 0x7e402081f51286) (w 0x1b040e285af0b1a 0x1902020c0030aba 0x214c2fb87b30c16 0x67c16b43ef8006))) (q (q (w 0xb5c189856e882f 0x2e242c443138d5e 0xd42bb83f688cb 0xf92252c4b71936) (w 0x1a84016891d00e2 0xfec2c346418312 0x340a3f6c55d0dc3 0x39442747f19442)) (q (w 0x5b408d47f981de 0xbba08dc15102a6 0x41a427c0d50582 0x75c4644a8381ca) (w 0x10dc62b8209171e 0x42468981730786 0x2c007810d096a 0xd141a382c300ee)))) (q (q (q (w 0x2f9c35081ab05ca 0xf8428a84b89193 0x282a21ac429086a 0x241225cc5290a46) (w 0x12e625c88f30a42 0x2bc635886b71345 0x303c51185c313e5 0x62432084349623)) (q (w 0x2d0e0ea82088c83 0x251a5a9cb530119 0x378c435854b8a96 0x1a84252829c96df) (w 0x137c4f4429d85ca 0x3bc5c4c9fb16e3 0x152c43580710212 0xf1c3674bfb9192))) (q (q (w 0x303c14e82de981f 0x4240778bfb142e 0x5cc2a5886b00e2 0xa764648a1316de) (w 0xb7c5b7c6a11a79 0x3822657ce1d17f7 0x136c5034cb79bbe 0x303c25289f5094e)) (q (w 0xa746578205021a 0x394c3204c0f9192 0xd141a388c9041e 0x80c0864641835a) (w 0x251c32042038786 0x2772101c203035a 0xf1c02c86d3128e 0x80c0ff810d0212)))))) (q (q (q (q (q (w 0x232465781ad181e 0xa445a1822c8c83 0x344c21a843700e2 0xa460c686a1058e) (w 0xce41a2864105c2 0x23246578343068e 0xce41a282908c83 0xb941708343068e)) (q (w 0xf9421a42919192 0x23241a38435928e 0x16457481ad0312 0x2d0e14881ff0212) (w 0xb7c70b8bdf190d 0x4240b980591686 0x7fe14881ff021a 0x2fea5a1c37b1b6d))) (q (q (w 0x2fee14881ad1192 0x303e26e84e113cd 0x424320829d01de 0x7fc5fd8203040a) (w 0xd1c1a284350522 0xa440c481ad17f6 0x59445e41ff9192 0x57c44e4165913e)) (q (w 0x2fda0b2c16502b6 0x22b2101c5a50bfe 0x124424b89f10546 0x125c24989f28523) (w 0xa8e15c8b28853b 0x5c008801b10f9 0x1cd459f44359166 0x224641788908c83)))) (q (q (q (w 0xec2464c32b0ded 0x1af415c8b299aee 0x12406f4bf786d2 0x135a5fdc2ed05d6) (w 0x135a657c05900ba 0x1b2265dc04f00a6 0x2fb438d4a999532 0x1114305878a97db)) (q (w 0x1116001856f0ada 0x330e1bd80db05d1 0xc295852f0f15 0x33963a086ca9993) (w 0x44a045c0030115 0xc60941138006 0x302e0018c0a9827 0x328248cc0031231))) (q (q (w 0xc3a84ca18006 0x2600180088ea3 0x1d523afc0030ebd 0xc3ad47558006) (w 0x1ede00187b68eb7 0x1eca3dcc0030f71 0xc3ac47b38006 0x1ebe00187ae8eb3)) (q (w 0x1e2a674c0031a3d 0xc68d478b8006 0xa3e001828e99fb 0x391a10cc0030431) (w 0xc48a4d038006 0x2b260018ac8922b 0x1512001c0030f31 0x1a245cf454589d6))))) (q (q (q (q (w 0x291c65c8a228f33 0x152428484b4973f 0x3c426a84d308e6 0x136c5038d0f894e) (w 0x1c34526899f13ea 0x14a41b78a59027a 0x17842f38a1c9a2b 0x347e28085589a37)) (q (w 0x28ca695ce5711a9 0x15aa697ca491ba6 0x393269fc78b07d6 0x111c3c54d7d8e82) (w 0x12440ce85590cda 0x28c42ed89f5144a 0x17dc62986390c6e 0x20943f1885f0b4e))) (q (q (w 0x15626cac3b50fca 0xfac244856b088e 0x18ec31e819d0f16 0x179451889f5144a) (w 0x20946ca8a470bbe 0xed43ef87e5105e 0x2dca6cac5a70bee 0x1c6433f879902c2)) (q (w 0x34526dbc36f0a52 0x9dc6ca4d1585ce 0x2d6c0de820d0412 0x329438d8d15133e) (w 0x1c6436f868b0cfe 0x1f7453481910a52 0x386c0b0836f0766 0x13e456a8a069a2b)))) (q (q (q (w 0x27d4249855909b6 0x14a468a8079116e 0xdbc1d987e5104a 0x1e840e74d1582c2) (w 0x96c2c18d958eb6 0x34b45ad80b901ae 0x5f26deca690a52 0x3c4084810700f2)) (q (w 0x13844c78c0f1cae 0x1b242708dbd13ee 0x4f41d48e1b1a2a 0x1c6433f8a590e36) (w 0x1f7401381eb0a52 0x36dc1d987e115da 0x1d7a68ac16106de 0x32409f81410086))) (q (q (w 0xb4a6e6c0cb0246 0x1c6433f8d150f8a 0x34a41b785290f32 0x15223e2c36f02c2) (w 0x13542398d1589d6 0x129c694cb21096a 0x25346ebc0f11bab 0x1b2426e8dbd12ae)) (q (w 0x386c09e870d12ca 0x3c46ea89e69b7b 0x13844c784e113ce 0x1b2426e81f116b2) (w 0x377e3868dd683e3 0x29c2705c4db13e9 0x267c69680b901ae 0x7c47058a071bbe)))))))) (q (q (q (q (q (q (q (w 0x386c6de81990326 0x17dc3cc813d0e1a 0x1c6436f867f0e36 0x1f74534836f0a52) (w 0xb4c01387e115da 0x1f141d987df15c2 0x1c6433f879902c2 0x7c66db836f0a52)) (q (w 0x18bc6fd8e631a5d 0x1f16294836f0e36 0x364a697c75b0f6d 0x289c0cc89671c46) (w 0x1f1638683a90f8a 0x36f63ad87a10399 0x36f26efc0b90096 0x4fc0a180bb008a))) (q (q (w 0x347a6dec5831bbe 0x23c08a84e30926 0x1ddc3c487fd102a 0x204240ac7550ebe) (w 0x347e27185d51002 0x24944fe83f5191d 0x13e456a84bb096a 0x163468f841f0ab2)) (q (w 0x2ec40a8039008e 0xe6362813f0286 0x323e4ab8e231409 0x129c59085091c55) (w 0xe40688c8f15aa 0x18c431d863d1b7a 0x17dc294813d0e1a 0x129c7158b208073)))) (q (q (q (w 0x200c24484e29b7b 0x18fc42888570f6a 0x36f4068814304c2 0x13e4284855908c6) (w 0x17dc09e8c8f15aa 0x1ffc3fe48038d8a 0x215e248848d09c6 0x255c647cd1b0da1)) (q (w 0x215c2ac84f915aa 0x1c3401c88030c6e 0xe636285f70a52 0x374c6478dff12b5) (w 0x200e294836f0e36 0x323e6478dfd12b5 0x200c4aa8d7d173d 0x1c6c0b0803909b6))) (q (q (w 0x1c6436f868b194a 0xe6362836f0a52 0x2ee05c80bb027d 0x33c08a87870ef9) (w 0x6740c98038822b 0x1c6436f85f70eb2 0x5840a18261004e 0xe6294836f0e36)) (q (w 0x16340ce8193191d 0x122420c80450226 0x18bc2718815083e 0x11a413086c50bee) (w 0x1ff4247808e808b 0x132402387550eee 0x156401c880b008a 0x98423481150246))))) (q (q (q (q (w 0x1a1c6bc813f0286 0x2014013868b0bee 0x1f140b080bb15ea 0x1b7c38d8ca50f1a) (w 0xdbc2948a590e32 0x64c2ea8e708073 0x17dc3d9863f033a 0x17440fd404590a6)) (q (w 0x21143ca80478342 0x6642e9856a811f 0x95412d808f0ba3 0x1a402282130c7a) (w 0x329c3fe8441091e 0x1db42fb846319da 0x502022c8450fd6 0x48c3fe808f88d2))) (q (q (w 0x1e8402285590a02 0x3643aa875b0ebe 0x1e6431384db098a 0x19fc652871b0bee) (w 0x33c38c86df0d16 0x14a40b080bb0efa 0x1092022c02706de 0x14040918dcd011e)) (q (w 0x15ac647408f8bee 0x84c12a86171a42 0x214402580490c7e 0x10843fe87b50eaa) (w 0x215c20f84890836 0x138c047855908c6 0x1df440580cf008a 0x1a2c33f85f70c5e)))) (q (q (q (w 0x329438c80270d8a 0x58405d871b14b2 0x11a022c36f0a52 0x84c31e82550ba2) (w 0x64c68f804a808f 0x11c3d9863f033a 0x20443ff87971002 0x122421e84e3101a)) (q (w 0x118c42b87b10882 0x50408a81230ab2 0x364024803d0086 0xe402287fb0ea2) (w 0x1b14345867f0bee 0x58405d8af5004e 0x1c6c652878d14d2 0xdbc29487190dbe))) (q (q (w 0x20bc3d388251c36 0x1f743ef87e10fca 0x36dc1b781610766 0x1e640b08bc903e2) (w 0xdbc29487190cfe 0xf61fe858c8073 0x27fa021c49113cd 0x17843a589971a1e)) (q (w 0x11636786d10bd2 0x11e5038dd7133d 0x1af402383a90089 0xe435d86b90d62) (w 0x2c7a022c70d027a 0x22fc6dc88691822 0x287407888750212 0x25744cb89ff0332)))))) (q (q (q (q (q (w 0x27f40cc8956811f 0xfdc0788cd08177 0x37ec25384b71936 0x25340cc899481b3) (w 0x23c6fd80bb01b2 0x1af402380451792 0x19f435d86b90d62 0x1c6c3cc862f0072)) (q (w 0x14a41b7813d0e1a 0x1e4104403982c2 0x11e0de8208808b 0xe4047cd271135) (w 0x275201cc16106de 0x3662ae86310b52 0x1e6a08ac7510ed9 0x5060d081238eb6))) (q (q (w 0x1d543db878904a5 0x1e7c0e641a18eb6 0x19044d041cd8f66 0x12445f641f19346) (w 0x107e248866a84a7 0x6c008801710d5 0x1d7c212443d9426 0xde45b28b588883)) (q (w 0x134a231c1c90c7a 0xb5a244c4af01ea 0x30746df45018332 0x1ac43598a348ba3) (w 0x92c124813a8ba7 0x1a8407882fa8497 0x362c20784d68bab 0xb5401381408c2f)))) (q (q (q (w 0x1184333414185a6 0x21bc54486370e2a 0x1cca230c87710be 0x2b1c52946278726) (w 0x1b3a343c36705da 0xaac4b043bf877e 0x180c382475f9472 0x13844f847778bfa)) (q (w 0xefc3c4ca3d0f0f 0x10dc2168433087a 0x1e360cc81fc877f 0x16723cacde313a1) (w 0xbf23cbc59f00ba 0x38c083479f81e2 0x1f1658b81fa8f43 0x1d7a3f5c1c516b1))) (q (q (w 0x29ca3afc5b10b72 0x1d1c6f547fb8dae 0x200e2708a3c9003 0x10cc21684e10879) (w 0x1c12405ca3d086e 0x1aa4520897f068e 0x1c162fe86030d4a 0x1b5c406cb0b0d91)) (q (w 0x205640589f09023 0x1e2421e48459002 0x71417c899a90a7 0x16d43e24857837a) (w 0x34723e2c9611472 0x14a429088fd01f6 0xa4435c863117de 0x1cf4520843d148a))))) (q (q (q (q (w 0x24e413b85f10e86 0x10dc219842d0456 0x258451c85b50b02 0x2c5c0fe81910af6) (w 0x6f40e2899b05fe 0x18042fe82770f8a 0x211451c85b5077e 0x1f161e489611442)) (q (w 0x1b24354879512fd 0xa4433549d18d66 0x1cf421e8a450c62 0x21dc43189d1147a) (w 0x9dc3e287530f5a 0x10cc216822b1272 0x211451c85b5086e 0xf241e289611442))) (q (q (w 0x13d425386948523 0x1f16655858e8d2b 0x18042fe85f10af5 0x17fc301872c94e7) (w 0x12343aa8d529617 0x19ac0e380c90d1e 0x217c0fa82d105a6 0x21dc3d687cb1512)) (q (w 0x10f4364887b10de 0x235c4bf81b9003e 0x1ddc1a68347062a 0x10dc219842d0442) (w 0x25842da89d30be6 0x18c40c887050d66 0x1c542a8866a869b 0x21bc43b8a8910be)))) (q (q (q (w 0x1b5c31886b30b6a 0xd34520843d0d92 0x1c145398b0b148a 0x10b413b8a3d0d66) (w 0x16041df84370866 0x28844228a390b6a 0x1e2a1a6c29112c2 0xa4436745518c1e)) (q (w 0x136c4f84291869a 0x10cc216843d069b 0x1cf43964845886e 0x10b42ff860310a6) (w 0x214e1df84370866 0x215a539c3f90abd 0x1e1c50948578586 0xdcc11c87568f0f))) (q (q (w 0x1ae415c87eb05a6 0x1e8c57a8a6915c2 0x6643d2882f0ada 0x1dda585c5af0aba) (w 0x35bc51c47778e86 0xc543bb8a410c0e 0xbe46fb82fa8eef 0x266c3bb82d3056e)) (q (w 0x2b84417856d1616 0x16041df82270f4a 0x214c52285af0aba 0x25840cc8787147a) (w 0x3c417f47778522 0x6f40e2899b162f 0x9dc0cc877703ea 0x258414885af077e))))))) (q (q (q (q (q (q (w 0x10b421984371a3a 0x71442b899a8eef 0x28e443f8a4090af 0x215c36787470e86) (w 0x25fc357877690af 0x25841df827710ae 0x28f44298a450522 0x14845ea47778f0e)) (q (w 0x1d1c51c843d0c0e 0x290421b8433085a 0x1e1c51e8d970d9e 0x214c52285af04ee) (w 0xa4614889610eee 0x2aaa3bbcb0b03e9 0x125c50947658eca 0x1b2443b885f1556))) (q (q (w 0xaa421a82770e0a 0x1ae421684370866 0xaac51c875f0c62 0x1c164298a450522) (w 0x2aac42e8aed13a1 0xf141e4843d092e 0x10d413b875f0e0a 0x10b421b84330552)) (q (w 0x28e44298a450c62 0x27c2382c2910556 0x365c51e475f8b66 0x1d92382ca410e0a) (w 0x18c435c8277092a 0x10cc154843513e2 0xaac51c842d086e 0x1d964298a450522)))) (q (q (q (w 0x36943038cb91441 0x10f424b8bef0a9a 0x10d413b8765147a 0x10b421b84330552) (w 0x214c52286310d72 0x1c1414882ab1472 0x1ab40ff897e8553 0x28e43af82a8886b)) (q (w 0xa4438284350556 0xaa636b86f28523 0x10d65208e2d11ad 0x46a251c4a30fb1) (w 0x1c16009805b00ae 0x202a3afc4330819 0x27c41e287658d9e 0xacc338859e9017))) (q (q (w 0x1dc03980f103c2 0x8840868107079e 0xefc30082270bfe 0x200a1dfc291145a) (w 0xf243b248038d9e 0xefc07283e28793 0xf2449c880b020e 0x280a1dfc75f13e2)) (q (w 0x28b41df840b108a 0x1640f043bf8522 0x167426a820101e2 0x211450184a70b4a) (w 0x28b430082270bfe 0x4220f0c3bf0522 0x39ac40a429181ca 0xac42ee8d9e877f))))) (q (q (q (q (w 0x17fc1108815077e 0xefe0f08601044e 0x36021e4c0f10215 0x1d7e29080db02c2) (w 0x280a3b2c2c31bd1 0xf5e28b852107ae 0x2e14544879905d5 0x25fa405c87b10de)) (q (w 0xc9421a485385ca 0xc542fe8603064e 0x215e57d84d2886b 0x23f452285410e65) (w 0x180c1ae836706d2 0x8e42b6487f8bfe 0x37744074235846a 0x3ec17f42398522))) (q (q (w 0x274655c83b09273 0x7140cc86af0eed 0x338459547778b5e 0x21ec5c286b9038a) (w 0x2052555c86f15ea 0x4540344b658da2 0x2e7e26d8a02822b 0x2902401c80313e1)) (q (w 0x179c39a8a210c0e 0xed419688d697db 0x218c08687e702ea 0x27c452084910cda) (w 0x26d413b873517da 0x81c15a8a390b4e 0x78411086710562 0x1a9c3644c11844e)))) (q (q (q (w 0x200c6088788983b 0x81c0864c1196ca 0x19c415a81750562 0x89c0f08b651006) (w 0x140c5ca4c8f8442 0x2fb43998a410a2e 0x27c424887890e6a 0x169c13b85ff0c06)) (q (w 0x2f0c608835d1472 0x88411382b1040e 0x7845b288030ce2 0x203a103cc8f11ae) (w 0x284a401cdc11bc6 0x19c43674207840e 0x89c0f082210562 0xf5c47e480f96ca))) (q (q (w 0x9dc509891704a6 0x7844da89f10b4e 0x203c2f48a390c62 0x28b41038a4516ca) (w 0x24e44cd43d7877e 0xd741b7836911fa 0x7844da83d71823 0x284a1ebc207148a)) (q (w 0x1b8457a8859083e 0x27c435c85a704ee 0x18c42f38a210aba 0x2d9440785e91472) (w 0xefc5168207148a 0x81c1eb8a02840f 0x2d02103ca130f12 0x202c36486830cfe)))))) (q (q (q (q (q (w 0x13546d78104877f 0x78c02e8e0687af 0x17472541e383ca 0x202e02e840e8f13) (w 0x1b42407c6350f15 0x1e1c51e82070402 0x28f433886d08403 0x78411082b10f0e)) (q (w 0x28f436782270402 0xa1c00341e18f0e 0x2bdc3ab400794d2 0xcc418f81991c12) (w 0x8063568607138a 0x502103c6d70de9 0x1fac16a82ed0172 0x2dec04681cb0572))) (q (q (w 0x1b5c356832716b6 0x29b444d87cb170a 0x8861b487fb1126 0x200a3abc4fb1815) (w 0x30f23c3c17b1506 0x22cc14488039aae 0x169c1a68a030f0e 0x290430386ab0da2)) (q (w 0x1e1e4f884911b2e 0x291251ec3f70965 0x28e4367873d0f0e 0x1b442f085dd12c2) (w 0x380c28b86948f0f 0x169c21989f10922 0x181c36b8a2d0da2 0x1d1c51c834d1406)))) (q (q (q (w 0x1e1c367873d148a 0x1e1e5098d971482 0x7142c78c9505dd 0x266c1c3893895ef) (w 0x22545c2883d15ee 0x152415b823f1136 0x78c34a86a30a2e 0x10cc1138603094e)) (q (w 0x179c4b08601086e 0x136c50186b90dae 0x284c2f18a390c62 0x27c4367873d148a) (w 0x1e1c51085d9145a 0x1b442d38d971482 0xd746a88b408f0f 0xc5418f83cb0f6e))) (q (q (w 0x19a41d58c649273 0x29b442c8897011a 0x181c41d8af5107e 0x2f0a1d5c6d70c62) (w 0x26d40b488b300f2 0x105434289de96cb 0x15ac37981910412 0x29b464e8af500f2)) (q (w 0x208440f88b3105e 0x7845ca85590516 0x355c35584910aba 0x280c5b286950a2e) (w 0x2fb45098a41069a 0x26d42d38433163a 0x28842f08a2d0f0e 0x17a451c89f10bce))))) (q (q (q (q (w 0xd3636889610d9e 0x3854029800b0471 0x1a542a480eb09aa 0x284c26d8a03094e) (w 0x27c42f084370866 0x8e61a686d112c2 0x103c60383a10e09 0x3ac26984d70d42)) (q (w 0x89c28b852911fa 0x291421b84330456 0x52417f899a869b 0x14c2c6810d038a) (w 0x135441e83f9081e 0x152438c80eb112a 0x129c0f186951822 0x1b5c4228a03069a))) (q (q (w 0x29145098a410d72 0x1574367873b0e82 0x17742f18a2d1442 0x10dc21982271472) (w 0x1e1c4da86d10b4e 0x2c21a6c23903d6 0x2afc381814b0266 0x180c39a8ba10c82)) (q (w 0x2c60f085fd0bfe 0x12ec086807307ed 0x214a0a5c42d09f2 0x327418a83270322) (w 0x216c536814b0dfa 0x290435586070cda 0x22cc47e88d70162 0x5540b4816102ce)))) (q (q (w 0x8e414386d10b4e 0x10b424d8787136a 0x27c424884330cb6 0x3662058c565069a) (w 0x25fc5ca82c30a2e 0x181c4c68d570d46 0x280c52084a71c42 0x180c05884db163a)) (w 0x180411582270bfe 0x8e414386d10b4e 0x27c42488787136a 0xb1869a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,231980319633811849511895247523618401842687926962634756),(3,11474383756343523115049),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(24,125355601207437),(28,4685909879624235917343),(30,886400735277397600362601693191),(32,59488956659663841706005026728650768388),(33,963832449174519889),(34,792726454291169425),(35,792726454156722215),(37,108203214755541699262603271),(42,113260906135695),(63,936835043887792261),(69,389300641935207681905832873525591345864708),(70,14020088513050473963580),(71,1724914395572043808),(74,38884340957047103400135936313234882695),(75,72845418376549429549342860),(88,1148554809948545121),(93,8412679160296561352741),(95,1491011),(97,9445818463007429746864),(98,292173496603584993957834391574),(99,118209647952019),(102,1400655222401368112),(108,38387564200851427920691238),(129,87970997739653),(135,2535603290470878943056945564057636),(137,2150128559605231334346751075393563),(138,21763099804354644795244548),(139,118211594543254),(141,549711270910478344306795102350),(145,1319590975911280644),(147,13245334269153927553118),(150,11806208975237504303121),(160,419247151880939454853230208444748456411142),(167,4503234731599910820776388678795406),(171,70428452356703584127434902),(178,711654512695975969),(191,9482495749231247278216),(192,222108194734179),(193,1148557008569901229),(194,140202162643094),(195,2072795),(208,1753254225954763819422961832527388271059811970501207703556),(209,10773348927599370608644),(216,99517413433477),(217,1031427681043259565),(220,810742502202318980),(221,1026915284316102788),(230,262460819745340580137078677510),(231,10847144907794660253702),(232,10847144912193109417990),(238,8781695141208258961583),(241,1035946123473518759),(242,1035923583082487942),(243,1035927981128999046),(244,1035927981531652230),(248,75264413921088933163139126),(249,14093884489946423025695),(255,12953493673),(256,37783101291044110716018729),(257,631419243840446821342454792354),(259,14020097521899197530172),(266,14462751817976295047214),(268,307041168527758110209454997532),(272,2576175540341064595609294572281909),(282,107598678058756990325727277),(284,16712032296),(285,1153060604975915181),(287,14093884496544566927454),(293,1067474069577007261),(296,4828598639107266825844091419660092787478790153),(297,2576145827361938038853907807453232),(300,11437512780695877312527),(305,128452426897000134244352014),(309,14093884498193632993367),(310,837769598330101906),(313,131957436235919),(327,277330607695589446404865884176),(328,14429610120),(334,131947905556497),(337,38388006895667805359087654),(338,8892384591956164354210),(340,14020097521899197530204),(358,1144052860663316666),(360,1387141674136010772),(364,3137905),(372,1396149973036613654),(376,11437512780696078565398),(388,126035017979635242799349786),(392,9335174003719268483232),(393,257522057164172478927826354196),(400,14020088509750529450013),(411,125358017388709),(414,9335106449725394895010),(422,16712032368),(423,1031424932129906845),(427,9298023808193998979227),(429,1135011022027219100),(448,8633945526239057166495),(453,106113543618696),(457,9408893424920318804130),(465,1144019871287656606),(466,9371810781190369296534),(467,14094316844858177691710),(469,888879336213870784220666568769),(471,26296534901074886576562205),(479,314473344338429959794820833318),(484,118209782218888),(488,631422266007399388426418774173),(491,8486470663288825053334),(492,1117020816129425449),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(503,980486596373007170792585642030),(507,125358017388676),(513,12027664488512367419398),(515,11806353092075787255839),(518,117661570228358),(519,126457663250566),(520,126458200121478),(523,93091568209844249846513669),(527,111225344864159682557190192),(530,15053020595190753755202),(532,923326993851793540),(535,932334193106534532),(538,129196978839605),(540,119860593524899),(542,119860593524832),(544,262470492037476332790507159556),(546,32519705027659348935003224510071125509804759826468),(549,129661279064764051601522700),(558,72544293960510362747142301),(560,933445177517486532621052477519),(561,38387896309799845997486127),(562,7261870196599025378302320429162534),(580,122060220588179),(593,1032478869355459468289835941907),(594,15638085797),(604,1144031963700273247),(614,69521167678161807717236870),(615,14966907031),(628,124826092304153396034289690),(634,14899929223),(635,1794203),(640,93091568209844249846685716),(674,1004424227301474462),(675,139652943757470),(677,12148088979),(680,20771479616327491572077834781940203566),(687,13208440776058035019846),(689,15436906723),(698,5192923331761425261500518847054021),(712,11806353092076257116189),(744,631425893486019157450286407842),(745,139653412757623),(746,118211661512887),(778,13429734148748914294828),(779,67103316016394208050987140),(780,13429788191944442740780),(784,1153061709319905485),(787,631424986680973997978596769954),(788,1080994217999302828),(789,1135039063399170220),(790,1135037413527748780),(799,13503521126143398363182),(800,1148557009912447198),(810,1144046262788341966),(811,1080995317645164718),(812,1144046262788145326),(818,118211594469559),(835,292173496529775496914805170198),(842,126458737123534),(858,139654620700759),(880,886400735498763035597200875593),(886,1053947328648847525),(893,3481957),(909,1720444884026638398),(910,38387453479834795660148768),(911,2576175538829575279709225532833823),(936,1751936540138848260),(937,3481897),(938,1787965337157812228),(939,21104030009139818081447655068085469228),(940,1751958533056086060),(941,1823994134176776196),(942,3318039),(943,38386973832963681350451231),(944,945855437886111891),(945,126035128903311657187844116),(946,1026921332502495364),(947,3514653),(948,11843318661460032880688),(949,1080989263283986504),(951,3318025),(953,107598382910851808959569961),(955,38387195256937462955900969),(956,3481873),(957,3514641),(959,77077913385024565716205728),(962,111225787599526599590420497),(963,16712032449),(964,118211594215559),(965,262470492037476332793191841836),(966,89464348029142593159110664),(967,3514655),(968,3547423),(970,12617949344),(971,1071984270166999175),(972,1720444882952634419),(975,118209782366374),(976,12282232979),(979,3449129),(980,1148555905367113890),(982,3547433),(983,1769972931565568044),(984,14352044320389790793794),(985,1783483730447679532),(986,14499618272979467206722),(987,1819512527466643500),(988,1842030525603495980),(989,14942340130748496445506),(990,881448370804924729784841445381),(993,15369732229),(994,7261652348470038079608838326902822),(996,881451091183207301929778298916),(997,3547445),(998,2924855),(1000,3137847),(1003,3449189),(1004,126035018231867610875183154),(1005,108207678930658481849253958),(1011,3547457),(1012,2576175541550174941234547688718396),(1013,93696104915640006664953897),(1014,886400735498763035597402202185),(1015,3318085),(1016,1026940575633997924),(1017,3318087),(1019,3449161),(1020,1144032512986611838),(1021,115457101809206640602046526),(1022,14610298737421724516418),(1023,3252569),(1024,136905372770497),(1025,4361032539338299644286884230332464),(1026,3383639),(1028,3449175),(1029,126457663250599),(1030,309521886523486869287005290556),(1031,18777597050402363529304283675741339692),(1032,314474553374993101358482817084),(1033,1148555906575147164),(1034,2031851),(1035,756685010740740136),(1037,12950091770787864870978),(1038,1026900988382969956),(1042,3514721),(1043,80273342496840),(1045,864771401797632064),(1047,3416421),(1048,3137845),(1049,14093983877),(1052,31133566412661804285370376),(1054,3449191),(1055,3481959),(1059,1134987379439861884),(1063,11437512798288398827539),(1066,1080944183911415920),(1067,999917327058518166),(1071,3481969),(1072,963850593599782998),(1074,124826092412252981700476978),(1075,819735405523927094),(1076,1035908187637710950),(1077,80273342496864),(1078,810728206269186100),(1081,3121529),(1082,14429905059),(1086,657604719426961424),(1087,1058464114294644791),(1089,137454121574547),(1090,279804976653788186214161260582),(1095,1153060609605869629),(1096,1032535084037082625523725967380),(1104,2535600817613557656686692804059165),(1105,114856402354971225879380028),(1109,14020088501504192159789),(1117,9372026932528314458153),(1119,126458266828947),(1124,114852565098911131373150253),(1125,7221300425026880611667086758289449),(1136,1148557009912176828),(1142,11437661434118532382758),(1143,711649014467035166),(1155,14020097521897922011165),(1157,4464580473187998277652),(1159,37783433390982034291671069),(1160,125352446599209),(1161,14094708658021262041135),(1162,419247152002633912475140212974032112369668),(1163,4685968444011913281567),(1164,419247152002633912475140212974033521770502),(1166,1026920232789541001),(1167,1310743),(1169,314473344264642967556929617951),(1171,13872496543863466237993),(1173,299616552193046385068060434461),(1175,940942028867007175288410374204),(1177,1148554810352263394),(1178,299617157098880736327386284070),(1180,79404434030883806236469449231226834069769747437486137863678820390),(1181,37783212016539602115731488),(1183,104466155495590),(1185,13208364209366676987945),(1187,1867923),(1192,824256599484973119),(1193,126034354072493372836585513),(1208,1117012568181407864),(1221,10921224649951651635208),(1234,122060489285782),(1235,887309742778802308),(1248,1116993323036344440),(1250,4612194980714644938793),(1252,314474553264218049226603929629),(1253,14899929271),(1254,14130737419306098114582),(1255,12282380423),(1256,1391648023146627120),(1258,314470019275912684102266372134),(1259,1441256888481579056),(1260,107598235332395619655786537),(1262,1116972980930379896),(1264,77077654900915705845399702),(1266,299617157098853693286393544736),(1310,1026941675414061188),(1321,11806208974138932191261),(1322,104465887043734),(1323,11806208975238779363357),(1324,14093884498194169839678),(1325,14093884498192558907423),(1326,9408893426020367302818),(1327,2353039321721917269672125079879748),(1328,108313439240333),(1329,106115020243101),(1330,1148536116574019782),(1331,7261870196598804012851693875413014),(1332,3383607),(1333,14093884498192760234015),(1334,3416445),(1335,14056855885013754445856),(1336,28318010464902690997973752619012672195767316824068),(1337,13208765042928458195045),(1338,1153061708313116883),(1339,126455112474729),(1340,66498963579883554308505740),(1341,11437535333329435811862),(1342,13023973324872827199510),(1343,140754468831452),(1344,11437512784544503603222),(1345,14429716627),(1346,1153061709319864540),(1347,140202162667679),(1348,3383679),(1349,3137917),(1350,314474553190408551085539557407),(1351,83021986971678),(1352,3121521),(1353,2535603292889062664220725840937040),(1354,981885336094474395),(1355,108203214782563847118823494),(1356,1724945185656176744),(1357,1148557007965921468),(1358,3121473),(1359,1157562001888608320),(1360,96718234826099057001496593),(1361,106113677393950),(1362,675614717339238430),(1363,2576175533993503016825790451154975),(1364,140204713124072),(1365,933445176853336168330711982121),(1366,1157494381789249600),(1367,2548021),(1368,1148518521434792086),(1369,1148518522240098454),(1370,3137895),(1371,1589806406750830624),(1372,2629941),(1373,15827743316089871400992),(1374,14130642861308592652320),(1376,14093884496543291547703),(1377,3137857),(1378,869283249371987996),(1379,2629943),(1380,284377893859581743626061815833913518716677039432286214),(1381,114852565098911131373248581),(1382,11363739315200122454036),(1383,111527760786504077349011494),(1384,12617949331),(1385,1459226207484157956),(1386,1802455),(1387,633902378470167539338148495518),(1388,14093884498192089227295),(1389,87421711728776),(1390,16980263069),(1391,1144046262788087982),(1392,3416373),(1393,287221736372624968617094840352),(1394,88521222914112),(1395,88521222914078),(1396,12953297032),(1397,1153060607592603709),(1398,3449209),(1399,3088705),(1400,139650191532151),(1401,2454463750954141672437497559515153),(1402,3383655),(1403,487335861376858580438606891988761142771753),(1404,14093884494344268505150),(1405,116010759012502),(1406,107900983300638041969311782),(1407,118207634505758),(1408,77380661420845722727334094),(1409,1153060605781213341),(1410,1040445326731427912),(1411,1400655222401368096),(1412,3121461),(1413,735374771010397199157640470569),(1414,37783433305389451108974621),(1415,309521886338902304169849552916),(1416,131956697145449),(1417,77682671352606235182931997),(1418,7895855029177391915049),(1419,118210252169382),(1420,270345),(1421,106389051217826614903808017),(1422,17114833145),(1423,15369650309),(1424,14899929238),(1425,12282232991),(1426,160950341023760704156727484438),(1427,114852565098911131708653601),(1428,292173496603584993957834522646),(1429,11437553318590417354790),(1430,38385793119740276106379296),(1431,314474553190408538990710325280),(1432,8855473082259450224692),(1433,2758699879593230740131686360809501),(1434,2629929),(1435,136904701436071),(1436,2271904730338006202848682145497134),(1437,544759510679549847462653173906),(1438,11806488217657465503775),(1439,1153061709319880926),(1440,38387896201690914952200230),(1441,2576138395792324455417543477428255),(1442,623994323983129723818510745733),(1443,9335106447525834768546),(1444,1157564205609951396),(1445,13614165527149926465544),(1446,14094467165),(1447,14130777986341454708796),(1448,11363716799950899028004),(1449,63145550647122476797166260155119534116),(1450,12282405028),(1451,12148162621),(1452,11437512784544503603238),(1453,11437553318590417379366),(1454,5152281742740121736583994464714894),(1455,76775423486547194581106838),(1456,89464348029142593159110694),(1457,89464680070542517336350758),(1459,14020097521899197399100),(1460,38388006895662307465281567),(1461,107598124629397786098835497),(1462,633898146528692003996467200157),(1463,15302287492),(1464,8120959063),(1465,287221736446443471758726266900),(1466,11437373174605322436639),(1467,309521886338974364513270726688),(1468,1144014365272825887),(1470,77379886400854259230040221),(1471,103366375415972),(1472,6641476438213530296372),(1473,129204898652212),(1474,3547447),(1475,15975411826677053276198),(1476,14362288224),(1477,107598936367221066481573956),(1478,1080989261941514281),(1479,8633945525140149616802),(1480,8633927506343123763357),(1481,968374535937245319),(1483,1157562001888608368),(1484,12148162733),(1485,79172421296209),(1486,9335097462319832473764),(1487,129206978355273),(1488,1153061709319880894),(1489,1720413),(1490,810710061843882036),(1491,1148524020133838998),(1492,1044961022799282309),(1493,8855148793948214386743),(1494,314474552304843223513463832608),(1495,9408965508355497320607),(1496,89464237222577360865640456),(1497,292173496603584993958035767328),(1498,118211593625623),(1499,14020088509750529458227),(1500,15790975927630359339028),(1501,7674566190327676371077),(1502,1605725),(1503,2548009),(1504,963858841480118288),(1506,1228833),(1507,93696104744499372399837215),(1508,287221736446443471758726299680),(1509,114852565098911132782731356),(1510,38388006895662307666608159),(1511,114852565098911132782338093),(1512,11806208974137992675345),(1513,9298023809293577765020),(1514,314474553079800153585719427120),(1515,1445689568937689110),(1516,19647332212727234408218646),(1517,1802309),(1518,309519165813126853029454643217),(1519,1761476),(1520,3137893),(1521,77380661380303427791585442),(1522,104465887019167),(1523,99517749076101),(1524,100617462030469),(1525,9445818464106941358256),(1527,2576175540341064627155384631164976),(1528,633898146528692006745246269599),(1529,1144019871287582878),(1530,1121523316177813670),(1531,38385793119740276307787798),(1532,633897844481704544924962390160),(1533,6288235307460345300722147330867218),(1534,13171538285660035973180),(1535,12617965749),(1536,118210789040275),(1537,14430027926),(1538,8633945525139679756445),(1539,109413689344135),(1540,13208332683068834390054),(1541,314470321470415540720478142508),(1542,93998336402091954316001318),(1543,14362288225),(1544,8670938079831362379839),(1545,172884213875445638383925584918761343156265),(1546,11208491143),(1547,99517749002373),(1548,118209782243382),(1549,13171484235866900856880),(1550,1693419988264484965),(1551,633896029395829624506663829661),(1552,108203399286036679835312198),(1553,14765072517),(1554,16711999717),(1555,140754200436967),(1556,9445863475360914858144),(1557,1040435979809603759),(1558,633896029395852146353091379345),(1559,107601666485341776270606372),(1560,103366240837765),(1561,126451958226985),(1562,114852565098911131373051949),(1563,2535603292889062655211326757535792),(1564,1153061708313157822),(1565,15235195044),(1566,2576175539736601708340870654853168),(1567,1085494519158849702),(1568,1040432131183132807),(1569,7895855044022208176169),(1570,8855256897381701705751),(1571,14161453220),(1572,9298023808193663434908),(1573,125906229543045),(1574,1153061709118161007),(1575,77078356174458869278744738),(1576,100617462079638),(1577,2576145825245948775514051426254880),(1578,108203214782563847118823462),(1579,963870386419851397),(1580,100615380787239),(1581,111225861386506744800010288),(1582,1080943079768596521),(1583,14130498728526183006240),(1584,810733703222796349),(1585,77077654900917355112841366),(1586,14093884496544566927422),(1587,1148524020133961878),(1588,77077913385045457242562722),(1589,1080943080238358569),(1590,314470925933343368481358725158),(1591,1482915),(1592,738667313830600773),(1593,1071984270167023814),(1594,77380587633865579531305157),(1595,14093884498194169970750),(1596,9298194926832661831741),(1597,1134992872836702269),(1598,131949516365865),(1599,140200014921887),(1600,140200014946463),(1601,11806488200064943783967),(1602,116011228913814),(1603,7896021713497137275014),(1604,14093884498192089202719),(1605,14093884496545103724606),(1606,138553766912117),(1608,819741998432395327),(1609,633901773896658357116427010258),(1611,9445881489758954578080),(1612,20771479608898340437291402634765606944),(1613,1720525),(1614,126035128867289459990429732),(1615,1080994217999302821),(1616,2150190453584585897409895756611588),(1617,1153061709319749822),(1618,14093884494344469831742),(1619,123314603042287727034376258),(1620,111225344864159682825683021),(1622,11806425149670160670752),(1623,122060220457095),(1624,869295345343127702),(1625,1117018059497611305),(1626,77078171589914098054824056),(1627,2535588436701712375976671587041316),(1628,16711983273),(1629,122060220211335),(1630,9150589481488032718968),(1631,74961333861926786544353400),(1632,981897982156210240),(1633,11437553330685045162015),(1634,93696104699460626541625351),(1635,1148557008100139198),(1636,2576128491667288936085707345477676),(1637,115457101795695840444506143),(1638,136905372475561),(1639,107599010140684363347304516),(1640,13221675141),(1641,1711506404651393084),(1642,14020097521898996146236),(1643,968387732626989206),(1644,14020088509750529458235),(1645,14093884496544902029359),(1646,1148557009375576286),(1647,13134604256868827963428),(1649,93696104699460627078701094),(1650,139104932995304),(1651,14020088509750529499195),(1652,4259615214973086965939501976721855834537443372),(1653,299617157098871729127997325380),(1655,11437841578103627202598),(1656,107598678076773038438522948),(1657,89464347758918367367462917),(1658,1720444884563615838),(1659,9445881516150925017278),(1660,14765711556),(1661,1400686012485501032),(1662,14905446628855839596585),(1663,108312969494662),(1664,11806479192865621934111),(1665,28317910111549796070685366212282779530186689921028),(1666,631425591586668718407416283326),(1667,14094172729670101811294),(1668,7932955736241568268447),(1669,118207567093831),(1670,118203875909655),(1672,14093884494345342009403),(1673,138553096552604),(1674,1144036915731349662),(1675,995374690807808016),(1676,2271899778577775274351287710793772),(1678,981902380337037398),(1680,257511175503540295367743766536),(1681,1148548762098712766),(1682,15385156583353704218684),(1684,1144032516946247830),(1685,1139537163991171100),(1686,15237582613718174720022),(1687,262463237744553761983627837444),(1688,77077913385040509440196770),(1689,8781690634858913194150),(1690,9335169515515287289976),(1691,15237582629114894598206),(1692,2535581006341135292622127065735221),(1693,122060219670551),(1694,15302541444),(1695,266401423530833523479219857332663364526229284976967724),(1696,314474553190408538990576066592),(1697,9445872508951535780027),(1698,9372080983420290474079),(1699,16712081639),(1700,17114800369),(1701,8634103167071704154309),(1702,1053967671761715406),(1703,2941239),(1704,122408425186410819356295234),(1706,14093884496544365264951),(1707,1761373),(1708,1004420922859913246),(1709,140204444623079),(1710,140204444623080),(1711,8228216242957416915008),(1712,1148557009912430780),(1713,1148557009912316094),(1714,111225787599528250737033264),(1715,9408965499558397796542),(1716,131955422757063),(1717,12617949347),(1718,16845807780),(1719,16712081601),(1720,1040449725516660871),(1721,126034796825896133218549828),(1722,108202698242201285109932073),(1723,11843341154166113714198),(1725,14020088509751603462235),(1726,139104932995241),(1727,70126220951332925597876358),(1729,255035295425001063863829135382),(1730,255035295166715117785609134102),(1731,2109625634075198725154377962881032),(1732,140204444623017),(1733,8523395679379461947524),(1734,14093884498194169970782),(1735,9445881521099398168751),(1736,8633891475896837357725),(1737,1144052860529279168),(1738,252559716987521837668862312452),(1739,16980582593),(1741,11437445232199360462895),(1742,93696104915636158038458375),(1743,1121527164670107874),(1744,114852565098911132446892085),(1745,131407076188294),(1746,2576175539736601708340871393149008),(1747,9445872513900143747292),(1748,99516540854405),(1749,15680241429891131244592),(1750,14429905056),(1751,126457663250569),(1752,1720389),(1753,17114800321),(1754,6198754580444501057576),(1756,118209782030471),(1757,122060220809399),(1759,1148557009173881022),(1760,10738606213),(1761,16980582641),(1762,118210789040294),(1763,111225344855152483302244369),(1764,126458804101254),(1765,1035946125889290374),(1767,10671497351),(1768,14093884491596093440062),(1769,115457101755155197662339103),(1770,139652406427798),(1771,139652406632606),(1772,1049447026616762533),(1773,1144036914724708510),(1774,14429520007),(1776,10738655367),(1777,1310855),(1778,141300197728391),(1779,1157533419083047045),(1780,1026920232789540996),(1781,140754200436965),(1782,140204444623077),(1783,1121526065091354820),(1784,14093884498192559169598),(1785,139104932782269),(1786,139104932995301),(1788,140204712665245),(1789,136905171460325),(1792,14130714927699797540944),(1794,13245334269154263154750),(1795,118210789040263),(1796,107598678099293235598630948),(1797,136347495702615),(1799,4612194980714980483113),(1800,99516540821555),(1801,11342708869),(1803,108314513285254),(1804,136904701681775),(1805,67),(1807,9445881521099398504670),(1808,17114521759),(1809,16712081577),(1810,12953313430),(1811,16980304077),(1812,1873563973359403112),(1814,1139548160517439645),(1815,115457101809195093984813111),(1816,14093884498192558989367),(1818,1148544913002610895),(1820,2039913),(1821,14647174191377277050886),(1822,11806479192865823432736),(1823,140754200355045),(1824,14899929286),(1825,122060220809351),(1826,2393557084698662332589892580884502),(1828,9335137996365948010660),(1831,11363757332347545362452),(1832,114856402354949784798199845),(1834,93091568047714663261249556),(1835,16980304029),(1836,138003609215111),(1837,77380144848956864553558185),(1838,1802387),(1839,11806488200064943972400),(1840,15369732301),(1841,16712081637),(1842,93696437024588977114882070),(1843,111225344864159680946511889),(1844,122060489285767),(1845,16711999657),(1846,111225344864159681416273961),(1849,711647912471830561),(1850,1396180210076278806),(1851,1080990362527146057),(1852,633901773896631326170330546338),(1853,126035128903311656718057517),(1855,14429716639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742598,get4 s2742598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc1938b831335 0x20a43f383b70772 0x1a5435185170ab2 0x280c52084a71aae) (w 0x10cc30184db163a 0x26d411c82870c02 0xd344f884910f0e 0x2c451086d10bb2)) (q (w 0x27c473f8b9e8163 0x1e1c4da816111fa 0x1e2a058c0b102aa 0x1b7c0a5c60b0c12) (w 0x217c5608ca50cda 0x18dc3ee87e31512 0x21fc38e83b70c72 0x7864e985f30d7a))) (q (q (w 0x1abc21a8c111791 0x13544bf8b370332 0x7844cd80f10586 0x1b442d38a210bda) (w 0x8e4143865b03d6 0xd342488787136a 0x1a8c15b80b1148a 0x280c3008603094e)) (q (w 0x94a0f0c9f109b6 0x28b40f186311822 0x169c11381e10bb2 0x8e414381eb0da2) (w 0x29141a68787136a 0x27c426d8a030162 0x134c07588fc83c3 0x129c0f085170a52)))) (q (q (q (w 0x29144f884db1406 0x55473f40b18162 0x26d4058816111fa 0x284c4f88b9f0f0e) (w 0x7861f48bbc8163 0x78e0cc86af05a5 0x7f2113c3691b0d 0x1ae4110422b966a)) (q (w 0x8e627c8c3c8443 0x1f221a6c057081d 0xe86356855d0332 0x10b6292863b0e29) (w 0x33f2219c7591091 0xd8c68844358eb6 0x1ecc0e18754886f 0x17f614383b08be7))) (q (q (w 0x17fe36c84e70de5 0x180636d831f0de9 0x8fa301c2310f15 0x2a6452c463b8dae) (w 0x1e72382c6a50d62 0x10fc33347598f5e 0x29b4306843f8de6 0x1e1e43b885f10e2)) (q (w 0x1eda3e4c759039d 0x3192422c36d06c6 0x379c5ef48499842 0x21fe0de82e890a7) (w 0x1622459c28713ad 0x18c411f88d78d16 0x258627d878a91fb 0x33a4bfc0dd0ea9))))) (q (q (q (q (w 0x1622067c7510efa 0x205212fc25704be 0x7b416940b18162 0x2e143e583b116b2) (w 0x243c1477d8fce 0x70c3ad481597f6 0x266e35b8c1c931b 0x6642ae825103f1)) (q (w 0x26d60bb810684a3 0x3fa4e9c1690259 0x6543db49d782e6 0x199c51b49df8f76) (w 0x280e14381fa93e3 0xf461e8834917c5 0x284e191819d05a1 0xbea0f6c1ed18a9))) (q (q (w 0x77c2d04a218712 0xe140c5822c83bf 0x2c417d82fd06fe 0x28e60108cf2945b) (w 0x2906010802703f9 0xb42522c2c305f9 0x332a55fc1930646 0x64c5384b358dbe)) (q (w 0x2192538c1990572 0xdac3d941818302 0x494052436186c2 0x11f43994b658252) (w 0x1ce44d64b7b82a2 0x64c19782d09707 0x2e7e15d8864972b 0x6025dec1c50b1d)))) (q (q (q (w 0x15e20c0c70f0c62 0x175c2bc470f8d2e 0x2c452e4bc38ac2 0x8b6058822c94bb) (w 0xe0204ac0b10129 0x2c45a243818162 0x2df60588b7c968b 0x2e3a5c8c0b11721)) (q (w 0x2c46024b8f8162 0x2fb60588c1e97c7 0x1bb25f8c0b117e1 0x2c41c946ed8162) (w 0xcf6058833c8727 0x2d7a5a3c0b1168d 0x2c46314b5f8162 0x278605889e0980b))) (q (q (w 0x30b2008c0b10021 0x2c400b4c118162 0x6e058801a802f 0x34c260fc0b11a99) (w 0x2c46a54c2d8162 0x323e0588d9098c7 0x313a152c0b10549 0x2c43bf4c4f8162)) (q (w 0x31a60588c688eff 0x39e25b6c0b116d9 0x2c43134c958162 0x2c605885d08c4f) (w 0x68a2e8c2bf10c9 0x1b6c2e841a3846e 0x32ae0bb88d08ba3 0x21b2665c2770795)))))) (q (q (q (q (q (w 0x3a46584ce18022 0xbfa679c2c319db 0xa1c33640f781ee 0x346e1b287b69a1f) (w 0x21a268fc01b108d 0x349e008801b002e 0x3382698c73f1429 0x1cba670c01b002e)) (q (w 0x3a41cd8ab30d36 0x4400d88169a97 0x2b160b98ac49a9b 0x8b26a9c55d0ad9) (w 0xb1456b439d873a 0x26c0a7815095af 0xc9c37e409b81ce 0x35e634782d2829f))) (q (q (w 0x347e00880171a3d 0xb4c0a0822f0761 0xc5c19187b69b03 0x35e66bc86f69b0f) (w 0x23426c8c55d0add 0x5c444e4d9995ce 0x5d444f489d82da 0x15c26dbc89d117a)) (q (w 0x10c408d4dbd8c0e 0x3736139811b8cae 0xe461cb83910459 0xe5e29d85430879) (w 0x8b26a6c0171a99 0x95c0e7437f86fe 0x3de0ec80f6839f 0x8221bfc38506fd)))) (q (q (q (w 0x1c5a6efc1d500e2 0x1a2c6324df78c72 0x37fe11b82d29bfb 0x211438b86610761) (w 0x1b5c19386f5179e 0x383666d83b09c07 0x1c3a70ac6390cd1 0x1c3e6d385e50c36)) (q (w 0x167a665c35d1995 0x27046024adf95be 0x2e645168b5e9383 0x2ad42c74a2d8586) (w 0xb7c5a38bd29c3b 0x1c5470c897a9c57 0x191c2cf4715847e 0x38663188c208c8f))) (q (q (w 0x211a719cb8b1795 0x18aa71bc07700e2 0x18ae2be857b08aa 0x8b2723c7e710c5) (w 0xb7c17282c5034a 0x18d40e485889c97 0x154630685509c9b 0x1112729ce47076d)) (q (w 0x96c38b44458d16 0x38361b68e0c9cdf 0x1cca70ac27d1c29 0x3602738c15104e6) (w 0x7a26c0c7e70f96 0x844106826584ca 0x10ce21986149cf3 0x209a3d4c7a91899))))) (q (q (q (q (w 0x265a626c0e301da 0x1b3273ec6bf0d86 0x2f8c1ea46cd8bce 0xffc2204e8182ee) (w 0x2ad46e844418802 0x3a1624b866a9d07 0x3a1e0b4828b076d 0xee2744c7690761)) (q (w 0xd946974e8b82d2 0xa2c6e34e8d86be 0x346e1af8d1a9b8f 0x314a747c36f1ba1) (w 0x2bd40204c538516 0x29c60cb8a709d23 0x2d72749c6050ee5 0x2d76329847908fa))) (q (q (w 0x20dc41687ad1d21 0xae42ae81990ada 0x60e0c18a5c9d23 0x11e46514e958e5e) (w 0x107a651c6e30e5a 0x9bc17f4e9790be 0x24665ca89189d33 0x1112370c6bf0dc1)) (q (w 0x1c6c38c86390c6e 0x16fc5234445966a 0x1642d04b35944a 0x36fe3288dbe972b) (w 0x3a6e50a85bd1419 0x3a7657a8a8911f9 0x16820eec26903b9 0x29746df426995be)))) (q (q (q (w 0xbba2d0c33d0696 0x2b7e3418681181a 0x6c0088017104d 0x350e6a182a4981b) (w 0x354a311c6230459 0x19343394d538b5e 0xecc56187989b7f 0x1a2561c369165a)) (q (w 0x2a24683406982d2 0xe761ca839c9a0f 0x2e8274fca891581 0x306c7044ea18cae) (w 0x33d45f08cde9837 0x2d8c5df8b5897c3 0xec267ac365037e 0x1c0a751c9530fbe))) (q (q (w 0x3742289c6250a26 0x3a82752c7eb0fa2 0xc2c1aa4ea19946 0x3aa613e8d869d4f) (w 0xd861b58e3b06c1 0xd82407c633101d 0x2d8c0fe8323007e 0x1f9c3d683b9076e)) (q (w 0xd862e08199050e 0xb5271dc19305a5 0x3aae15c836913a2 0x2762756c2c31895) (w 0x1b0c42749d98b5e 0xaa635282a8909f 0x30d2732c6bd1cc9 0x1a944934c358d5a))))))) (q (q (q (q (q (q (w 0x105e3578416924f 0xeaa3f6c6bf0fd9 0x1ae43fd43ab8b52 0x1fae36087ea8ff7) (w 0x2ef208ace1b0229 0x1ab45e74bbd8d82 0xe862d483a0979f 0x36f2216c6b90859)) (q (w 0x1ab46d04dbd8d56 0x53e356814e9b43 0x39325e5c6ab1795 0x35ac7254e4d8d82) (w 0x39ee3568e7a9c97 0x2b5a231c6bd08c5 0x4c04d4ad78586 0x2d763278b5c8137))) (q (q (w 0x52a2a8c5f50aa1 0xf6c220414b8bea 0x110635c8e9c87b7 0x203a56fc6c115bd) (w 0x31bc5af480f8bee 0x23f635c88fc96bf 0x38aa1c7c38f07a1 0x16bc74843d198de)) (q (w 0x306e2d48c1a9c57 0x602020c1990081 0x1af475241818e26 0x340e3608d028e27) (w 0xa57bc6c115ed 0x1ab456440038d86 0xb7c35084b49593 0x1fb2748c3530a22)))) (q (q (q (w 0x1abc58547ed8b5a 0x26e218809a9617 0x38aa1c7c73f071d 0x1ab47014e2b8d5e) (w 0x226c3498b869c07 0x2e1e3188dd113aa 0x3a762e685bb145d 0x1c1c38586e70c45)) (q (w 0x1b9e2988e8e8c47 0x102385caaf0fd5 0xc02752caf50ea6 0x353c2c64eaf8d36) (w 0x7d2759c2eb1d63 0x9dc0234eb58b6a 0x2d8c4c68d86808f 0x2e644e0498d99ea))) (q (q (w 0x27064a082c31d5a 0x15aa75bc91d0211 0x217c3e94eb98296 0x3af63a08c269d77) (w 0x9f6141827d0f71 0x2552725cb471c95 0x170c4ad4ebf9222 0x28d275fc9111d7e)) (q (w 0x27b2760ca290b56 0x2872761c5c30b56 0x3b0e76189eb0b6e 0x85e10b83170281) (w 0x27b2762c0d11cc9 0x2452763c9f30b62 0x1abc50982d1033e 0x224657088909427))))) (q (q (q (q (w 0x1e7401fc03f03a1 0xc5c19182570f5e 0x14242868d4c83a3 0x3b2e2558adc9d93) (w 0xeda2d0c5a11535 0x532754c3b31d52 0x142469a414d952a 0x99e133822c952b)) (q (w 0x112a69ac4550965 0x112e30483eb0916 0x3b3618e832f0f6d 0x7f2280c6af0a01) (w 0x6c1f04ecf850a 0xfc4768c439002e 0x64c0014ed387ea 0x17044f540038332))) (q (q (w 0x33f25c6cb8d13e6 0x33f61dc83b306c6 0xb9c05f82b90005 0x14242868ce08007) (w 0xcc01780ac9dab 0x386c06743f787ee 0xde40df8b58819f 0xa1c14588a49daf)) (q (w 0x3b6462e89629db3 0x3b6e19288d09db3 0x254a06ec0dd1989 0x32c3ad4bdb97b6) (w 0x1640824cc58192 0x10240428bf500da 0x21ac21e824b08ba 0x1a6401984571c5a)))) (q (q (q (w 0x2b7476584bb09ee 0x234428881390276 0x26b475e8315064a 0x331476640599b2e) (w 0x4e64e881e2810b 0x105a125c2b903c5 0x12a425944098196 0x3a4558445d8a12)) (q (w 0x1404065804093a3 0x1f4c5708753107e 0x19da662c2b90f9e 0x1a8417c4ecd88da) (w 0xd2c52e80b09dbb 0x262419288c48163 0x86c10f839e9dbf 0xe541cd826c9dc3))) (q (q (w 0x1f2c51c8500872b 0x38ac6a988370f5a 0xae435785af0332 0x1f2c0f14e2b838a) (w 0x38ac44781e29dc7 0x1b94769488f8572 0x24c2387cda70e1e 0x1dca499c18f1266)) (q (w 0x484280477387d2 0x3b9626f89f88243 0x66e0cd83ed0add 0xcf4311456f8b8e) (w 0x1424286843c8c47 0x39de73b8ec69dcf 0x1172346c68d0991 0xf9222ec6e518ea)))))) (q (q (q (q (q (w 0x16d44f644398872 0x210a63ace9d13e6 0x7141284e9d9dc6 0xa6419e42518f5a) (w 0x2dc626e8b709d8f 0x3b8e0cc8cdf04a1 0x3b3a774c279076d 0xdb47744ecf80ce)) (q (w 0xa6e14d822c86db 0xac2181c3030f15 0x71422042b1847a 0x35ae6b5890c9dd3) (w 0x2a5a775c0e91459 0xee21ffc63307fe 0x209a194c32904fe 0x269c0844eed80e6))) (q (q (w 0x1d1472d4eef8976 0x62c022887c9cb7 0x6400780150312 0x35606a897e808b) (w 0x25fe2fa85f713e1 0x15c24f8c35f0f5d 0x15e22b8c023004a 0x26ba228c451089a)) (q (w 0x26a2778c9b10b56 0x27e2779c9b10b6e 0x26ba77aca350b6e 0x295a77bc9b70b7a) (w 0x3546ce4a57864a 0xd7c68d87b30eb6 0x14c406d8d2c9df3 0x157c2608dd09df7)))) (q (q (q (w 0x1b8277ecaf51512 0x311c25a4dfd9bfa 0x2bd45448dfc9dff 0xaec10b4dfd8c62) (w 0x28342e189e8842f 0x1c2464f82e29e03 0x327e05c80ce85c7 0x3c0e3a087451371)) (q (w 0x285a782c4db1351 0x59c5e44e0b9c16 0x2dc47054f07864a 0x3c2e26d898e9e13) (w 0x26b2786c6d11e11 0x136c4b94f0f9b2e 0x17bc6e185ec9e23 0x136c4aa45ef9e1a))) (q (q (w 0x3c4e3678f089e1b 0xd8c01f83230eb1 0xedc0fe8b610772 0x1f9c1b687ad0332) (w 0x17bc75e8f08807f 0xee455c81e28eb3 0x233255cc167064a 0x136c4f54f1589b6)) (q (w 0xd437f84ba9e2f 0xb0c3b28b5505be 0xbfc07488f49e33 0x6f41ae836f1e37) (w 0x234419288850272 0xa1c15b86a115ba 0xdbc5f288f49e3b 0x10741154f1f86ba))))) (q (q (q (q (w 0x6642e38ea30762 0x107657c84448457 0x14c4222c8371136 0xc940aa8d99007e) (w 0x3c7478f822b00b2 0x3c644bb81990d5e 0x28444e3858105ce 0x286c35d8a0d0b8e)) (q (w 0xfe4ac82870e6a 0x1e8c1db8b1903f9 0x2be61b48efb0fba 0x1a8425b8c9b066d) (w 0xb8219bc2e505be 0x12d425d86a11bb2 0xcde19b83510dfe 0xc946cc819915f1))) (q (q (w 0xcdc4bb822b00b2 0x1b4401f899306d2 0x171c39a8a1b0bde 0x285414389e9141a) (w 0x3c2478989590eb2 0x25a41b4894c807f 0x38b422a82e280b3 0x2b7425d86990d42)) (q (w 0x27e2115c51106a6 0xcdc36842e389b6 0xd4e26d803e866f 0x4346f1802f104d) (w 0x1d7c1b0844495f3 0x5540b688f106de 0x144476584bb15f2 0x6644f78e1b0b02)))) (q (q (q (w 0x1aec5c689eb0d5e 0xa1c39a89f90a42 0xd743cc436193e6 0x1f744c78a8917ca) (w 0xee415b82b911e2 0x59c1928ab90072 0x14841438361119a 0x25544b989f913e6)) (q (w 0xfc19b835313d6 0x17bc3ac8f130e6a 0x365c782403f9e12 0xfc787803f1e12) (w 0x6f44a8403f9e12 0x1b7c1b98718866f 0x166c23a865686a7 0x1a6475784d904de))) (q (q (w 0x25fa1b0c72f0e62 0x3012222ca370922 0xb0c49b8b9901e2 0x36cc4d9459b9402) (w 0x28dc51f8a1f1c1e 0x17be6ad8b1d184a 0x1d664f784e11421 0x257c2f7859b12f9)) (q (w 0x1d6451d8a2b1cd6 0xbfa2cdca431332 0x61439284d51016 0x16044e584a70d9e) (w 0x13844f745ef81e2 0x266450085ef1476 0x1b222cdc59b1486 0x166c50845ef90e6)))))))) (q (q (q (q (q (q (q (w 0x25f46d089b28b37 0x1e6664284d28ebf 0x169c222c44513dd 0xd7428b871a90e7) (w 0x135a4a8c2ff10ae 0x319428b8a2b0b32 0x257e2fb85fb0e36 0x135429f8b371015)) (q (w 0xbec47d86a109a6 0x25444af835d06de 0x28dc43988591512 0x370c50886d11366) (w 0x21ce07885f71b2e 0x1e242398599081d 0x1a8436884d309aa 0x55a4afc0f105f6))) (q (q (w 0x169c4ea8a2b094e 0x3c436885f70bf2 0x257c17a835d037a 0x1ae4702858a85eb) (w 0x1b442d385991456 0xbd428b84d707f2 0x3c42fc85f70bf6 0xbd64af835d037a)) (q (w 0x224c5368d570de5 0xb0c4be86ad12a2 0x21cc51f82f505fa 0x3c42fb85fb0bea) (w 0x17dc2dc893485eb 0x1d6451d458b8bf2 0x390217ac99905ea 0x1914639475988d6)))) (q (q (q (w 0x280417a859a90e7 0x149e293855885eb 0x17ca2cdcf1112e9 0x13f406745f3837e) (w 0x24d670d87550ffa 0x3682088c1110611 0x2a2444687170cc2 0xb5475587c10f96)) (q (w 0x1af436b86ad0572 0x25fe2e6841e92bf 0x103a4ccc2871571 0x275626984d50a7e) (w 0x1a8a491c3251245 0x33c20c6c18d031e 0x11d433b4a37905e 0x2cde3588a0a947f))) (q (q (w 0x1bf2639c07b0219 0x152237cc6f90cfe 0x13c626b84d509e2 0x321629286370e35) (w 0x376632784050b39 0x183e30786070281 0x2cbc1d98ac71ce9 0x346c5944b2f86d2)) (q (w 0x196639486589653 0x20bc41e81ed0ad9 0x18c45ea8893112a 0x181c355855d0c76) (w 0x22b40708eec83db 0x4340838de311e2 0xd2e1a583808e53 0x134a1c0c3311c75))))) (q (q (q (q (w 0xe9e34c86d5074e 0x109268dc6a11935 0x1a842684e0589f6 0xf8c1f284d09c77) (w 0x2bb473a86c89d47 0x39d63ee87e114d2 0x18663dc884d0c31 0x1f72426c48d1951)) (q (w 0xc9401c4ca99a6e 0x3aae2818c3c9a6f 0xe25b6c74716d9 0x5dc5b64eaf864e) (w 0x3bb636c855096db 0xc8628183210dee 0x25fa776c6db1dd9 0x199a567c5b5159e))) (q (q (w 0x14dc6704efb901e 0x3a744a14f0f8a7a 0x1e415a4943903a 0x5410e820b1cf2) (w 0x88e111818b0312 0x218c49487e71d15 0x16fc193828b1cce 0x554547810a856b)) (q (w 0x1f9c1d883b906ce 0x1e413b866910c6 0x181c15a887d008a 0x21d443384bd0b7e) (w 0xc9c00c8015001e 0xad465c892c856b 0xb540108d02856b 0x1f2c1fe81fb0702)))) (q (q (q (w 0x218c5678b850f5a 0x21a44bf81c50d82 0xa1c4968c251252 0xad440b8e0f0b9a) (w 0x219c15c89371236 0x6400a800f10ea 0x2c744a283270d5a 0x24cc4a18816856b)) (q (w 0xad442a8d891bda 0x3c43a88670572 0x25141938019002a 0x1a1c00e42b5963a) (w 0x21f40ba80d1151e 0x17c033810d0212 0x7600a800f0032 0x2f1c1dc8a8f1789))) (q (q (w 0x1e8c3a98a690fc6 0x714360801d03f6 0xa1c4968c2510d2 0x3c00c8e0f0b9a) (w 0x7619382b9002a 0x3a241b38e2111c5 0x16cc19389290922 0xa2c022487d8c0e)) (q (w 0x179c496404584ee 0x1142c0887d0446 0x24f425e801d1212 0x21d443389451a92) (w 0x209c58e8c6f10da 0x5400780191056 0x24c42f0859e8447 0x24f400e89090446)))))) (q (q (q (q (q (w 0x21b415a862f1a92 0x2c746378867128a 0x20ac0c7818b10ea 0x540078827097a) (w 0x1764315401d8032 0x8743778e0f125a 0x62e49e818f0312 0x63e1b4870b16a1)) (q (w 0x3c00c8c1910cd 0x6640c7421d802a 0x178c2f4881d102e 0x3c00c822110aa) (w 0xc9c356891b002a 0x17840c58816831f 0x640c789310bba 0x24320c5c015001e))) (q (q (w 0x1b440c5818f98de 0x5400780191056 0x62e10e801d1292 0xa1c3188e970fa5) (w 0x309440b88690fd6 0x5400780190bce 0x29ca110c5a706d2 0x2a3c42c84d715ea)) (q (w 0x94c48b841f0a2e 0x160431885ed008a 0x169c49e8827097a 0x540078019103a) (w 0x2ae472b88c0808b 0x24c42f08817050e 0x24f4110881d008a 0xda46e186d11252)))) (q (q (q (w 0x31bc43682b91292 0x640078015104e 0x740c58945043a 0x5400780191056) (w 0x248426d8928803b 0x764a0801d124a 0x3a82022c3270761 0x2a6438b418b8e6a)) (q (w 0x1a9436b86b1043b 0x209c27089288443 0x88e00c8015001e 0x1be2129c81b0a69) (w 0x135215ac4bb09f2 0x129c07889cb1b92 0xfa42b482b48a6b 0x76111801c856b))) (q (q (w 0x1a522b4c46b081d 0x365c166843109e6 0x136c43084a7031a 0x8a400a800f0032) (w 0x742c089291242 0x7411189411b66 0x7b62d781ec89e7 0x178648683471ad5)) (q (w 0x24c2315ce53083d 0x28f2385c4f3184a 0x36cc166842b09da 0xdcc688418d831a) (w 0x1c2c6cb818c859b 0x744a08861094e 0x3c00c84e109b6 0x245a007c229002a))))) (q (q (q (q (w 0x3c49040158c62 0x6627d8d7a801f 0x1f1a0c6c2cf0bc1 0x8a615c87c11d4a) (w 0x1c4a007c00f1251 0x18c4110442b86f6 0xf845ef45e18b62 0xf8425b470b801e)) (q (w 0x312389c00f07ca 0x15aa40dc2b9064e 0x16d477444138826 0x20fc44d88fc903b) (w 0x19b2413c7d3170a 0xd62415c4970512 0x2156185821b071a 0x1ee42a883350de9))) (q (q (w 0x39458f83e6866b 0xf9e34e84d31c86 0x21a607180ed10c1 0x21f6039806d10c1) (w 0x2306038807710c1 0x1f7c471ca6d0df1 0x1be454e8cac921b 0x248625282e49237)) (q (w 0x2b845368bb703c5 0x24ce0b48bd0925b 0x24de5708a6d1af1 0x24f6142815d0771) (w 0x1b2a4a1cad51415 0x29fc34c84550aea 0x286a22ac4b50976 0x1b2e505857585c6)))) (q (q (q (w 0x151c23f494995aa 0x151e49086d088ff 0xb8c5054ab98d42 0x21ce202887285c7) (w 0xbc258fcd471469 0xd425d4bb7838a 0x2d423880aa97a3 0xa5c5f140ab82f2)) (q (w 0x129c25286d082f3 0x3ad214bca1b05c6 0x14e44d242e3850e 0x1ab41938bc888e3) (w 0xa1c2e6862a9793 0x344614380449833 0x23214bc297149d 0x1f2c44482d30d1e))) (q (q (w 0x181c70488370df6 0xd425b4d6b8d5a 0x13844fc4d79894e 0xa5e50d82971af7) (w 0x135427584731da5 0x13426e4c4a71b16 0x135a729c59d08f2 0x35fa73cc47508f2)) (q (w 0x2ac0084b95972a 0x42055c50f0a16 0x34f2745c50f0a16 0x13bc08e4e97894e) (w 0x4dc1ab813a823b 0x7bc4768104826f 0x58c1dc41ef80be 0x13fc77d4357865a))))))) (q (q (q (q (q (q (w 0x34e424886010db2 0x17a45258607011a 0x278c4fc85ad0da2 0x25a42ae882f10b6) (w 0x1bec44482b503c6 0x1f2c5a88a290572 0x23619386ad106e 0x293a476cec10d91)) (q (w 0x21c42c088ed011a 0x66c35686c1105e 0x38ac0f186130452 0x1aac2dd82b9064e) (w 0x237a046ca290aba 0x3ac0988905164a 0xc54668810d01a2 0x248469e802f056e))) (q (q (w 0x261c4a18bdf05c2 0x1b4414b81c5011a 0x34f2046ca0b094e 0x2344d185350016) (w 0x178c5cb8747137a 0x282c36884a70d9e 0x388c4b489f909b6 0x23632d8b1f0b02)) (q (w 0x2360468d7b149d 0x2bf20cdc50b0969 0x16bc2ae89d9038a 0x237c56e8a5091db) (w 0x8a24a1c327064a 0xae40f188ed07da 0x119c38b41e38d82 0x12454489351c62)))) (q (q (q (w 0x14143ee80270192 0xecc5e48b73018a 0x1b5c15c8b2d1a82 0xcb435683690d7a) (w 0x23b658e8a1887db 0x246a096c15d0259 0x35443db49e398c2 0x2c7e07284d495fb)) (q (w 0x2c9621384310a29 0x13ac236844f19c1 0x31845a78e30972f 0x3a762d98972969f) (w 0x3a863c28e470259 0x1b5c52d8a8b1795 0x2fe65fc872c9517 0x21b607780e510d9))) (q (q (w 0x166a1d5c3ab0abd 0x25d2752c97710da 0x3b064bb8eb589b6 0x25dc4b98bdf1d69) (w 0x216c3458d729dd3 0x181c35586671526 0x3b0676089729ae7 0x1ccc4c385291515)) (q (w 0x2614351826d061e 0x133c60f850909da 0x25e42c984050b2a 0x1562187c96b09f2) (w 0x230c0b384cf94fa 0x26146cb8add12da 0x29944c38a8b06f6 0x134428b84eb183e))))) (q (q (q (q (w 0x3ac4b588e7061e 0x3ba42588ec101e2 0x3a9400680d109f2 0x260424885d912f2) (w 0x25dc36889730bba 0xc3c56a8eb4861f 0x25b2187c97712e6 0x44c09f45939b66)) (q (w 0x3661b480d8827f 0x312752cb1d1309 0x3ac4734eb5856e 0xda40e28b869dd3) (w 0x2c825c3c5b50d72 0x3ba628b85291dd2 0x22644128ba30ab1 0x230c0b38ee91ba2))) (q (q (w 0x3a944c384a71cae 0x25cc6be89810922 0x3c444ba8d9712da 0x3dc4ea4efb930a) (w 0xdbc4b588e701f6 0x25b477d835d06d2 0x261c4c284a71b2e 0x160478889751d4a)) (q (w 0x3e40798ea281ef 0x39ac4bd4ea39b16 0x157475840f781ee 0x7144bc841905d2) (w 0x25ec1fa85590b76 0x2f7c27c86bd14fa 0x12d44b58b79061e 0x3ac43680f111ce)))) (q (q (q (w 0x3dc4a5897301a2 0x26146cb896d02ce 0x25d477484a71186 0x3de75289871e22) (w 0x3a966e185ed0da1 0x3dc08b8ed515a9 0x3c444ba8985094e 0x25d472b898481ef)) (q (w 0x119207bc0f71e22 0x25da232cb85107a 0x104c54b40f781ee 0x22044438af50fae) (w 0x1c544bc44138aba 0x207c5368a891796 0x102c70347159042 0x3ac607d896a930b))) (q (q (w 0x140c24b87150ab1 0x5dc0bd88c3114e 0x1c5607b86d702aa 0x367a2c9c3a90b25) (w 0xafc2f94c399872 0xe3e2a0838e9dab 0x325e0bb8c971d01 0x22522c9c5931305)) (q (w 0x1af438b889b08ca 0x3a060688b2088cb 0x2e946d24adf95be 0x146c2928adf0aa2) (w 0xde41b9896f0a2e 0x260407b86d708ca 0x1a4c2538af68a4b 0x209c44a883d0b12)))))) (q (q (q (q (q (w 0x1af407b85251b1a 0x166c6ab8981038a 0x35bc2c989871306 0x35bc59845259306) (w 0x261c4c185810a4a 0x1d1c61345258b26 0x2a2c73f88e695bf 0x129c7748ba30e2a)) (q (w 0x1af44b984db12ea 0x2b7c4c08593130e 0x14944bd8c2512f2 0x1e62292c98301ee) (w 0x14a4473838701f6 0x13ac25a47158a2e 0x4f46ea47998a92 0x14944b5859301e2))) (q (q (w 0x1ae470e863a95ef 0xfe42cc897b1662 0x1a840de86d109aa 0x239c1c38cb105fe) (w 0x3dc38a80f115ee 0x14944b58593130e 0xe1e2cd865b1306 0x260c1c38d6f1301)) (q (w 0x25ec6128978870f 0x1d1c4c085b50b82 0x260c1c385a70da6 0x309474e897a870f) (w 0x16fc4b945259306 0x25d2292c52512f2 0x124426d8a931aae 0x181c7358b3112e6)))) (q (q (q (w 0x261c36b89790d56 0x252c4c180f70b26 0x32e4292865b070e 0x14961c3894b1306) (w 0x252c2928ccd1301 0x2f8a1c3c983070e 0x3042292cbf10532 0x25da0bccbed02f2)) (q (w 0xcf46a14387870e 0x13844b942998532 0x317c52c433d92ee 0x372406086a28b27) (w 0x129c25a84b709da 0x18745e144ed8ac2 0x34276459b9da6 0x13b678784d2801b))) (q (q (w 0x25da30ec5ef0551 0x1cfc70f471589c2 0x1a94630892a9297 0x2a9e2948aa695ef) (w 0x355253aca7514c9 0x154410a4b3186d2 0x339c37988c90f5e 0x19f435c846904c2)) (q (w 0x2a240a18a590e36 0x208440f879114da 0x14a41b785591052 0x3ac4d242158dae) (w 0xcf4367898284c3 0x19f6788897688d3 0x3902464c6071a1d 0x239a5d2c44f1ad2))))) (q (q (q (q (w 0x59c10a8b2f1d62 0x2c844618c6101a2 0x13e44be896f0a16 0x1cec4c384e501ee) (w 0x1d646708469174a 0x25b433e8975089e 0x260c2408b97070e 0x212210ac977067a)) (q (w 0x11a63188af51512 0x120635286b11021 0x3742272c4971635 0x12c6ce467d9532) (w 0xa663a282988097 0x3a520c1c1831945 0x1ce40c148118e72 0x161e1fc85868307))) (q (q (w 0x376a424ca7b1661 0x14f466e496f884e 0x175c43949758c92 0x188639b862090e7) (w 0xbf24bec5311515 0x1c1253dc2cb01ea 0xbc5ef4a9986f6 0x3b425cbc86d1637)) (q (w 0x2b545ef8c9b09d6 0x129c5908833022e 0x28dc42d4b97972e 0x1aac2d687850c0e) (w 0x28dc6a48980946f 0x229c2498aa7130e 0x103c592847700fe 0x1bbc078896b01de)))) (q (q (q (w 0x13e4187897b07d2 0x3dc25384b5042a 0x25dc1c3896d02c2 0xfd44bc80eb11ce) (w 0x21b44c18bdf12e6 0x2a9c03f8b80861f 0x152428a898708f6 0xc3c26884eb1e1e)) (q (w 0x13e410a816112e6 0x25b43778c9b12ee 0x260c1c380f7096a 0x3ac473886d094e) (w 0x25cc38a80f112d6 0xc3e2538116842b 0x13b238acadb1185 0x129c10a89871936))) (q (q (w 0xe1c3778d9289db 0x260c07b84ed0e1a 0x1c543cc486d867a 0x220468382fe8e2b) (w 0x1aac5a78b6712d6 0x25ec40589790d72 0x1b5c3688d470bc6 0x1c5408f832d01ee)) (q (w 0x2e8c276870d10da 0x25b426a81170a2e 0x260c1c380f71642 0x129c5cb8215067a) (w 0x85612d87b681ef 0xcf66e88c5911f9 0x33da103c6a5040d 0x9c459f43878e7e))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc371872f192a 0x1c561b489d289db 0x2bc0598175010d 0x20bc536892e810f) (w 0x3a3c55a855e8167 0xe2e075838a8e6f 0x1bf4345804b0c1d 0x1f2c5368af50dee)) (q (w 0x21c443780c9170a 0x16c4364890b10f6 0xccc15c86b70d4a 0xc2c11e82668b63) (w 0x45c6d784d484cf 0x1ad635a8b368617 0xb5a00cc6ab0031 0x1f1c7328bfb0172))) (q (q (w 0x1af41b482b90fa6 0x10342398d668dfb 0x77e20581de881b 0x21b64ab8a031409) (w 0x6ca453ce0b140d 0x31020d9c37f171e 0x27845af48c381da 0x23d2473c2c31732)) (q (w 0x15e247ec8b102ba 0x2bc0be490b9da6 0xf741ef8b9e925f 0x18fc42887b50f5e) (w 0x95433184470466 0x3684669846709ce 0x1c5c1d886c916ce 0x1f7c438888d1916)))) (q (q (q (w 0x1f0457087cb1512 0x1b5c35286ef0d62 0x139c59c43dd864e 0x1c5c12a866108ce) (w 0x1f9c35883b11916 0x334c4378a8910f6 0x1b5c6d084470dde 0x29b4352832716ce)) (q (w 0xb24376425590e2 0x18fe6408eea87bf 0x1a3c33f8cfb1655 0xb1c38946618d62) (w 0x198e17281b705be 0xbba111c22314b9 0x13520e7c2ed039e 0x1f6c39946ed881e))) (q (q (w 0x1bd236ac6d50d16 0x1f6e19583b10466 0x214615c837b1681 0x196235ac6c50d69) (w 0x3c4434465984e2 0x98629c826090d3 0x18020c6c18d0621 0x1af41a943118d5a)) (q (w 0x18062578b1e86a7 0x6ca166c6bd0599 0x1d1431141b3870a 0x37636180dc8c47) (w 0xffa22ec50908b9 0x17d430c43ff8d7e 0xe0635683808c33 0x2e4a4b5c4051ca5))))) (q (q (q (q (w 0x14f453a496d81da 0x1d66236875892e7 0x28b2020c2b90081 0x16cc6fe497798de) (w 0x162e359858a92f3 0x24da4bdc6b71ce9 0x1ae423449378d5a 0x239e63788e688d3)) (q (w 0x104a496c6ab1259 0x1b0402544138b5a 0xf5e08b83d68097 0x9424c0c5af1dc5) (w 0x1ab430742518b5e 0x107666f841c8c1f 0x28ca4c1c6bf1df1 0x265a4c3c9f70b6e))) (q (q (w 0x1eda501c98f0b6e 0x298409b4a2d9bee 0x1d7e2fa875e826f 0x2986111801d0725) (w 0x29d669385b71819 0x2b6e46685b711a9 0x259a58fc0110e25 0x2d4259bc9f70b9e)) (q (w 0x1a941988207046e 0x21c4536887b0f96 0xcd428382a8969f 0x109436b86a50aa2) (w 0x3122154c7b11032 0x199443343358436 0x283a283c3e307ca 0x2f2a332ca0d13b2)))) (q (q (q (w 0x338c0fa48198dae 0x394077886a96bf 0xc1c18282ec9703 0x940108312860f) (w 0x2c2c5a881f90452 0x6642ae82b9038a 0x9607e83008043 0x1c3c286850914e9)) (q (w 0x396c3a2867508de 0xaac76185a70c36 0xd62180ce7714ee 0x5141d143139dc2) (w 0x2e1444b88488747 0x1c3e1b48843107e 0x1e32424c2b916e5 0x145c740478d8b8e))) (q (q (w 0x29de2da8c5a94eb 0x299a585c3f517bd 0x21ec4378b8515ea 0x80e206820294cf) (w 0x2f92206c4e113ed 0x20045134b938596 0x2e5e2e685c71492 0x7e40fa82890229)) (q (w 0x260e6cd8982822b 0xaca5cfc2851a41 0xf3c11e8bf91852 0x30e2159c38907a6) (w 0x1cba5d2c73b0c86 0x27da29dc6e90a76 0x2f8e50c8bcb89b6 0x2e6418683350459)))))) (q (q (q (q (q (w 0x12ac163876115a2 0x2d440428acc861b 0x1b442347618d52 0x3944234be580e6) (w 0x1a846f4484781de 0x28225f6cc251a7a 0x309e4238c1197c6 0x1b2434186811d65)) (q (w 0x1a0e0e286b71556 0x41c0868da9184d 0x30e626d8a089853 0xc32620c40d1431) (w 0xc3672e8ad10262 0x1b4425381311241 0x5f426d8a0915aa 0x3104526830d17ca))) (q (q (w 0x30a450c89450752 0x32ea186c10913ee 0xbc689807b09d6 0x282456a8bdf094e) (w 0x30a40bd817717c6 0xc344dd49458212 0x38dc084430d928a 0x2932186c30d0a96)) (q (w 0x3c46084945881a 0x385a5f2c30d1342 0xecc5ef80ef062a 0x2cdc26e897b1412) (w 0x26ec1b380d11432 0x2bc6a38d68966f 0x13ac11e86951c76 0x2c946898359013e)))) (q (q (q (w 0x4c4162817d066a 0xd40198e1705c2 0x129c077884708a6 0xc340808ad517be) (w 0x315c613423d9852 0x55459b8a4d047a 0xb9c614830d1206 0x1b3c4a24b3797ca)) (q (w 0x28245ef88471bce 0xc3450c8b3717c6 0x293411e8c10861b 0x8f618681ff1882) (w 0xc3611e80eb1821 0x2516419802d188d 0x282425384711a25 0x8f40b6830d17c6))) (q (q (w 0x2bbc096423d9852 0xc361b386b70d92 0x1a9c2d5855d19d5 0xc540c88cb68b57) (w 0x2bbe30382df05c2 0x207c4178a890839 0x24341dc4b379042 0x9fe13f832b0c26)) (q (w 0x1622486c28b06ad 0x3125f2c6350382 0x2cea608c31b057e 0x29e409b821f048e) (w 0xa9c14d41378976 0x226c3f38714848f 0x3dc760429b9c5e 0xa9e6a38d9281ef))))) (q (q (q (q (w 0xaca2c8c3690b21 0x34ec174417982f2 0xda40e285b91556 0x2bca159c87b170a) (w 0x57635b836702ba 0x26421a6c4770699 0x281a53cc15b154e 0x21a452a4aab981e)) (q (w 0x1b5c5864af39d5a 0x2e143d68b5e961b 0x1dfc07b4b3b837e 0x2d7e5c780f68eff) (w 0x2b2a1a3c34701ed 0x198423244438886 0x2632330c369038a 0x1e9c1768a410172))) (q (q (w 0x1f7c3f08a691122 0x1af42e082870fba 0x1a2448c2b906d2 0x343c0e185710922) (w 0x1bec42f81f503fa 0xedc59e86fd0ea6 0x1abc2e089c31122 0x361c3ae876f0332)) (q (w 0xda414382b90272 0x15c635e8cf51402 0x1f2c17680b90a01 0x52c652889b170a) (w 0x2634034897f0c6e 0x4e46c3876f062e 0x1af467a83690572 0xa1c0fa81c303fa)))) (q (q (q (w 0x105a034c1990b82 0x45208bfb155e 0x1bf43a9885f00d2 0x1abc2e089c302c2) (w 0x4e46c3875d0332 0x28041b482870572 0x1a62b886bd19ea 0x18dc5448ca50295)) (q (w 0x1a41db871d0fba 0x361c2b886091aa2 0xae467a8139062e 0x1af414389c31402) (w 0x21f4082406986d2 0x5b405288af082f 0xc2418c88cf00fa 0x24405b8001017a))) (q (q (w 0x197c29484b917f6 0x52c36f843706a6 0xbb40e181bf01a2 0x1f7c305870d1656) (w 0x1dd43f1877914d2 0x1ec43b887b50f02 0x28044e186bd194a 0xedc3ee8a89190a)) (q (w 0x63048369050e 0x434782bf1459 0x28046528c850f76 0x182c30486bd1386) (w 0xa1c1db87dd1512 0x2822000c9fb06d2 0x59c46786071d22 0x27ec000806901ee))))))) (q (q (q (q (q (q (w 0x1f6374872e8003 0x9c06980d7019d 0x13844f54091818a 0x1e2c6fb8d18814b) (w 0x2de52c871708ce 0x12d205ec53d1969 0x35c438941bf9d16 0x8fe70c823e8613)) (q (w 0x3da2b8c0ef1ae1 0x13844d646fd9026 0x1dbe0808da88ebb 0x2df2160c2c11da9) (w 0x35bc4f945258a4a 0x8cc30889388ee3 0x38ac010846304ee 0xae43bb85af038a))) (q (q (w 0x1c4a3bac6ad0dae 0x1fcc201477781c2 0xb0c1e382de8807 0x1b5c3f447818d9e) (w 0xe045848c348f63 0x72448982628f6b 0x9661bc82590c7a 0x13e437887730975)) (q (w 0x18f629b89a484c7 0x344a378ce1717bd 0xaf425147738c7a 0x3f407a87128947) (w 0x3f62f7820681eb 0x17be028804f05fd 0x1e2a3f4c8330211 0x2f441f243118622)))) (q (q (q (w 0x286a3f9c4b51cba 0x13fc3ab487d811a 0x11454e8da08eaf 0xdb46c38cfc9123) (w 0xfd422c8dee9227 0x17642b087c3168a 0x20bc1318c9c88b3 0x10144b942638332)) (q (w 0x38d43a5464f8c9e 0x129c0bb8e571d16 0x268446489889273 0x23262e08b1d1b66) (w 0x26244908d3701ed 0x20644d08d971be6 0x24e446288c91346 0x20844118a6d10be))) (q (q (w 0x43427c81550ab2 0x141c4748833096a 0x3c07780e501d6 0x39ac4a68c25132a) (w 0x263c4ce89930922 0x25ce25386cf0da2 0x309474b8cd117bd 0x181c19688e2931b)) (q (w 0x7c4462898910b6 0x165449c8db31192 0x390408684f91346 0x145c41984b50a52) (w 0x3ac4b98e9711d2 0x30944ca84a7131a 0x264c2488e6b129a 0x1b3c368898f133a))))) (q (q (q (q (w 0x7c426d899083e3 0x1e320f8c98f1326 0x13e4496459580ce 0x136c50248c997b6) (w 0x24e61cc8c2a91c7 0x27ca1c2c3851855 0x28b650a897389b6 0x2632184c0f50611)) (q (w 0x28b4502898d81e2 0x26340f84aaf83e2 0xc241658156931b 0x136c4fe415781ea) (w 0x255426d89568613 0x2d8c0e881fc9597 0x1f7c3d28cad076e 0x74614385c10332))) (q (q (w 0x27da584c6051ac1 0x2d52595c9eb1c1e 0x34dc4664b639af2 0x2ffc1c28b8e96fb) (w 0x31ac11c43858586 0x4340398c231736 0x8e64da8177189a 0x1c4c02a817b1775)) (q (w 0x116c45688c319da 0x3b745928515089e 0x139435084ab0952 0xfa441084b70976) (w 0x27240878c9d06ba 0x8e446683330a06 0x1b5c30386af0332 0x365c4fb8db313f2)))) (q (q (q (w 0x36cc4fc85210d76 0x43e39e817880ab 0x2caa02ac05513cd 0x279c02a89a9007e) (w 0x1e3202acb8d13d6 0xa1c3d281d11632 0x7460b688ce82f3 0x32b459e832511e6)) (q (w 0x165211cc155050e 0x5c43f088af0f4e 0x23cc07481070472 0x3a4a11cc2870072) (w 0x12ec716882f07d2 0x2b74288869902f2 0x8e418a8325119e 0xbd44d58b1d1416))) (q (q (w 0x383c5044179807e 0x5e426d82399356 0x263402a8b8d0b02 0x7c45578c251cd6) (w 0x38c039871282f3 0x5d4083810d1bc6 0x1540bc830888b7 0x309473581f1131a)) (q (w 0x310c3364179955e 0x98c467885b08b6 0x282430389c50666 0x12445c684db1b2e) (w 0x181c755459580aa 0x7c44c685949633 0x5e45578c251cd6 0x39ac61280550612)))))) (q (q (q (q (q (w 0x1564c68aaf03e2 0x39ac02a898d1595 0xa9c37f87f280ab 0x230c5aa82df0d9e) (w 0x3dc00783850586 0x15142cb873282f3 0x204c5e882f9164a 0x1d9431f86d107a2)) (q (w 0xb0c49c8c8f16aa 0x5e40078c4f1b66 0x30944c6805501ee 0x2d4a02ac1f11cd6) (w 0x181c355882f14da 0x7dc2108d0e82f3 0x6f40bc87a510b6 0xe4c5aa82f90322))) (q (q (w 0x3c5ff8b99062a 0xb0c50686070b82 0x26b44f48959050e 0xea415341f79b66) (w 0x26b20fbc1f70dde 0x7de00781f7070a 0x27ec0fb803f1431 0x1b445b1815683ef)) (q (w 0x308a0abc1f7094e 0x125403d8c3709f2 0x378c458810d0512 0x25644688cab08b6) (w 0x1cf450d86d713d2 0x105426441f78d9e 0x32241ae82fb01a2 0x1a8467688f50a62)))) (q (q (q (w 0x15b41f48691096e 0x224c44387d71b7a 0xccc0bc8cd5100e 0x1cf450d86bb03ee) (w 0x28647078607135a 0x263436789fb007e 0x1abc4ac81990b82 0x27a4506815701ee)) (q (w 0x309473581f1155e 0x47409a405580aa 0x1566a38054823b 0x4d632284050b45) (w 0x26620abc2490c59 0x1b41f241f18572 0x2ada0fbc1050206 0x145c482855906ce))) (q (q (w 0x45c0b38e4101d6 0x144460f88df080a 0x27e4248874b0a12 0x1544a484b109f2) (w 0x286c52589bd050e 0x20bc5368e328493 0x3da153c6070d56 0xfc3a543859bce)) (q (w 0x39ac4b482491416 0x5ec05a424990fa 0x22ec0558b250936 0x124442d866d04ee) (w 0x25a450d82a70c0e 0xea47358743155a 0x16fc01780330492 0x27e43628a291a7a))))) (q (q (q (q (w 0x114c25884f907d2 0x309443e8a4b1292 0x2ae3658bdf0d9e 0x393a05ac1bf1a79) (w 0xd7c60841bf864e 0xf463bb81068493 0x1a1c68980d10c79 0xf961b3890f0d0a)) (q (w 0x3992188cbcf0621 0x145c068871b0fa2 0x12c61b484d109aa 0x1c4a2a2c0d10189) (w 0xc7c05b459581de 0x1ed437b852d0c1a 0x1b5c1bd8a5b0de6 0xae417380bf0d7a))) (q (q (w 0x1e3205bc89b111a 0x34402f82ed1996 0x1f3c3d289b5021a 0xccc13188d11956) (w 0x256415c89c5062a 0x5cc62b45978c0e 0x379c084810d17be 0x165c07b8bed128a)) (q (w 0x1b3c6d980ab0d7a 0x176450a8a0d13d2 0xb9c36885a70bba 0x28622cbce6b00aa) (w 0xba22cbc5971b2e 0xb9c05f82ed0582 0x18e431b8eb88583 0x1c6c1a9868b0dba)))) (q (q (q (w 0x2a2417380bf1582 0x18b63ef882f0fba 0x15405583691359 0x243472387848d97) (w 0x204e01f89fa900f 0xc9c4e28c251419 0x1cd450c8959135a 0x37a245dc73b142a)) (q (w 0x22c2461c86b058e 0x23d46cc8171100e 0x1a7c16282029273 0x24740de81b10d36) (w 0x4340fd88c301d6 0x218c3d68de3020e 0x19c403878511a2 0x28344ac8a15050e))) (q (q (w 0x373c461420393d2 0x80c45888c39b82 0x28344f489390407 0x3dc3688c250b4e) (w 0x1cec50c8a151176 0xd9c47a86cf0e6a 0x1541ae86cb135a 0x1b2e2cb801d1cd6)) (q (w 0x6c45688de310d5 0x201c74488d1062a 0xe7446188b1092a 0x170430382870406) (w 0x28545068e0f01ee 0x2fb20d8c9e912b2 0x3a8445882039b82 0x3dc4f481b111ea)))))))) (q (q (q (q (q (q (q (w 0x28646128a0d1c1e 0x25646ad8a15163a 0x2cc15a81788363 0x5d4468832d0167) (w 0x3a843ef88b114da 0x6c40aa8939076e 0x286430385c113d2 0xa1c6128b1d141a)) (q (w 0x26b44ac8d5b142a 0x39ac2cb86cb003a 0x165c32d8d9282f3 0x1df20d8c6ef02f2) (w 0x4e430a42b58572 0x2ce4425821304f2 0x139c22384670f76 0x285209cce310e2e))) (q (q (w 0x23420d8c1b11a8e 0x17c08242139cae 0x9e6732878d01a2 0xe761438bc5076d) (w 0x3445c08e1105d9 0x1af413c80f7073a 0x9e614383b702aa 0x17644f48a0d1026)) (q (w 0x1f9c5c287ad0da2 0xe764ac80551136 0x119e36885d9007d 0x23d40968dc11161) (w 0x55408380eb1702 0x27ec53487dd076e 0x3af450a828708ce 0xb7a273c9ad12b2)))) (q (q (q (w 0xbb430ac0f7056e 0x1df635e80d11cca 0x9e211ac2351a7d 0x8d441b87e70f5a) (w 0x1b7431c86370296 0x1c6438d867f0d16 0x2834590851706a6 0x2fc2d385d913d2)) (q (w 0x1df435e8a1105ce 0x139c3688055062a 0x2ac1ce846713f6 0x25644d68ebd142a) (w 0x129c37f8920846b 0x3ada13cc6cf15aa 0x9e44fd439d8d42 0x92c07b86d1007e))) (q (q (w 0x1f7c5708c25141a 0xa1c02a82350762 0x25644d68ebd142a 0x39ac0bc81b11432) (w 0x36820bcc6cb0b2e 0x226c5b38cd30272 0x1af436b82b5111a 0xc9c15c82e7017e)) (q (w 0x16546c541398d5a 0xbb418a80cc8363 0x43415b8c5d1862 0x39c3898c171b82) (w 0x2b22066c0d101c2 0x2cc45ad86370386 0x17d45348ae11c62 0x1f7c446889b0172))))) (q (q (q (q (w 0xad45fb88910fba 0xb9c05f82871a22 0x1ab415c86d70d7a 0x17ca11ac32712be) (w 0x2d6417682798172 0xb9c05f86850db6 0xdec26743b18572 0x3ac28b88eb02b6)) (q (w 0x45c72080ab01a2 0x143466084051c6a 0x5e402a84f90a12 0x1bc407b4467894e) (w 0x165678289aa89cf 0x165e4dd81791cae 0x2b522cac59502f1 0x16544d4849108ce))) (q (q (w 0x5e44dd8597118e 0x1c346c94467936e 0x16522cbc4670dde 0x38d460f46cb97be) (w 0x2b5425388c70a16 0x26bc4a789c50666 0x126c497810c8dbb 0xac40058033013e)) (q (w 0x38d405a8833066a 0x24845f68e2108a6 0x30947358ad5094e 0x1b7407b809f8da2) (w 0x119c3778e6b184a 0x16542cb80ab136e 0x3946c542b18d96 0x1c8c22c81b18362)))) (q (q (q (w 0x119e26d89aa88b3 0x2b52158cd470561 0x2b141e5449b89d6 0x16564e283150666) (w 0x2b1444f82891631 0x13c22cbc6ab02f6 0x370454788ef0816 0x22f458c8289113e)) (q (w 0x165c54183cb068a 0x23c4248859501ee 0x1c3425e88ff11ca 0x355c37b44f18d56) (w 0x1b2e0b98e7e8b2b 0x5e456f8e6b09e2 0x9e2278c6d10b4e 0xbac176831f0f7a))) (q (q (w 0x2e143e587d70a02 0x221c14082b9138a 0x206461e80f7111a 0x2b541de84f90f2a) (w 0x181c24885970d9e 0x23fc47288fb11e2 0xb9c05f835d0d96 0x15435e8adf1cd6)) (q (w 0x1aac36885a702f2 0x181c248880284f3 0xef635588ff11e2 0x9e427882770d96) (w 0x1b442d3817915be 0x13c60758cd684f3 0x39043ac847b07ed 0x165c44f84a7096e)))))) (q (q (q (q (q (w 0x23c41de84910512 0x101427888ff11ca 0x39ac0bc8279084e 0x1b442d38adf184a) (w 0x1b3c4298bec84f3 0x236406889b4877b 0x3dc15c89c905da 0x1af456f8e6b077a)) (q (w 0x29ac44d8b8506f6 0x5e42948d571516 0x234a13cc27900aa 0x34429489c9136a) (w 0xdec05b8b8505da 0xae435686cb11ee 0x2b541de84f901ee 0x9e44ad8a23143e))) (q (q (w 0x2b7c6128e6b02f2 0x2aa05bc0550d7a 0x211a05bc0b71b66 0x5dc4da810d1066) (w 0x2cdc2ac4279894e 0xdec13c88dd02b6 0x2ac6a289030d7a 0x1abc6ab8db30d96)) (q (w 0x292424880f70332 0x259c11e8a27172e 0x2b7c61280b713ee 0x15417380bf1b2e) (w 0x282205bc1791cd6 0x5e46cb83bd9796 0x1ca21fbc2b1016e 0x2714131885b1056)))) (q (q (q (w 0x2514086459792aa 0x5cc2cb80f717da 0x27ac3b88179027a 0x39ac4aa8b8d0ed6) (w 0x3fa2cbcc2515be 0x5dc4da8e5d1bc2 0x25f427c8503119a 0x36cc055859711e2)) (q (w 0x15417389e713d6 0x1dc461280b702f2 0x1b766d982b08b2f 0xfdc2cb84db02f1) (w 0x275c08446f18562 0x251c0058945021a 0x309402a82e717da 0x43403988ae8efb))) (q (q (w 0x29ac1448a8f02ee 0x216c44989b50cda 0x27145868263119e 0x1df407b82b90176) (w 0x181c2df86f112ae 0x309405b8e6b00aa 0x5e424886dd0156 0xc2415883f70b2e)) (q (w 0xac42cb8c25016e 0x165c47183f702f2 0xac405b83f715be 0x34408b40b782f2) (w 0x66e254819a8177 0x2ce53686070165 0xac60bc8c251e2d 0x3a3209cc3690271))))) (q (q (q (q (w 0x2fc5c282b501ba 0xc2615c86c305ce 0xac61588c2513f9 0x1f8c42f80430cd9) (w 0xa1c2e08607076e 0xd9c73589570562 0x5e405b816100aa 0xae40cc8bc88087)) (q (w 0x10c6a38a0487ef 0xda45d280aa8087 0x177405b805506ba 0x43419681d08b2f) (w 0x2fb442d89450166 0x3dc4f384911a1e 0x281470785c10c0e 0x255c02188f31a8e))) (q (q (w 0xac405b81791cd6 0x7460b68f148087 0x29b437c84db0ed5 0xcb428183b90fbe) (w 0x5540b88c5d03a2 0x20cc38941d18aca 0x378c48e80e10d42 0x3dc0e8810d020e)) (q (w 0x383c4b941d18aca 0x2dc0bc8e6b03a2 0xf420e8c2b10086 0xf460b88dcf1b82) (w 0x5e473581d11e19 0x25cc02141d18086 0x58440d45bf82f2 0x23fc62283670dbb)))) (q (q (q (w 0x312378c6c305ce 0x23941b3816101b6 0xae419386f11c1e 0x2ae45ab46f18d86) (w 0x255464c877d862a 0xb9c05f84db13de 0x5e405b82b10086 0x1bc407b80551cd6)) (q (w 0x5e405b804303a2 0x1e3615880551cd6 0x3dc0aa82031ce5 0xac402181d10de2) (w 0x1547358179016e 0x351c2df865b0f1a 0x37046f1870a8087 0x10c73981d19506))) (q (q (w 0x80e0bc80b702aa 0x10a158c60712b5 0x80e10181551cfe 0x2aa09cc6ef0271) (w 0x160407b81391c42 0x258c02180b700aa 0xe7454345bf9cd6 0x39ac3678c250e96)) (q (w 0x3ac37780b70752 0x3884021439d8086 0x8d41588b768de3 0x1d2c1b486d71c7e) (w 0xc9c35686f10156 0xea41ce80f70b7e 0x2dc37780551cd6 0x18bc4bf88f0846b))))))) (q (q (q (q (q (w 0x23dc3f18dfb10be 0x5e41938e0f195a 0x2dc73588e5050e 0x1d2c04f8bde8563) (w 0xac407b809f8d9e 0x2dc1d4823511fe 0x80e10180430dde 0x13542d180d110fd)) (q (w 0x1bdc1d8860e846b 0xb9c05f893b029e 0xae45b98bc9004e 0x334c57087dd14d2) (w 0xc9c1d987df14da 0x33a158c6ef0d5a 0x2e406b82b10a06 0xd9c5b98bc9004e))) (q (q (w 0x58435682b9064e 0x206c3428594819f 0xecc3ef8a6d019e 0x10c07b83270d5a) (w 0x80c0b0805506ce 0x10a067c179016e 0x1bbc05b83a9013e 0x1d2a067c0cf013f)) (q (w 0x746fd8e3f08b2 0x10c05b86ef0752 0xfdc04f80f68087 0x33c4b180431446) (w 0x39ac101836702c2 0x351c05b817900aa 0x10c58e8a268087 0x38fc5548458813f)))) (q (q (q (w 0x356c04f85d91bf6 0x27e05b83a9003a 0x289c067c03f13f9 0x10c735809f184a) (w 0x2fd45ae88f6813f 0xbac17681bd01a2 0x2e1454487170d1e 0x3064431885902aa)) (q (w 0xea417385cd083e 0x245c23a83690d7a 0x27c0558179050e 0x80e3178055016e) (w 0x1c742908ea313cd 0x35fc5ae800b02aa 0x23c42b085d9172a 0xa1c48b820313d6))) (q (q (w 0x39ac1d4801d05ce 0x27c055805506d2 0x11e43178179016e 0x135c4ab401d88ea) (w 0x15842ec8b9509b6 0xb9c00e895b12aa 0x11e40bc80551cd6 0x90c5ce401d88ea)) (q (w 0x9dc62e80af010e 0x14842788a04810f 0x23fc5ae81550e3a 0x1440058087122e) (w 0x17645fa8b951afe 0x29244b18a230ac2 0x11f423a846f003a 0xea4173862f0c8a))))) (q (q (q (w 0x1541b480431cd6 0x5e405b809f0156 0x344187401d884e 0x14a459e87dd1a5a) (w 0x27f420284f111ee 0x3af45118287007e 0x746fd8a2712b6 0x2ac02180551cd6)) (q (w 0x760bc80b7013e 0x1fc401f8e2713f9 0x740218e6b144e 0x126c4d2401d984a) (w 0x2cf43ee8d2d01a2 0x15413088f70a52 0x740bc809f0156 0x289c75e8a23050e))) (q (q (w 0x39ac4ad80b70086 0x10c7358a27019e 0x40c69e401d984a 0x2e140ba8e6501a2) (w 0x7cc142889b1172 0x12b41308903122e 0x159431786451a3e 0x356c0558f0711ba)) (w 0xae42cb86af016e 0x8f407b819900aa 0x5e47358967003a 0x878086)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4340750126107612206546724747403305),(1,421967749017621098016838501415330152333316),(3,11474383756343523115049),(4,1805979735667294212),(6,8523427206779433664659),(7,163),(8,119860593524869),(10,38387564200849226951163935),(11,119860593524871),(12,14020088505353087230043),(13,119860593524883),(14,16711999588),(16,2576153253188748146221171624812585),(18,7932955736241568268423),(24,125355601207437),(28,4685909879624235917343),(30,886400735277397600362601693191),(31,139103523110999),(32,886454532439467932373360123908),(33,16711999613),(34,11806479192865823432752),(35,761198506106298407),(37,886458763716739102561779728391),(42,16711999542),(44,9371765736939972976680),(52,35559425033071141196817587282702147625),(62,1153061707239350462),(63,936835043887792261),(66,262463237855265752723526688774),(67,76171514199769262702911692),(69,389300641935207681905832873525591345864708),(70,139654150996065),(71,1724914395572043808),(72,160624078421806672051872830817179434975253),(74,4422080338314117699579800034803847),(75,72845418376549429549342860),(77,8191286701821508419719),(82,125352446558305),(85,139654688727166),(88,9408979020801700765858),(89,15385147569556574478396),(90,125358420115613),(91,16711999552),(93,118211594543127),(94,9408956492909435781240),(95,1491011),(97,9445818463007429746864),(98,292173496603584993957834391574),(99,118209647952019),(102,39880511385874610083560486492910837801),(106,14647106643980540108804),(108,314470925933374897526504087590),(110,11437373169107428777991),(122,118209782145156),(123,1474612),(126,314474553374993101358751350844),(129,87970997739653),(135,5172631015613410521824752869572765),(136,1032478867289171909012273487901),(137,2150128559605231334346751075393563),(138,49183728013840390285115098396371238916),(139,118211594543254),(141,326710787595978910934708934924408521375886),(142,547226323740569427308912459916),(144,762601591827481013987880181787),(145,1319590975911280644),(147,13245334269153927553118),(150,11806208975237504294929),(154,8892375605649576943782),(155,41875144537137545573279022198291579024),(156,314474553042879622396837797929),(159,26125523834744543262775689672621798926481331822614),(160,419247151880939454853230208444748456411142),(165,279807395833728110513388732462),(166,4422035766125953499335997233741966),(167,14020088505352482988085),(171,1135037413527748797),(174,299616552525263421529078882321),(178,711654512695975969),(188,16711999584),(191,9482495749231247278216),(192,68629589690347990210229843445890564146),(193,9408979014205570556066),(194,140202162643094),(195,2072795),(197,77078356174462170967818414),(198,1139547607875887264),(199,1335348),(205,1794205),(208,1753254225954763819422961832527388271059811970501207703556),(209,10773389486384832880644),(216,1040453574143000708),(217,8449478085502700003490),(220,810742502202318980),(221,1026915284316102788),(223,11363757335096324431892),(230,262460819745340580137078677510),(231,6288274921542192697173355966676998),(232,14429716625),(238,8560329707621518287023),(239,8560329705974398378119),(240,761925),(241,255046176163273525740431646761),(242,1035923583082487942),(243,1035927981128999046),(244,1035927981531652230),(246,314474553264290111771061764137),(247,767571185743399682469947285513),(248,279804977834402326029422370845),(249,14093884489946423025695),(251,7785255670216062550161),(255,12953493673),(256,37783101291044110716018729),(259,14020097521899533074492),(265,139102650105884),(266,14905469169393964777511),(267,51177630844841242232007917163149148166),(268,307041168527758110209454997532),(270,314473646680628390387004538942),(272,4686036011203483729982),(273,1148524020670759033),(275,2576123542324171682469133957726216),(276,93393320049403090404974596),(277,1139542662422372509),(278,102266259734690),(282,6288136306716938574234427721236535),(284,623986464415239727803475075113),(285,1153060604975915181),(286,16912916604),(287,7748766872050815147554488925798470),(291,1085469776657268881),(292,37783285587324972227100694),(293,11363649245956488470569),(296,8783169758512061568340150718996521),(297,2150173131189928875084353894891550),(298,7646782895130054670844387771531317),(300,8620969961438410985317472563249199),(303,108203214755541699262930991),(304,14698602655),(305,1032479775680835256239520129065),(306,1035927981732978822),(307,105016045478050),(308,76775645027646455489609894),(309,14093884498193632993367),(310,837769598330101906),(313,131957436235919),(316,1135025316550647932),(318,15089945617330784911409),(319,37782658519626953905217568),(327,277330607695589446404865884176),(328,14429610120),(331,17047003262),(332,9335137994714264248482),(333,314474552489409746191140593681),(334,131947905556497),(337,38388006895667805359087654),(338,1085473625552068770),(339,126035128889807458127282244),(340,34712080154090341327987238397894703216697601900590),(345,7647018130938571280943393435738153),(346,8782575547291691768124030245576745),(352,6287839163020111044943508718927876),(358,1720444884026351671),(360,1387141674136010772),(364,3137905),(369,89464680079549715785760804),(372,1396149973036613654),(376,11437512780696078565398),(378,7181353014),(384,1139537162514931817),(385,463021614547717266309927780396),(387,11437512783995016241174),(388,4828269244114166900325524046922763820886802436),(389,1035946125889290377),(390,299616552193046382318341840913),(392,4237311749177297981555786200275051154778791982),(393,623979815286680679502962737308),(400,517249969260299925194123394567616422330397),(404,11806208965891655467037),(410,1135012671898640540),(411,824256598410518567),(414,7748766888976957276835357435682910),(419,139101174472756),(421,9334921801041160978591),(422,15436669071),(423,1031424932129906845),(425,1720444882952609847),(427,11806479192864883712017),(429,1135011022027219100),(432,633902377990552206066352316566),(438,11806488200064071442464),(447,869299743725289634),(448,11363757328498919055401),(450,1157533419082653748),(451,9408924972110560370878),(453,118210453299336),(455,77077913299456171521073309),(456,860288145685758111),(457,1148522920622260386),(458,9408699764088759378066),(459,1148540514217484384),(464,107599010140683813456879657),(465,9371810785588482941079),(466,9371810781190369296534),(467,115461677007078480159907902),(469,38388006967746293205090369),(471,26296534901074886576562205),(478,138552827412577),(479,314473344338429959794820833318),(484,118209782218888),(488,1302673),(491,1035946125889372310),(492,1117020816129425449),(493,262474421489161483201370275844),(494,765085332285368784425711026229),(495,860288146155643045),(496,887298196832829572),(497,896305396087570564),(498,190836674818326618674371882057676085591865096709333021),(499,125909316911319),(502,314474552821352054828417941533),(503,980486596373007170792585642030),(511,108203030288100962368938063),(513,14942250052158476574726),(515,11806353092075787255839),(516,11363649242107862032389),(518,138546787590241),(519,126457663250566),(520,126458200121478),(521,7727890247903465320234632484626505),(523,7895927121961238536278),(526,34897321296803696484846055595743661010020081106975),(527,111225344864159682557190192),(530,15053020595190753755202),(532,923326993851793540),(533,314470925933343350887830331423),(534,14093884496543895789647),(535,932334193106534532),(537,277331515939669825596911108140),(538,2150098845719447346883892655210500),(539,14093884494345342033979),(540,65894242622850078675615876),(542,119860593524832),(543,63145794036039534116643755205296193613),(544,124826276857169123925016614),(545,14020088513050675093573),(546,1657456611449176161),(549,129661463572743782413180940),(552,1044961022799651021),(554,1153060609539834076),(557,12282208401),(558,1153060608466002139),(560,933445177517486532621052477519),(561,4686022490505305563183),(562,314473646274736963220564008998),(563,963875879883710528),(564,124826276857169123924820030),(568,120410952949910),(575,628945478939383576167573602446),(576,4686036011203080978492),(580,122060220588179),(593,1032478869355459468289835966483),(594,15638085797),(600,532377692803725957057456037941),(604,1144031963700273247),(614,69521167678161807717236870),(615,2576106208444534829790038247866390),(626,106389641527148872808505361),(627,118210117550132),(628,124826092304153396034289690),(630,9408979020803647176866),(632,118211393142943),(633,1335399),(634,14899929223),(635,1794203),(640,11363649242107862130708),(643,7932829615108083712054),(649,9445872513899338244253),(658,77380144655263594448150685),(659,106389051208812818512216095),(666,126458267099270),(669,1153061707037786271),(674,373893557574219460328368259104),(675,136903292059829),(677,12148088979),(680,309519165997544756919495245870),(687,13208440776058035019846),(689,15436906723),(692,126457864577158),(695,107598678045244540498288645),(696,127008023134343),(698,17046683735),(707,108206203191135883687157858),(709,4464634542225271103526),(712,96718751479049958212427805),(713,2576175540340363448195508410384416),(715,136905372786751),(717,8892371100950639263949),(720,9408979015305954599074),(725,4464643549974282149956),(728,20771641885506934479092479140827562013),(744,1022576255735541137062188507191),(745,139653412757623),(746,118211661512887),(752,4686036011203685048382),(759,104465886683271),(761,2150098843603716459575852614696964),(766,11806425149670295044137),(767,14020088509751603486811),(768,14430027923),(769,2150158270771006118243477641109550),(778,12616892467),(779,67103316016394208050987140),(780,37480722248663321169739820),(782,314474553374993101358751350876),(784,140204713058509),(785,9335137989766461898914),(787,77078245444448234050519202),(788,1080994217999302828),(789,2292184663456931848695686485114912),(790,436943662973957392534725584658481287774263),(797,14093884498193834369118),(798,140202431144086),(799,100617461973151),(800,1148557009912447198),(803,8892375605650314879142),(807,1153061707843297487),(810,1144046262788341966),(811,1080995317645164718),(812,1080995317175402687),(816,314473344043282059563471659049),(817,125906699329670),(818,107602884474849399105036329),(830,2576165636820861038088427181686846),(833,2576165632589140860415081416417321),(835,292173496529775496914805170198),(838,103367696007569365902344214),(842,126458737123534),(858,139652339015799),(869,14429986975),(870,140754200338601),(874,7261734054629726861080875672330310),(878,2535593383624579634376039356162070),(880,108202919607636519910301769),(883,115457101755155196991250463),(886,8486470663288824971398),(892,1711436585126035516),(893,3481957),(894,1148555906574942260),(898,4686036011203080994878),(903,108505778314892924187762710),(905,9798992004),(906,96718751479049957876768785),(909,1720444884026638398),(910,38387453479834795660148768),(911,2576175538829575279709225532833823),(916,87965762306064),(923,314470925933374897526839713823),(936,1751936540138848260),(937,3481897),(938,1787965337157812228),(939,2576175538225075449395465035399212),(940,14430118095),(941,1823994134176776196),(942,105561237037120),(943,14020390286112150470763),(944,51177732271744540592822693277680771078),(945,126035128903311657187844116),(946,1026921332502495364),(947,3514653),(948,11843318661460032880688),(949,1080989263283986504),(951,99515936874629),(952,136902150586440),(953,9408974502909562814614),(954,2152239713477064530535231209245137025966186537),(955,87421308944516),(956,3481873),(957,3514641),(958,16711589949),(959,9408924951215812640820),(960,1121502422369738913),(962,111225787599526599590420497),(963,933444573054567718107344601165),(964,118211594215559),(965,262470492037476332793191841836),(967,3514655),(968,3547423),(970,12617949344),(971,1071984270166999175),(972,1144036914993152158),(975,118209782366374),(976,12282232979),(979,3449129),(980,77380661150593457308581999),(982,3547433),(983,1769972931565568044),(984,314474553264303625318252920892),(985,1783483730447679532),(986,37783433282871452972195881),(987,1819512527466643500),(988,1842030525603495980),(989,14942340130748496445506),(993,15369732229),(994,7261652348470038079608838326902822),(996,262474118076930293647676858374),(997,3547445),(998,2924855),(1000,3137847),(1003,3449189),(1004,126035018231867610875183154),(1005,940931148534693700615275003949),(1011,3547457),(1012,14094090373),(1013,11437445230550093045801),(1014,13208364209366677250121),(1015,3318085),(1017,120957353345158),(1019,3449161),(1020,1144032512986611838),(1021,14093884498193834369086),(1022,14610298737421724516418),(1023,3252569),(1024,136905372770497),(1026,3383639),(1028,3449175),(1029,126457663250599),(1030,309521886523486869287005290556),(1031,279808000370424893023302664236),(1032,77078356178959722744389794),(1034,421969742839352174943318742096617521856516),(1035,756685010740740136),(1036,14020097521898996146268),(1037,309520675531379683284700364822),(1038,124826276857168573564903465),(1042,3514721),(1043,93998668456996079970009126),(1047,3416421),(1048,3137845),(1049,14093983877),(1052,31133566412661804285370376),(1054,3449191),(1055,3481959),(1058,14905541226988472623148),(1059,1135025313731870844),(1060,287221736446443472858439221268),(1062,111225344864159682825822285),(1063,1396163716931960851),(1064,38387896201687066527186975),(1066,9408974489714014150812),(1067,999917327058518166),(1071,3481969),(1072,963850593599782998),(1074,124826092412252981700476978),(1075,819735405523927094),(1076,100615448461398),(1077,80273342496864),(1078,6004187518583481351833409825325064),(1081,1085494519158989007),(1082,14429905059),(1086,17047625854),(1089,137454121574547),(1090,279804976653788186214161260582),(1095,6247616059698610531864942471454761),(1102,88521356574736),(1104,2535600817613557656686692804059165),(1105,114856402354971225879380028),(1107,16644751480),(1109,14020088501504192159789),(1113,11806776456829710336041),(1119,126458266828947),(1120,963863238788849750),(1124,126035128849273409461723177),(1125,7221300425026880611667086758289449),(1131,108203399286036679835312166),(1136,1148557009912176828),(1139,105565398671510),(1142,140204443664480),(1143,711649014467035166),(1150,711647912404721697),(1155,14020097521897922011165),(1157,8707908163813708087502),(1158,11806479219254303629329),(1159,37783433390982034291671069),(1160,125352446599209),(1161,1000352270494106844472881258528),(1162,419247152002633912475140212974032112369668),(1164,419247152002633912475140212972383449022470),(1165,309519165960660268824102510624),(1167,1310743),(1168,128107199037621),(1169,2576165636215955190222519139557405),(1171,13872514559911377379369),(1173,299616552193046385068060434461),(1174,126035128835757662777286697),(1177,11806353092076122742801),(1178,2535563671855190644012429787316228),(1179,15385147558008749203492),(1181,37783212016539602115731488),(1182,11806208974137992667153),(1183,104466155495590),(1185,9371891814639795150901),(1186,12147826821),(1187,1867923),(1189,9408965510005369061569),(1192,115460348697398782632910958),(1193,126034354072493372836585513),(1200,20771337609745775615891122542405337132),(1205,8560329705974398599375),(1206,118209782218887),(1207,139652943683742),(1208,1117012568181407864),(1209,131948912320599),(1210,1148557009375387855),(1211,139650259132566),(1212,124826276857168573095288894),(1213,11843354688055209811990),(1215,111225344864155832655675433),(1216,8783169831047979680099375392399401),(1217,3456759802611396243640586916833859183545827332),(1218,127008022913159),(1219,1135033558257049705),(1221,10921224649951651635208),(1228,279804977834402324929709416477),(1229,1693419987324936247),(1234,122060489285782),(1235,887309742778802308),(1242,12953297046),(1248,9408956496205822992504),(1250,4612194980714644938793),(1252,314474553264218049226603929629),(1253,14899929271),(1254,14130737419306098114582),(1255,12282380423),(1256,140200014823583),(1257,11806353092076256960529),(1258,8486470663285670854790),(1260,13134545706772720951337),(1262,1116972980930379896),(1263,17614319690372888063741565640026431525),(1264,9408663734191759048854),(1265,3651220003732659028513435479777312),(1266,299617157098853693286393544736),(1272,118780872779649556926545964),(1281,1035927977974374454),(1289,51177428023221085793878941840464576518),(1296,1148524020133937302),(1302,16107044951),(1307,309519165776233364882236907537),(1308,10920940888539839766533),(1310,1026941675414061188),(1311,77380144848943670346965168),(1312,10920940892388331790341),(1314,100617462005910),(1321,11806208974138932191261),(1322,104465887043734),(1323,11806208975238309601309),(1324,14093884498194169839678),(1326,1148524020670759074),(1327,2353039321721917269672125079879748),(1328,1148522920622260345),(1329,106115020243101),(1330,1148536116574019782),(1331,933442456770242035414397665302),(1332,3383607),(1333,14093884498192760234015),(1334,3416445),(1335,14056855885013754445856),(1336,421971238626495623837783361260723659489286),(1337,13208765042928458195045),(1338,14429184023),(1339,111225861386506744732450857),(1340,35560540600268916693626272998060449821),(1341,118209782268051),(1342,13023973324872827199510),(1343,140754468831452),(1344,11437512784544503603222),(1346,1153061709319864540),(1347,140202162667679),(1348,3383679),(1349,314474553079768622890031177759),(1350,314474553190408551085539557407),(1351,83021986971678),(1352,3121521),(1353,2535603292889062664220725840937040),(1354,1139547059999326328),(1355,108203214782563847118823494),(1356,38388007003775639509983263),(1357,1148557007965921468),(1358,3121473),(1359,1157562001888608320),(1360,96718234826099057001496593),(1361,106113677393950),(1362,675614717339238430),(1363,314474552489432272435614580767),(1364,140204713124072),(1365,136353803935830),(1366,1157494381789249600),(1368,1148518521434792086),(1369,1148518522240098454),(1370,3137895),(1373,15827743316089871400992),(1374,14130642861308592652320),(1375,11363487112520941248532),(1376,14093884496543291547703),(1377,38386863053417298511839264),(1378,106113676853276),(1379,2629943),(1380,34714098371530974360876913147404806476809793323014),(1381,117659019255848),(1382,11363739315200122454036),(1383,19608405122490663825724948916166008870),(1385,1459226207484157956),(1386,1802455),(1387,633902378470167539337812926622),(1388,14093884498192089227295),(1389,1035913684323213340),(1390,16980263069),(1392,3416373),(1393,287221736372624968617094840352),(1394,88521222914112),(1395,88521222914078),(1396,12953297032),(1397,1153060607592603709),(1398,3449209),(1399,448188096032489008625240285276),(1400,139650191532151),(1401,1031428780554887254),(1402,3383655),(1403,3651220003732954158389372244975645),(1404,108312633950280),(1405,116010759012502),(1406,2576128492272046993798201285656620),(1407,118207634505758),(1408,77380661420845722727334094),(1409,1153060605781213341),(1410,1040445326731427912),(1411,1400655222401368096),(1412,1148557009912037485),(1413,15369691269),(1414,38388006895661207953637405),(1415,309521886338902304169849552916),(1416,131956697145449),(1417,77682671352606235182931997),(1418,7895855029177391915049),(1419,118210252169382),(1421,14429528197),(1422,17114833145),(1423,981897982155833478),(1424,14899929238),(1425,12282232991),(1426,138553297854620),(1427,114852565098911131708653601),(1428,67128407373934418065678652638176313366),(1430,38385793119740276106379296),(1431,314474552304843223513463783446),(1432,14093884496544365289527),(1433,2758699879593230740131686360809501),(1434,9150666049822886010953),(1437,1072091741169988442425332670500),(1438,11806488217657465503775),(1439,1153061709319880926),(1440,38387896201690914952200230),(1441,2576138395792324455417543477428255),(1442,76171182117838041390874757),(1443,1139514621721690274),(1444,1157564205609951396),(1445,13614165527149926465544),(1446,14094467165),(1447,113945944534689999508381741),(1448,11363716799950899028004),(1450,12282405028),(1451,12148162621),(1452,11437512784544503603238),(1453,11437553318590417379366),(1455,869298643609600052),(1456,89464348029142593159110694),(1458,673467491848248150193405566990),(1459,14020097521899197399100),(1460,38388006895662307465281567),(1461,107598124629397786098835497),(1462,9187564022332707324061),(1463,15302287492),(1464,991319),(1465,287221736446443471758726266900),(1466,11437373174605322436639),(1467,309521886338974364513270726688),(1468,1144014365272825887),(1469,631424986090556572836222460054),(1470,47152792874854010675699743),(1471,103366375415972),(1472,118207634505824),(1473,1157565308946088000),(1474,3547447),(1475,38387564200847577683779625),(1476,14362288224),(1477,107598936367221066481573956),(1478,131956697014313),(1480,851279847053607069),(1481,104465886863507),(1484,12148162733),(1485,79172421296209),(1487,257511175503508768520681955336),(1488,1153061709319880894),(1489,1720413),(1491,1148524020133838998),(1492,1044961022799282309),(1493,8855148793948214386743),(1494,314474552304843223513463832608),(1495,9408965508355497320607),(1496,89464237222577360865640456),(1497,292173496603584993958035767328),(1498,118211593625623),(1499,93696104915636158239940630),(1500,15790975927630359339028),(1502,108202919607636518030991401),(1503,2548009),(1504,963858841480118288),(1505,1085497268072390852),(1507,93696104744499372399837215),(1508,37781330218939061262123040),(1509,138546787393623),(1510,38388006895662307666608159),(1511,14020088513050473570349),(1512,14765301893),(1513,9298023809293577765020),(1514,314474553079800153585719427120),(1515,1445689568937689110),(1516,19647332212727234408218646),(1517,126038633730647414276530217),(1518,309519165813126853029454643217),(1519,1761476),(1520,314472437570291788827159412772),(1521,16912449623),(1522,886400735609443500039457857577),(1523,99517749076101),(1524,100617462030469),(1525,9445818464106941358256),(1527,2576175540341064627155384631164976),(1528,77380144655277888233537695),(1529,1144019871287582878),(1532,5192928283521582204839591849230480),(1534,13171538285660035973180),(1535,12617965749),(1536,118210789040275),(1537,14430027926),(1538,9408663735841026490518),(1539,109413689344135),(1540,13208332683068834390054),(1541,314470321470415540720478142508),(1542,119860593524808),(1543,14362288225),(1545,172884213875445638383925584918761343156265),(1546,11208491143),(1547,99517749002373),(1549,287236245327382478658266857508),(1550,1693419988264484965),(1551,125358957019342),(1552,108203399286036679835312198),(1553,14765072517),(1558,9408924967160811716770),(1559,107601666485341776270606372),(1561,126451958226985),(1564,1135024762163830857),(1565,15235195044),(1567,1085494519158849702),(1568,16912449657),(1571,14161453220),(1573,125906229543045),(1574,100615448461384),(1575,9408979025199076122786),(1576,100617462079638),(1577,2576145825245948775514051426123793),(1578,108203214782563847118823462),(1579,963870386419851397),(1585,1026940575633998021),(1586,14093884496544566927422),(1587,1148524020133961878),(1588,9408924972108614082722),(1589,1080943080238358569),(1590,314470925933343368481358725158),(1592,738667313830600773),(1593,756692707993239684),(1594,131956831232041),(1595,14093884498194169970750),(1596,9298194926832661831741),(1597,1134992872836702269),(1598,131949516365865),(1599,140200014921887),(1601,11806488200064943783967),(1603,7896021713497137275014),(1606,138553766912117),(1607,815249400767201437),(1608,819741998432395327),(1609,633901773896658357116427010258),(1611,9445881489758954471581),(1613,1720525),(1615,126113435359428612),(1616,2150190453584585897409895756611588),(1617,1153061709319626942),(1618,14093884494344469831742),(1619,123314603042287727034376258),(1620,11843381719552337100862),(1622,11806425149670160670752),(1623,122060220457095),(1625,1117018059497611305),(1628,16711983273),(1629,122060220211335),(1630,9150589481488032718968),(1631,74961333861926786544353400),(1633,11437553330685045162015),(1634,93997782959210404992327709),(1635,1148557008100139198),(1636,2576128491667288936085707345477676),(1638,136905372475561),(1639,107599010140684363347304516),(1640,13221675141),(1642,14020097521898996146236),(1644,14020088509750529458235),(1645,14093884496544902029359),(1650,139104932995304),(1652,4259615214973086965939501976721855834537443372),(1655,11437841578103627202598),(1656,107598678076773038438522948),(1657,106115154485407),(1660,14765711556),(1661,1400686012485501032),(1663,108312969494662),(1664,11806479192865621934111),(1665,3456759802610970310560007358970267057571020804),(1666,631425591586668718407416283326),(1668,7932955736241568268447),(1669,118207567093831),(1670,118203875909655),(1671,111225344855152482161532969),(1672,96718677764131257546350633),(1673,138553096552604),(1674,1144036915731349662),(1675,995374690807808016),(1677,1679539),(1678,981902380337037398),(1680,257511175503540295367743766536),(1681,1148548762098712766),(1682,15385156583353704218684),(1684,1144032516946247830),(1685,1139537163991171100),(1686,15237582613718174720022),(1687,262463237744553761983627837444),(1688,1157565304919687264),(1689,8781690634858913194150),(1690,130306893562061),(1691,4685909879623765975069),(1692,2535581006341135292622127065735221),(1694,15302541444),(1696,314474553190408538990576066592),(1698,9372080983420290474079),(1700,17114800369),(1701,1153061707239055519),(1702,981897982156013608),(1703,2941239),(1704,122408425186410819356295234),(1705,107598678076772488547999780),(1707,1761373),(1708,1004420922859913246),(1710,140204444623080),(1711,8228216242957416915008),(1713,1148557009912316094),(1714,111225787599528250737033264),(1717,37783101291044111051563044),(1718,16845807780),(1719,16712081601),(1720,1040449725516660871),(1721,309519166034501308107826266180),(1722,108202698242201285109932073),(1723,11843341154166113714198),(1724,14429757573),(1725,139646433435745),(1726,139104932995241),(1728,4828269243116819972885765104543256983550181382),(1729,255035295425001063863829135382),(1730,255035295166715117785609134102),(1732,140204444623017),(1734,14093884498194169970782),(1735,9445881521099398168751),(1736,107598678058758090038738980),(1737,1144052860529279168),(1738,252559716987521837668862312452),(1739,16980582593),(1740,88517128732700),(1741,11437445232199360462895),(1743,1121527164670107874),(1744,14020088513050138124341),(1745,131407076188294),(1746,2576175539736601708340871393149008),(1747,9445872513900143747292),(1749,15680241429891131244592),(1750,14429905056),(1752,1720389),(1753,17114800321),(1754,6198754580444501057576),(1755,88512699531280),(1756,118209782030471),(1757,122060220809399),(1759,77380144848956864553672879),(1760,10738606213),(1761,16980582641),(1762,118210789040294),(1763,111225344855152483302383633),(1765,1035946125889290374),(1766,39881687938962269401209586782764712082),(1768,14093884491596093440062),(1769,115457101755155197662339103),(1770,139652406427798),(1771,139652406632606),(1772,9408884439714182652111),(1774,14429520007),(1775,792729753027379335),(1777,1310855),(1778,141300197728391),(1780,1026920232789540996),(1781,140754200436965),(1782,140204444623077),(1784,14093884498192559169598),(1786,139104932995301),(1788,140204712665245),(1791,93091568245876895357747245),(1792,14130714927699797540944),(1793,549959783289143256090528917142545979940917),(1794,1010196854899879905402200621122),(1795,118210789040263),(1796,107598678099293235598630948),(1798,945882908765622199109221318703),(1799,4612194980714980483113),(1801,11342708869),(1802,111225861386506744799698991),(1803,108314513285254),(1805,67),(1808,17114521759),(1809,16712081577),(1810,12953313430),(1811,16980304077),(1812,1873563973359403112),(1813,3984960646211910934569),(1815,115457101809195093984813111),(1818,1148544913002610895),(1820,2039913),(1821,122060220711091),(1822,11806479192865823432736),(1824,14899929286),(1825,122060220809351),(1826,2393557084698662332589892580884502),(1827,3023169),(1828,9335137996365948010660),(1829,1139510223205376162),(1830,108203030288100962167349295),(1831,11363757332347545362452),(1832,114856402354949784798199845),(1834,93091568047714663261249556),(1835,16980304029),(1836,138003609215111),(1838,1802387),(1839,11806488200064943972400),(1840,15369732301),(1841,16712081637),(1842,11437553318590417379350),(1843,111225344864159680946511889),(1844,122060489285767),(1845,16711999657),(1846,111225344864159681416273961),(1847,115457101795695838296924199),(1848,5172633491494854327299237135769750),(1849,711647912471830561),(1851,131956831363177),(1852,131406069620886),(1853,15385147558008279416877),(1854,126456051982423),(1855,14429716639),(1857,13245334264205454065726),(1858,111225344864159682556985361),(1859,11806425167262682431505),(1860,279807093712908628154984661040),(1863,115457101755155197461012511),(1864,16980025501),(1867,15302582404),(1868,1076464776828543126),(1869,1080989263015518304),(1871,15237582629113283747895),(1874,1139547610359300264),(1875,7084410015749225414812),(1876,1000352269977598010409617891360),(1878,125906363785349),(1879,4686035998006323879967),(1882,443218199774200755722719068182),(1885,3023159),(1886,139104932995303),(1887,125355600846953),(1889,126459139006569),(1890,11437661439067005837365),(1891,9335137974922786513058),(1892,1139532215585407016),(1893,16979828883),(1894,77380144857966263838302384),(1895,89464347903048400192700433),(1897,125908712800453),(1899,93696437024583479422476329),(1900,1080956279209861169),(1901,702614322790506549),(1902,116011228913830),(1903,7084369465202650300469),(1906,139646433435735),(1907,139103053660256),(1910,37783470270965980770877486),(1911,990892534208200836),(1912,8486529200182671515712),(1913,1035933475532513344),(1914,1144040757646008425),(1915,8855464081656862548032),(1918,124826276857168574034927678),(1919,14765432996),(1920,125352446599264),(1921,1157564208629350464),(1922,105559626539072),(1923,287231407963689860433635999773),(1924,2031703),(1925,100062068400182),(1929,2097239),(1930,85768417239068),(1931,125351037247575),(1933,855784545655193630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10145b587cd0469 0x156c5ef80b507d2 0x15940438d9f0d3a 0x3c1c46e85dd13ee) (w 0xae42cb86af016e 0x8f407b819900aa 0x5e47358967003a 0x129c05a40878086)) (q (w 0x2dc78388dd0aca 0x15415c85970d5e 0x39ac4b3801d0332 0x21c213804302f2) (w 0x30e4021823d01ee 0x21e02189f702f2 0x27e0bc80430779 0x240c6a2862d1679))) (q (q (w 0x45c05580eb06d2 0x2f7c05a83e91c6a 0x27dc2e38565094e 0x266446e82870d5e) (w 0x3dc15c80871492 0x10c00e8967047a 0x5e402a8e6b016e 0x5d40e84043813e)) (q (w 0x2cf40b388bc810f 0x2bc76c409f876e 0x34b43ee809f04ee 0x145c236847b06d2) (w 0x45c72080ab01a2 0xbc2028e3509e2 0x34f4019850918c6 0x2f7c56a8e2715ba)))) (q (q (q (w 0x39ac05b8179094e 0x3af400e856500aa 0x12344ef409f8086 0x19fc345866d0ada) (w 0x329456083530296 0x18dc544882f10be 0x1f7c3f185f70c72 0x2fc1db871d0fba)) (q (w 0xda435e828705ce 0x3a243be80f6819f 0x2ac1b480690002 0x124414386cf0e6a) (w 0x255c4f38a05171a 0x10c75e809f007e 0x15473580b702f2 0x29f2000c01d0aca))) (q (q (w 0x4421c401d81a2 0x12d45e88c468023 0x26ac19688ce807f 0x6c00b8b1e8087) (w 0x1563e88b308037 0x22d2034cb850581 0x5c008409f853a 0x2ae31b85508023)) (q (w 0x238438384eb0035 0x18aa05bc6e30e6a 0x1f220a5c24f04b6 0x143400d4179862e) (w 0x193c2d081d18a12 0x2c8211ac00f0407 0x93413442438a2e 0xac62c081bd0f92))))) (q (q (q (q (w 0x15636b80551cc9 0x5be0b787470a49 0x1bd2187c3671035 0xd4e35683311bfe) (w 0xfb45b3812505a9 0x49619686ad0572 0xe762ae85a91a71 0x2dca1d8c3691035)) (q (w 0x306a1dec2b906d2 0xfde141860b033a 0x1852171c1c505c5 0xecc73282ed062a) (w 0x58444d87e7170a 0x253402c88e503e6 0x1ae431880f101d6 0x253c4b4896312b2))) (q (q (w 0x259c3a187350e82 0x1b3c068800112ba 0xd1407b40598dde 0x10e629b8d4c868b) (w 0x2da22cced30965 0x3da23ec2d5062a 0x16a4667449b8f2a 0x3944198816895b)) (q (w 0x5dc4da810d1bc6 0x13ac34a4525894e 0x2b546898595964a 0x2b2c29284a70002) (w 0x33e2292c9590dde 0x259a2cbc1d11da6 0x2cfa292c5251b2e 0x168629e8a6508ea)))) (q (q (q (w 0x344a2d1c4e112a9 0x176634c85bf8dd2 0x2dea16fc2df01ed 0x1a6425b45438a86) (w 0xf4c76383ce8bbb 0x183e23c865887a7 0x25d427686210871 0x3b4c5e144399212)) (q (w 0x17426646158c36 0x3c46dd885709ae 0x133657780f680bb 0x1d8a316c4a71935) (w 0x18b456546598d5a 0x1bd629b86948de3 0x3da383c515164a 0x7dc1eb470b94aa))) (q (q (w 0x239445280eb117e 0x24240aa816102d2 0x7de292894f0002 0x205a37ac4310de9) (w 0x35244b1476381ca 0x256c03f88a5146e 0x16c23b876307ea 0x344c0c28a650eb2)) (q (w 0x259c4aa86f51a9a 0x14944a7800112ba 0x2f7c1f484a70de2 0x3dc18a854680b7) (w 0x3444a683b1165e 0x14944a78b211b76 0x1ae456a84f9094e 0x2a9a0c2c00112ba)))))) (q (q (q (q (q (w 0x205c4a6807f1b6a 0x39407780f111ca 0x45c3ac853f08f6 0x6142758d4d1a26) (w 0x129c37881f712ce 0x16c4b48ad509f2 0x14fc6a6405b92aa 0x7de16380f6830b)) (q (w 0x1a8436885771bd1 0x3bfc01f84b50976 0x2ffc07b42c781ee 0x59c3478b728763) (w 0x11ee3568325121e 0x3da2a3ca8f020d 0xb3c13641a5834a 0x15de53180f684db))) (q (q (w 0x3da16ec2dd01ed 0xce407b42e185c2 0xd0e1a180f68673 0x3da172c2e501ed) (w 0xb0c07b41ab8356 0xd5616783548587 0x3da16dc2db01ed 0xcfc07b42c5858a)) (q (w 0xd061a080f6867f 0x3da0d6c1ad01ed 0xb3c0dc41b7836e 0xd461a880f68373) (w 0x3da378cb7f01ed 0x2e4407b47599692 0x1df65aa80f68ec7 0x3da3c6cc6701ed)))) (q (q (q (w 0x2e6407b423b8476 0x1ef65e980f68f2b 0x3da3e6cb4701ed 0x305c07b47d1980a) (w 0x200e62580f68fe3 0xd6a403cc3b01ed 0x321c07b435b859e 0x205e64780f69027)) (q (w 0x3da1d2c3a501ed 0x385c07b434f869e 0x31e06380f69057 0x3da0c6c18d01ed) (w 0x7fc07b484b97ce 0x152e2a580f683ff 0x3da3b2c76501ed 0x3ab407b485398a2))) (q (q (w 0x21fe4bb80f690af 0x3da448cad701ed 0x3a4407b489f99e6 0x22e64e080f6916b) (w 0x3da45dc2cf1d4d 0xb3c1ca48c39c96 0x23865ab80f6872b 0x3da471cc4f01ed)) (q (w 0x248407b422b8456 0x245e16789e29213 0x1d7a0d9c1b301ed 0x239c07b475f859e) (w 0x18fe31f80f691cf 0x2bda331c66301ed 0x291407b491d859e 0x8f611e80f69243))))) (q (q (q (q (w 0x3da497cd6d01ed 0xb3c09b4939988e 0xb3e5f480f6826f 0x3da4a2c94501ed) (w 0x1e0407b494995e6 0x1dbe3b780f68f03 0x3da066c0cd01ed 0x36c187403f807e)) (q (w 0xc3e2dc870481ef 0x37c1b883770f6d 0x26004875b0f06 0x37e285850f0035) (w 0x2bf21b8c37314e1 0x142e318863b059a 0x17fc1828cdb0c05 0x29b407e84610cd2))) (q (q (w 0x88443b885f10e2 0x1e1c4378a891b1a 0x1b5c35286b10d92 0xdd41be82a888c3) (w 0x94e296853304a6 0x246a154c6a91245 0x2cc3ef45ff865a 0x32b432c87de8c07)) (q (w 0x13be27781188f07 0x9d248dced317bd 0x8941ac88550786 0x235e34288d690ab) (w 0x207a220c5210881 0x113c4b84923903a 0x29bc483444f89d6 0x7145d6494d8a06)))) (q (q (q (w 0x2ddc2b38bc892bf 0x1b5c35583690572 0x1a4c6ba4967864e 0x21bc5c28af505d6) (w 0xf04399497790f6 0x14dc395497d8e56 0x1bec2b7498d8dd2 0x81a4ccc7c70452)) (q (w 0x64c19881f50466 0x71436089768467 0xd2408e813a92ef 0x35c177411d843e) (w 0xc8c3e4413b8386 0x85e3e582171b02 0xecc73283070431 0xda435e87e7170a))) (q (q (w 0xae419280c48433 0x87e3a18a08818b 0x41a183c1c50545 0x24cc457834982e2) (w 0x178c4fe88c90fbe 0xea436780e90e96 0x1b442d383270dde 0x264475788f30e1a)) (q (w 0x24d23e4c957060e 0xe040e38a41057a 0x33a41d68233157e 0x244c701854f14b2) (w 0x2a24706842d0f76 0x1f9c3d687cb14da 0x21c4437844709f6 0x1b2407e848110f6))))))) (q (q (q (q (q (q (w 0x1ae43e48a070b72 0x1ab44ab89c31402 0x2aaa119c6d7064e 0x8ce11989ff0002) (w 0x281c1d6cc0f13f5 0x1b423e4cdb30a9f 0xeb450389139212 0x20324e0c2df0d42)) (q (w 0x255c35a86a50b9e 0x20364f38a0b0dae 0x37044348a79151d 0x31ca4ebc17b020e) (w 0x275c1fa83c71bc6 0x1d1c4fd8a050922 0x203450384b70d9e 0x1f2450581ff1746))) (q (q (w 0x28241a288cf062a 0x1b3a4ebc9e7068e 0x27ea4efca071bca 0x21844ef880d0a06) (w 0x275c35084ab1006 0x233c18a87c903fe 0x27041a38a09068a 0x253450447c99356)) (q (w 0x36cc6cb8a0b0972 0x124c6078a07101b 0x27ec0bd88cf115e 0x378c0aa817302ee) (w 0x27064f387c91356 0x233c45784931019 0x5cc0bb89fb02f6 0x20364d587c902aa)))) (q (q (q (w 0x1ec553821f0d99 0x28220afc0a102be 0x7145e6821f9b2e 0x275e00089ff12ae) (w 0x1d1c457829d02bd 0x27ec4eb86cd00f2 0x4344348a8f1322 0x36cc505880d020e)) (q (w 0x12d427c89e71356 0x1f244e088610956 0xb42bf415f8a9e 0x1244549810d0c0a) (w 0x18c440686ad13f6 0x28242d38a050dae 0x20044ff8a0b13ce 0x46d98d970da2))) (q (q (w 0x12dc34e83ad140e 0x57c3e183f509f2 0x2fc20afc7c91356 0xa763a283d30696) (w 0x22ba1a5c2b705c1 0x20fc46b43d397ba 0x18c42a7c7d308ca 0x2f1a34ec36916b6)) (q (w 0x1192366ca53158e 0x281a400c1c506d2 0x5c4086480d9c46 0x27067098d3c90c3) (w 0x1c34377880d0e95 0x22ba4ebca070d9e 0x315c1f483d1146e 0x44ff8d3d096e))))) (q (q (q (q (w 0x277e4fe89e7140a 0x1f7c4678aa11781 0x2a3c059850306ce 0x1a8442588e1099a) (w 0x424355815513be 0x179c46089fd021a 0x279c2d986d10a96 0x44ff8d89140a)) (q (w 0x212e4fd82e7140e 0x3441dc804705dd 0x4243ef87cf02aa 0x34f2023c0b3021a) (w 0x1dc46089df8956 0x27f46b58191008e 0x36242d385e7140a 0x44ff86c10da2))) (q (q (w 0x212c19382b9140e 0x11e4d589d71416 0x18aa425c07910c1 0x247a4ebc28b02d2) (w 0xc8c467821902ea 0x374c01c8d371136 0x22bc42588f302c2 0x280434e81c913ae)) (q (w 0x282c318836913f6 0x35f450285b3163a 0x281c00089ff1412 0x12a421380948433) (w 0x9d469e865508de 0x377c0ea8093035a 0x212c14980ff18ae 0x152c46081090436)))) (q (q (q (w 0xfc37f82e48127 0x5f409e8a8f0356 0x43408483a30126 0x1b3c2a588c31182) (w 0x44928219116a 0x2c746be82e71356 0x279c50380471412 0x1474680880e808f)) (q (w 0x233c47981670ab2 0x674457845b1096 0x20942b687850cce 0x222c3f387d710be) (w 0xfac44688871112 0x15744e18d390df2 0x181c19386af0b5a 0x26ac4068a050922))) (q (q (w 0x11c4c88cb913fa 0x44ff89fb13ce 0x116c1e94093940e 0x28140498503119e) (w 0x26ac4fd8327101a 0x264465c89fd0b5a 0x44ff89e7008e 0x2c4c4674093940e)) (q (w 0x97c57d83b515ba 0x6f447981cd01d2 0x31546e9843707fa 0x1f9c57a8a890abe) (w 0x5a4733886310b2 0x7ac4fd8a010516 0x1b3c4f385ad0aba 0x282c31883f70d72)))))) (q (q (q (q (q (w 0x1abc502800113fe 0x35f458e8cb913fa 0x264450380931412 0x23ca04ac9ab008e) (w 0x116c42588cf1a6e 0x26ac4fd8095115e 0x2c7450580471322 0x24e50380931412)) (q (w 0xb3c04ac86911cd 0x11e02389910126 0x281a049ccb9140d 0x78452f40ff8d9e) (w 0x18c44f384911b4a 0x16a407f873d1416 0x1aac6668a050c0e 0x27fc04989fd0aba))) (q (q (w 0x11c50389fb0002 0x11e0238a07043e 0x27f2049cc57020d 0x370c50241cd9bd6) (w 0x8666e18a0683c3 0x26ac1b782870e39 0x18c402389570a52 0x27ec503800113fe)) (q (w 0x8645028d9704bf 0xfba167c155140e 0xb8c68781a3057e 0x217c3cd87eb05d6) (w 0x1d543ad8a690f4e 0x18cc3ee87e10fc6 0x19403180d30c6a 0x34845ec862b076e)))) (q (q (q (w 0x16d436081c506ce 0x282a1d1c491050e 0xb3c50383b7963a 0x36cc50342cf9412) (w 0x1a844e7807a87a7 0x13e425a87c31dde 0x3bb446786f702ea 0x264431a86330642)) (q (w 0x12441d1841f1a1e 0x1f8c536885f13ce 0xc9c65689fd0fbe 0x270c49286ad0472) (w 0x16d44fd870d02aa 0x26ac143800113fe 0x255c16786ef07a6 0x21a21f5ca07008e))) (q (q (w 0xe8c4c888e710ae 0x44ff89c313ce 0x11c4ab89fb140e 0x1f3c17543a39356) (w 0x1b040e28367054e 0x12dc15b899107d2 0x1aac26686a10586 0xb1c27c83a313fa)) (q (w 0x44ff85b51356 0xfac503804712ae 0xb3c1e9870d02aa 0xf4e1938bb28747) (w 0x28121f5cd49140d 0x281c1d183ef9a92 0xfde24987708747 0x233c457894d092e))))) (q (q (q (q (w 0x8cc4d5817702f6 0xb3c0aa8047140e 0x4f41d184b91416 0x2bc58a443793f6) (w 0x22418a80310b26 0x4040a183b10efa 0x19bc33883a501a2 0x1e4436786d10bc6)) (q (w 0x26ac1b78a591136 0x55402389570f02 0x27fc35c813d0972 0x27ec1d18a0b0002) (w 0xc65038437059e 0x97c4fe81b31291 0x24940188a0503da 0xb3c0aa804712ae))) (q (q (w 0x1ae44fd813d0972 0x44ff83a31416 0x1562018c437140e 0x22bc28184e507ee) (w 0x281c0bb817b119e 0x209409e84b902aa 0xc44c88a6b1132 0x27ec1d18a0b059e)) (q (w 0x22bc0ba80428113 0x2244d587151586 0x714535889b0fce 0x282c25c80311322) (w 0x27fc09e82cf0746 0x255c4fd8a070002 0x279a018c155008e 0x1f9441285590926)))) (q (q (q (w 0x22bc142815506ae 0x26ac023895702e2 0x5b4467850302e6 0x2264fd803111e6) (w 0x11c49282330c7d 0x23cc4fd81731356 0x9bc08d41438062 0xb2c399873b04e6)) (q (w 0x2ac46a5869b0592 0x50c5058c7f0736 0x23cc503800101d2 0x22604485170062) (w 0x16d40fd806713cd 0x1f843d3800113fe 0x7141f7828506ae 0x44ff895f1416))) (q (q (w 0x281c281804302aa 0x5b446780891322 0x11c4ab8171115e 0xc447981731356) (w 0x4752408993f6 0x11c50380891412 0x26444e88a0a8237 0x39b40de81c50c62)) (q (w 0x1f8c3d3885f10da 0x26ac19289330fc2 0x16ec0b688cf02e6 0x255c033800113fe) (w 0x5c44578493008e 0x28144fd803111e6 0x224504811b1bea 0x238c5054143940e)))))))) (q (q (q (q (q (q (q (w 0x39b40e286311322 0x1f8c3d3885f10da 0x44ff89250fc2 0x2642139ca0512ae) (w 0x21b40c881c50de2 0x1862167c95703fa 0x29c336844904ba 0x1eb43bd88630152)) (q (w 0xc1418a82cf0f56 0x9cc4e983b90652 0x255c142800113fe 0x37d40a18a051412) (w 0x19c249811b0aca 0x281c00089ff0b76 0x554023895713f6 0x5b446781731356))) (q (q (w 0xc44798171115e 0xc64f380891412 0xbfa044c6311cd9 0x218c1ae87ad1316) (w 0x23cc73689d701d2 0x44ff825f0c62 0x255c0338a070752 0x7844fd8493008e)) (q (w 0x105a053c9e7140e 0x18ac074835d1726 0x281412f863111e6 0x279c05388af0432) (w 0xc44fd800113fe 0x782053ca070752 0x11c4ab80a7050e 0x2c8c47940a7940e)))) (q (q (q (w 0xc44fd80a702c2 0x11f2053ca07076e 0x1a0473885431a06 0x23cc06881930046) (w 0x7d4436858906ba 0x2bd45ac8bc705de 0x21645c287ad0f96 0x2b3c4bf83fd10c6)) (q (w 0x27ec4e18a0113ce 0x27fc0e286c10062 0x29c4c882b90002 0xa1c5038a0b0dc6) (w 0x46e0238957140a 0x124418a8b090cd9 0x217c3ee89e70bfa 0xd743f587d314d2))) (q (q (w 0xa1c08d862f1742 0x27ec00089ff140a 0x29c4c8804712ae 0x46e5038a0b0e6a) (w 0x223a0a1c5e31551 0x27f42ae86af1332 0x1cd408d89e70286 0x44ff8a0b0dc6)) (q (w 0x26440238957140e 0xa4020411b814e 0x10615c850113b2 0x1d4c41f8741039a) (w 0x1f4c5028ae1105e 0x46c5ad869d0f9e 0x27fc0538991038a 0x11c4ab8a070002))))) (q (q (q (q (w 0x46e1f58a04814f 0xea44ab89fd0472 0x29c50482331416 0x282a0a1c04713f6) (w 0x29c50482331bda 0x281c023814313f6 0x21b40f782e2839b 0x1b0401887cf0f4a)) (q (w 0x27fc0238957038a 0x7865028a070002 0x1bdc73686331dd9 0xd942aa8557029e) (w 0x217c3ee8d11195a 0x1f3c3e98a6914da 0x2c9a0a7c3270d5a 0x1f8c0258cad0d16))) (q (q (w 0x21b43d1875315ea 0xe0401381ef1a06 0x2b845368e4f16a2 0xc9c35680311402) (w 0x53c15c81c50d82 0x29c50481cd140a 0x27fc4fd804712ae 0x7844e18a070002)) (q (w 0x233a025c2b9039a 0x24cc0b388af08b6 0x27ec0238957195a 0x2c8c72e8136829f) (w 0x1bdc22d819b09f2 0x18cc1908eed119e 0x217c20f866d0c6a 0x53c3ef87e314da)))) (q (q (q (w 0xc400089ff1386 0x124419386ad0752 0x37b4502828713ce 0x8cc505804b1322) (w 0x281c4fd80a71412 0x12e02389570286 0x27fc02585bb13cd 0x11c4ab8a070002)) (q (w 0x281c6e18a088097 0x13e416340a7940a 0x11fa09bca07008e 0x25c24c80990c9a) (w 0x1ec2088d1d048e 0x1d8c28781330ede 0x4346f1873b067e 0x126c0cd82c7020e))) (q (q (w 0x11c00089250d9e 0x28140258a070062 0x2cb46a48a0a812f 0xadc1618991038a) (w 0x11c4ab804b140a 0x10c503800113fe 0x233c0b380a70752 0x1d9204cc9fb012e)) (q (w 0x11c02580310fe2 0x2645028a071cc6 0x2644af89908133 0x10c0b3811b1416) (w 0x44ff8097119e 0x11c4ab89fb140e 0x12c05381370752 0x2a3c0b08bd88087)))))) (q (q (q (q (q (w 0xc4083409781a2 0x33404980968133 0x196c02580310132 0x1b04021828713f6) (w 0x44ff8957038a 0x25e0238991140e 0xbbc18a8ac71265 0xadc33188af01a2)) (q (w 0x2c3f88dc1020e 0x1b044fd804b0062 0x44ff8957038a 0x17b42a38047140e) (w 0xc404b83670da2 0x281c00080430cb6 0x1fc2021c0471322 0x12c02182c30062))) (q (q (w 0x12c1d48043012a 0x26ac018818c8087 0x126a025ca070086 0xa0428540958062) (w 0x15446d28669091a 0x146c44f8991059a 0x217c31d842d0972 0x1bdc44088891512)) (q (w 0x26ac4fd89c31402 0x282436b81370086 0x16d450586310096 0x44ff804712ae) (w 0x1f244fe4097940e 0x1d1c50280970d56 0x2d7c12680ff0e7a 0x12c5048095062a)))) (q (q (q (w 0x10c4d58a07124a 0xe840af89fc8097 0x11c4ab800113fe 0x281204aca070086) (w 0x221c3eb80951ade 0x282c02589fb120e 0x281c02189ab1b66 0x7142a787ea812b)) (q (w 0x26ac04a821e812f 0xf5204aca070086 0x15dc1a282c5054a 0x29a43f540998e8e) (w 0xf3c0fd835d0f46 0xa94457833b00ce 0x16ec4928277055e 0x2f3450540a7838a))) (q (q (w 0x29c5818c971412 0x264447981c50132 0x1dc43a38b6d02de 0x44ff8925140a) (w 0xc4023895713f6 0x233c50380431356 0x10c0af4099812a 0x28243ba89fd014f)) (q (w 0x3fc39e87431416 0xc44fd89c31402 0x11c4ab80431356 0x336503800113fe) (w 0x27f459184b903d9 0x1ae44ab89fb014e 0x26432d810f1416 0x10c4d58095119e))))) (q (q (q (q (w 0x27fc49280470062 0x26ac10f8a070002 0x12a018ca070086 0xc60188991019a) (w 0x11e4fd8043981e 0x2452025c3271431 0x64c0cb869317ca 0x196204ac2d105aa)) (q (w 0x350204cc3330a06 0x12a400840a7865a 0x1cfc6c740118956 0x1bfc6df87cc819b) (w 0x43e193878281ff 0x1be437b865f1841 0x4ce2d189588237 0x3b2209bc5390309))) (q (q (w 0x39520a1c43912ea 0x3b2425a414f8d52 0x57e2538e410a7e 0x107c4528277015d) (w 0x157c57a88591cce 0x16b4292894f0c62 0x258a057c00112ba 0x11344ad80af1b86)) (q (w 0x12cc02984571da6 0x25644b48ec9081e 0x150429c853f026e 0xd341fc8955094e) (w 0x4cc4b2800102be 0x2bc02c84d2815f 0x1660998965094e 0x2be0998dc312c9)))) (q (q (q (w 0x124409bcabd1d1d 0x2b5405784f912c6 0x44ae81610a52 0x4cc4b28525129e) (w 0x1664aa805911ca 0x17b4057c5a10b2d 0x50c39a86f51552 0x44ac805912d2)) (q (w 0x1660998965094e 0x45a0a1cd570ab1 0x16c4ac415f81de 0x166099896500b2) (w 0x16e1b380db0189 0x23e56c836f011d 0x1664ac80591595 0x15ea06dc22f16a1))) (q (q (w 0x2a02099c57919fe 0x6a0b7cb590092 0xd944f841858c4a 0x2e40e78a810f3a) (w 0x1635b82b9000a 0x16e361815900b5 0x2e63ee867f1d3d 0x2d62093c1270abd)) (q (w 0x1af45348a891cde 0x235c632418d86f2 0x7363188af51512 0x22820e7cba30ded) (w 0x19c5cf41e18d4a 0x254650803c83df 0x1a4c15d82bd032e 0x16ec16a82d10d12))))))) (q (q (q (q (q (q (w 0x1bdc3068934807b 0xc9c35684a31b42 0x13e4546409594da 0x866328839e83eb) (w 0xc210fc5c71191 0x144c1aa422f8d8a 0x86c11280b70036 0x62c6518d630a76)) (q (w 0x2de39a86e30002 0x8720c5ce010e2d 0x19ec33b85a70c5e 0x8743038a14843b) (w 0x286c1bd86d70c3a 0x170c275849d0e5e 0x285c50c8c8d0d6e 0x27a45068515164a))) (q (q (w 0x5ec1e183bb1326 0x1b3c1a381571546 0x43457480f1125e 0x334401a83851056) (w 0x129c69e800b1066 0x2b545ef845309f2 0x13bc0634157808e 0x20ac1f083450672)) (q (w 0x1b2c5ef8ad5031e 0x8960298c02843b 0x55a119c0ef0212 0x2f7c119821d07ea) (w 0x84402c4157808e 0x6b60d680588423 0x8e64888c3f1865 0x8cc126c9450439)))) (q (q (q (w 0x97e1f48bde84bb 0x11a139c4f31261 0x7dc170425d84ba 0xabe078878c854b) (w 0x272c15ec4e1131d 0x129c5748d1309d6 0x35ea163c6ef15aa 0x13ac03e88711a4a)) (q (w 0xeec75f8d130d92 0xfd4574810d062a 0x139c10e8ba3070a 0x2b545ef84a70466) (w 0xb1c35b86a50dde 0x27e5cd809e80fb 0x55c023825d00f9 0x6ce0d9870a80fb))) (q (q (w 0xd1c12ec23309cd 0x11c03e82c7847a 0x353c6ba407d83fe 0x6ce07881b2859b) (w 0x27d2167c25d008d 0x240445b8aa70926 0xc160aa817302f6 0x22da10ec2330439)) (q (w 0x56c55384931b82 0x27d428186cb1202 0x236c2818305043a 0xb3c1a38345047a) (w 0x11c51281b3133e 0x1f4527894102ae 0x267c07888528367 0x2a24365890114d6))))) (q (q (q (q (w 0x236c28186f71102 0x250418a834516be 0x224c53542338dae 0x1aac119825c859f) (w 0xb1c03e8157008e 0x3bc4ee4233808e 0x8cc0d942c781ca 0x23c20d9c07d149e)) (q (w 0xe145ef423394d6 0x11c0d9821d0d9e 0xc166d187328367 0x2c401869b1c76) (w 0x1f5c12f84ac8643 0x289430386f9110e 0xd1c11e83150642 0x30b45238a3114ba))) (q (q (w 0xc866d983431282 0x1cbc65d83c70215 0x135c34c84af07c6 0x297419082c709a6) (w 0x236c28189410686 0xd1c11e8db3068a 0x305402682748643 0xf141e387230216)) (q (w 0xb449c86ec8677 0x9d219fc00b0212 0x1dfc5fc83c50e46 0x4040f3892f013a) (w 0x2d7c03b802d00e6 0x406005834314ba 0x208c2da82891b55 0x82424b84e500b2)))) (q (q (q (w 0x18bc325826f148e 0x9be281892f0e5a 0x158c351872710a9 0x6ac0db82db03ce) (w 0xf0c45b809d04de 0x404086817b078e 0x874005833f0996 0xc8428b85410a7a)) (q (w 0x8f45af82af1462 0x29741a288db068e 0x2766d989410686 0x4341e385d90e59) (w 0xd1c1a2834314ba 0x25045af809d0ca2 0x406005824d1b66 0x35c419d86990e59))) (q (q (w 0x31c08082c70852 0x150429b80bd0232 0xd0c52e8339068a 0x25045af809d0ca2) (w 0xf1c3f841019b66 0x6c439987310d36 0x2d7c04e86510202 0x36cc4a0834314ba)) (q (w 0x1f402381b302ae 0x216203ec04704ba 0xda40e28e6d039a 0x3c2403e409d8c62) (w 0x27a208ccdb30203 0x1a84489415780ce 0x44f641b385be 0x79e0e2871e836f)))))) (q (q (q (q (q (w 0x283410eccb900b1 0x4340168712849b 0x6cc080402d9bc6 0x9be789807c8367) (w 0x285413ac4e113e5 0x1640e28c6c855f 0x283c51681ff13d2 0x264c1bd80010e8e)) (q (w 0x3c2403e88f50a62 0x40216dc26f00fa 0x9bc16d8a1b0e7a 0x27b40f3898e85b7) (w 0x136c32d8c750e52 0xb8403d82970142 0x43408380931026 0x8f40ff80591bc6))) (q (q (w 0x1f425e82db078e 0x9bc32d87490002 0x24e0d983470232 0x24c51687471e11) (w 0x1ea03ec26f00fa 0xf446f1810d128a 0x9bc03e81b3078e 0x38c016407d83fe)) (q (w 0x1df4367870b078e 0x6cc1a1818f06fe 0x16203ec10100fa 0x2ad45de407180e2) (w 0x24e31885b50c76 0x22fa050c5291299 0x23da080c00101ca 0xe2a08cccb90d96)))) (q (q (q (w 0x63e00080eb0616 0x129c41988470615 0x14d43c4817e8367 0x50a0bfc4a701e2) (w 0x26840f98899104a 0x18c44fb849102fe 0x294436787471492 0x56c6d98d451466)) (q (w 0x2374253818f1206 0x365c0d98a1904f2 0x2f8c01841438002 0x50e6cb86c50286) (w 0x283c0d9c4db13d9 0x7fe649870283cf 0xdc408a8a3905ad 0x1e8c3e08401109e))) (q (q (w 0x14842208093104e 0xae43568e1b09b6 0x18c40e286d708ca 0x27aa08ac0590b6a) (w 0x50c30384db1972 0x234c0bb89c084df 0x18ec4498a6d120e 0x32e408c84a70a52)) (q (w 0x1b1403e826f0062 0x2832137c1430c0e 0x9bc65c81430c0e 0x199c2488a0c84df) (w 0x1b4465c85a713d6 0x50c25d83e9095a 0x20b442c86f309f2 0x1f40a186ad1102))))) (q (q (q (q (w 0x1c4c07088f484f3 0x2a8c7098de3020e 0x129c53984d085af 0xb5c29080310232) (w 0x18ec28b8af50d8a 0x18c413782791512 0x264a08cc1430dae 0x14c41bd80311396)) (q (w 0x18ec28b81190a52 0x9bc13c8a890ff6 0x18c40a186d70d8a 0x402e89928233) (w 0x264c59188f484df 0xb5e2988aa304f3 0x18ec28b826f0062 0x9be08c81430d8a))) (q (q (w 0x34417f83c1020d 0x163c34881bd0992 0x1b3c4f483fb0dc2 0x18c435c82d71326) (w 0x225441e88090b6a 0x9be137811900b2 0x5fe078830b02fd 0xc436784a71326)) (q (w 0x9be362800104de 0xb5e253818f11e9 0x1e2c5368859087d 0x20ec57a82810aa2) (w 0x163c609852f0a56 0x28444f483fb0126 0x18c435c86d71c36 0x73a140c1c50b6a)))) (q (q (q (w 0x18ea0e7c6ad14da 0x224c1778bbd098e 0x18c435c87cf1076 0xc216dc1c50b6a) (w 0xdec1b982d70502 0x1b141378463012e 0x50c36b807d0d5a 0x46402c85b50c62)) (q (w 0x4542fa8bd484df 0xa0602c85b50a42 0x22f44da8b0b15fd 0xa04018818f11ee) (w 0x73c18a83cb04ee 0xd7410086d70d8a 0x2b142da8631012e 0x7145e68a6d120e))) (q (q (w 0x9bc0a1811900b2 0x17e408a428180fa 0x127c25387d90062 0x1b5c35686c50502) (w 0x9bc08c86b90286 0x300a08ac07d0572 0x2ef401880d107f2 0x1f3c41d82db05de)) (q (w 0x1f415c81c5022a 0x18c435c81430d8a 0x45608c80590b6a 0x145c294805d11d1) (w 0x1b3c000817e80bb 0xfd4283417f894e 0x26d408080ef17be 0x241c0bf8995118a))))))))) (q (q (q (q (q (q (q (q (w 0x18ec0f6889314da 0x1f4253818f00ba 0x1ae40a1800104e6 0x454137811900b2) (w 0x27c6358bee80bb 0x241c4c788cd08b6 0x148426d889314da 0x45402e803104d6)) (q (w 0x46402c85b504de 0x1b1403e86b90c62 0xc202ec65b0286 0x1b140bf811589b6) (w 0x17400089ed141e 0x14844e580308233 0x129c0c7417f8a2e 0x136c47c8031031f))) (q (q (w 0x241c4408a8914d6 0x265c0a186c500fa 0x17400089ed0232 0x1b14075811483db) (w 0x7b446a89b513da 0x29aa137c00100ba 0x23e4140c37b139a 0x23544da80d104de)) (q (w 0x1f415c814303da 0x408c89970d7a 0x402e8a0f00ba 0x1746b78a2e80bb) (w 0x27c4a641198002 0x5540bb817b11b2 0x25b429a41ed80fa 0xdec26d899d0062)))) (q (q (q (w 0x1b14000807d1392 0x14a40f681190d72 0x1743b88d6f11fe 0x3c408a41ed8286) (w 0x267415c828084df 0x23644da80d104de 0x1f46b788ff03da 0x1ae402e87710d8a)) (q (w 0x45208cc1430232 0x1dc43628119031e 0x78c506411980ba 0x46450a418f9326) (w 0x1be202ec05d1ade 0x15d208cc3330a06 0x1fe20f1cdb300ba 0x7b6253830b1066))) (q (q (w 0x326c0bb85950a29 0x50c37784b5021a 0x78c01881ed094e 0x46d9805d0d8a) (w 0x50e15e899280bb 0xa441398ddd0a0d 0x219c43a850683c7 0x7b42b881e283db)) (q (w 0x83402c41e38522 0x9be27089ec841b 0x34d45424273941e 0x14f45c1843d1dce) (w 0x142400b42818c7a 0x2fac21e42d78a1a 0x307a16dc8730bae 0xb6c327830b894e))))) (q (q (q (q (w 0x1cfc4948c69131a 0x1a5c4a542db8c86 0x285a190c53d1bb2 0xb6c4fd800109be) (w 0x3c43e842db93d2 0x14fc29c843c8673 0x183427f8da48677 0x9e0138c9e867f)) (q (w 0xd0e2d985c91461 0xd160b381611179 0xd1e435816111dd 0x37041aace7311f9) (w 0x3a407680e3068e 0x58c468434782aa 0x5541a3810682c7 0x14dc29e801a868f))) (q (q (w 0xdc6236844e86af 0x1a521bcc001117d 0x1af476b437f8002 0xe2e2d483fe870b) (w 0x2a021cfc5fb0ebd 0x5d408143a18d6e 0xe8e213859a8207 0x332178c6b705e1)) (q (w 0x458040cd871a 0xede3718810874b 0x1fca1ddc6b30b55 0x3c0d841898312) (w 0x5be35b816e8363 0x31f21e0c5f50865 0x468242398472 0xf1619388e08787)))) (q (q (q (w 0x299a1e3c6bd0e1d 0x1ac430e43cb8d82 0x3f635880fc879f 0xaa21eac11f1239) (w 0x18e405542a982b2 0xf8635789808157 0x821f1c6850da9 0x16e433040218b5e)) (q (w 0x8fe35c823e87d7 0x52a07bc6c301ed 0x1c0407f414b84ae 0x95e358867c81ff) (w 0x962001c1970005 0x386c00442598d82 0xfbe15c8b288013 0x23221fbc6ab0999))) (q (q (w 0x17a402c426384c6 0xa7e14f805887fb 0x162150c2a100b1 0x69402c41a7834e) (w 0xaae1558058834b 0x1621ffc5e700b1 0x176c02c44018bca 0x105e2ef80588823)) (q (w 0x162156c2ad00b1 0xa4c02c4295852a 0x1e603c80588527 0x16203bc07700b1) (w 0x1bc02c407580ea 0x6ae0d5805880df 0x1620e9c1d300b1 0x75c02c41d583aa)))))) (q (q (q (q (q (w 0x76e0ed805883af 0x1620d4c1a900b1 0x81402c41af835e 0x7660ec8058840b) (w 0x162105c20b00b1 0x83c02c42098412 0x7960f581e480b3 0x6e20ddc1eb0375)) (q (w 0x7ac2f841b983d6 0x107e0f585ec841f 0x6e203dc1eb00f5 0x6e62bc857d048a) (w 0x1be20f5cb4d126d 0x6442bf8605169a 0x10d20f5ca6d03d6 0xdec1d0424580c6))) (q (q (w 0x1dc53d87128853 0x402e89b08867 0xa8414a822c886b 0x2ec41228b60852b) (w 0x210411f42458b8e 0x2b1c20342a19132 0x10de1b382870fd6 0xbb221cc4870a4d)) (q (w 0x1c4a21fc3690d7a 0x3652224c10d0bde 0x2b2400f831f0be6 0x2d640b780d30362) (w 0x2e143e58a6d0742 0x21ec4388b4f0c72 0x1b2411085170a66 0x26fc35886a91532)))) (q (q (q (w 0x27b415c86d713de 0x1c4a226c37b0bc2 0x10ec6068b45001a 0x1f3c2968a6d0622) (w 0x6f42028b5910a2 0x19742cf87970b3a 0x3c31786390c6e 0x1b5c4f789bf0cb6)) (q (w 0x15842d3837b13ee 0xac418f81408623 0x2d640b7835301a6 0x2e143e58a6d0742) (w 0xc4463b889b1126 0x31f458885bd0ac2 0x17844f6844d0b4e 0x1c3435482b906f6))) (q (q (w 0x27bc4df865b0d62 0x12d20a0c9f70dae 0x1aa437b84f91dba 0x1d241e642b18dae) (w 0x27dc18a83271352 0x1c4c0d7820a8623 0x2a246c685170912 0x18bc18882b11102)) (q (w 0x167c0ef827103ba 0x2c440ed856104d2 0x1c3436285a718fa 0x263c4fb865b0d62) (w 0xb2c09941dd8282 0x13542b882fb0b32 0x15841ae85d5162e 0xaec0c0413381e2))))) (q (q (q (q (w 0x134c05587bb093e 0x1c1431b85170a5a 0x1834078813318ee 0x335407e89eb0c0a) (w 0x21c453689ef137e 0x1aa4364886f1512 0x5dc6d640fd8d62 0xccc4d488cd0267)) (q (w 0x27dc0ee80fd064e 0x154207ec141131e 0x2a2431d852d0a66 0x21bc230837d06ea) (w 0x27b436486310bc2 0x1ac435480fd1cee 0x27dc4f789bf0cb6 0x17543c48dca81fb))) (q (q (w 0x279a0a0c0f105fe 0x1dc08440fd81fa 0x2a620eec0f10303 0x28641bd83a1176a) (w 0x2e1427084a71326 0x3f42e486c910f6 0x77e35886a916e2 0x7b2105c60704c5)) (q (w 0xd7417d82cb0fd2 0x7b607884a705ce 0x145c0f68a591431 0x2a2427089851396) (w 0x1aa42e486c910de 0x2dc407e81df0d62 0xdec17a825283bf 0x18c42f0863b0f0e)))) (q (q (q (w 0x21bc544887114da 0x283c36b86b10d92 0x1aa42e48e1b09c2 0x1a2c2c384d683db) (w 0x95c38b80d10a2e 0x21ec5c2837b0742 0x1b244378a8915ea 0x94e31886b10d52)) (q (w 0x300c28b83f9047d 0x94c4d080f11396 0x2bd454481ed1466 0x1ac435486c910de) (w 0x37720f6c0fd0b92 0x95e29a823f80e2 0x27ec5b881df03d9 0x3f65b880fd09c2))) (q (q (w 0x12d20efcb710759 0x98e08b81ed9dce 0x98a134c75d1351 0x98e253899301e2) (w 0x45c1bd80d10741 0x21ec5c284b51dce 0x1aa425382630d92 0x3f44f485c90d62)) (q (w 0x74425a426383be 0x344158c11704e3 0x1b2443d8b850742 0x129c35886a906f6) (w 0xc4607882b08577 0xd4e25384e1131e 0x2c442b0896b04e1 0xd4c15d85a70602))))))) (q (q (q (q (q (q (w 0x395c4668d371352 0x196c13184e1094e 0x264a07ec1df01fa 0x98e06880f10852) (w 0x1c4a15dcae50219 0x2b9a1a9c0ed01c6 0x1dda07bc15501ee 0x2324714437581ce)) (q (w 0xdf62e286a7064e 0x71441b8b8505e1 0x249a1d6ca0f0cca 0x82e2e2820b10e2) (w 0x472214c3670741 0xf2c36440818102 0x283c4c986b30b6e 0x38d46dd83f901a2))) (q (q (w 0x10f429e8a65022e 0x129c4f481bd0336 0x47672b8a190d4a 0x26b418682950411) (w 0x1bac6988833006a 0x24a439987310bba 0x196c3528e2111ea 0x22c42538dbb1326)) (q (w 0x6ac18a82e4861b 0xaec1aa881b13ca 0x1b22226c6a500ee 0xc341ae844d12ee) (w 0x264c03f86b30b6e 0x11dc0688b81141e 0x38d46dd83f908d6 0x14f453281170c92)))) (q (q (q (w 0x1a9471084a713d2 0xc364fd8e571432 0x474186819b0879 0x27ec2538c9b13f6) (w 0x2dc431689fa823b 0x38d406f84b4861b 0x2dc44fd84a7089b 0x22c40ae82ba889f)) (q (w 0x2e044c9807f00ee 0x45c6dd846b08ee 0x1bd421e853d14ca 0x388447a84a7089e) (w 0x172472b8a190d4a 0x27a408e830d142a 0xf2a0aecb7113f6 0x3444c98927038a))) (q (q (w 0x299408b8dbb07f2 0x1bd4359843d0a7a 0x17244fd84a7141e 0x1adc10542bb93d2) (w 0x113415d43cb9326 0x47450a830d02ba 0x27ec2538e571432 0x31c451b411d96e2)) (q (w 0x4341728a0d025e 0x360c03b81ab07fe 0x286440d828b0da2 0x1b041b388b106aa) (w 0x2e044c9807f0c82 0x11ac23b847501a2 0x14f453281171b76 0x1744d68001141e))))) (q (q (q (q (w 0x28da03fca8711ea 0xffc01b8a0d07d2 0x206c45886d10356 0xd9c086815502ea) (w 0x264c04180770d82 0x283c06880f11702 0xde02e89ad0002 0x1b3a041c3671091)) (q (w 0x1c4084412f8e4a 0x286401b84d5081e 0x10f454388f5163a 0x437a89e900fe) (w 0x202c09782fe806f 0x40788dbb09aa 0xd540338d20825f 0xd9c0e280871162))) (q (q (w 0xdc143812f1326 0x26b450785b300fe 0x23d400089e900ba 0x45c0974037950e) (w 0x2852043c0f100ff 0x285c25380371a92 0x32bc0f24037823a 0xbec1ff83990e4a)) (q (w 0x3c436786d105fa 0x2b1c688412f8002 0x1caa0aec367178e 0x150407583a51cf2) (w 0xbbc2628d74861b 0x71435f8a6915ea 0xd5603c810c85df 0x107c51b88b102ea)))) (q (q (q (w 0x1744d68d49142a 0x450788ed141a 0xe9608e8a1713d2 0x5d403c802d0411) (w 0x19b40de88b104ee 0x20ec42d8c090f0a 0xf1450a80b30c0e 0x26b40008a0f07fa)) (q (w 0x107a016c5a700ba 0x1a84255802d1a92 0xe941f4841b096e 0xdc4fd88ed141a) (w 0x47450b89e90002 0x1eec06a83ee805b 0x1be436c860d0ffa 0x35619386ad0dee))) (q (q (w 0x22c2001c35f0005 0x264c13c845b127a 0x43402f81fb038a 0x1f7c3d28cad02aa) (w 0xc9c1438001141e 0x39421d2c05d135a 0x1e9c2118ecf07d2 0x9e21f7c0670fee)) (q (w 0x1f84656893d02aa 0x116c458849507de 0x26b419386ad1326 0xfbe1d28a6d00ba) (w 0x228c07083f50e25 0x378c083819111ea 0x71407b8b5102ba 0xe945708a6d07de)))))) (q (q (q (q (q (w 0xfec35f86ad064e 0x1744d68001141e 0x251403d40f7942e 0x2b9c1e88de3021a) (w 0x1c5ba43a591ea 0x11221f7c1c506ce 0x6241c980e30262 0x239c1d88857139e)) (q (w 0x174161877d069e 0xf143508908869f 0x264c1f78449862a 0x285407b83a5069e) (w 0x169c0168ded07fe 0x23b402e89ad1252 0x4507803713f6 0xb608e8a1713d2))) (q (q (w 0x1b4201bc50f1cc1 0xb608e8a17005a 0x2e0207bc6a91255 0xedc1408ee70f86) (w 0x26b425389290306 0x3dc140cd13023b 0x129c71086f511ea 0x1b4450b8f0913f6)) (q (w 0xd3e2c0802d11a2 0x63a1d2cf0913f5 0x63e17385bb069e 0x300c06882810759) (w 0x3dc0c783f9082a 0x23d42538a1711a2 0x27ec37a85bb1c42 0x160401686d11e12)))) (q (q (q (w 0x941ae81e081ef 0x6e4286869f1432 0x2c2538ed30966 0x1f7c6564025887a) (w 0x3b9c3108bdb142a 0x94506837d1432 0x10f45d389ad02b2 0x3c429a81170f12)) (q (w 0x129c46880f71326 0x1acc2dd8e2111ea 0x3c244fd86f5142e 0x962c0802d0da2) (w 0x2e0c54d85a11dcd 0xccc1928a19135a 0x8d207bc4a7062a 0x2e0431e418f9706))) (q (q (w 0x28345ef8d1307ea 0x28540c78a19138a 0x234407b89ad05b6 0x3c43b9418f894e) (w 0x28640f0c3d51326 0x23d4468818f094e 0x283c71a81ed1c42 0x129c07b85cf004a)) (q (w 0x1b4450b8f0913f6 0x1f02012c02d11a2 0x157415c824b05de 0x944f442358b5e) (w 0xa0637a8d12804b 0xd3e01682ef894e 0x28641a781e1031d 0x942d3802d11a2))))) (q (q (q (q (w 0x63e71088f5094e 0x7862538e3503d9 0x7840f68975041d 0x1b1401284a7031e) (w 0x32449a418f9712 0x12140e381ed8196 0x19ac2c78505007a 0xf8c31786f7179e)) (q (w 0x1f7457a86ad0e66 0x217c3ef8a6d15c2 0xf635f83fb0fc6 0x46c0e381ed05a9) (w 0x163c349848b090a 0x2bd435686e10cd6 0x1f7c5368ae10fba 0x1afc1fd87e310be))) (q (q (w 0x32c346809483db 0x161417f891901a2 0x1ab419281bd038e 0x1f7c57087dd100a) (w 0x25631986350d7e 0x1bdc06485051269 0x1a2c031806505aa 0x2542c681fb0d26)) (q (w 0xf428b81ed0c66 0x1ab419283fb0d7e 0x2b843ee8af5050e 0x1f843d387df14da) (w 0x5540ac827880c7 0x269a032c05d135a 0x1a6c0f582fb07ea 0x1f7c03186970d32)))) (q (q (q (w 0x5044fd8065195a 0x283c5088929138e 0x28344f483250002 0x1b3c39d8a151c1e) (w 0x1744d6899311da 0xfd40da88a280c7 0x12ac4e7871280cb 0x1b438940958d42)) (q (w 0x424441817d036b 0x12dc4d38573020e 0x1f7c5368065012a 0x1c841c9839b008a) (w 0x383c506806306ba 0x1cec3568a15050e 0x24a44c986cf11da 0x26b446883250b4e))) (q (q (w 0x1ea022ca1700ba 0x384083810902e2 0x1340a940638e26 0x13dc35183950212) (w 0x39c0098d130dd2 0xf4c1ae803c8027 0x4404d8155195a 0x169c03180130d32)) (q (w 0x1bbc0e286c1064a 0xc1714011850e 0x1d4c175884f1b36 0x1b043e087c714d2) (w 0x42001c1c50572 0x156c1f8839707ea 0x210c4468d751146 0x32c06481910612)))))))) (q (q (q (q (q (w 0xc7278b510702 0x23d471089fb07f6 0x178c4f48a1502ba 0xc942d38a11138e) (w 0x1b0402e89ad11a2 0x283c02281c50572 0x463568a170002 0x388437d856f1921)) (q (w 0x27ec3e3822905d6 0x157411a824b198a 0xc943568011141a 0xb9c02e89ad11a2) (w 0x1140e282b90d82 0x4507802d004a 0x8ba008c18f142e 0x283421e823512ea))) (q (q (w 0x283c6f68621030e 0xb446883250002 0xd7400387ea8027 0x27ec1d788f5016e) (w 0x28544428a0d050e 0x450781c5064a 0x2ba003c2b9135a 0x283422e8007094e)) (q (w 0x1cd40098a15110a 0xae40e280111432 0x283c4d68325008a 0x63c50b800100ba) (w 0x1e01688d1004a 0x1f843d3815703f5 0x23d41e888b1121a 0xa1c19681c507de)))) (q (q (q (w 0x4603e89ad142a 0x1ef419a81e505f1 0x264c16183b1139e 0x23b417789fb0022) (w 0x352450785a70e6a 0x234400086d10d9e 0x173c495401180fa 0xcb407889e91326)) (q (w 0x10f450c863d0d4a 0x23d42538e3503c2 0x36144c940139c42 0x28544e580d1050e) (w 0x3b9c4ba853d022e 0x5640098a0f05de 0x388456a8c9b11ea 0x1f44d688d1094e))) (q (q (w 0x285c5c48011142e 0x1e01680070022 0x18bc3498cef0e65 0x29a457a8bbd1aea) (w 0xe92008c1c50d82 0x9647a80139c42 0x22c401ec07910c1 0xcb4059885b0f0a)) (q (w 0x23b450689e9142a 0x9436883ff07fa 0x23d4003802d11a2 0x1162db89e8804b) (w 0x357450685a91429 0x169c0228a17043a 0x4a012c007004a 0x23d40128a0f0002))))) (q (q (q (q (w 0x960d5877c8027 0x2c74026c00105dd 0x41c03c817c80c7 0x4f41d480658212) (w 0x1414141830280f3 0xe2c726835909fa 0xb7c3ca83f7076a 0x2cc35087df1076)) (q (w 0xd9c02d8c571a7a 0x56409e83a905ce 0x3b7204dc32d0aba 0x2be25281a70726) (w 0xa4c1c9893f0459 0x6f40578209053e 0x20ec0868c0902fa 0x38c38980b300ee))) (q (q (w 0x1e404d899301da 0x2854196806313f6 0x169c1fe8a0d11da 0x1b441ff8b1d141e) (w 0x24a44e38a170002 0x4f41d488d11422 0x3c4032406393d2 0x56406240798752)) (q (w 0xd9c35b802d11a2 0x6ac75a82e08137 0x3441b386b70136 0x1e44c980651702) (w 0xea409e88d102b2 0x4c0318b7113f6 0x139a03cc02d000e 0x3bc03c8315064a)))) (q (q (q (w 0x27ec09e83a900ca 0x4c003806316e2 0x10f2009c02d11a2 0xff46ae40639936) (w 0x26e156821080f3 0x2be60e80b310e1 0x4c4d6805d0749 0x39e3c481e8816f)) (q (w 0x105412087a9152d 0x1f1c57a86fb1b22 0x10045a88a0d0f82 0x39c10480590322) (w 0x24a41e680b106b6 0x1acc155873f0d52 0x234407b8a0f0b6e 0x27a412b8993094e))) (q (w 0xb6c05b8007005a 0x26b402e8a1700fa 0x377443540b18026 0xe340738209034e) (w 0xaac14880b10446 0x17450b8257094e 0x26b416d80b7000e 0xb18026)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,6267544374017579297857590547357737),(2,421970241705587918949327415112471710703635),(3,17113546793),(4,2150148362716445149295238034014212),(6,8523427206779433664659),(7,163),(8,8377266591294229977744454587965481),(9,17113546817),(10,38387564200849226951163935),(11,119860593524871),(12,14020088505353087230043),(13,14631420108),(14,13024081429407973490743),(16,314471832627739589806016340009),(18,100614239846440),(19,166648580919173126),(22,17114046560),(24,14362280022),(27,15369609373),(28,4685909879624235917343),(30,10671497256),(31,14765039668),(32,7261984144513478249273217291558953),(33,14362091606),(34,66527500755040),(35,1753174),(37,1134959887018074165),(38,1148556460156444828),(42,38388006954214600514904086),(44,1044931881714384936),(45,3210026233041367851037),(46,2040001),(49,119860861976672),(50,864778000343941160),(52,8782575544269266507089020627107844),(55,79723788034088),(56,9195020328),(58,79723788017704),(59,9195003944),(60,140204444622888),(61,648593671881523241),(62,1581108),(63,9408960992110680924310),(64,58337054090518173519593605),(65,287221736372633977464543240212),(66,262463237855265752723526688774),(67,1148554808607260855),(68,911162256478245238451875618857),(69,389300641935207681905832873525591345864708),(70,139654150996065),(71,38388006850631809420754975),(72,160624078421806672051872830817179434975253),(73,314474553079777630087809523753),(74,14161469572),(75,314470019275912664308439752745),(76,15385147560757058314260),(77,8892375568811239211048),(78,314470925970277385176596537385),(79,131951059804241),(80,314474552489378214395135647773),(82,125352446558305),(83,314474553190408538990240333853),(85,314474553079813667132507963450),(87,37783396506509884837896252),(88,140203906891872),(89,15385147569556574478396),(90,125358420115613),(91,17114513504),(92,11843381716801947181111),(93,118211594543127),(94,9408956492909435781240),(95,1491011),(97,9445818463007429746864),(98,292173496603562474858977927190),(99,118207835955252),(102,1148555360107765935),(103,21103786602892809248501934089470025760),(106,2329486769000774954205589980249645365086154984430896513028),(108,314470925933374897526504087590),(109,93091568025197764837515309),(110,11437373169107428777991),(111,14832746653),(122,118209782145156),(123,9408807804292408188957),(126,572023680713269279),(127,5132046386948660105942762339450932),(128,16711868563),(129,86321730297989),(135,309519165370242854677112946708),(136,1032478867289171909012273487901),(137,2150128559605231334346751075393563),(138,117655798030409),(139,118211594543254),(140,14020088505352818434077),(141,4237628892841830226480252541472067797706653756),(142,9408979014206106632256),(144,762601591827481013987880181787),(145,1319590975911280644),(146,7708078258839841491549495354630173),(147,38387896287281850947977286),(150,11806208975237504294929),(151,9408960999807597863090),(153,118210453495965),(154,8892375605649576943782),(155,21103786600415720133422095515993243679),(156,314474553042879622396837797929),(157,93696104699460626541699079),(159,26125523834744543262775689672621798926481331822614),(160,126458267156663),(161,12214804534),(165,279805884528803071295477833760),(166,4422035766125953499335997233741966),(167,93091752515155400356765716),(174,2535593388460282881308258346516511),(175,118211594543239),(177,702614322790277137),(178,711654512695975969),(183,11437526295343385714695),(188,17614339910880350967769306588158156806),(191,824228558851022943),(192,10067419176),(193,9408979014205570556066),(194,1139541013222342862),(195,2072795),(196,14765301894),(197,2576168112700828914875934930763838),(198,15237582629110666403887),(205,1794205),(208,1753254225954763819422961832527388271059811970501207703556),(209,10773389486384832880644),(210,95118829191208),(212,125905692565544),(213,90718635196456),(214,125905154768936),(215,125905155432488),(216,127008492937348),(217,126450683093079),(218,80274080735364),(219,16710942792),(220,70126147164355527891656745),(221,1026915284114505769),(223,11363757335096324431892),(230,124826276857169123924754470),(231,15385530382123178360885),(232,16980353230),(233,100617059360808),(234,96218475716648),(235,127005338427432),(236,100616522227752),(237,127005875298344),(238,118209781997608),(239,1753209),(240,1148557008704299104),(241,968389377733460022),(242,1035923583015108649),(243,15435874391),(247,257513593465923039463133675537),(248,279804977834402326029422370845),(249,14093884489946423025695),(250,547207885371119329798991085599),(251,12013690932),(255,77380587633869427754893522),(256,37783101291044110716018729),(257,77380661434351572800250018),(258,128104178720808),(259,14020097521899533074492),(260,792724804889280552),(261,37783396506509884636176425),(262,1044926384022028328),(264,1044931881580167208),(265,139102650105884),(266,14905469169393964777511),(267,2654369087968549681109046117004306293529295216821600927750),(268,631421661876526472489854222494),(270,16711983144),(271,126035128835747217416822825),(272,4686036011203483729982),(274,118207567437959),(275,2576123542324171682469133957726216),(277,1139542662422175796),(278,102266259734690),(279,16711860310),(281,115458245516350257065689143),(284,891803993805496361),(285,1153060604707446836),(286,16912449588),(287,14429511720),(289,14429634655),(290,3300654585889090928969156612836980741860638724),(291,1085469776657268881),(292,37783285587324972227100694),(293,11363649245956488470569),(294,136895909330984),(296,8783169758512061568340150718996521),(297,4361032538129263103672664084357151),(298,7646782895130054670844387771531317),(300,1052364497245899770231578312751),(302,14429945908),(303,1761349),(304,14698602655),(305,767587809691228790695454482463),(306,1035927981732978822),(307,105016045478050),(308,12885893184),(309,14093884498193632993367),(310,837769598262722613),(311,126451958202465),(312,16980263118),(313,15436030054),(314,131949516423265),(318,15089945617330784911409),(319,37782658519626953905217568),(320,9408974511156236009628),(327,277330607695589446404865884176),(328,14429610120),(330,1085469776657268776),(331,17047003262),(332,9335137994714264248482),(333,314474552489409746191140593681),(334,9335137974920974434463),(335,97318390079528),(336,129359748680723983330164806),(337,38388006895667805359087654),(338,11007057972),(339,126035128889807458127282244),(340,38387859353240412939870237),(341,132504104607784),(343,16107118704),(344,139102651039894),(345,7647018130938571280943393435738153),(346,8782575547291691768124030245576745),(349,5172583963009076264395201734950953),(350,100063679094838),(352,6287839163020111044943508718927876),(353,12282388532),(354,12550823988),(355,1117010915222388856),(358,93997819861729392307134505),(359,15348263095205009743903),(360,1387141674136010772),(363,139103053660295),(364,3137905),(365,1148550411634352224),(366,103366039732276),(367,12617924660),(368,11946721332),(369,89464680079549716725309476),(370,12617809972),(372,1396149973036613654),(375,1148556458881376412),(376,11437526291494960676886),(378,7181353014),(384,1139537162514931817),(386,77078245408419438105444486),(387,314474552710815711071929016361),(389,125358957060302),(390,77380661420850671200690335),(391,38388007003775089754226729),(392,139102651039927),(393,623979815286680679502962737308),(400,77077913376038259464462529),(404,11806208965891655467037),(410,1135012671898640540),(411,824256598410518567),(412,9408807852128613974068),(413,1004420928095117408),(414,7748766888976957276835357435682910),(415,2576175539736601690325922725101645),(416,139100906020916),(417,1117019159009239113),(418,711654509541597217),(419,12281454625),(420,10671538321),(421,11006279731),(422,15436669071),(424,139100905906228),(425,12282159236),(426,10738606120),(427,140202699579596),(432,633902377990552206066352316566),(438,11806488200064071442464),(440,1117015317967151224),(442,10671546500),(444,136903627292819),(446,37783396506503285150490665),(447,136904097587406),(448,11363757328498919055401),(450,11437553313092724973609),(451,9408924972110560370878),(453,13208377720165559361615),(455,77077913299456171521073309),(456,860288145685758111),(457,1148522920622260386),(462,309519165776233375327597371445),(463,1711473419906539573),(464,11437526295343385714710),(465,1085494519159013581),(467,115461677007078480159907902),(469,38388006967746293205090369),(472,12617965620),(475,9408979014206577189026),(477,544994935452770372),(478,314471831225602389870454767636),(479,314473344338429959794820833318),(480,33853944789819433645621292),(481,77078319285472674836906174),(482,97864924012605),(483,13245334262553636167702),(484,118209782218888),(485,450647957696362405352375230505),(487,38388007003782237519675484),(488,1302673),(489,309520675531379683284700413984),(491,1035946125889372310),(492,1117020816129425449),(493,262474421489161483201370275844),(494,765085332285368784425711026229),(495,860288146155643045),(496,1072164286016540534145626316841),(497,886442145340542829720847048774),(498,190836674818326618674371882057676085591865096709333021),(499,125909316911319),(501,38387859380282902230523945),(502,314474552821352054828417941533),(503,279805581928377254618731978783),(507,53801811167832815182774324),(510,136905372803112),(511,136904835899432),(512,132506789388328),(513,14942250052158476574726),(515,11806353092075787255839),(516,11363649242107862032389),(518,138546787590241),(519,126457663250566),(520,128108608659496),(521,7727890247903465320234632484626505),(523,132506789404712),(526,34897321296803696484846055595743661010020081106975),(527,1080992019110461481),(530,15053020595190753755202),(532,93696215424963814657089558),(533,314470925933343350887830331423),(534,14093884496543895789647),(535,932334193106534532),(537,7932924201695576113192),(538,16710942784),(539,279805582297312133344009723935),(540,106389641527147772424486943),(543,11437553318590417354774),(544,1022576860013929463193937829926),(545,14020088513050675093573),(546,1657456611449176161),(548,1049407437016637492),(549,129661463572743782413180940),(550,1148544913002610845),(552,1044961022799651021),(554,1153060609539834076),(556,1031445275578351822),(557,12282208401),(562,314473646274736963220564008998),(563,963875879883710528),(564,124826276857169123924820030),(568,120410952949910),(573,37782510824075525559132180),(576,4686036011203080978492),(580,122060220588179),(594,15638085797),(598,13134644792563942072388),(600,532377692803725957057456037941),(615,2576106208444534829790038247866390),(627,118210117550132),(628,124826092304153396034289690),(630,9408979020803647176866),(632,118211393142943),(634,14899929223),(635,1794203),(640,11363649242107862130708),(666,126458267099270),(674,373893557574219460328368259104),(680,309519165997544756919495245870),(687,13208440776058035019846),(689,15436906723),(692,126457864577158),(696,127008023134343),(709,4464634542225271103526),(712,96718751479049958212427805),(715,1139536614437609678),(720,9445881522746920943823),(728,20771641885506934479092479140827562013),(735,1148556460290621596),(744,1022576255735541137062188507191),(745,139653412757623),(761,2150098843603716459575852614696964),(766,11806425149670295044137),(767,309519165960660268822827368477),(768,14430027923),(769,11843372707404340568124),(775,131957436178623),(778,9335137995816192131278),(779,67103316016394208050987140),(780,37480722248663321169739820),(784,140204713058509),(785,9335137989766461898914),(787,77078245444448234050519202),(788,1080994217999302828),(790,1761485),(798,140202431144086),(799,100616186880052),(803,8892375605650314879142),(811,1080995317645164718),(833,2576165632589140860415081416417321),(835,292173496529775496914805170198),(846,314470925970277376929588224038),(858,139652339015799),(869,14429986975),(870,292173496529775498564542390301),(878,2535593383624579634376039356162070),(883,115457101755155196991250463),(888,103366375276596),(890,140203169374423),(892,1711436585126035516),(893,3481957),(894,1148555906574942260),(898,4686036011203080994878),(899,77078319195395184261693596),(905,9798992004),(906,96718751479049957876768785),(909,1720444884026638398),(916,87965762306064),(923,314470925933374897526839713823),(936,1751936540138848260),(937,3481897),(939,2576175538225075449395465035399212),(940,1157564205609812020),(941,1823994134176776196),(944,51177732271744540592822693277680771078),(947,3514653),(948,11843318661460032880688),(949,1080989263283986504),(953,9408974502909562814614),(956,3481873),(958,12282265652),(964,118211594215559),(965,262470492037476332793191841836),(967,3514655),(968,3547423),(970,11946795060),(972,1144036914993152158),(975,118209782366374),(976,12282232979),(979,3449129),(982,3547433),(983,1769972931565568044),(984,314474553264303625318252920892),(985,1783483730447679532),(986,37783433282871452972195881),(987,1819512527466643500),(988,1842030525603495980),(993,15369732229),(994,7261652348470038079608838326902822),(997,3547445),(998,1139514621251829812),(1003,3449189),(1005,940931148534693700615275003949),(1011,3547457),(1013,11437445230550093045801),(1014,13208364209366677250121),(1015,3318085),(1023,3252569),(1024,314473646274736963220765335593),(1027,15235055668),(1029,126457663250599),(1034,421969742839352174943318742096617521856516),(1035,801736402056486964),(1036,14020097521898996146268),(1037,309520675531379683284700364822),(1038,124826276857168573564903465),(1042,3514721),(1045,108314512900148),(1047,3416421),(1048,3137845),(1049,14093983877),(1052,31133566412661804285370376),(1054,3449191),(1055,3481959),(1058,14905541226988472623148),(1062,111225344864159682825822285),(1063,1396163716931960851),(1064,38387896201687066527186975),(1067,125906363392052),(1071,3481969),(1072,10671497352),(1074,124826092412252981700476978),(1076,100615448461398),(1077,80273342496864),(1081,1085494519158989007),(1086,17047625854),(1087,139650258878516),(1089,137454121574547),(1096,633902378470167539337678536756),(1102,88521356574736),(1107,16644751480),(1109,14020088501504192159789),(1113,11806776456829710336041),(1116,9408956496205822492724),(1117,7084410015748688412725),(1124,126035128849273409461723177),(1125,7221300425026880611667086758289449),(1131,13208422760010325221414),(1137,9408979025199075967028),(1139,105565398417460),(1155,14020097521897922011165),(1156,128107199037492),(1157,8707908163813708087502),(1159,37783433390982034291671069),(1160,125352446599209),(1163,3164365417335621246404594833367072),(1165,125908712874190),(1168,100616455241780),(1169,106692389562949135944310825),(1173,299616552193046385068060434461),(1174,126035128835757662777286697),(1177,11806353092076122742801),(1180,14161313844),(1181,37783212016539602115731488),(1185,9371891814639795150901),(1186,9195003956),(1187,1867923),(1190,314474552489441279634735104029),(1192,115460348697398782632910958),(1193,126034354072493372836585513),(1199,2576175535806817837663254319800352),(1200,20771337609745775615891122542405337132),(1203,314474552784620701765276704800),(1205,8560329705974398599375),(1207,139652943683742),(1208,1117012568181407864),(1209,131948912320599),(1210,1148557009375387855),(1211,113945095885355379990126633),(1212,124826276857168573095288894),(1213,11843354688055209811990),(1214,9408965508355497402529),(1215,111225344864155832655675433),(1217,3456759802611396243640586916833859183545827332),(1219,1135033558257049705),(1222,1153061708313092311),(1229,1693419987324936247),(1234,122060489285782),(1250,4612194980714644938793),(1252,314474553264218049226603929629),(1253,14899929271),(1255,12282380423),(1258,8486470663285670854790),(1260,13134545706772720951337),(1263,15302025348),(1264,9408663734191759048854),(1281,1035927977974374454),(1289,51177428023221085793878941840464576518),(1296,1148524020133937302),(1302,16107044951),(1308,10920940888539839766533),(1310,1026941675414061188),(1311,77380144848943670346965168),(1321,11806208974138932191261),(1323,11806208975238309601309),(1324,14093884498194169839678),(1327,2353039321721917269672125079879748),(1328,1148522920622260345),(1330,1148536116574019782),(1332,3383607),(1333,14093884498192760234015),(1334,3416445),(1336,421971238626495623837783361260723659489286),(1338,14429184023),(1339,111225861386506744732450857),(1341,118209782268051),(1342,13023973324872827199510),(1343,140754468831452),(1346,1153061709319864540),(1347,140202162667679),(1348,3383679),(1349,314474553079768622890031177759),(1352,3121521),(1354,1139547059999326328),(1355,108203214782563847118823494),(1356,38388007003775639509983263),(1358,3121473),(1359,1157562001888608320),(1361,106113677393950),(1362,675614717339238430),(1363,314474552489432272435614580767),(1365,136353803935830),(1366,1157494381789249600),(1368,1148518521434792086),(1369,1148518522240098454),(1373,15827743316089871400992),(1376,14093884496543291547703),(1377,38386863053417298511839264),(1382,11363739315200122454036),(1385,1459226207484157956),(1386,1802455),(1388,14093884498192089227295),(1389,1035913684323213340),(1390,16980263069),(1392,3416373),(1393,287221736372624968617094840352),(1396,12953297032),(1397,1153060607592603709),(1398,3449209),(1400,139650191532151),(1402,3383655),(1404,108312633950280),(1405,116010759012502),(1407,118207634505758),(1410,1040445326731427912),(1411,1400655222401368096),(1413,15369691269),(1414,38388006895661207953637405),(1415,309521886338902304169849552916),(1416,131956697145449),(1419,118210252169382),(1421,14429528197),(1422,17114833145),(1424,14899929238),(1425,12282232991),(1426,138553297854620),(1430,38385793119740276106379296),(1432,14093884496544365289527),(1433,2758699879593230740131686360809501),(1434,9150666049822886010953),(1437,1072091741169988442425332670500),(1439,1153061709319880926),(1440,38387896201690914952200230),(1441,2576138395792324455417543477428255),(1445,13614165527149926465544),(1448,11363716799950899028004),(1453,11437553318590417379366),(1456,89464348029142593159110694),(1458,673467491848248150193405566990),(1459,14020097521899197399100),(1460,38388006895662307465281567),(1463,15302287492),(1464,991319),(1468,1144014365272825887),(1470,47152792874854010675699743),(1472,118207634505824),(1473,1157565308946088000),(1474,3547447),(1475,38387564200847577683779625),(1476,14362288224),(1477,107598936367221066481573956),(1485,79172421296209),(1489,1720413),(1492,1044961022799282309),(1493,8855148793948214386743),(1495,9408965508355497320607),(1499,93696104915636158239940630),(1500,15790975927630359339028),(1502,108202919607636518030991401),(1503,2548009),(1507,93696104744499372399837215),(1508,37781330218939061262123040),(1509,138546787393623),(1512,14765301893),(1515,1445689568937689110),(1517,126038633730647414276530217),(1519,1761476),(1520,314472437570291788827159412772),(1525,9445818464106941358256),(1529,1144019871287582878),(1534,13171538285660035973180),(1536,118210789040275),(1537,14430027926),(1539,109413689344135),(1541,314470321470415540720478142508),(1543,14362288225),(1550,1693419988264484965),(1551,125358957019342),(1553,14765072517),(1558,9408924967160811716770),(1559,107601666485341776270606372),(1561,126451958226985),(1568,16912449657),(1574,100615448461384),(1577,2576145825245948775514051426123793),(1578,108203214782563847118823462),(1579,963870386419851397),(1585,1026940575633998021),(1594,131956831232041),(1595,14093884498194169970750),(1596,9298194926832661831741),(1597,1134992872836702269),(1598,131949516365865),(1599,140200014921887),(1601,11806488200064943783967),(1608,819741998432395327),(1613,1720525),(1618,14093884494344469831742),(1619,123314603042287727034376258),(1620,11843381719552337100862),(1622,11806425149670160670752),(1625,1117018059497611305),(1629,122060220211335),(1630,9150589481488032718968),(1631,74961333861926786544353400),(1633,11437553330685045162015),(1634,93997782959210404992327709),(1635,1148557008100139198),(1636,2576128491667288936085707345477676),(1642,14020097521898996146236),(1644,14020088509750529458235),(1650,139104932995304),(1656,107598678076773038438522948),(1661,1400686012485501032),(1663,108312969494662),(1664,11806479192865621934111),(1665,3456759802610970310560007358970267057571020804),(1668,7932955736241568268447),(1669,118207567093831),(1670,118203875909655),(1673,138553096552604),(1674,1144036915731349662),(1675,995374690807808016),(1677,1679539),(1681,1148548762098712766),(1684,1144032516946247830),(1685,1139537163991171100),(1686,15237582613718174720022),(1687,262463237744553761983627837444),(1689,8781690634858913194150),(1691,4685909879623765975069),(1694,15302541444),(1700,17114800369),(1704,122408425186410819356295234),(1705,107598678076772488547999780),(1707,1761373),(1708,1004420922859913246),(1711,8228216242957416915008),(1714,111225787599528250737033264),(1720,1040449725516660871),(1721,309519166034501308107826266180),(1722,108202698242201285109932073),(1723,11843341154166113714198),(1724,14429757573),(1725,139646433435745),(1729,255035295425001063863829135382),(1736,107598678058758090038738980),(1737,1144052860529279168),(1740,88517128732700),(1745,131407076188294),(1746,2576175539736601708340871393149008),(1747,9445872513900143747292),(1752,1720389),(1753,17114800321),(1755,88512699531280),(1756,118209782030471),(1761,16980582641),(1762,118210789040294),(1763,111225344855152483302383633),(1765,1035946125889290374),(1766,39881687938962269401209586782764712082),(1768,14093884491596093440062),(1770,139652406427798),(1771,139652406632606),(1774,14429520007),(1784,14093884498192559169598),(1788,140204712665245),(1794,1010196854899879905402200621122),(1795,118210789040263),(1796,107598678099293235598630948),(1799,4612194980714980483113),(1802,111225861386506744799698991),(1805,67),(1808,17114521759),(1810,12953313430),(1813,3984960646211910934569),(1815,115457101809195093984813111),(1818,1148544913002610895),(1820,2039913),(1822,11806479192865823432736),(1824,14899929286),(1825,122060220809351),(1826,2393557084698662332589892580884502),(1827,3023169),(1828,9335137996365948010660),(1835,16980304029),(1836,138003609215111),(1839,11806488200064943972400),(1841,16712081637),(1842,11437553318590417379350),(1843,111225344864159680946511889),(1844,122060489285767),(1848,5172633491494854327299237135769750),(1851,131956831363177),(1852,131406069620886),(1853,15385147558008279416877),(1854,126456051982423),(1855,14429716639),(1857,13245334264205454065726),(1858,111225344864159682556985361),(1859,11806425167262682431505),(1867,15302582404),(1868,1076464776828543126),(1869,1080989263015518304),(1876,1000352269977598010409617891360),(1879,4686035998006323879967),(1885,3023159),(1889,126459139006569),(1890,11437661439067005837365),(1893,16979828883),(1894,77380144857966263838302384),(1895,89464347903048400192700433),(1897,125908712800453),(1901,702614322790506549),(1903,7084369465202650300469),(1906,139646433435735),(1907,139103053660256),(1912,8486529200182671515712),(1913,1035933475532513344),(1914,1144040757646008425),(1915,8855464081656862548032),(1918,124826276857168574034927678),(1920,125352446599264),(1921,1157564208629350464),(1922,105559626539072),(1923,287231407963689860433635999773),(1924,2031703),(1925,100062068400182),(1930,85768417239068),(1931,125351037247575),(1933,855784545655193630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc0388b811b95 0x1c16d84a70162 0x2c605b8013135a 0x18f4257811700c5) (w 0x1dc0388b810e26 0x2ea2031c0b7000e 0x39e2088561035e 0x39c5068e9b015d)) (q (w 0x286407889930d6e 0xa440f0810910d6 0x23442b88a1501ee 0x285c003807d005a) (w 0x2dc00989ad00ba 0x2dc25380630162 0x47477381fe81db 0x129c3718b830b42))) (q (q (w 0x264c0ee81e281ef 0x2e8c2d8411d894e 0x129c07b8a19023a 0x285403180ed141e) (w 0x17450b80b70162 0x1c00989ad00fa 0x1e01688d1138e 0x145c26a83f90125)) (q (w 0x4e25384f501f2 0x129c016cc9b0675 0x24e0388aa480c7 0x254428b81bd0f89) (w 0x18c457a8a89067a 0x2de6dc8ddc8163 0x272c08b86cb0f31 0x26b400380f1094e)))) (q (q (q (w 0x2e043cc861681db 0x3de25380071252 0x45a07cc4a71066 0x129c07c8b1b1702) (w 0x307207cc9ad0d96 0x1ac41fa8a0d0b86 0xa44389805d142e 0x29a443784a7096e)) (q (w 0x23d403e810904c6 0x26b402e8a170d96 0x27a407c80071436 0x47613188f481f3) (w 0x54626b834d02a1 0x264c3f5835d00c6 0x283c077807d01da 0x23d425380f90ae2))) (q (q (w 0x24c67d89ad1546 0x1c50d86b10d52 0x283c2db80ef00fa 0x27a425380f90ae2) (w 0x18e4d6805d142e 0x13d42a484791d99 0x1faa049c61b0532 0x18c1bd823f19f6)) (q (w 0x3e42b88a0f0b6e 0x1ac435489e9094e 0x3b44c980071436 0x26b402e8a1700fa) (w 0x3b616687ea80c7 0x17450b80631711 0xb2414a4063935a 0x22c207cc79f00b2))))) (q (q (q (q (w 0x36640ba836f025a 0x18c0038a1b11a2 0x2b7476d8bda825b 0x21c41be8a191dce) (w 0x18c35386b10d92 0x4220a9c0071436 0x2dc44fd815781e2 0x21cc2b880f682b3)) (q (w 0x173c2db8a0f01ce 0x3de4f48b89094e 0x286427c804b16cd 0x21c456e8a6d096a) (w 0x3dc15486c911a2 0x1ac435480fd142a 0x129c0038a1b00c6 0x11a2025c8f51712))) (q (q (w 0x3de5448dd11a16 0x4245c48b0b1701 0x30ba0c7cf0101fb 0xb045ef8693032a) (w 0x318a0cac369087e 0x2f7c56a83f309d6 0x65406884d3022e 0x21ec5c286a71422)) (q (w 0x1ac460e8871105e 0x1c50d8063141a 0xd2a0cac4a7003e 0x344732843f0356) (w 0x21ec5c281950302 0x5644c9818f183a 0x18c07e8a0d0d62 0x286207ec0071436)))) (q (q (q (w 0x2e0408441598426 0x110c2b540fd81fa 0xafc12d8cc90c22 0x10fc17487db0d26) (w 0x1f9c5c2882f14da 0x88443d88710986 0xda43588c1d0e0a 0x2e220c7c6d70d4e)) (q (w 0x38e450b40fd81fa 0x1e8c0fd419581fa 0x71404e81cd0842 0x186204ec28706d2) (w 0xca41b683190916 0x4b43358a77195a 0x42c3ee885902aa 0x18c435c80f10162))) (q (q (w 0x1b4420f8565050e 0x27a450a809d1326 0x1c50d8063141e 0x40ca8a191b86) (w 0x17f20d3c0fd142e 0x1df430c832506c6 0x64411b81c111a2 0x22c40fe81fb08b6)) (q (w 0x399c53b848b0842 0x1f743d188590cd6 0x2744c982870c62 0x286c0318001141e) (w 0x6f478d41af800e 0x7062c786e706ba 0x6bc57a8a8908d2 0x15940d389fb07f6)))))) (q (q (q (q (q (w 0x2744c986d1083e 0x27a46e18a150c62 0x450786b900c6 0x28640ca80071436) (w 0x9320d3c0fd142e 0x1c50d86310fda 0x71e57a8001141e 0x3dc34780d1087d)) (q (w 0x37144c983691662 0x2a5c62a83f9037a 0x71c4fd821d141a 0x18c5348af51512) (w 0x1c50d86310d72 0x12920e3c001141e 0x19ac13b8209094e 0x2a5c62a8419037a))) (q (q (w 0x1c50d86310d72 0x283c10e8a0d0da2 0x73607e8a170002 0xf1c06882430e35) (w 0x18c441f889706d2 0x3f450b8001141e 0x77603180071436 0x7340ee81571325)) (q (w 0x285c0d381c710b2 0x9320abc19501fa 0x218447a85310e6e 0x22c40ab89fb07f6) (w 0x18c40e388591cce 0x283c03180071436 0x69c50b81950002 0xff4369415781fa)))) (q (q (q (w 0x55c4f441c78e82 0x28640d381c7142a 0x297a0abc0fd142e 0xeac30384150832) (w 0x27a4506855d0d56 0x18c43a586d307fe 0x1bbc0008a0f0cb6 0x18c1d480071436)) (q (w 0x736239880a834f 0x28540eec3fd0da1 0x3f450b8195034e 0x1b4450b419582ae) (w 0x178c6c941a781fa 0x2b6410f889283c3 0x3c407489fb11ea 0xc9c0ca8a1b0212))) (q (q (w 0x1bbc0d381e1141a 0xea407e8a1702ae 0x69e4f4800700c6 0x23d4078808f13f5) (w 0x24a431f83c511ce 0xd1c1d480071436 0x55c0d382c300c6 0x3445eb812c811f)) (q (w 0x286c1b48109021a 0x264c0e28063000e 0x6540008a0f011e 0xba20d3c0fd142e) (w 0x4340688155160e 0x55c0d3832d0212 0x18c0038a1b06d2 0x283c0478993038a))))) (q (q (q (q (w 0x65407e8a170002 0x3f60d582e4811f 0x1b443be80950949 0x12d20cac85702af) (w 0x7d44fd41a78dfe 0xf1447a8d7917a2 0x24a431f877d02ae 0x285c03180071436)) (q (w 0x3a0c2af41e38586 0x300c59083f90a2e 0x7ae1438d8283d3 0x8920f6c4a71b95) (w 0x2e041bc41fd809e 0x23c58d81fd10d6 0x83e0ed843283fb 0x54c506802d0095))) (q (q (w 0x45c10785cf10fe 0x1c29a89cb01e2 0x54e4f484a7011e 0xc94068812d020d) (w 0x1f9c5c282b50742 0x1ac435486c910f6 0x286c0a9899306d2 0x285c2e78063000e)) (q (w 0x3b4a096c9e903fa 0x34f406384f7022e 0x2f7c58d886b1702 0x31e253808f025a) (w 0x251c0fb81ad05c1 0x12c19d84d2825b 0x2e042538c9b1a7a 0x23c03b886b025a)))) (q (q (q (w 0x12e0fe8a17018e 0x28641138add02c5 0x8e44588705050a 0x14402f807100da) (w 0x13c2538d71141e 0x7f450b8cbb0a2e 0x14c703899306d2 0x1c50d804b011e)) (q (w 0x784368404b80c6 0x18c1d480070dde 0x12c5068b89142e 0x2a240e0897880a3) (w 0xfec35d806315ea 0x286c318804b13f6 0x1d0450a81af000e 0x28644f485bb0d9e))) (q (q (w 0x285c0008a0f00a2 0x2852029c04b1712 0x14c4c9809d1b86 0x14450c89e90b76) (w 0x2e2450b8001141e 0x12c03180071436 0x1b443a0841e80a3 0x2dc450b80010d9e)) (q (w 0x1442b2804b13f6 0x23d40b88b2280a7 0x224c7678ad91162 0xc9c0cc821f0f4a) (w 0x283c2d789e903c6 0x12c4fd80010d8a 0x1aac03180071436 0x3c2402880531432))))))) (q (q (q (q (q (q (w 0x63a04ec04b13f6 0x34b43d140c78b8a 0x20e40fd84c1098a 0x21aa0a9c1c50b5e) (w 0x1cc0368163928e 0x283c0a982851162 0x264c0638a170002 0x15940298a19013a)) (q (w 0x286c50889c700a2 0x23c02f8063000e 0x58a028c04b13f6 0x144047807100ee) (w 0x87478440538aca 0x12c4fd8053141a 0x994106405180a2 0xf7c02c40538422))) (q (q (w 0x8b202cc2ff05fa 0xe4c16482ff03a6 0x764389405f93c2 0x18e5598ab10596) (w 0x38c0bd807b0211 0x2b32036c7130f42 0x1c4a015c02b0052 0x1c403b8205054a)) (q (w 0x16602c820c80e7 0x1a7203ac0750135 0x15b203dc5b5038a 0x2ff43568613033a) (w 0x23e35683310c26 0x28fa022c045141d 0x184147409b88d6 0x3242f98b6103f2)))) (q (q (q (w 0x2cec197831d0ec2 0x1eb412581990a02 0x27615c87cb0812 0x21ec4378af504a1) (w 0x1cb432181e4818f 0x3c4510869b019a 0x1222066c389162e 0x10cc3898c01039a)) (q (w 0x191a071c07100ee 0x2a120a9c41703ae 0xedc0e88537030a 0xf6414a41638306) (w 0x1faa0c2c6730cee 0x2684481818f86f6 0x1c4a0d7ca511466 0x1bc20e0c07100ee))) (q (q (w 0x6ac17041cd834a 0x764037820883c3 0x7361a881cc80df 0x15041cd80fb06c1) (w 0x78e13e842481f7 0x1a6472c8da309a1 0x3a120f2c72f0e62 0x99c10441f78516)) (q (w 0x1adc4cb41f985ee 0x8c40bc41fd8d66 0x101c12783b302de 0x5e65e3816106ce) (w 0x38608680e10381 0x1cfc4c683210035 0xb1416e42058c86 0x105c5f582048427))))) (q (q (q (q (w 0x816155873f0c86 0x86c1cc8e990c4d 0x1a641fc80108437 0x39c2008c4d309ae) (w 0x32b42fe815506ba 0xf0c10c872a843f 0x1d8210cc69b058a 0x21ec3e582b91676)) (q (w 0x88e35b86a90d92 0x240cb8a391599 0x1fac5db81c501a6 0x1adc09d87cb0f5a) (w 0x2622004cb850572 0xae41c0422580fa 0x8a618f8cd8844f 0x8c656a86ff04b9))) (q (q (w 0x129c7208e430609 0x2364192892a846b 0xe8211bc6a911fe 0x90e068823986ba) (w 0x326c1ab84d3046a 0x134a126c6e3094e 0x79625381e50486 0x25d427685090035)) (q (w 0x10a448142438c42 0x2c6c086424f9342 0x145427387130262 0x1bd4721812d08a6) (w 0x9462538bdf15aa 0x3d2079c0f30e25 0x1ce42d040f5804a 0x344a12bc4a71342)))) (q (q (q (w 0x3940e0825b95d2 0x97621884a709a6 0x1a8c26c80c104d9 0x2cfc2b1838308ea) (w 0x1b8c0c18739198e 0x1d3a060c00f094e 0x2e140f2824d04ba 0x1acc4c786c910f6)) (q (w 0x1b1427089ed0a6a 0x390c268840f1cee 0x60e00386a9094e 0x11d41288231167d) (w 0x129c2688e43081e 0x9c20c1c18304a3 0x60c12ec4a71c6a 0x2bc07389ea84c7))) (q (q (w 0x263c19386b70362 0x9a427089f313ee 0x2be0c182630096 0x98e58880e70361) (w 0x80a057c183015e 0x2332101c00f0e72 0x1dac5748a6d0232 0x1b24073807710e2)) (q (w 0x27dc4c786b70362 0x80c354804b09c2 0x60c1318183015e 0x8640f0404b9396) (w 0x9743a78e210362 0x1f402581830d8a 0x3d449040af8096 0x60c02580af03b6)))))) (q (q (q (q (q (w 0x2be06886dc8097 0x26a44788c9113ee 0x129c27084d3131e 0x3c0fe804b0486) (w 0x26ea07ac0071c42 0x79415e4183849e 0x1aa4364887b170a 0x144025873f03fa)) (q (w 0x348c2cf40f581ea 0xbb4178835d037a 0x1adc25384d301a2 0x1b2443d8b850572) (w 0x190c35482bd0d6e 0x3d4003804b082e 0x4320f0c25101eb 0x66c03b807502fa))) (q (q (w 0x4b400d871319fe 0x15c45ef8e351936 0x1d61028417094e 0x388402580f503c2) (w 0x23c464880ae81eb 0x3bcc27084d3015f 0x261c0fe84a71406 0x3d4022804b0486)) (q (w 0xf9c2bd4045801e 0x169c761861f0352 0x114007804b185a 0x116710825101ea) (w 0x12c0f0c2430819 0x2bc4c74203801e 0x129c27086c709a6 0x26a2057c0f50406)))) (q (q (q (w 0x81405780f589c2 0x388400380450096 0x2bc7108074815f 0x1164e5804b008a) (w 0x3b7c4ce88b31311 0x1b8c72b824d046a 0x134c0688e210306 0x1b2443d8b850fce)) (q (w 0x7f435484a718fa 0x2edc519404b808a 0x34402580c104ae 0x1b2443d8b8509a6) (w 0x1140fe86a918fa 0x129c7218e41081e 0xaf43a781e48097 0x1b2443d8b850d8a))) (q (q (w 0x1140fe86a918fa 0x96a03ac04b0dde 0x134c07287131066 0x1d42538e430dea) (w 0x285203ac04b0dde 0x109c02580750576 0x390402284bd081e 0x292025c4a71c86)) (q (w 0xaf435b82750416 0x6c4585825d081a 0x286203ac04b008a 0x1d45068a150796) (w 0x11412e81b11616 0x784025c9cb0096 0x8e41c34075801e 0x21ec4f689a9170a))))) (q (q (q (q (w 0x27ac36480c706fa 0x3943898b0b1222 0x1adc2698e4301a2 0x129c27089ef131e) (w 0x1d402580450d52 0x360a025c0071396 0xd1426989ed01a2 0x388412e8e571922)) (q (w 0x27cc143898f094e 0x27dc4d4800f0486 0x1f44e5804509c2 0x1a443d40758096) (w 0x24444f586c904fe 0x394389801f1616 0x390c1b3816101a2 0x2e8c47889a909a6))) (q (q (w 0x1a942538e2100fa 0x263c02286b713de 0x272c03a804b09c2 0xd540b24045800e) (w 0x395c463404b82aa 0x1a60b0815b1376 0x1d6193832502b1 0x6a052ce5713ed)) (q (w 0x11429e85370c5a 0x2be64d801a808b 0x30661983a31221 0xd14463815b11d5) (w 0x3e453d81c0818f 0xa7207cc41703b6 0xbd20acc00f02e6 0x5962fd85f71662)))) (q (q (q (w 0x25fa044c4910111 0x7da0c1c63904f6 0x3e20f0ce871c8e 0x1a6c38440f9801e) (w 0x1934228801a83cb 0x7f633d86750d2e 0x3c27686210179 0x164405c83bc8407)) (q (w 0x2445e440b9864a 0xae404183670d82 0x381a048c6ad064e 0x2444cf8535180e) (w 0x10442bd420b9462 0x21cc1d189708433 0x2460b08090846b 0x17345128235148d))) (q (q (w 0x71459642398b8e 0x93642d8dc68487 0x4127c41f0da1 0x4bc350807e84a3) (w 0x3b1407b407f81e2 0xeca07bc36914d2 0x7140ae412f9952 0xdbc097415d8d82)) (q (w 0x96e5f988ba84af 0x98e5128b350c05 0x7f66d3861b03f9 0x2b61a685690159) (w 0x1abc7158aeb0041 0x1ae4318818a8043 0x100437281fc8317 0x3c0c31182ab1b4e)))))))) (q (q (q (q (q (q (q (w 0x271451241fd801e 0x14a421542658666 0x9b6163811684cf 0x43408380e50381) (w 0x186c0618a9484eb 0x3c0c15581fd0802 0x2a5410140c38752 0x3c11641fd92ea)) (q (w 0x8b600783928407 0x10ba13bc00f0f99 0x3c6164279801e 0x9f6007881684f7) (w 0x188a13fc00f0721 0x3c4714285801e 0x36007800c851f 0x18fa148c00f0531))) (q (q (w 0x3c1234293801e 0x3fe00780fe848f 0x58a14ac00f0671 0x3c1c74163801e) (w 0x7e600781f88533 0x24a0c2c00f0309 0x3c02f4093801e 0x3e007821a80bf)) (q (w 0x86e2538b0b04d9 0x2a24045819d0839 0x208440f8791105e 0x1af41bd85591052) (w 0x168214ec6af0a52 0x22dc14e8a4f155a 0x3c4086899f02f6 0x7c0c0807701a2)))) (q (q (q (w 0x86c5128b351a7a 0x74436589010096 0x28ec6ab8ad5094e 0x12444dc88db13b6) (w 0x285c3778a4713ea 0x7145a5897e8437 0x116214ec5cd0c62 0x129c08b847103a2)) (q (w 0x1c4a15dc0eb055b 0x15243e182bf801a 0x35c408b84d303a2 0x742ac42c1894e) (w 0x99c51882c102b6 0xaec480852906f6 0x1c344fa84911aae 0x14d200eca47142e))) (q (q (w 0x3c405b82ad0582 0x76386801d133e 0x129c08b8471183d 0x21412542bb81d6) (w 0x35c3e58b3b0a02 0xdec2ac8a7d1052 0xaec480815b0a52 0x28ec6ab82b90d7a)) (q (w 0x27d42e6849113b6 0x2165128199148e 0x740428311133d 0x60a00eca17094e) (w 0x742042c3851d76 0x129c0b181ff0b42 0x745278aad0dc6 0x26e446d86ef0436))))) (q (q (q (q (w 0x58e1638772803b 0x39e25382ef01ce 0x70408685bf12f9 0x18bc28b84d301ca) (w 0x217c41286670ab2 0x181c08c88891116 0x293c0738a25166a 0x1b2c480804b0142)) (q (w 0x124446d8d57094e 0x291c50b8a4d13ea 0x2820c1c01d1372 0x1b2c48040a182b6) (w 0x124452680a103ff 0x28646d8a1713ea 0x9942538b0b02c5 0x2845278a4d11b6))) (q (q (w 0x26e4523801d0306 0x2860588858803b 0x16420b1c9230ab1 0x60e19280f70fba) (w 0x2c440f817f0ab1 0x24040758183133e 0x59c6ab8d370d72 0x86e1a18a310922)) (q (w 0x24040e880bb0d0d 0xc942538e2115aa 0xb5a05dc6c10572 0x129c29a8ad5022e) (w 0x293c05d899f01e2 0x285c4fa8a310436 0x1b6c69740bb948e 0x72c0a580d30196)))) (q (q (q (w 0x1b343438083121e 0x1ab4192816706ce 0x24020a5c6c10572 0x24ec0a582659c42) (w 0x59c4ed8a3b1aae 0x1ab41a18a3111b6 0x6a403742c1949a 0x1640be85eb053e)) (q (w 0x14d403881d9021a 0x3c402f80fb01e2 0x2ec3a782c1133e 0x236c1d4821b149e) (w 0x285c52389f5003a 0x240421b899e80b3 0x293c28b8e211396 0x217c41280890ab2))) (q (q (w 0xa1c1dc87e30fca 0x355c518834300b2 0x7446d832502ce 0x285c52389f50922) (w 0x3ac15682ba80b3 0x34dc1f68901149a 0x294a02fc1671476 0x293448080e704c6)) (q (w 0x17c527825d1c42 0x27d400e88db064a 0x17e02c8a17148e 0x1be20581810e25) (w 0x1bc26c860f0b49 0xbfc17e8afb0d3e 0x267c07881db14f6 0x289202fc05900be)))))) (q (q (q (q (q (w 0x272c585899f03e2 0x20942ac85170362 0x17c14383b90fca 0x355c4fa849100b2) (w 0x236c1928167148e 0x7da00eca17003a 0x1ae431880b110b2 0x1ae4050866a80b3)) (q (w 0x1ffc3d9405f8c62 0x36440ce808a80df 0x1f3c3ea882f0f1e 0x5ec0de88b705e6) (w 0xd408680d10412 0x7c419818107d2 0x1abc2d68d3d17be 0x2404512852906f6))) (q (q (w 0x28ec15581590186 0x27d400e88db13b6 0x129c36082b91372 0x12cc1f88a24803f) (w 0x32fa010c50d0042 0x22e253808981d6 0x1a2c07684190ab1 0x14a42dd81c510a2)) (q (w 0xdec3f587d5104a 0x135c1b886768143 0xb1c04d8a7f1cf2 0x289458582910c36) (w 0x24041bd87eb198a 0x7c01089710116 0x7446d8f03030e 0x28c44cf8a171372)))) (q (q (q (w 0x29ac0ff401f894e 0x293448388811512 0x26e446d801f0043 0xbba00fc99f142e) (w 0x7c527801d03fa 0x19e41b88e40803f 0x2b5454a8645080a 0x7478184170556)) (q (w 0x81452780211372 0x285c4dc801d11b6 0x2b8409089528043 0xdec72282ed0f9e) (w 0x145c48083e902b6 0x390427880d117be 0x1af41858405022e 0x8d45278239144a))) (q (q (w 0x236c25381fd030e 0x22e15c89f5003a 0x15c411a8b0b057d 0x2634689409b894e) (w 0x2c34527873f0c86 0x129c04d8a250332 0xae450b801d11b6 0x7c010808b149a)) (q (w 0x7e50b89b9133e 0x308a010c0b70a69 0x1b436581091a2a 0x3c42538117016e) (w 0x1cfc066406d9396 0x7407c80b700da 0x7e4dc801f0042 0x145c0c883e71c91))))) (q (q (q (q (w 0x2b840b380b905a2 0x1b619285910fbe 0xae406480cb1029 0x2894200806c8117) (w 0x29a4570808b1426 0x1f743ef81cb0392 0x34dc1b48591165a 0x28ec25e81fd149e)) (q (w 0xae4192801d13b6 0x1b646d81670d82 0x32c36d8e7b1a5d 0x35c06981c90fbe) (w 0x1b345298083121e 0x388448083670d0e 0x355c35683ed149e 0xae419289db1476))) (q (q (w 0x293a041c1670d82 0x29340fe806d0486 0xae4192801d0106 0x285c00f88db02ce) (w 0xb5c25a406d9462 0x5c40a64083894e 0x11c41ae88b71a12 0x253448089c90926)) (q (w 0x59c4fa8d370d72 0x15c3c4801f11b6 0x20c52685171806 0x272c07884a7022e) (w 0x28c4036899f0a6a 0xca4241811280af 0x1f7c1b5812b0ab2 0x26423d8767104a)))) (q (q (q (w 0x2660b383251772 0x20c02b8281149d 0x3c42538535022e 0x15e50b806d133e) (w 0x26c09a84710615 0x2cb448081bd01d6 0x7f415c8a4f0072 0x59c02b8325003a)) (q (w 0x1b600f88db142e 0x388425383e51201 0x293c35682b9064a 0x59c51d8a4d07da) (w 0x7c03688db142e 0x1b407c899e80db 0x20e02b801d082e 0x293c7108a531201))) (q (q (w 0x92c57087df0b22 0x7403685d7144a 0x15c50b88db064a 0xc2a036c01f0106) (w 0x26c601847108e6 0x293c01c89011396 0x236c00f8325003a 0x267c0788057142e)) (q (w 0x2c600e81fd00da 0x289411c841b1195 0x5fc04d84710ab2 0x24043e587d7104a) (w 0xe444688871116 0x27d400e8d5716ce 0x15c46d8167064a 0x1b44cf80f10106))))))) (q (q (q (q (q (q (w 0x29343568a17003e 0xcdc12240398162 0x32c1d98d011a36 0x2643ef87a50192) (w 0x2f4512843b125a 0x272c04d89010a2e 0x28ec4ed8d571c42 0x59c19289f5003a)) (q (w 0x3c4041805711b6 0x2c4526806d133e 0xe45278a17003e 0x7e0bb8274803b) (w 0x844cf4039803a 0xe601c89b88043 0x15e03382890539 0x58a033ce570039))) (q (q (w 0x1edc3c98d5102d6 0x1b5c19f87b50f5e 0xdcc0338a4d0d5a 0xae404b808500ae) (w 0x355c09e8133133e 0x7408f8a3b13b6 0x285c4fa84910b66 0x28c45238a4f0c62)) (q (w 0x8202bc0391372 0xe402b890104ce 0x293c5238a171462 0x15e0b68e7e8043) (w 0x14a409b406d803a 0x1b4480408382c2 0x355c52780210106 0x285c52384911462)))) (q (q (q (w 0x2c2c512402193ea 0x29341eb8201058e 0x5dc5188df9094e 0xe400e8133133e) (w 0x2160108a471372 0x267c68d80bd1395 0x395c52680910416 0x584518801d023e)) (q (w 0x8404bce211202 0x7fa010ca17010a 0x71472b8a4d16d2 0xae45188133133e) (w 0x26e400e8133133e 0x20413d40398072 0xf5c05e80e5058e 0xa640bb84a71936))) (q (q (w 0x744dc8039149e 0x5b407583d68073 0x129c5268eaf1202 0xe4527801d1cae) (w 0x285c0108039012e 0x7141b383d28043 0x14a426740398d82 0x2b5408b80de8103)) (q (w 0x25e2268a4e810b 0x3440cd811712e1 0x2e1451282ed006e 0xdec294889b1516) (w 0x25c25386bd14d6 0x129c02b8a4d1202 0x4cc4cf82b91cae 0x8400e8d571372))))) (q (q (q (q (w 0x25a02bca47142e 0x395c2538a4d1d5e 0x7402b806d1202 0x25c202bca170042) (w 0x1cfc71a8c9b131a 0x34a204bc4a70c86 0x226c5c282ed01a2 0x293c535837b0d7a)) (q (w 0x267c25380970572 0x26e40338a4d0266 0x15c50b8021003a 0x2d2033c06d1202) (w 0x3abc52780979c6a 0x395c253809b149a 0x15c036890100ce 0x76010801d142e))) (q (q (w 0x157a010cb7d11e1 0x7a41fc80d1078e 0x18c425383690962 0x1ae42098da480af) (w 0x19e30388190c62 0x34dc47c80eb0211 0x421a8a3511aa 0x202036c1010382)) (q (w 0x2aec150408186f6 0x300c08583f902aa 0x20fc44b81f28133 0xfe4075855f11d6) (w 0x18c402e8e411642 0x23ac0638b428163 0x2c428b809901d6 0x18c402e89af1312)))) (q (q (q (w 0x60c02b88d28163 0x2c8428b8098816f 0x20c05b88e88133 0x26407580f10162) (w 0x3ac34389048133 0xae4360810901a2 0x237c08081c11346 0x1744de894315ba)) (q (w 0x792058c01d094e 0x2fcc4b7825b0c52 0x45c0a48c0703a2 0x14d44e583c91806) (w 0x129c56e80f10282 0x2b74058806c816f 0x262058c01d094e 0x59c59940998922))) (q (q (w 0x26dc46c82b906d2 0x2c435c8099133a 0x129c56e806d016e 0x70410e80011aae) (w 0x1b442d3805d0202 0x36dc086406d803a 0x18c41b4818303c2 0x1740368d928133)) (q (w 0x15c4c9406d803a 0x283c08081c1016e 0x8745068a150002 0x286402e89ad1436) (w 0x286c2d986af00ce 0x1b45078a15141a 0x7410e80011aae 0x28c225878a80af)))))) (q (q (q (q (q (w 0x359411480191156 0x1fd442d88890846 0xfe441a86fb0c6a 0x12b46b982a71152) (w 0xfa40ba845f14ca 0x12dc689810d016a 0x26cc4dd86af0c0e 0x386c02e89af1362)) (q (w 0x1bd408081c1043a 0x169c2538b1d0002 0x38f200cc4910da2 0x3c43f3899706ce) (w 0x58437c8109111a 0x287447c83270c0e 0x52a033c0011466 0x1ab40b080911276))) (q (q (w 0x386c5138a1f11ee 0xd9c6bb840680db 0xe7468b89030516 0x4341f4811f02ea) (w 0x34425a84b71a26 0xae4360806d0212 0x19c36885a7094e 0xe72051c21d0382)) (q (w 0x8744d089951b62 0x129c04340b1894e 0x19c05180b0810f 0x4040e0821d0032) (w 0x388458e80010dea 0x47c6894019810e 0x26dc47f899d0122 0x21c00c8a2f1492)))) (q (q (q (w 0x437a84a71c42 0xe7200ccb1d00ba 0x283450c806784be 0x645078a15135a) (w 0x46ab8057163a 0x6600e821d00ba 0x3aa439b84870805 0x72c294808302c2)) (q (w 0x3dc34e80990fba 0x15e2d484bd06d2 0x22b40b881750041 0x263c07883c900b2) (w 0x7044fc89e900ae 0x1744d489ef0202 0x27cc10e89eb0b52 0x27da010c00113da))) (q (q (w 0x27ac0108b1d00ce 0x644f689f31352 0x1740008d57043a 0x57c13c4019803a) (w 0x2b5458581d10043 0x1b3c368874b083e 0x40402e8001094e 0x45c64d801680af)) (q (w 0x7402b8018802f 0x166192859080af 0x1c4c27a8c9b06ad 0x20e25380679616) (w 0x2c744dd8201135e 0x17400089b10202 0x26404389888133 0xd5c27a409980ba))))) (q (q (q (q (w 0x383c0338a1c8147 0x2c625380011466 0x2de47a815d1431 0x240c707808300d9) (w 0x2c405b8e21086e 0x31d40808b1d1c42 0x2652036c0990002 0x21c4d08e0f00ce)) (q (w 0x1b458e8101094e 0x58401c40678132 0xe471088fe8073 0x1fc127406d945e) (w 0x1b4524407f8002 0x26dc0008a15163a 0x19c03f899d00ba 0x6400e8d5700ae))) (q (q (w 0x2e6c1a488f080af 0x3c402f89e9002a 0x31d44fc807b131e 0x26a4143800113da) (w 0x27da02fc9f300ba 0xc3410f8735064e 0x2a1c00886990fba 0x10dc4788d5901d6)) (q (w 0x27cc00089ed18ea 0x263c386805d1352 0x15c02f89e900fe 0x33a008c01d0032) (w 0x357a00cc52902c2 0x1742538b211936 0x1044d7405781d6 0x20bc3a9883f0bc6)))) (q (q (q (w 0x1f3c3e98ce515c2 0xdec5b482eb1376 0x26c435c82b9038a 0x345451e40418002) (w 0x272c08b800b12de 0x3c400084a70a6a 0x1044c4805f9cc6 0x26f40ee805711d6)) (q (w 0x5c0f6404180ba 0x9840758001094e 0x3b43458b40802f 0x134c26a851707f2) (w 0x28ca02bc1c50572 0x282033c9970272 0xc1c48189f702c2 0x23a475789a080db))) (q (q (w 0x2412033c06700da 0x28d452889a30072 0x46e1805f00ce 0x5c0ee80410cb6) (w 0x129c0168b20802f 0x15a016c01701d6 0x92c5068b0b1702 0x264c3f587cf15c2)) (q (w 0x17c2dd836f00ea 0x27a450788f5135a 0x17400084a71436 0x352400b802d03ba) (w 0x466ab801d0022 0xee200bc5610431 0x44453401d8ed2 0x1d6c10a871a805b))))))))) (q (q (q (q (q (q (q (q (w 0x32402486df1512 0x4bc3ee819f033a 0x3c1c05c8ac3018a 0xae40b3832500b2) (w 0x1aa01cc6af06d2 0x2a401d87510eda 0x15640648b650252 0x2b843bc882505aa)) (q (w 0x1f7c3f187e5033e 0xa2c24b83b915c6 0xee19286af0572 0xc9c1dc8a9d01a9) (w 0x1b6425084e88083 0x1ee42468ca70226 0x340421c855906d6 0x222c3f3882514ae))) (q (q (w 0x46449d888d1102 0x136c45640578a06 0x216202fc8af1162 0xbfc0fb81bd0882) (w 0x263c36880e90b4e 0x17c629835d06d2 0x34dc29088f102e2 0x26a44fc8631064a)) (q (w 0x55426d89ed13e6 0xc40288f1500ba 0x19e01680010022 0x1ca2035c0110229) (w 0x59c192836918a6 0x34dc00880310a42 0x1b4591898e80db 0x27cc4fc8d3711e2)))) (q (q (q (w 0x174782806b13da 0x400880311e2a 0x19e0338051005a 0x18a036c02d163a) (w 0x2eba031c0e90302 0xb24165800f1b9a 0x31fc1cd80e90d36 0x15741f18864801f)) (q (w 0x1b444f58af50b4e 0x245c08c821d1102 0x9241ae83650aa2 0x130c28c851f1036) (w 0x26fc28b84bf0982 0x1ab400089ed0d7e 0x23340b382b90a06 0x22b203fc05d1352))) (q (q (w 0x8744f5803b007a 0x1744d48167137e 0x32c53489828077 0x43c1e987dd0192) (w 0x1fc01d81c5195a 0x59c02d893b11e2 0x19c15c805d1352 0x27b435f89ef137e)) (q (w 0x444f3802d0002 0x233428183330d5a 0x1ac4f9806d13ee 0x148c00788f08077) (w 0x15a007c0010a2e 0x18c10e88f10ed6 0x27cc35689ef137e 0x3c02e89a902ce))))) (q (q (q (q (w 0xf6016801113ce 0x156436c83db0235 0x2bd453688250dee 0x18343ee87df0fca) (w 0x17fc65680c90196 0x1b442d3803d021e 0x1744d48167001e 0xccc281803b131e)) (q (w 0x27dc46686bf0d5a 0x27bc4f689f313ce 0xb4000801100d6 0x3e028806d00ce) (w 0x26da01dc05d1379 0x8744f5403d80ba 0x16e78289ac80af 0x44016822f00ba))) (q (q (w 0x19e00081e680c7 0x17c0fb82d90dcd 0x5d431885a711e2 0x4344fc86d102da) (w 0x19c76581c1163a 0x144016800f045e 0x8bc26d80630022 0x17e0088051005a)) (q (w 0x19e0b680e1020d 0x8bc028805f1795 0x2c8a02fc011005a 0x40d9406b82da) (w 0x1fe028802d00db 0x1ae4c7806b11e1 0xa1c007807b002a 0x18c02f807f00a2)))) (q (q (q (w 0x56008802d045e 0x14444fc873508a9 0x136c016800f002a 0x44028802d045e) (w 0x2edc5df82e2802b 0x14400a8bca80bf 0x56008802d045e 0x1b4404a87c3083d)) (q (w 0x54516407b8002 0x56008802d045e 0x1fe1cf8a910889 0x26a2033c06711e1) (w 0x934456408380ba 0x16a4303845b0166 0x2441938057131e 0x1744f680671352))) (q (q (w 0x47c016800109b6 0x14400a8031001e 0x17478240578022 0x2e1406e8d0280cf) (w 0x102043c0d5111a 0x1ac49d805f032e 0x148c2a684c30aa6 0x1afc1438e1b0d5a)) (q (w 0x13fc4b0405f89b6 0xf4c020835f06ca 0x1042aa80868083 0x89c0df8b51032e) (w 0x1ab415c81c50006 0xe35f8287064e 0x156427c807b0969 0x27c65687e5104a)))))) (q (q (q (q (q (w 0x263c035845b02c2 0x6c22f805f0006 0x66c26d89eb006e 0xc9c707807f00da) (w 0x463a80630752 0xc470d802d001e 0x15c0088051002a 0x1444b980308007)) (q (w 0x23aa001c0030022 0x277c389400f80ba 0x1b442f189ea802b 0xc0ee802c806f) (w 0x354c0148ad28083 0x2c3c44387d713b2 0x21143ab87ef16ce 0x224c1358df106c6))) (q (q (w 0x27da014c8c9011e 0xc400184db1b86 0xa202bc02d0022 0x6642ae85af17c2) (w 0x1b5c19381b7006e 0x148435d80570d5a 0xc01684db011a 0x10400880311c36)) (q (w 0xc6a4805100c6 0x13840284003805a 0xa60e982f88023 0xb64c880451345) (w 0xde52880451411 0x10647980451209 0x15e4fd80451435 0x54c48585090509)))) (q (q (q (w 0x105c43985610c36 0x1aa406d8e5e80bb 0x9a02fc3230006 0x4940df8b5102de) (w 0xc35483691cca 0x21cc30a4063864e 0x1b6270800280d7 0x1ee514804513f9)) (q (w 0x1fe50280451495 0x21e4f3804513f1 0x23e46f8045119d 0x2ef2048c4ff1c09) (w 0x25640e8bb71a1a 0x2d6c0b78005042d 0x1f9c5c2818d00be 0x1814103888d1102))) (q (q (w 0xb4c16a8191002e 0x1aa41b4832707ba 0xae42b28e1b0006 0x22c0a740058dae) (w 0xae43e58e1b0552 0x21ec5c2836902de 0x5e00186a90d92 0x26600180eb0239)) (q (w 0x42204fcc0f0005 0x15c40a180f1041e 0x144001809f094e 0x2a65b880028143) (w 0xc35b817900a1 0x2de27080868163 0xc02880b98152 0xb4c01382d48177))))) (q (q (q (q (w 0x312013c0030d52 0x23340b3803914ea 0x27dc4f589ef1cae 0x14470d84e1181e) (w 0x2ec1b480030d6e 0x154c3d840398142 0x13844f589670ace 0x9541ee82d30d92)) (q (w 0x386c3548039064e 0x1adc15c858100a2 0x28405d83690006 0x25ac13889f68073) (w 0x303c4f784a7000a 0xe42b0841109c2 0x284001858100a2 0x29a404540058176))) (q (q (w 0x2cb41de87dd0092 0xc9469b8059018a 0xae470d86a902ce 0xe61b480030d6e) (w 0x16001800504d1 0x1384607801f1199 0x14028801f8006 0x2a2436582328093)) (q (w 0x241c44084e1181e 0x2ec00180510092 0x77c0014059800a 0xbc01a82108117) (w 0x27dc02e8bdf002a 0xaac045823f09c2 0x1640288003082e 0x5ec5cd4015800a)))) (q (q (q (w 0x18040688af90102 0x13e40e88b05022e 0x23c44f984b7096a 0x1b2c02584e113ee) (w 0x14400a808b094e 0x16400180a90176 0x284024811f000a 0xc0228d7a800b)) (q (w 0x5600184bd00ae 0x240c46e816d07ad 0x34425e8017094e 0x1b2443d8b851cca) (w 0x22c02285d30d52 0xbe05d8003000a 0x263a01ac0f50005 0x21ec3e58b8500c6))) (q (q (w 0x594270887114da 0x1b244378a89006a 0x1402285d30d52 0xc04584bd0176) (w 0xbc72b88cc8093 0x12f400b804909c2 0x1142e980bb006a 0xbe0458003000a)) (q (w 0x1c2411b861b11a5 0x111c1dd89f71cae 0xa34247855909f2 0x302c3d7802b0f7e) (w 0x7cc06982590342 0x2c412984070a52 0xc5c017813d00d2 0x34401383a7062a))))))) (q (q (q (q (q (q (w 0x17c732816f194a 0x386c15c8369002e 0x1e445c287e710ee 0x21e4412887b0f96) (w 0x2a2401a816509c2 0x174c35486c910de 0x12f405d8005008a 0x263c02480030116)) (q (w 0xae028800309c2 0x1400180a515b5 0xbe00185b70116 0xba024cd2b1465) (w 0x12404584bd0072 0x22c25e80050072 0xaa017c0510056 0xbc00280031406))) (q (q (w 0xc0028ef2805f 0x9a017c02b005e 0x160c02a8c771062 0xda415c83270396) (w 0x12f4151803904de 0x1404580450ba6 0x144017802b0006 0xac00180051406)) (q (w 0xac00280031de6 0x114002802b1dea 0x7b2013c0030116 0x174c1bd82ed01a2) (w 0x8fc15c8005008a 0x23c2015c0030116 0x1b2c015802f8022 0x1aa4364887b170a)))) (q (q (q (w 0x1404580450ba6 0x261a015c003004e 0x14001802b0602 0x73c167402b804e) (w 0x129c365833311e2 0xac36b84e1003e 0x7e00180270116 0x14400f80b90005)) (q (w 0x42200fc0030286 0x7c078800501c6 0x399415e40058116 0x5c44e8798803f) (w 0x21ec3f380450e2a 0x1435486c9094e 0x41c15e8003097a 0x2bc42538b21022e))) (q (q (w 0x7a00bc003008a 0x21ec5c2801701a2 0x1aa40228af10d92 0x12f405b80350006) (w 0x1d415a40178006 0x264c02b89ad06d2 0x2bc4364887b097a 0xc00286a9008a)) (q (w 0x11c40574017802e 0x272c00180450f32 0x5c07884a7022e 0x1b7c18e8110802f) (w 0xbb411180d314e2 0x386c15c837b0276 0x1b2443d8b8510e2 0xc00286a90d62))))) (q (q (q (q (w 0x129c6b88c32803f 0x9e07780050006 0x4e4015c0a51199 0x27a4043898f0072) (w 0x16e42e585cf097a 0xd600b80050006 0x21c69b8eaf0055 0x23c44f48003097a)) (q (w 0x5c00280030b9e 0x11c4060801a8057 0x30cc48888730056 0xc002801718fa) (w 0x173c4d4803501e2 0x5e0028003002e 0x283c4c9818f11e9 0xae002800300ae))) (q (q (w 0x23da00fc01f11a9 0x143f583e106f6 0x21c4417887b170a 0x25201ac86f15ea) (w 0x21bc57a887b170a 0xc00286a90d92 0x24c0f640398c62 0x145db803501a2)) (q (w 0x21ec5c28003008a 0xd600b8745030e 0xd447c8a2b003d 0x1aa436484a715ba) (w 0x21ec5c281af0006 0x1aa40228af10d92 0xa01ac003000a 0x3ac25382b11882)))) (q (q (q (w 0x1d8201ac0350093 0x4ec00483770326 0x395c04780490082 0x290c51a80370fd6) (w 0x2e1425e8e1b006a 0x2bc4364887b0f96 0xc00286a9008a 0x29ac01740358572)) (q (w 0x1aa4364886f1512 0x2e1425e802b0006 0x11457886c910f6 0xd4017c0030d52) (w 0xf3c21d83c0806f 0x14fc29c80910036 0xd741b981510f72 0x1fac1f0842d0b16))) (q (q (w 0x20bc70d86a9038a 0x21bc5448af510e2 0xe143e58003044e 0x1b5c43d8b85000a) (w 0x9cc00b817301d6 0x13e41e740498006 0x3b4c21d84b30782 0x14fc29c833b141a)) (q (w 0xf841ae837302a2 0x21c441786a90fd6 0xc113886f15ea 0x2e1400283850f96) (w 0x5c0b980eb10f6 0x283c025c049094e 0xd401b865b0092 0x1aa40228af10d92)))))) (q (q (q (q (q (w 0x14e448d40378006 0x5c0b981510a7e 0x104068835d00f6 0x245db87eb07c2) (w 0x89c01b8a43146a 0x1f2c5c284bd006a 0x2bd4438882f10f6 0x11457886c910de)) (q (w 0x2600180050d52 0x2e143f580391755 0x1435486c910f6 0x7c47c40358006) (w 0xac2228e57006a 0x21ec5c284bd035e 0x2bc4364887710be 0xc00286a9008a))) (q (q (w 0x14e42cb401f8012 0x288c52481510a7e 0x1fac1f0803906ba 0x21c4417887b170a) (w 0x1aa4364886f15ea 0x5cc0758003000a 0x2bc400f8273002e 0x260048003008a)) (q (w 0xe4025401f805e 0xae00186a90d92 0x27b4017c0110005 0x2bc4004801f0056) (w 0x2600a8003008a 0x26004802f131d 0x22f200ac2bd0005 0x240c47b8e57013a)))) (q (q (q (w 0x1c4c1bd8b0b11f6 0x386c06880e50742 0x21ec5c280170752 0xc00286a90d92) (w 0xc0228dd4803f 0x66411188bc8057 0x111448188f71cae 0x196c1bd81c31616)) (q (w 0x7c1d082f10e26 0x386c01580d101ca 0x21dc42f887b170a 0x1aa40228af10d92) (w 0x129c2b88003000a 0x45c05740098012 0x2400fc0eb08e2 0xc0228d7b094e))) (q (q (w 0x29ac03688f08013 0x244378a891af6 0x1aa40228af10d92 0x26253801f0006) (w 0x12f402b80990055 0x2bc4364887b170a 0x2400186a9008a 0x54004c4a7003e)) (q (w 0x375a004c0091326 0x38940018009008a 0x2600480f1002e 0x1c4c0dc800d1da5) (w 0x15842d380271616 0x30cc63e891110e6 0x27c00280030012 0x201c724400380a2))))) (q (q (q (q (w 0x1600181ad0802 0xefa004c5170565 0xfe427888f10a52 0x27b41b481c50d06) (w 0x8f456a81d1131e 0x1384001804515e2 0x11404680159866 0x1f4035800501ea)) (q (w 0xc11e8ad50a12 0x129c0968020800b 0x14200bc0031616 0x18043894005800a) (w 0x35ea00fc571080a 0x1f41348045002a 0x18c41f540158006 0x264c50d8a15141e))) (q (q (w 0x1f40028015135a 0x2b540e8801f002e 0x1142538b0b047a 0x3c443f40058006) (w 0xc0228005002b 0xc11886ce800b 0x744002826d0043 0x8f42538ad51616)) (q (w 0x9e0ef80058006 0x285a015c21d13e9 0xae015821d09b6 0xbe26d8dc313e9) (w 0x136c4f98b8713d9 0xc0ca40358a42 0x401a8f0b006f 0xae015802f1e12)))) (q (q (q (w 0xa5c49c81a705c9 0xac45386cf163a 0x16c02880030062 0x8f400280270062) (w 0x27ca002c00300fa 0x13ac7344027838e 0x2c2c152801b0e26 0xc0d6801715aa)) (q (w 0x5e78480470c5a 0x23342b0896b01bd 0x129c2d385cf1866 0x2bfc590401b95aa) (w 0x6c38285170a52 0x2c2c36b86a5121e 0x129c042401b800a 0xcb40b3895e8057))) (q (q (w 0xbc01588da805f 0x2c2c163809b1462 0x6c00284a71746 0x2ac517401b86d2) (w 0x146c18d81b10566 0x8841e784810a2e 0x1a9463e86c90e0a 0xda435e82e7017e)) (q (w 0x142538ba31616 0xd631888008057 0x6c400f8cbd1a29 0x291c2e680351462) (w 0x2c2c00d802b13ea 0x1c342538ad50c5a 0x5c02180050dae 0x6c07a89b88037)))))))) (q (q (q (q (w 0x145c1598a0e8037 0x1af461987050d92 0x3b4a015c6a506d2 0x15c4389800d003e) (w 0x365858bdf094e 0x14006802b142d 0x26b400d801713f6 0x1f2006cf090036)) (q (w 0x1f400640178006 0x2dc02b400d8006 0x14400684dd0037 0x2f416384d28057) (w 0xc4253862d1616 0x340158a4f1e12 0x215c62688e6801b 0x44001898f00fa))) (q (q (w 0x5600180148057 0x229a015c00d0055 0x344cf88b9002a 0x95a006c0030056) (w 0x28c389402b8a52 0x275201ac1010c5a 0xdec007801301e6 0x436b863108ca)) (q (w 0x71404185bb094e 0xf401a803b086a 0x2c2c00282251cc6 0x3e001800d043a) (w 0x364a009ce630019 0x2c2c00286ef006a 0x34731800f0752 0x3e00686c50062)))) (q (q (q (w 0x1ca201ac21d0019 0x71426d8cc31b6e 0xa6c000811f0366 0xe6717889b170a) (w 0x136c4668503005d 0x235463c8590805f 0x226c3f38039005e 0xbe00086ef1c5e)) (q (w 0x8c0d180610245 0x1e9c42782e303f6 0x743ee87e114d2 0x22b45cd81691266) (w 0x11241f788f107a2 0x7144f982870da2 0x136c001800118ea 0x3c05f80050aca))) (w 0x1440098035001a 0x3c006800103ce 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,53),(2,125906295726135),(3,2089056),(4,7647000773181431812099627150663721),(6,2031845),(7,15369420886),(8,991305),(10,17047412919),(11,193),(12,2576145825548438628951577661349919),(13,8456708182),(15,1040449725517127812),(16,16980582615),(18,100614239846440),(19,1139547602439176232),(20,855784546461147176),(21,314473646569853322311669907487),(22,819724409534857270),(23,616532527571015056800421961769),(24,14362280022),(27,16711983287),(31,14765039668),(33,14362091606),(34,17114521721),(35,1753174),(38,1148556460156444828),(40,96),(41,70126183859667699789512744),(45,12885614656),(50,864778000343941160),(51,136895707930688),(55,1553800149451784236),(56,9195020328),(57,128102298976296),(59,9195003944),(60,140204444622888),(61,1026889992394014806),(62,1581108),(63,1080933187922559062),(67,69277353427016),(68,9150553449942234685560),(70,139654150996065),(75,9408879934464549601437),(83,314474553190408538990240333853),(86,69520577152638178315796614),(89,15385147569556574478396),(90,125358420115613),(94,9408956492909435781240),(95,1491011),(99,864778000343506977),(108,314470925933374897526504087590),(111,14832746653),(126,103363018915880),(127,626470506219318860588716105780),(129,86321730297989),(138,117655798030409),(139,118211594543254),(147,38387896287281850947977286),(159,26125523834744543262775689672621798926481331822614),(171,136901479661620),(194,5192910949640875522083311016607930),(196,14765301894),(197,314473646385435442613838282814),(210,95118829191208),(213,90718635196456),(217,126450683093079),(218,80274080735364),(219,16710942792),(221,1026915284114505769),(230,1139511322648936488),(232,16980353230),(233,100617059360808),(234,96218475716648),(235,127005338427432),(236,100616522227752),(237,127005875298344),(238,16712081448),(239,1753209),(241,2292174755704676234238833057022001),(245,279805581116707001826910928918),(246,126458266828934),(247,257513593465923039463133675537),(249,14093884489946423025695),(250,547207885371119329798991085599),(251,111225344864159682557124625),(252,57733181580107307199561768),(254,9408979024653212901496),(257,12483674284),(262,1044926384022028328),(264,1044931881580167208),(265,103366643712052),(274,100059853537332),(277,1139542662422175796),(278,140200551833772),(279,16711860310),(280,141304224473140),(285,1153060604707446836),(286,16912449588),(291,132503634845841),(295,1121528264047493161),(296,136905305653289),(306,1148554258850709534),(308,12885893184),(315,139100905914420),(318,97868213100596),(319,105015642783903),(327,1148557009911996468),(329,12282224692),(330,1148536114761793588),(331,17047003262),(338,11007057972),(339,126035128889807458127282244),(343,16107118704),(349,15302582431),(353,12282388532),(354,12550823988),(367,12617924660),(368,11946721332),(370,12617809972),(372,1396149973036613654),(391,38388007003775089754226729),(393,623979815286680679502962737308),(410,1135012671898640540),(416,139100906020916),(418,711654509541597217),(419,12281454625),(425,12282159236),(438,11806488200064071442464),(442,10671546500),(447,136904097587406),(453,13208377720165559361615),(472,12617965620),(481,77078319285472674836906174),(482,97864924012605),(488,1302673),(492,1117020816129425449),(507,53801811167832815182774324),(515,11806353092075787255839),(563,963875879883710528),(627,118210117550132),(674,373893557574219460328368259104),(687,13208440776058035019846),(689,15436906723),(696,127008023134343),(744,1022576255735541137062188507191),(790,1761485),(811,1080995317645164718),(835,292173496529775496914805170198),(858,139652339015799),(888,103366375276596),(894,1148555906574942260),(898,4686036011203080994878),(899,77078319195395184261693596),(905,9798992004),(940,1157564205609812020),(949,1080989263283986504),(958,12282265652),(968,3547423),(970,11946795060),(1011,3547457),(1027,15235055668),(1042,3514721),(1045,108314512900148),(1047,3416421),(1049,14093983877),(1054,3449191),(1062,111225344864159682825822285),(1071,3481969),(1076,100615448461398),(1086,17047625854),(1089,137454121574547),(1096,633902378470167539337678536756),(1131,13208422760010325221414),(1156,128107199037492),(1159,37783433390982034291671069),(1180,14161313844),(1186,9195003956),(1187,1867923),(1211,113945095885355379990126633),(1213,11843354688055209811990),(1229,1693419987324936247),(1234,122060489285782),(1255,12282380423),(1324,14093884498194169839678),(1328,1148522920622260345),(1330,1148536116574019782),(1334,3416445),(1348,3383679),(1349,314474553079768622890031177759),(1354,1139547059999326328),(1356,38388007003775639509983263),(1359,1157562001888608320),(1363,314474552489432272435614580767),(1365,136353803935830),(1376,14093884496543291547703),(1386,1802455),(1390,16980263069),(1398,3449209),(1402,3383655),(1421,14429528197),(1422,17114833145),(1426,138553297854620),(1463,15302287492),(1464,991319),(1468,1144014365272825887),(1474,3547447),(1477,107598936367221066481573956),(1485,79172421296209),(1519,1761476),(1543,14362288225),(1550,1693419988264484965),(1579,963870386419851397),(1597,1134992872836702269),(1601,11806488200064943783967),(1608,819741998432395327),(1622,11806425149670160670752),(1625,1117018059497611305),(1642,14020097521898996146236),(1656,107598678076773038438522948),(1663,108312969494662),(1670,118203875909655),(1673,138553096552604),(1674,1144036915731349662),(1689,8781690634858913194150),(1694,15302541444),(1700,17114800369),(1714,111225787599528250737033264),(1722,108202698242201285109932073),(1737,1144052860529279168),(1753,17114800321),(1761,16980582641),(1768,14093884491596093440062),(1770,139652406427798),(1796,107598678099293235598630948),(1802,111225861386506744799698991),(1808,17114521759),(1818,1148544913002610895),(1824,14899929286),(1835,16980304029),(1854,126456051982423),(1867,15302582404),(1906,139646433435735),(1912,8486529200182671515712),(1915,8855464081656862548032),(1918,124826276857168574034927678),(1922,105559626539072),(1924,2031703),(1925,100062068400182),(1931,125351037247575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742598 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1440028f0b001d 0x14033800e800b 0x3401b8051001a 0x1c4c03b8052800b) (w 0x9dc1098202801b 0x844106823b03aa 0x9da007c00300e2 0x1dc07e820d03ae)) (q (w 0xa940078713001a 0x24382400d8006 0x261b485b90d92 0xbaa007c16903dd) (w 0x4e34788d70e22 0x76001807d1355 0xb7a011c00305c1 0xc17240358006))) (q (q (w 0xe600182c2806f 0xd0201dc0030589 0xc378403d8006 0x12600187588083) (w 0xec2025c0030ef9 0xc3ca40538006 0x15e001827680ab 0x1bf202cc003100d)) (q (w 0xc13e405d8006 0x186001882a80bf 0xa3a031c0031121 0xc11540678006) (w 0x1ae001890880d3 0xfda036c0030525 0xc11e40718006 0x1f6001893880eb)))) (q (q (q (w 0x139a040c0031289 0xc01f40838006 0x21600180fe807f 0xa52045c0030355) (w 0xc0d2408f8006 0x24e00181568123 0x3f2039c00300e5 0xc0e640958006)) (q (w 0x9600180248133 0x8c204dc0030449 0x40c0da40038006 0x34344bb409d820a) (w 0x4c544871905d2 0x2bd443d8b85038a 0x2c0f6401390de 0x2e00284a71a7a))) (q (q (w 0x5f432684990309 0x15c01e86ff0e02 0x34f40408095021a 0x1456a81d1094e) (w 0x43424c817c813f 0xf640418081010a 0x27c00580ef1a7a 0x142538ad503a2)) (q (w 0x1ac435e899e8017 0x28ec03784e2810b 0x226c3f3836d061e 0xac52c832b0636) (w 0x1c340b08b790a52 0x22037c6d7010a 0x23dc47489010d56 0x35d2004c005010a))))) (q (q (q (q (w 0x20f4553855d0832 0x16ec44a899f144a 0x14a40378a59061e 0x1c34004816116f2) (w 0x3072004c005010a 0x23ac778837b0026 0x2144d7809b1372 0x2a62004c009000a)) (q (w 0x28c447c85c50a52 0x140048a1d132e 0x4e13489b88013 0xcb463d84e111b5) (w 0x432015c6d70056 0x20404a806f8262 0x1456a84a71a7a 0x22f435380a68137))) (q (q (w 0xac47b88e91202 0x1456a84f9010a 0x204037402b818e 0x242b8801f0106) (w 0x13e425380df0136 0xac009400995aa 0x5f2004c0750012 0x4342368677048e)) (q (w 0x204720803d0e02 0x191420280030106 0x7440058571003e 0x129c56a800915ba) (w 0x241578a468013 0xaea004c0510086 0x24021800b800a 0x1c3400a400980a2)))) (q (q (q (w 0x7e04580228027 0x2638680150011 0xbfc0e980570069 0x5601c809904fe) (w 0x2602880091555 0x263c47886871199 0x33fc18a8023056e 0x34407780e500c2)) (q (w 0x26c0058bdf00ca 0x1c346ea402b89c2 0x32444bd8406807b 0xf406888f1131e) (w 0xac1438cb30016 0x13840028009010a 0x75c3298d328057 0x16402b81d10bd6))) (q (q (w 0x33fc0308075001a 0x14a407780e51516 0x26c005890100ca 0x267c386865b0e9a) (w 0x2b5427c8bdf144a 0x224480400d800a 0x18b40068cb30032 0x14512899f094e)) (q (w 0x14455580090056 0x156432f8b8a801b 0x14a40f9837b0e32 0x144d788eb018e) (w 0x209403a8e570016 0x21e441782a71512 0x13e44d7887110de 0x145ef83e915aa)))))) (q (q (q (q (q (w 0x26b44c48085183a 0x26bc353865b1dee 0x344d580051372 0x4e009800d8012) (w 0x1d447988690029 0x32b466a8c83004a 0x1f9c1a38053062a 0x30744388a6d10f6)) (q (w 0x27f42de870d0d6a 0x4c4d58a07000a 0x2600b8009001a 0x3656a8b2506fd) (w 0x1aa009c0051d2d 0x2c6c368810d0262 0x2425384b50026 0x2b545928d148027))) (q (q (w 0x24386800d0016 0x8bc00480130042 0x3678480098012 0x3403a84db004d) (w 0x7746c940138012 0x4c377800d0e1a 0x5600289ea8027 0x1d426d8dc313e5)) (q (w 0xfa00cc00d0012 0x15401a81bb0dfe 0x1436780390096 0x6240fa88f08043) (w 0x12c4e783c500da 0x1aac017898f0072 0x2400284db13d6 0x3c1400c800d0026)))) (q (q (q (w 0x1b3a009c0170012 0x33c40c883e90092 0x27b477e882d1c12 0x23c200cc4db0002) (w 0x2334013c3d1027e 0x155c14189ef1736 0xe2c334884d098a 0x148431881270316)) (q (w 0x44f68e1509b6 0x1432d806909b6 0x225c3c8883d10be 0x19fc560889b112a) (w 0xb9c05f85210032 0x9c456401986d2 0x20f41c5855f098a 0x226c44a81f70f22))) (q (q (w 0x3bf46e881c910b2 0x2fc290863101b2 0x59c1b484db05ce 0x136c00088cd13da) (w 0x182c002865b00d2 0x16c00c85f50c12 0x136c00a81b70b52 0x1d40048013001a)) (q (w 0x263c0128092802b 0x84785401989b6 0x2400a80750032 0x1b3c0064009801a) (w 0x196c00486ef0e96 0x14400b870d0026 0x361288a468013 0x293a009c0171371))))) (q (q (q (q (w 0x240188a4703fa 0x66004801a802b 0x2f4351800300c5 0x293c253862d0dc6) (w 0x158c1d480190062 0x3c2400280090b02 0x2c0ef400380ea 0x6c00580308037)) (q (w 0xd404a8b6e8037 0x3c2400d4021800a 0x1c1c56a40038006 0x160400dc62d0136) (w 0x281c52780030dde 0xe78480090032 0x96389805d1105 0x9e01c83990051))) (q (q (w 0x8b404881f90081 0x76417e82f9009e 0xe400f805f004a 0x247724025804e) (w 0x137400c40278032 0xec189401980a2 0x17400f8a950786 0x8469e8e35017a)) (q (w 0x26c253862d15aa 0x145038a4f0016 0xc51883a90012 0x28d2005cf090032) (w 0x140048563004a 0x298404880228033 0x640ed82f9004e 0x2c01c80030752)))) (q (q (q (w 0x1dc0fc80948033 0xbe4116809106a6 0x293c51881db05fa 0xc00580390032) (w 0x2e0ee80038012 0x1b3c25a86ff0e95 0xea414b807d006e 0x2e00580090006)) (q (w 0xc200cc0730da1 0x2c7436280010036 0x1ccc59286568037 0x7e02e8335007e) (w 0x78a011c0051e2d 0x20b41da838b0ba2 0x1f7c41d84ff09f6 0x324405980710ada))) (q (q (w 0x263c4f789f30ed6 0x14355855d017e 0x127c03e819109b6 0x12f462b8d3d0d42) (w 0x9e00280011cfa 0xdd40a28147003d 0x9c011401f82da 0x55418a86d10b4e)) (q (w 0x458e801f00a2 0x6c02881b30752 0x8458e810d00ea 0xc00580790002) (w 0x6600180190212 0x158c1d480250015 0x1400c80030002 0x2e00b89bc8007))))))) (q (q (q (q (q (w 0x26a200cc0090006 0x11c26f80170006 0xc0098019008a 0x5c54f86ce802f) (w 0x119a00dc0090006 0xc4d689a90136 0x5c02689bc803f 0x7c23380090006)) (q (w 0x26b44d4801b0dde 0x36cc00c40038006 0x292a001c003002e 0x5e0048a1b011a) (w 0x21a00cc4dd13e9 0x7e4fa801b8012 0x6600f801900a1 0x5c00c8d4913e5))) (q (q (w 0x66004887c802f 0x3a00fc011002d 0x28c42e38367038a 0x28944cf8901116e) (w 0x1400180071a92 0xc42538096800f 0x146a480071e12 0x299471a80ac800f)) (q (w 0x2d4419803301de 0x2f7c4a3809d1a7a 0x5d47848031094e 0x1e00280071a92) (w 0x269434786850a89 0x2f4355832d121e 0x129c31680751a26 0xd9c26d8031002a)))) (q (q (q (w 0x267c48088db018e 0xea46a48051144a 0x142003c005000e 0x7c0038e21022a) (w 0x452003c019002e 0x14c1208051011e 0x5c00380110096 0x352400940078032)) (q (w 0x1c00c80170022 0x1403f800c800f 0x5c26d80090006 0x12a003c007142a) (w 0x2a006c009052e 0x137400d400b8012 0x9444fa400f80a2 0x196c0078003000a))) (q (q (w 0x450e400f800e 0xc65985c10b6a 0x445274015800a 0x289200bc009001e) (w 0x66004800500f6 0x7aa00dc045181d 0x45c1b38a3101a2 0xd140e889011c6a)) (q (w 0x129c72b8ad51c42 0xc03a801b140e 0x6c016899e8037 0x14400b84db0012) (w 0x196c128800f000e 0x5e0018005000e 0x445038055011d 0x14400dc4db0072))))) (q (q (w 0x3c03a800d00ce 0x266c5274017802e 0x992004c0091346 0x444cf8a07080e) (w 0x21743f38aed0012 0x5400c8d6510c6 0xc0288491050e 0x1c028801709b6)) (q (w 0x6c0064009801e 0x94400780510012 0x1400180070cb6 0x1145b8801c8013) (w 0x2600480130016 0x4003865b049d 0x180050012 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h74 h76 h92 h100 h106 h112 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742598 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,Z4127,Z1022,Z1022⟩,Z1785,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,Z1195,Z2011,(R u57 Z2916 57)⟩,⟨⟨(R u76 Z596 76),Z3978,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1393 u123 123),Z2344,Z3204⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4046,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1582,Z2594,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1064 85),Z4143,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u44 Z1836 44),Z2793⟩,⟨⟨Z353,Z3898,Z353,Z353⟩,Z1221,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨Z677,(R Z3994 u100 100),Z677,Z677⟩,Z1510,Z2388,Z3241⟩,⟨⟨Z906,Z4063,Z906,Z906⟩,Z1601,(R Z2644 u123 123),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1107 85),Z4159,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1908 37),Z2830⟩,⟨⟨(R u65 Z446 65),Z3942,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1251 57),(R u44 Z2175 44),(R u57 Z3014 57)⟩,⟨⟨Z748,Z4012,Z748,Z748⟩,Z1533,Z2427,Z3301⟩,⟨⟨Z943,(R Z4080 u100 100),Z943,Z943⟩,Z1642,Z2660,Z3563⟩⟩,⟨⟨⟨Z147,Z3830,Z147,Z147⟩,(R u21 Z1145 21),(R u37 Z1960 37),Z2863⟩,⟨⟨(R u76 Z539 76),Z3961,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u44 Z2240 44),(R u57 Z3124 57)⟩,⟨⟨Z787,Z4029,Z787,Z787⟩,Z1556,(R u121 Z2516 121),Z3328⟩,⟨⟨Z983,Z4100,Z983,Z983⟩,(R u101 (R u65 Z1692 65) 101),Z2682,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1036 u92 92),Z4131,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1810,Z2765⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,Z1201,Z2022,(R u57 Z2922 57)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z3982,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,Z1470,(R u106 Z2361 106),(R Z3209 u122 122)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4050,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1586,Z2616,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1069 85),Z4147,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1890 101),Z2802⟩,⟨⟨Z379,Z3903,Z379,Z379⟩,Z1225,(R u121 (R u106 Z2096 106) 121),(R u57 Z2950 57)⟩,⟨⟨Z689,(R Z4000 u112 112),Z689,Z689⟩,Z1514,Z2392,Z3257⟩,⟨⟨Z922,(R Z4067 u100 100),Z922,Z922⟩,Z1606,Z2648,Z3512⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1111 85),Z4163,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1915 37),Z2840⟩,⟨⟨Z465,Z3947,Z465,Z465⟩,(R u121 Z1274 121),Z2196,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z760,Z4016,Z760,Z760⟩,Z1540,(R Z2432 u112 112),(R Z3311 u112 112)⟩,⟨⟨Z954,(R Z4086 u112 112),Z954,Z954⟩,Z1652,Z2664,Z3569⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3839,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1159 85),(R u37 Z1974 37),(R Z2881 u64 64)⟩,⟨⟨(R u76 Z544 76),Z3965,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1362 u28 28),Z2299,(R u121 Z3143 121)⟩,⟨⟨Z797,Z4033,Z797,Z797⟩,Z1560,Z2560,Z3339⟩,⟨⟨Z988,(R (R Z4105 u100 100) u112 112),Z988,Z988⟩,Z1712,Z2691,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u92 92),(R Z4135 u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z1815 u100 100),Z2770⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1213,Z2028,(R u57 Z2926 57)⟩,⟨⟨Z621,Z3986,Z621,Z621⟩,(R u85 Z1487 85),(R u106 Z2374 106),Z3226⟩,⟨⟨Z883,Z4055,Z883,Z883⟩,Z1591,Z2620,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1078 21),Z4151,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1895 101),Z2811⟩,⟨⟨Z403,(R Z3909 u112 112),Z403,Z403⟩,Z1230,(R u106 Z2148 106),(R u57 Z3000 57)⟩,⟨⟨Z713,Z4004,Z713,Z713⟩,Z1518,Z2401,(R Z3262 u123 123)⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,(R (R Z1628 u28 28) u64 64),Z2652,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1131 21),Z4167,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1934 101),Z2850⟩,⟨⟨Z512,(R Z3952 u112 112),Z512,Z512⟩,(R Z1309 u28 28),(R (R Z2217 u108 108) u123 123),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z775,Z4020,Z775,Z775⟩,Z1544,(R u44 Z2440 44),Z3317⟩,⟨⟨Z962,Z4090,Z962,Z962⟩,Z1656,Z2668,Z3575⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3859,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1170 85),(R u101 Z1988 101),Z2903⟩,⟨⟨(R u76 Z548 76),(R Z3969 u100 100),(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1366 u28 28),(R u101 Z2313 101),Z3178⟩,⟨⟨(R u76 Z808 76),Z4037,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1565,Z2567,Z3372⟩,⟨⟨Z993,(R Z4109 u100 100),Z993,Z993⟩,(R u106 Z1755 106),(R Z2698 u100 100),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4139 u112 112),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u44 Z1823 44),Z2778⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,Z1217,Z2047,(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),Z3990,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1503,Z2383,(R Z3234 u64 64)⟩,⟨⟨Z898,Z4059,Z898,Z898⟩,Z1597,Z2630,Z3491⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R u21 Z1085 21),Z4155,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2815⟩,⟨⟨(R u1 Z408 1),Z3916,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z3010 57)⟩,⟨⟨(R Z720 u74 74),Z4008,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1527,Z2421,Z3294⟩,⟨⟨Z930,Z4076,Z930,Z930⟩,(R (R Z1632 u28 28) u64 64),Z2656,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R u101 Z1939 101),Z2856⟩,⟨⟨Z530,Z3957,Z530,Z530⟩,(R Z1314 u28 28),(R Z2222 u123 123),(R u57 Z3111 57)⟩,⟨⟨Z780,(R Z4025 u112 112),Z780,Z780⟩,Z1550,(R Z2459 u64 64),Z3323⟩,⟨⟨Z970,Z4096,Z970,Z970⟩,(R u37 (R u1 Z1666 1) 37),Z2675,Z3591⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3863,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1187,(R u101 Z1998 101),Z2910⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R (R Z1389 u92 92) u123 123),Z2329,(R Z3182 u64 64)⟩,⟨⟨Z817,Z4042,Z817,Z817⟩,Z1571,(R Z2588 u122 122),Z3395⟩,⟨⟨(R Z1013 u28 28),(R Z4113 u100 100),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1765,(R u37 (R u21 Z2719 21) 37),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,Z4128,Z1027,Z1027⟩,Z1787,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,Z1197,Z2016,(R u57 Z2918 57)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z3979,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,Z1447,Z2345,(R Z3205 u122 122)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4047,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1583,Z2601,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1065 85),Z4144,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1841,Z2794⟩,⟨⟨Z365,Z3899,Z365,Z365⟩,Z1222,(R u57 Z2080 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z678,Z3997,Z678,Z678⟩,Z1511,Z2389,Z3245⟩,⟨⟨Z908,Z4064,Z908,Z908⟩,Z1602,(R Z2645 u123 123),Z3508⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1108 85),Z4160,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1910 37),Z2837⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R u44 Z2177 44),(R u57 Z3015 57)⟩,⟨⟨Z749,Z4013,Z749,Z749⟩,Z1537,Z2428,Z3303⟩,⟨⟨Z944,Z4083,Z944,Z944⟩,Z1646,Z2661,Z3564⟩⟩,⟨⟨⟨Z151,Z3832,Z151,Z151⟩,Z1154,(R u37 Z1961 37),Z2866⟩,⟨⟨(R u76 Z541 76),Z3962,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1339 u74 74) u122 122),(R u44 (R (R Z2247 u12 12) u42 42) 44),(R u121 Z3132 121)⟩,⟨⟨Z791,Z4030,Z791,Z791⟩,Z1557,Z2537,Z3331⟩,⟨⟨Z984,Z4101,Z984,Z984⟩,(R u101 (R u65 Z1698 65) 101),Z2684,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u92 92),Z4132,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1811,Z2766⟩,⟨⟨Z305,Z3878,Z305,Z305⟩,Z1202,Z2023,(R u57 Z2923 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3983,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u85 Z1475 85),(R u106 Z2362 106),(R Z3210 u122 122)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4051,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1587,Z2617,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1073 85),Z4148,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1891 101),Z2803⟩,⟨⟨Z400,Z3905,Z400,Z400⟩,Z1226,(R u121 (R u106 Z2100 106) 121),(R u57 Z2951 57)⟩,⟨⟨Z694,Z4001,Z694,Z694⟩,Z1515,Z2394,(R Z3258 u123 123)⟩,⟨⟨Z923,Z4069,Z923,Z923⟩,Z1608,Z2649,Z3514⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1112 85),Z4164,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1931,Z2841⟩,⟨⟨Z476,Z3948,Z476,Z476⟩,(R u121 Z1277 121),Z2209,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z770,Z4017,Z770,Z770⟩,Z1541,(R Z2433 u112 112),(R Z3314 u112 112)⟩,⟨⟨Z956,Z4087,Z956,Z956⟩,(R Z1653 u92 92),Z2665,Z3570⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3841,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z545 76),Z3966,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1363 u28 28),(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨⟨(R Z798 u12 12),Z4034,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1561,Z2562,Z3341⟩,⟨⟨Z989,(R Z4106 u100 100),Z989,Z989⟩,Z1724,(R Z2694 u100 100),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3730,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1044 21),(R Z4136 u112 112),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1819,Z2771⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,Z1214,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,(R u85 Z1490 85),Z2375,Z3228⟩,⟨⟨Z894,(R Z4056 u112 112),Z894,Z894⟩,Z1592,Z2623,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1080 21),Z4152,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1896 101),Z2812⟩,⟨⟨Z404,Z3913,Z404,Z404⟩,Z1231,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3001 57)⟩,⟨⟨Z717,Z4005,Z717,Z717⟩,Z1519,Z2402,(R Z3263 u123 123)⟩,⟨⟨Z927,Z4073,Z927,Z927⟩,(R (R Z1629 u28 28) u64 64),Z2653,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1132 21),(R u101 Z1936 101),Z2851⟩,⟨⟨Z524,Z3953,Z524,Z524⟩,(R Z1310 u28 28),(R (R Z2219 u108 108) u123 123),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z776,Z4021,Z776,Z776⟩,Z1545,(R u44 Z2442 44),Z3318⟩,⟨⟨Z967,Z4092,Z967,Z967⟩,(R Z1657 u92 92),Z2672,Z3577⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),(R u101 Z1995 101),Z2906⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,Z1367,(R u101 Z2316 101),(R Z3179 u64 64)⟩,⟨⟨(R u76 Z809 76),(R Z4038 u100 100),(R u76 Z809 76),(R u76 Z809 76)⟩,Z1566,Z2570,Z3375⟩,⟨⟨(R Z1010 u28 28),(R Z4110 u100 100),(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u106 Z1756 106),Z2700,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1060 85),(R Z4140 u112 112),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u44 Z1829 44),Z2790⟩,⟨⟨Z344,Z3886,Z344,Z344⟩,Z1218,(R (R Z2058 u100 100) u112 112),(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),Z3991,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1504,Z2385,(R Z3235 u64 64)⟩,⟨⟨Z899,Z4060,Z899,Z899⟩,Z1598,Z2639,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3786,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1103 85),Z4156,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1905,Z2823⟩,⟨⟨(R u1 Z411 1),Z3917,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u57 Z3011 57)⟩,⟨⟨(R Z723 u74 74),Z4009,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1529,Z2424,Z3295⟩,⟨⟨Z932,Z4077,Z932,Z932⟩,Z1635,Z2657,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u101 Z1940 101),Z2859⟩,⟨⟨Z531,Z3958,Z531,Z531⟩,Z1319,(R u44 Z2228 44),(R u57 Z3112 57)⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,Z1551,Z2488,Z3325⟩,⟨⟨Z971,Z4097,Z971,Z971⟩,(R u37 (R u1 Z1672 1) 37),Z2677,Z3602⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3864,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1189,(R u101 Z1999 101),Z2911⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,(R (R Z1390 u92 92) u123 123),Z2332,Z3183⟩,⟨⟨(R u76 Z820 76),Z4043,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1572,(R Z2589 u122 122),Z3397⟩,⟨⟨(R Z1014 u28 28),(R Z4124 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1773,(R u37 (R u21 Z2720 21) 37),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1031,Z4129,Z1031,Z1031⟩,Z1808,Z2753⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,Z2017,(R u57 Z2919 57)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3980,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R u21 Z1449 21),Z2349,(R Z3206 u122 122)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4048,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1584,Z2607,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1066 85),Z4145,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z377,Z3900,Z377,Z377⟩,Z1223,(R u57 Z2083 57),(R u57 Z2947 57)⟩,⟨⟨Z684,Z3998,Z684,Z684⟩,Z1512,Z2390,Z3247⟩,⟨⟨Z920,Z4065,Z920,Z920⟩,Z1603,(R Z2646 u123 123),Z3509⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1109 85),Z4161,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1911 37),Z2838⟩,⟨⟨(R u65 Z450 65),Z3945,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R u44 Z2179 44),Z3052⟩,⟨⟨Z756,Z4014,Z756,Z756⟩,Z1538,(R Z2430 u112 112),Z3305⟩,⟨⟨Z945,Z4084,Z945,Z945⟩,Z1647,Z2662,Z3566⟩⟩,⟨⟨⟨Z157,Z3833,Z157,Z157⟩,(R u85 Z1156 85),(R u37 Z1970 37),Z2875⟩,⟨⟨(R u76 Z542 76),Z3963,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2276,(R u121 Z3137 121)⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,Z1558,Z2541,Z3335⟩,⟨⟨Z985,Z4102,Z985,Z985⟩,(R u101 (R u65 Z1703 65) 101),Z2686,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u92 92),(R Z4133 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R Z1813 u100 100),Z2767⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,Z1205,Z2025,(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z3984,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R u85 Z1481 85),(R u106 Z2372 106),Z3211⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4052,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1588,Z2618,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4149,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1892 101),Z2804⟩,⟨⟨Z401,(R Z3906 u100 100),Z401,Z401⟩,Z1227,(R u121 Z2102 121),(R u57 Z2953 57)⟩,⟨⟨Z701,Z4002,Z701,Z701⟩,Z1516,Z2398,(R Z3259 u123 123)⟩,⟨⟨Z924,(R Z4070 u112 112),Z924,Z924⟩,Z1614,Z2650,Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,Z4165,Z1129,Z1129⟩,(R u101 Z1932 101),Z2842⟩,⟨⟨(R Z480 u12 12),(R Z3949 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1282,Z2211,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z771,Z4018,Z771,Z771⟩,Z1542,(R u44 Z2436 44),(R Z3315 u112 112)⟩,⟨⟨Z957,Z4088,Z957,Z957⟩,(R Z1654 u92 92),Z2666,Z3572⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3854,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z546 76),Z3967,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1364 u28 28),(R u101 Z2310 101),Z3155⟩,⟨⟨(R u76 Z804 76),Z4035,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1562,Z2563,Z3351⟩,⟨⟨Z990,(R Z4107 u100 100),Z990,Z990⟩,Z1728,(R Z2696 u100 100),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1045 21),(R Z4137 u112 112),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u44 Z1820 44),Z2776⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,Z1215,Z2030,(R u57 Z2929 57)⟩,⟨⟨(R Z643 u5 5),Z3988,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1500,(R Z2379 u112 112),(R Z3232 u64 64)⟩,⟨⟨Z896,Z4057,Z896,Z896⟩,Z1595,Z2626,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1081 21),Z4153,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1898 101),Z2813⟩,⟨⟨Z405,Z3914,Z405,Z405⟩,Z1232,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u57 Z3002 57)⟩,⟨⟨(R Z718 u74 74),Z4006,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1520,Z2404,Z3291⟩,⟨⟨Z928,Z4074,Z928,Z928⟩,(R Z1630 u64 64),Z2654,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1937 101),Z2853⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,(R Z1311 u28 28),(R (R Z2220 u108 108) u123 123),Z3105⟩,⟨⟨Z777,(R Z4022 u100 100),Z777,Z777⟩,Z1547,(R u44 Z2448 44),Z3321⟩,⟨⟨Z968,Z4094,Z968,Z968⟩,(R Z1658 u92 92),Z2673,Z3578⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,Z1180,(R u101 Z1996 101),Z2907⟩,⟨⟨Z554,(R Z3972 u112 112),Z554,Z554⟩,Z1378,(R u101 Z2317 101),(R Z3180 u64 64)⟩,⟨⟨(R u76 Z814 76),Z4040,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1569,Z2579,Z3384⟩,⟨⟨(R Z1011 u28 28),(R Z4111 u100 100),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u106 Z1758 106),(R u37 (R u21 Z2710 21) 37),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1061 85),Z4141,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u44 Z1833 44),Z2791⟩,⟨⟨(R Z348 u69 69),Z3896,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1219,(R (R Z2059 u100 100) u112 112),(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),Z3992,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,Z2386,(R Z3236 u64 64)⟩,⟨⟨Z901,Z4061,Z901,Z901⟩,Z1599,(R Z2641 u123 123),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3787,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1104 85),Z4157,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1906 37),Z2824⟩,⟨⟨(R u1 Z417 1),Z3940,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1245 57),Z2170,(R u57 Z3012 57)⟩,⟨⟨Z724,Z4010,Z724,Z724⟩,Z1530,Z2425,Z3297⟩,⟨⟨Z936,Z4078,Z936,Z936⟩,Z1636,Z2658,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u101 Z1941 101),Z2860⟩,⟨⟨Z532,Z3959,Z532,Z532⟩,(R (R Z1336 u92 92) u122 122),(R u44 Z2229 44),(R u57 Z3117 57)⟩,⟨⟨Z785,Z4027,Z785,Z785⟩,Z1553,(R u57 Z2490 57),Z3326⟩,⟨⟨Z980,Z4098,Z980,Z980⟩,(R u37 (R u1 Z1677 1) 37),Z2678,Z3614⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1191,(R u101 Z2000 101),(R u57 Z2914 57)⟩,⟨⟨Z558,Z3976,Z558,Z558⟩,(R (R Z1391 u92 92) u123 123),Z2339,(R Z3184 u64 64)⟩,⟨⟨(R Z827 u112 112),Z4044,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1573,(R Z2591 u122 122),Z3412⟩,⟨⟨(R Z1015 u28 28),Z4125,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1775,(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z4130,Z1034,Z1034⟩,Z1809,Z2764⟩,⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1200,Z2019,(R u57 Z2921 57)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z3981,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,(R u21 Z1452 21),(R Z2351 u42 42),(R Z3207 u122 122)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4049,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1585,Z2615,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1068 85),Z4146,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1889 101),Z2797⟩,⟨⟨Z378,Z3901,Z378,Z378⟩,Z1224,(R u121 (R u106 Z2093 106) 121),(R u57 Z2948 57)⟩,⟨⟨Z688,(R Z3999 u112 112),Z688,Z688⟩,Z1513,Z2391,Z3251⟩,⟨⟨Z921,Z4066,Z921,Z921⟩,Z1604,Z2647,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1110 85),Z4162,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1913 37),Z2839⟩,⟨⟨(R Z455 u74 74),Z3946,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1271 121),Z2188,(R u44 Z3060 44)⟩,⟨⟨Z757,Z4015,Z757,Z757⟩,Z1539,(R Z2431 u112 112),Z3308⟩,⟨⟨Z946,(R Z4085 u112 112),Z946,Z946⟩,Z1648,Z2663,Z3568⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R Z2880 u64 64)⟩,⟨⟨(R u76 Z543 76),Z3964,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1341,(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨Z793,Z4032,Z793,Z793⟩,Z1559,Z2554,Z3337⟩,⟨⟨Z986,(R Z4104 u100 100),Z986,Z986⟩,(R u101 (R u65 Z1704 65) 101),Z2688,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u92 92),(R Z4134 u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R Z1814 u100 100),Z2768⟩,⟨⟨(R Z323 u5 5),Z3880,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1206,Z2026,(R u57 Z2925 57)⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,(R u85 Z1484 85),(R u106 Z2373 106),Z3225⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4053 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1589,Z2619,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1077 21),Z4150,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1894 101),Z2806⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,Z1228,(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨⟨Z711,Z4003,Z711,Z711⟩,Z1517,Z2399,(R Z3260 u123 123)⟩,⟨⟨Z925,Z4071,Z925,Z925⟩,(R Z1627 u28 28),Z2651,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1130 21),Z4166,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1933 101),Z2849⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3951,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1288,Z2214,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z772,Z4019,Z772,Z772⟩,Z1543,Z2439,(R Z3316 u112 112)⟩,⟨⟨Z959,Z4089,Z959,Z959⟩,(R Z1655 u92 92),Z2667,Z3574⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z2902⟩,⟨⟨(R u76 Z547 76),Z3968,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1365 u28 28),(R u101 Z2311 101),Z3158⟩,⟨⟨Z806,Z4036,Z806,Z806⟩,Z1563,Z2565,Z3357⟩,⟨⟨Z992,(R Z4108 u100 100),Z992,Z992⟩,(R Z1734 u42 42),(R Z2697 u100 100),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1046 21),(R Z4138 u112 112),(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1822,Z2777⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,Z1216,Z2031,(R u121 Z2939 121)⟩,⟨⟨(R Z666 u69 69),Z3989,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1501,Z2382,(R Z3233 u64 64)⟩,⟨⟨Z897,Z4058,Z897,Z897⟩,Z1596,Z2627,Z3489⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3783,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u21 Z1083 21),Z4154,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1901 101),Z2814⟩,⟨⟨Z406,Z3915,Z406,Z406⟩,Z1235,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u57 Z3003 57)⟩,⟨⟨(R Z719 u74 74),Z4007,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1525,Z2420,Z3292⟩,⟨⟨Z929,Z4075,Z929,Z929⟩,(R (R Z1631 u28 28) u64 64),Z2655,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u101 Z1938 101),Z2855⟩,⟨⟨Z529,Z3956,Z529,Z529⟩,(R Z1312 u28 28),(R (R Z2221 u108 108) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z779,Z4024,Z779,Z779⟩,Z1548,(R u44 Z2453 44),Z3322⟩,⟨⟨Z969,Z4095,Z969,Z969⟩,Z1659,Z2674,Z3579⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3862,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1182,(R u101 Z1997 101),Z2909⟩,⟨⟨Z555,Z3973,Z555,Z555⟩,Z1384,(R u101 Z2320 101),(R Z3181 u64 64)⟩,⟨⟨(R u76 Z815 76),(R Z4041 u112 112),(R u76 Z815 76),(R u76 Z815 76)⟩,Z1570,Z2583,Z3385⟩,⟨⟨Z1012,(R Z4112 u100 100),Z1012,Z1012⟩,(R Z1761 u100 100),(R u37 (R u21 Z2716 21) 37),Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u85 Z1062 85),Z4142,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u44 Z1835 44),Z2792⟩,⟨⟨(R Z352 u69 69),Z3897,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1220,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z671,(R Z3993 u100 100),Z671,Z671⟩,Z1507,Z2387,Z3237⟩,⟨⟨Z903,Z4062,Z903,Z903⟩,Z1600,(R Z2642 u123 123),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1106 85),Z4158,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1907 37),Z2829⟩,⟨⟨(R u65 Z443 65),Z3941,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),(R u44 Z2171 44),(R u57 Z3013 57)⟩,⟨⟨Z747,Z4011,Z747,Z747⟩,Z1532,Z2426,Z3299⟩,⟨⟨Z941,(R Z4079 u100 100),Z941,Z941⟩,Z1641,Z2659,Z3546⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,(R u21 Z1144 21),Z1958,Z2862⟩,⟨⟨(R Z534 u12 12),Z3960,(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u44 Z2231 44),(R u57 Z3118 57)⟩,⟨⟨Z786,Z4028,Z786,Z786⟩,Z1554,Z2511,Z3327⟩,⟨⟨Z982,Z4099,Z982,Z982⟩,(R u37 (R u1 Z1678 1) 37),Z2680,Z3615⟩⟩,⟨⟨⟨Z284,Z3868,Z284,Z284⟩,Z1193,Z2009,(R u57 Z2915 57)⟩,⟨⟨Z564,Z3977,Z564,Z564⟩,(R (R Z1392 u92 92) u123 123),Z2343,Z3200⟩,⟨⟨Z830,Z4045,Z830,Z830⟩,Z1580,(R Z2592 u122 122),Z3415⟩,⟨⟨Z1018,Z4126,Z1018,Z1018⟩,Z1782,(R u101 (R u85 Z2742 85) 101),Z3668⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
