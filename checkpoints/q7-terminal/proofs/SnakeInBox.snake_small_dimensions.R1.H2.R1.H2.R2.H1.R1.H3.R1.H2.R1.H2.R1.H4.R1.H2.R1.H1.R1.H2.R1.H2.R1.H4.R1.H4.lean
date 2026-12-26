import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012447
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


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
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 34 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 34) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 34 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 34, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 34, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 34 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012447
namespace Q7.Orbit012447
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
    (ports : Ports p a b c d e len = [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012447
namespace Cert012447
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
end Cert012447
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert012447
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 45631141994499) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131)))) (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108257235091) (.fork (leaf 117108525670547) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117108525670533) (.fork (leaf 7822230218758660702340) (leaf 1237015)))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 101715094446217) (leaf 119307280490633)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (.fork (leaf 120409073885339) (leaf 102815008776339)))))) (.fork (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606218043535) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 18144022437905) (.fork (leaf 87046201075363972919820304) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 88521223381137) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 21442960056323))))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939)))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 125905692565667) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 127004935774371)))) (.fork (.fork (leaf 127005338443943) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 26940786663461)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 26940786647049)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128105521160357) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563)))))) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (leaf 33538393350181))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292621)) (.fork (leaf 95119232770189) (leaf 130303739125901))) (.fork (.fork (leaf 130304007577765) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 6936768500368374268044)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 97318524510351) (leaf 131404458762415)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971407)) (.fork (leaf 105015105872015) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 62125695688745) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751783081)) (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 33538661834789) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553))) (.fork (.fork (leaf 9150418326558640242840) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178115550791936065562))))) (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559979)) (.fork (leaf 103916399648923) (.fork (leaf 103916399583387) (leaf 105015911276715)))) (.fork (.fork (leaf 105015911211163) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723570860077) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 106115557187757) (leaf 106115557187741)))) (.fork (.fork (leaf 139101174472891) (leaf 103916399599773)) (.fork (leaf 139100906021021) (.fork (leaf 106115557073053) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015911243935) (leaf 140200551866543)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 9371806279240076607646)) (.fork (leaf 1581121) (leaf 141300197744829))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 106115557171377))))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 106115557105825)) (.fork (leaf 141300197728433) (.fork (leaf 141300197695665) (leaf 141300197630113)))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 44535120453641)))) (.fork (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107521035) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772278987)))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 1744981))) (.fork (.fork (leaf 51133264076883) (leaf 51132995625029)) (.fork (leaf 51132995624981) (.fork (leaf 51133264076869) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 121510599237829) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526426882073)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 53332287234073))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890978005) (leaf 123709890977949)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 121510330736797) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 141302345490653) (leaf 141302345490649)))))) (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345474265)) (.fork (leaf 141302345474257) (leaf 141302345441489))) (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 1876069) (leaf 55531981545509)) (.fork (leaf 59930430971973) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134706081112293)) (.fork (leaf 130307766132933) (.fork (leaf 130307766132901) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076801099) (leaf 61030076604459)) (.fork (leaf 58830516477995) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))) (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929895))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192074417) (leaf 114)))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 134706483732693)) (.fork (leaf 9298276040562678857908) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 139105067229371)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 68727731888189) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023808625) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 141304359002305) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3244303)) (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3490067)))))) (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (leaf 3211543))) (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3490079)) (.fork (leaf 3178785) (.fork (leaf 3244321) (leaf 3178789)))) (.fork (.fork (leaf 3195173) (leaf 3162407)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3309863)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (.fork (leaf 3440943) (leaf 3457327)))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))))) (.fork (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567)))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3408201)) (.fork (leaf 3490121) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3244369)))) (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3359063)))))) (.fork (.fork (.fork (.fork (leaf 3490135) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3277145))) (.fork (.fork (leaf 3293529) (leaf 3178845)) (.fork (leaf 3195229) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3514795) (leaf 3309923)))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3441003)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (.fork (leaf 3391859) (leaf 3539315))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847)))) (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303)))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1695883) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (leaf 125354526933016)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 102266124582956) (.fork (leaf 11543371820) (leaf 13892943916))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def trieR : Replay.Store := .fork trieRL trieRR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012447
namespace Cert012447
open Q7.Orbit012447
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 34, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 34 36 56 = [0, 1, 2, 4, 4, 7] := by decide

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
end Q7.Orbit012447
namespace Cert012447
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨linkRootsLLRRL m,linkRootsLLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLL :=
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [24, 29, 17] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 19] (by decide)),⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 24, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 41, 1] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [44, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨linkRootsLRRRL m,linkRootsLRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRR :=
  ⟨linkRootsLRRL m,linkRootsLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLR {f : Assignment} (m : Model f) : Replay.Claims f trieLR :=
  ⟨linkRootsLRL m,linkRootsLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsL {f : Assignment} (m : Model f) : Replay.Claims f trieL :=
  ⟨linkRootsLL m,linkRootsLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [51, 53, 57] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [48, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 31] (by decide)),⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨linkRootsRLRRL m,linkRootsRLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLL :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 15 0 (by decide)),⟨(m.bitC 15 2 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 18 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 1 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩⟩,⟨⟨(m.bitC 43 4 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 52 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 1 (by decide)),(m.bitC 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨linkRootsRRRRL m,linkRootsRRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRR :=
  ⟨linkRootsRRRL m,linkRootsRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRR {f : Assignment} (m : Model f) : Replay.Claims f trieRR :=
  ⟨linkRootsRRL m,linkRootsRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsR {f : Assignment} (m : Model f) : Replay.Claims f trieR :=
  ⟨linkRootsRL m,linkRootsRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRoots {f : Assignment} (m : Model f) : Replay.Claims f trie :=
  ⟨linkRootsL m,linkRootsR m⟩
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012447
namespace Packed012447
open Replay
def s0 := Cert012447.trie
theorem start {f : Nat → Bool} (c : Cert012447.Roots f) : Good f s0 := init c
end Packed012447
namespace Packed012447
open Replay
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,5100507140,9395474437,9395605510,36243148807,37316890632,39464374281,43759341578,39464439819,43759407116,39464570893,43759538190,43759800335,46181904453649,46182978195474,81367350284307,81369497767956,151738241945621,327691245096982,433244361363479,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,433251877556253,50583172648992,59379265671201,182524567982114,59379802542115,332092513292324,340888606314533,393665164447782,464033908625447,340889143185448,464034445496361,464035519238186,85771840229419,94567933251628,94568470122541,367281180872750,376077273894959,393669459939376,376077810765873,393669996810290,393671070552115,499224186818612,27651248181,19596021814,23354118199,27649085496,55572729914,57720213563,62015180860,53959954493,57720410174,62015377471,62015639616,57718050881,62013018178,178140481753156,230917039886405,178140479787078,230921334984775,459649822396488,477242008440905,442056560644171,512430675628108,477242006474829,512426378563662,24427991119,398961164933269543421546577,55572861010,58794086483,63089053780,55033827413,63089119318,63089512535,63086891096,34536232497912903700570,204529834561627,239714206650460,239718501879901,459650896138334,521224621297759,486039175204960,521223547293793,450852653797474,521227842523235,486039173369956,521223545458789,21745864807,25503961193,29798928491,21206896749,56109797487,59867893873,64162861171,55570829429,208931102888054,195736424386679,208930563919992,477245766996089,543217001664634,477245765030011,472846644777084,490439904563325,543216462696574,208932176760959,204533591281792,208931637792897,490441517404290,486042931925123,490440978436228,427975384820241810414702725,34536448719079703908486,244119770468487,230925091967112,244119231500425,512434434576522,525629111111819,543221297156236,512434432610445,508035312357518,525628572143759,543220758188176,244120844341393,239722258862226,244120307208339,244120305373332,235322064867477,525630184984726,521231601340567,552018464051352,521231599505561,525629646016666,516831405510811,552017925083292,31947657373,33021399198,31410196639,31409672352,31408623777,33021464738,31947067555,31946543268,31945494693,33020809382,33020285095,33019236520,26577834153,26576785578,22281818283,3664450022650534889795930886316,66311590061,67385331886,65774129327,65773605040,65772556465,67385397426,66311000243,66310475956,66309427381,67384742070,67384217783,67383169208,60941766841,60940718266,56645750971,302267762492004626020765884,274910391472317,266113224183998,266113223659711,266113222611136,274909317206209,274909316681922,274909315633347,257312834621636,257308539654341,547622564827334,547622564303047,538822176313544,279308438048969,266113761120458,266113760596171,266113759547596,279307900653773,279307900129486,279307899080911,261711418069200,261707123101905,547623101763794,547623101239507,560817241297108,279309511921878,274910928015575,274910927491288,274910926442713,279308974526682,279308974002395,279308972953820,270508584964317,270504289997022,556420267086047,560818313597152,552017925607649,552013630640354,30507002302834934255472677865918693,2317670402008590994683928187112,3723878398533908715133967536362,33649887875507965694188,275657520292919820109484269,33945864616760112255216,33946116849130403926259,374793864665728548109258999,295012731564574974149791993,2525699939344351588941450088699,2476109802223759500190707257596,27451673835331179581695,3367337155829698736959615799552,251482546378130106297258242,311907879299243541086212356,23909610725211147211013,2416152839,4026765577,6174249226,10469216523,36780085517,38390698255,40538181905,44833149203,3490025749,4026896663,7248122137,11543089435,37853958429,38390829343,41612054817,45907022115,120960507810084,129756600832293,116561923903782,116561923379495,129757137703208,120959970414889,120959969890602,129756063437099,129756062912812,411265404080429,411265403556142,391706724319651455163306287,33650680691584670011696,31289353326164871090481,33650536567599693697330,394124871286943072905269555,33945864629959086248244,191337842970933,200133935993142,186939257491767,472847183614264,481643276636473,468448598135098,481643813507387,472846644646204,481642737668413,226526510551358,235322603573567,222127925072192,508035851194689,516831944216898,503637265715523,2525699939344351588937154597189,2337514919485463383937099796808,101210296650,110874169675,37635807919851809476941,2079954478262363281442927645006,104431063375,111947714896,111947911505,102821106002,110876397907,3733767402735228284338795843924,295012141304800008190693717,114094936406,27599554015103870439768,473913975381508598435877209,494455678061052546466845019,24339961177120204072243441976840541,158197117715687752731464747466059223392,2367220645020199975997378335073,295012731600610359648588131,2060145022143449308805405741412,2476152119350389026202514690405,2476152119350389026210031047014,2139382855178826834701491671399,113021456744,82956423529,1911609144309427916660282003819,102822875500,696982703006230876627884922821027457634672,7356691043136901280877927794681389498147117191735974957428,2179007819572222628763345228149,1911609144309409902263651832183,1911606725867492890238977347961,1911606725867474862646328332666,3050424500902124420003460845949,2337464144601039569515252420990,301056917940763964056211843,24989077512599129068293972283920772,2416744296976998214624686018950,2060145021258005580073207730567,696978715322273208257674721511243397075338,5709682305685905030576451060872606052309701003,36750364204313750999437,295010370147117758516138383,85080409585223917500413821525277938064,278084965896596592349352338,2228553225847193157073919119764,126291426936989628764777006963582243223,2198811229291259196762999067033,102823137691,84567363997,102284104095,116242747808,30830500685095895032031022117589410,102286266787,113023685028,102284235173,110874038694,101210362279,112486945192,33208120860016988361129,30551231273664879989164,113021522349,83493360046,2466273990020326973536880857520,1862087914042038434918423728562,83086161844304760700203810415336296885,478750269027835068952154550,304682514663746579754258871,484784271504135513069195705,3723878398533872666537954611642,272040926355635695628194235,3819501137640591805,272040926283578101590135230,233350577761484685413061055,3070237586602510439716137669056,28485177916405778813378,2198811231504886504404969624004,3080149578105511013968670101958,307095643360032216690594247,28485177916384302305736,3783299521305122794240196153801,28485177916393698759116,2466236504464184582819367489998,470287788290532664729211344,105505984977,470277161668759962972721618,67797605706495997883648211980384342486,664302963572076130396118206641637491347930,3070244840157428127491185906139,302266286590364541470970333,102283776478,233350873089307347243700704,24015571433298488652639064568369633,85080896402656397139494066357909393893,105505788390,102823268839,461828407236833154376339945,3763492480381354750471275680236,10304702164991478401066422056653293,111948763630,28883300220580992939598538756723183,301056475002715806500065777,84411008364206417289128929221346529779,3050424501049752422387882791412,102286004726,111950074359,4129922732009881355041239863800,3793203041324257920268678074873,102284038650,3773381483992414502928971338235,696981374102783336583550588416830081208828,3783299521305122734857978089981,3060334066288227397516944675327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 342307215278570635710836266044916203138441547673103626408936494541275504937102253507275040717278561613340122946190768067428622658512524417675577300560046223064301953392894220951525852776679651057243506844097417915899183225801636328144516717947470039816918312792068293753008554024285492279720962925956005468220722517229127466650196491779753629495892015240025239776736810341432988842449480096155469822786154020791881117644738592149195175972702591274339823318306974113490100372126340151084632509819464077005798902738294311505926836306711759594522489167952588441039954041947925368221389415552687139775310470463772636255678663779904930421065891239582687042693559245923439940058651184926665151830385597535319884619886170122441304728753399753278666775344261060858879033126748221268058976229530887735102302302057298511920699060177049022919989124447107470368440495908619480877729434284874549061181293835692858083156972514580474938865006594215413459529637029966369173735673421968844935263101513592105738915610771829624215181453337852465333695954108670572966147880908840897689335768789874154116468803483288356387361536432008430822064697540320645993189292548082259497994579872316472723392840348673839384374712110837794242858587600182382164299086529139792609578825960059416778526426162513037591177717024460831054185570225281173309376424412908120680000420774296239747934454781464498381784013739796167284847902172706508815572226863567181019692006745764401700109970005717383921066800097805810875998496759902115168751955088591584332814889985361338901686271989288155961434784912265980151384146359078295355691990694896338153666531059279136714471635797461824456017077277359507287453095102296955944523496289819553872632505014110187712451085106914438567283820163449122660461877150431930552337479392586203071102976660389641948403674152200577970013363762662356009892491081360411127934046550728817847460689073925215419843130387782685328461298027908337636877897168484439293079025322306040172742316901343487961155086577918459715171436772092326949145602004263855080404159106133069909366642403680450959483367561639288835079768729867444676555789231640502340053738988783097924329769512255863243746609238838022384903204369950810640112471214372014704460499580779031621786060890972068846817157394226265536410859245172909771438275426203678293098184957455226787473560630436521126006695467847509346643545739171822717243950706908667384454055346094710482678653767252472858934697050176833123217667739961359537245701565241094594088590404952843072440072653234450129136682801960135513496720674514107023337765784877704898263607669813079304354062048519266549100906144614613826172187310771017973232529885566405841360852513623582873069410248187808150555786267886417015734268572995373607263745813166012318994509558415942846927831973593030552308745482820348969171374102293756381672195707693923638247630824553615104990835184762191703761750344439232885170615351875499920165037598462337703772261411570590953163309241375336524967367039579379037862713166864916093483894180773284223237808766498174674972170517137902188439650345026002814155548174692164969321409283867803174586690167210525429665686479116196563079118648286396648988333216473006283283404468648023459714391689052359436571339445128547427860851493522378534904703547902920914519942475029200357318817219473795850035875840774198940315014846440897060034825030621914367790466988621997630757529072151329963959509859162985451250871599409953450060267842714726354943223287739703017692526831302754313936963116092384240896059352758083967019823284482312510452204917552745662735528778061344797994843714107310107707655443857758770330502471852950680739188635082421018122225241672009472310115882937022818501356442397337213481819780103345143185142127928487572844024624161412237463937937277933560902197201105847615185761654139594530199859105615365188044849373656977255083593122635670297295749829883944540651195666928520810711134103757962919256117177950515919523983726907675276394625063461800072833002041022581329700942238490295207841253224129420198510148309325594397777427293454915180483086015479087662394848992698733587387834565270494030128477020507400820585654203973539428938208233846610562337476628422258692191105298644658524164939489583078108602883609555771745415543350121221578082880426399254307607728153756643094729789758233476209003206480918085422258643437374894640078374858320383049730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25151445801896717317554086385226242,83493556740,9817300338970708342938067867996679,24340010752750362258780844715020808,114095002121,102820712971,102820975117,3080149578991026791500423827982,284125610047548079492993552,3723878399419406515654096589329,10385831768338971542009828030419475,1881880445346907620353327534612,33208120860027728302613,1733320387077744279796490441239,34536232493505190302233,297430878405763610013012506,3050428136091370625695795515931,3773381483992360453135567819292,10304078169458791172989369094705693,1822452069906183584195434549790,114094805535,101209903648,3763492480381408740881655829025,302266581756288516842918434,3050406367162458202950262493732,30992779768966474831232562157818406,555392668548685884668290331002590109766184,16815420743458435572145318164672261282710884912,2476152119350389026202514788913,75729922594317519256485578309858745209281148339661022053995069,24501695552863879513411458949485121,23203690671332491853376231406244419,101212262980,25151356598886822673028004585443909,3070237586602492414317411734087,3793203039553154298817187156552,2060145021258005580073207796297,251485055297462513474933323,3723878398533908730519077163599,30830530399284500837764638853993040,25151356598886822673028006196384345,2357267558304590876233798455898,308312391481982579375968859,4120019211105230444888229417564,301058836456188620449813086,24989077542822864908519858592584287,70456386216624323759461067773664432739,30506011840789780536712606355067492,372358007887384040822149740,461828554846790351815905902,3050356800613450082208637424240,24177890131257704209623073411109491,30992789678531565876414272769593974,30992789678531565930457468298039927,1938453072505124126963317885601132298506873,479948568225676996370371195,70452816175774495827795735522111001214,2047288275396462272596912771779483372622471,24989077512599129068293976579412616,479958604479581744309408394,70457359891139638563532955323616924301,110873776782,115168023183,75641185027846977629742024993401953686893362746083,3050424501049680358194627777253,696982703006230821012279327862065770959594,116242682605,85080734143412216007620653001469498095,130087472816109308461992601534741739686213767533296,3773381483992360453135567295220,24015403004544226530929624579445494,3733781919438559667073520112381,25475914766627096899847914417197825,25475964356764217491943257934304002,1938453072505124126963317885607733932200707,696982703574227489305465605738508566008582,30830530399284500837764636974945032,10304662541229516724192954207572751,2198814860495936618340010103568,1911609144309572047243131654929,30506011848043778176258150432543506,3109912123005168590539379774227,461828407164757958756635416,2047288274341638320295848380206545040610082,1257893376615039338133994246951,24502240263406274219370601326875432,30506011848043778176258149627237161,3783299521304960605267365434155,25151445798269497118827035401425731,114097165143,4209150892753042071183292896088,29856974740725743986936139279012698,253228318989209752806616308309103350625,233350430241601706659713929,1911609144309409902262846526346,93911516660993336191786912761514614975109436969895,195868859424670205243167656,101209379753,139584870173287385101561220282697230114971278873518,149815381634603705528987044339136346249990665573316,1911609144309427916661356008389,1125508631524046424078703608719171794071482302765634503,261155133526676654000935880,769323144486857412077366100550928305783638677153027030,276870283918123871910335447,276870283918130469516973016,2047288274341638320299390281176101359883225,340167645148928985124910350637475163604317657635860596112564244760394978726911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 68601945741198756343792539765125922902357016441535302195281360005688124625940934665803379705239437020581555584894811042517137827906242168312362442974785348385043492051165925473320030109956335505192527830949763956072080471946180231971077628676970238976222270350071626751736236802109497264729330652293886757103677624053392969105188531334207743266591351677336958347713454250667990505707087569407304690598276487811507880914184082665319624555466315236703804872883793914890239219898822613326541091215976204542281350330972401009180998614063747816610904489587935580169183569760101167444253838327431528973938585095670418197140719928456113081788084581496724793248206863831347770440631549872908779865102317281020941807832573763828758331063446946177904491560504553716095591599105777362138406601488395531648627016296743542442356900844844976277907149677906642132504147339229611437922772364469286535724051859140271022202800709687957997859269149036938477084625367690109537866795592899872616106258283733266183993977830266516606138516274836910308584937578169856766929373908608703191360457533320580841489054211077657519155465267180354052237610051829470379559575469307257311512628361251895085317197505739635618602689374345945616698660326073661400177730954423185997142002579569979198673271641160623980351370022132239176523925840705788934860637193855526631864425383398288728743457673610161910926216848073989180686516818118411042594868367513099974474155735530474202604790950017856067595804336931045050532422150138302566894667414660863350948757794564292494990153780583459948600276302189241081508848800015012693689758611184481286902272195260108405833566334682292648400604529098266924910330778606186641707583617527447772827432424814122474031926588617938426763821003933531882058725103983095323882191610303926796145857207472929304344605473631222365291016609394459316680311260363868423899336355913838527729273048366664711729106767878187762030298494271784659468697704170255399275246547652400210095257820962457956210066208588413911938482346508680875042683260389957546356866374716881011036711905114537196309930411853199803543893461045214664018622158576451230674594069561262126544241479563667067399420065262621600521996369210627330551007781467177633129639474826912138626457736447308636668626337133973013355807248241336983667396081603369415905465103473874733970551482599677381840576378181393533970517431791613448522396255069612424989511166859832565833379515847515399506686773506821221346730944462802218095510608475189574777319053039857916747017939129430990627378952914829731495978481779572217328132365476486373370068720377976296185455054728411916333786352872028704063159581668159693126876667591850688154465167024574624851827244152676039133492675205743135401653528816904801115420504993638344639325297925602527969103138794088692830799544617309510909315999721621146133849247423891993889632086847343257562406693937076470418654869474254914444955315366515420416781419390500126036400480943481769202499057023996105932240024066571849856661096331205369524320876036534053484619297856203514785236679409209500803500878088178626242687985140090500809171173126980570410631482077960036443329731281375965478519549757186846389175978)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [287750321236769538634388510,3723878398533908723922275439655,3723878398533908688737902826537,25151356598886822673028008880935978,268405146651490075718423596,116242879533,3070244839271966393155766752477,3763492480676610742045980366046,2198814858282327329494863910111,22068380834827200363113491885987040,3783299521305122734856098256098,3783299521305122776637540635877,115169989864,3080135061402197639036995769578,3733773447659456241663342318827,24015403004544226548948421135439084,85080734083956028483959120700346537198,20852545614900760592356445169292528,3060318349957280364977865233649,28883270503974387380156560709915892,2337507665930509660763399034101,285334240503053957113156854,2416735833167861145130045183224,111947453689,162184964378319173067663356096038966522,3763492480381408776077034001659,374776154674522877107836157,3070166259093691429063660082430,3723878398533818651929728488710,114094019847,302259202175810550217938185,109799773450,24339961177119318538449306784011532,4549820300882864046527025410208304708802712845,461828554846790343225611534,24015403004543193405155310282773775,25151356598887265412911167240443152,372366714822651027402134801,4209129124560900398920001328402,3000909317625070300434263119123,3793181271361012626553895589140,116241765653,105504740630,356648170878889568489379097,67797605706496000835523644320311874842,571731539559820266956078559138598772413723,34831632655246777521437,3050424501049698372594478257440,111949288737,2416744296976998197031158060322,374784861591768861665695012,3070233959382329738058779628837,18824344290380910050531342291866920,2347400303698572666690706478378,489630011036498777707058480,3466348180898822679940456748338,3723878399124258614864468776245,3783299521305122770042350179638,70456386216624325530816945786311742778,9317956058027188911068416241286539404453251273538647954750,32470161148251430589760,454574999821002989960435011,379620269776376397172643141,37192743583977506772295,37192743713720954688842,696981374102783361978372380764608531010892,2228553227175809090343743526221,2179007819572186580172700783950,3763492480381354750475570648399,3763492480381300689685440238928,277154422952952319776017004200585205077,114096772438,23909826915584906827096,4576057476125529434,295011108088938300936131931,29856974733472189105270564448539996,127895220419994674564521869248765150071068923041117,33649779844097590302047,36601258895891119215969,26861378024972473800035,23909718829193849738597,2476109802223759500190170060134,2505820363166608626787749041511,34684040540910610683241,2476113429001218344082526770538,3793203041324257920268679124331,4540129834176255341,23909772878986988361070,32321614270791040505200,3783299521305050712447506158961,523482737404368250154554739,3763492480381300700669818606964,307094610216265481500693879,224887063195659512342091128,307104350097061633353291130,37191554706249824998780,3763492480676610709047746139517,37486702611429177890175,470287197922664710911759745,459410703171527897864082819,304684728561435151883965828,30507259758095331026126583596062085,3773396000105323967916474635654,10385831803405642649062245852812684,374785156793719442012575118,3783299521305122770040470345103,93912587222008046770533719308618788587530960410000,468280382616925646485327670351186534471058,11463857198782330095885479683173626087646860691,93912810283914516759656118520117268489851297764756,93912185781361248987059853815823237771384539747733,93912810283914516759606562231296168017047225800086,93912810283914516435088008572869441233891205223831,93912185857601116636915567867661553843210045527448,11463938881172466942605606484660980305272411545,11463971548279691352698098968623293755020711322,11463835420710522597656078343339789705595753883,93912587238344259487975429931933411444128359290268,93911739766462596016677570552336117343855134283165,391706724409732243803739550,3763492480381408751883483223456,32174472690159508329889,33945288098829181195682,34535439789602838222243,27451890065298370401700,34535655962384952006053,31584104809011551475110,29517817253581004346791,30108185121534821668264,31584104822205691008425,33945288085635041662378,28485177916388061615531,360275538129065881879254444,360275537912893099765470637,340930363831955191593768366,340930363327552033328272815,360275538129070279925765552,336094069753274360757032369,355439244338615427194230194,355439244482743809409619379,423138205676134613663028660,285340291935918021595534773,308303831273901293110203830,233350725623694065024931255,272040779628476411782600120,308303831273901288814712249,282918750245189330402219450,406213243949297436000261563,372364058473490014717515196,454574999821002981101966781,379621450313938522672108990,253902021276796855387788735,374785746963422407639733696,2971186666981249111185874326977,1257898213499540007081870235074,1198400920284492276967687263683,3070244848864345375677988148676,1267801729533547841065361479109,1257819624170995367112986006982,3763492480381408787059264886215,3109856503562975099229216085448,30911660032861337989466484223645129,35049271596843900279592537636476362,67796956609947007405797159546214553035,493256788495342665231177164,4119990192014934616617689290189,493257378863210619048629710,488421675800973269150012879,4159626037183951283645597423056,4278468282136083506145896502737,4090296556919147956344774661587,4090301396164705704361229620693,115168220630,4248709354123799555275068380632,4248735956100614165207198209498,4248752881947676631531862562268,4129915477421837873158001595870,113023030751,105504216544,105506575841,475112864947218479671547363,475123491568991181428037093,106578548198,106579531239,484794307758040261008233961,484794898125908214825686507,489619974782594029768021485,489630601404366731524511215,109799380464,109799249393,109799904754,11463857198782330095885479683173663471042205171,11463857198782330095885479683173645878856160756,11463857198782330095885479683173615092530583029,11463857198782330095885479683281754260145608182,11463857198782330095885479683173571095957968375,11463857198782330095885479683173632684716627448,11463857198782330095885479683173637082763138553,11463857198782330095885479683425869448221464058,11463857198782330095885479683173571095957837307,11463857198782330095885479683173619490577094140,93911918172424848145493849567067444377599218226685,93912810251238103640943786767394721722423997797886,93911918172424848145493854403951314456834670761471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 33430025898612632931229511578370099029822166610480720952612126912295774454348250091588648618968437192796718234963603906966317285855212817438791014131724503318976726183919540085479845057039186897865444178992743342711568149517926281544191834783056236944106418454309237684629330615574793834598288832717480915562117733156912915260857921468434968340861226811707747240189192462897618151925704667319029925547619935923788298681389978029415211680448396474455229322981283618853623460252102243485290008310656763437598409792965928754387518546820577674524540011410479770853050849491014820852932102439828093900712793794990172208884360591661718112459455544707960769376257812466317261196480647750854004306794699668958945184529640697815111052119123214313457798742887471243005759192566276632491865836267556451748833514921836058160907396482049932462471154389505582365186922963861297873719006586689645406820570063480027529788502888251192463196735441925976616504921136727180010951757644828594632192790286474553010775754197649219574004448014523980977983450450092149488406486050057750727617069603162102893176073568107562654707198922464162246994233090115989685572811992529234779631898550613787790242969753668682176819070958906927246670198523664165791481317077048749240355546965808317690778957336486768163031814777601784881707122660568679343961346424621409506992719966398418146584931738668834840996789268601694819979800623758276395751016504780985740343596030537028270505477990891076622910040423825813813139684163646741260602028554635546733342565457846744023414604646871047295258369522371256218534621009296308043640958449451580032822428336118881673595952530455255963770814109136041839307832268560787029569771921108275330168140006266117573720531171076267164144287424553985512014313717883866092628525048397556821430953059115699804334137437800334383042372287378291248640518350396619382084489137431278459797136808002318271321147196623193034315255630944137494785978799312928573876591071738224049902953467415521912335688504143708764171173932091832291627419226892571732389487871322487993859926267785675184901276465491603348249744696366874053421194740399603144438976869903490913891088544657720963071857479198948381680094277509469011343783949085507806096709529762720550353579763417334112339172206826129061305690130698454196611842747599356990059872552075609697575567686243527500825432587393070998681128537928501750133219954168285396788535817452816317352434731955851899457151863903614659703783521836656242637243228093699846493423596335268312334334778838045738790582929020480772957960875799118674668560138376134101203326344869652872279395470375469276767539793887480120750003755066792397573150973906359741275493303554686433833059829157890130038477407248610172153721185782260668286113597820290741595056624000901806649997899524128524083593949705882373001580444725862220297974388370658137269478897547435715819615961073868271365712288134206940962656883142436938625410626503282619958174684355342089287984774201840118469985554172256761071381167085078527470801060617483729467756030349299799355078837480277349902301212174604210831063620766766549012731307884021155629982366162064550694031854852870150994804144505216635598569832966625240215588388371790355417561235868416348692597151646509339879588417765196403790719649414766288418759682379175241808381593257562155441425801078298586686748711220441155675707150684111083351099915910464686428828548827306924890109988550342890934828934820482921247086196979823492673729224636474784068203629791807609513749441111770740430208424115015384311406927339608504202032012221167268969818653712969966123155172709784980588675228961603874534980955816897)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93912721048257309518451220624521631124579927365120,93911918172424848145493849566772296472419865335297,93911918172424848145493849564558597111582171076098,30255578934535570724355,34682797512225863112196,4863988756925355527,1399390646588247629889799271050945463227914,1399390646588247610546838349077108368250381,1399390646588247629889651462911175163549200,37339633152164432025106,454574852247070182097589780,1267804147680352996499180033558,295011403236843491831715351,93911516584762774192636488349957232594893558715934,24795342688717003560483,170825595388028443832807280296320996904,1733320387077744306186111587882,11463835420710522597656078343519984268225451563,3723878398533530386369204688428,3070237586602510439716138194477,285340734711818994744170030,302264663006639271734515249,2060145022143449308805405611570,2476148492572930182314990343731,2416735833167861145145346496052,2416739461273719756116578145845,4576066273292424759,37488252071820866033210,93911918172415542657037911471184311624832978163259,20447046011897116604632826269275709,34240327906621554660927,459424427603199320989242944,30831778316589461103425851427264067,769323144799105958475326186377455984169377974458160708,85080734133505068915752721102109677127,37192960029468036306505,3070293205454462146271476520522,167502525477800362327216208234809529933,6302322144612566166608749045269462258192338009217063097935,295011698492852656843920977,302267467019820483630143060,2347406355559875410397355841109,2179007819572222628763344967254,3109912127876189896508756792919,3773396000105323967916475684441,3070244848421623515705372251739,2416739461273719753907621893726,696978715322273227600782983254887592302176,27156778182317086840418,268409573888093161519683172,6302295205116967059725345319861323936580821253477107406437,93911516742661103847114427064860467790720173512297,287752387290192760381085292,2416735833905766943472515978861,94230648430,6302328134211785162452824757239870113298844575571598022256,63810651965122397204138449283530167924,1049896470536797712518548264568,2476164203885642158507327035001,162184639830051325739460439622682809981,222468326869541567297984127,93911516584762774030377211520743869203315548362368,2476109802223759500195002422913,308312391481982578569746050,3723878398533314149815147075204,3070273862641348312204681221765,3733781919438559667073521161863,2416744296976998106865030305416,264782796933714012697237130,34978161647371867461260,51629137993025329496832491674393880001706080607589332728583824,2238410805652363463629657446033,2179001772729533281170834888339,268409573888093128766494356,411048357058066173695497879,208709403989753979929430320979849418392,287752387290192794472388249,2228558066273847025726294824602,85080734133484513781951772922246633135,277154422952952319775224271699651991219,250569863037254002317148130494045099700,6302322144612476827504373843578161872499406894003136403128,10170294133399294109311005329875657360950990550,85080734133502651064185549435918653167,85080409565402373451361176314947868414,2179022327420179975438831589120,253227345304788505297110627480798631683,85080409565416876133923917786426349320,2228539928991595186434796558091,28485214011174031922957,85080896402689045958799755536240187151,696978715322273223973710376501422668945169,3070237585569438710798272665363,28485213877015359723286,28883300214535773545715035251447575,28883389355890008650011861386041112,11463808176850924574153715314166364624282883865,102285612826,212794558696989165732796187,2179039251643550623518786426652,42388588039088110638547471222378470547784763152164,25151356591633120091309052928169765,93912810251238103884421833694043314189583750174504,84416120135610193865603353880189966127,2416730997464582686614689027888,2228558062140731386156382820145,3842681951956134581177951196978,460609592719251970575701811,18499736594158879659962358762182454,307092543226093552830650167,2476148492572930182322506864440,29856974723800044570495395517994812,24989077562165678022353925388539709,696981374102832879579058226062518505871166,10385831797359241744817104956593984,4159633292952730481638818846529,244588337076039802588686110220977739586,36601709328421623699268,37192005138780329482054,277153449228916991009307096971806906187,34535493832798366832460,11463857198782573484800723503218750838057637709,11463873538318036357792594942805539876494808910,1257893376615039338133994116943,658865095573719212305854200108931993081683,3060328028448395935792596391765,2337458098201018016701543389014,2228553227175809090344280790871,3109858921414632362678089488216,2337514919485481402737951381337,6302328130923094191794952412582943229134663666192638187355,6302328130923228072489393786612008259240211621077753435998,27599608148458812938080,19148892559436573398894741836928865,317309547632615659758158690172641915485339541842368358,3050424501049698372588841572200,357857391305911442713319274,3763492480381246525530747344750,22392978635996709780170508754622334,4040787420632753455921579235200,769326433668515237732386331035513908962702646144833410,6302295204386216241063217579964331417819738101766453630851,380168002392596665094567311982422365111180523290695563,3733781917667456045622029195148,618735427528740226835340080152481718873680600147093658484227577745,287759176754980183470413715,93911873592717175676469259508170984522357617104789,93911739766462594961992271162449255298598067410838,295011108088942715088803737,85080896432399607344587011642351163291,275661947511497510402856860,85080734133499023252970383310096603038,45677323562231731524274072920384882694458347558815,6302376025793964922795054695785168980884704910906131912608,37045314008291889780642,2238421686427551918456736683939,295012731672674566862411684,1743228744423435342615979431847,272040779520359225272965032,10385831803405641748329126239180717,2337507670653596706381431478191,295010370201160965587343280,85080409585200949090504828480282990521,307094757591989314265683899,85080734133499023252970383310096472001,6302295203655956055122362713986422762358535927071931799490,769323143862403874092343790599932418162421806921324485,36455018197933184128967,11463857198781194171995650154299787750367991752,51628868240879947449658391544683997484507431343732141162403786,277154422952952319775224271699652515788,93911516720890344010676255922718883369379832698829,35126023839124121130960,2179001774795568621825156585425,29518339723916216670162,2337456889275198415268387657683,24989077512599129068293971209983956,20447154954256206821151155791468503,516713542176878468666013457419403722997683510306693115406431950820,696981374102832883207163850541287111137255,14280529874316782128285604215363561,13955308070362652726132898336479210,3109856503562993133419739551723,308303683537808117436684268,83764784482056561583854031221101366103807784495142394818402303]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4004252649387103080345608103801539437461495281489579086540977011357375495872927188203277306707626900186039576014373690245305531751898183014112160421625158004462753023484370898101396372607990314006622945101141962322003534967311127153806746431788111891718226492711508420423881314388233022944185254845825365562288341051253296001845305429915234573522555870615044047005154308149162669623880484197190851412329660254284110444395797824070667043787498636593074317426638702502725680313327301546072956746858803807403010959960833310294176964886087694605055043114596112318229568210953516985427361438512987764301622802387571964731961073617225067728279869485613390373790716960966662965072985506272795036039449489193742585632218966746231555859068933148312985216308488308597124639869604936849332798248258899901050075470361191016325099649284459431967650096579411991189072317509972012837049887465892418823766451341941390606110022060297400564533373640858406930163630028462317050283144908793385179180244924614963579273919597111088127315157823912375985362971970835368040705457519527490467447033083858097321177897201642381430955120985157643881042725911881664920787073424705453380781169048075028036111112810117712304158955305936944976438446890885601251918900009140604454019127029711907736639736680362695971953477887441844367224186965118914447321958663283335204608172603648316393243954016568149451125271288773389199280473215073247248043241678427043186500645357965776192169022086803598338611804439109609669390673393608701728483583157932243591854598954171304589854635166242670593794258067812168260486038654931375652685478508991913826007485323444555384417602936702767564416941184237429026493825735351704784417680960773484503941799143863675737792796055412938552628702056705961819820661738339050709049577794042352253599804222610192791624402699088335987794760909200876573176201645748398291419112177772872838541523257283922722978514175504314739059139033275364408865646044182247586462210205772607647546299518002815353980043149512837558704723918963070680994733820904411785661963497314429707916784609878638848903866656365189085935022613950883301657707360370886890195771803734528161873301912718597601994295961684534851254304490173279088823403604169376269973403777905040227024544427662538196204417498683560790664364675516117050819428603888891009568641179093701490708127939285159463206966121390724239061201549538042616385696789565084811676369602982334716838234353252905510288621200560288093961823711871757435003439149054207300606892957568520314882340133629160944974811635867308591384446017893211373782496823262817708359393906469749728347824834176770887693191995283162862206544882374258327645331924782214902944739053121880169659788051079869626887928653776604452771957091915099663194540136555935413526810098427598395597286223006273464692662105481437934184339161360834029682438146344750719294163656371746388379627586261137989106385477990250330667213076064728110150546220567743345150528083233510951182432384718449412244482832072520382238656461619463102736764210971445474532236704531159094213651829782308970224503138629956688066681252165988247191910098431370451337977206643743260010906148440511483811746831992207236980694439514042232138106815315592376605258421385562273432905879378067705464757040047628731333033498981359895009225064140557389335791501930666239474916681391358252542130284547871968195748032114926602066860668844822242825456370393263197934000034625954940403214791217440300891046962951743108856514339682851377708732156864242071573786398624294653689057100977026426161174910491079382253485877061444092173204126945924686)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10225193418219527299371861103900852836386578946086748231680,3783299521305176813237878626305,28042438110221288937476,168831103911521256955801531206855956485,27156489905753658497032,680641837260320210849177688211651086850059,10385792179644418643879110057629709,696978715159984189434856885181354175928336,227305653569578170133059601,227305653569584767202826258,769327529973176436703010408775400821682518953693976596,769326433668509793214515596020098494968983737853450262,85080734133492979066594174530859210775,168822178809387606603971444087015479321,2228556849082877147605302122523,769323144799105958475326245800996311802670786671187996,1862070986719092325309359888414,14929656121781454110424799922886689,31879811277092125317155,10142403264407387126731452154550308,51628672069478460712083568888875927588474252757118335785277477,2476152119645536931389383809064,67797605706495997293460516603259197484,85080734143412216745436372754323118125,5665069925587676673362733793092482113867028547,209169109619915558012524612,285334978570979689565919302,696981374102783355926363648201103472465991,85080734113695610434880810926968805449,85080734133492979066594167933251491919,769327530196205671414125875784632582570985406120761424,2357271185524969736273956116561,227301668748550692085340242,3060342538067312797528396535891,85080734113695610434880810926969329749,2268172147088005049414071228505,2436561009897618968197820127323,276876482852898333780482140,24015403004543931401038843736168541,461828554846816746537982047,30992789678531565876414268742539360,2357324384901914691888170342497,272038565550731833475995746,3050424501049752422387882268771,502931885031655350696646757,2270449032992933821782380903406934020233326,4120019211105230376705622579311,2287990063768852693607158782065,9817280525885007812789975659812979,1238086335986491268133580740724,301058541308287839143499894,28883300220580402643788181124978807,10304702164990592849198520632842367,454574999820996384031807617,4143813095423580290,85080734143402544010713867017989527687,273244834714925284021344392,3763492480676610735434146158729,3050356800613450082206221506698,3050424501049698372593137064076,3050424501049698372587767830671,18243686561005654557808087485114705637470836884,24989077562165678022353925388408981,85080734083981415483268999769270229143,24989127097901136785827552086333592,37193104124837518547098,1238086335987229873867779774620,3070244848864273304883368335517,11463835420710765917233378089966948421390211230,17525824341162468728607610947967137,6302307178835621356077697315352911134658421757312790861991,6302307178834506286146674739815070113631300890508811475113,93912810283914516759606562231296041916257659426986,3464771153100370024340570929046851762306177209933310061437706082883757,24340010752750362402902629859858607,1236242590072362054636626701689802761447978099730356417,93912721140814112185022598905053949453008637696195,27599482034482358163652,2416716488878863553430177355974,34241282748907394603208,374785156793719442013100234,10385792168764824173152388099905741,11463949755584996667263760215491961113426958543,6302295194520857165290760569095453972030385733555170482386,27599554059083795339476,24989166711981803550128392893143255,152367255374054305724067777887879167391407429327066,3525804365175551058874964515037,2227012519653604516969650643044061765900510,28484673513235432610015,30506011840789780536712614946052320,36602447894566155884771,24989127097901136677734560738089188,85080896432393560500852723380489984291,696981374102832885625458337764288428251464,85080896402679367025142574303210150266,3763492480381390772662366018026,454574557099165003281635820,3050435381382074904257051630062,3050435381382074908655903447535,3050464403865959064571037161968,229723357652873638582655478,1399390646588247626262874202208079057689080,3070233959825051595825124317689,93911516584762773219031307355254033875765749783035,5709682307679990413227103623625420495244990975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4181607457762651240209911118033977344107602546429859512101848610473605988762574475622382381002866446462107774893817851634045849867386775427410354142858272119331650657831845280880629550469791006675141651661453811444279546291510774029119898660889947912400580194901210500666498141034346705479727533551230908739095900667446180725728382162828287860968412505367106671252540497143397945748409417118696137704135475868085293528236594188818387509050132966504069501546966874894968506584952582622999306174067391583923851257617815233616547059397948737753717120404129409767006928134962453358008372085012717775360966665047343344090271508168461741701687466904376176759284626235965797603212712633156770429801276467820629918089493622674720887615435298407029294649301307033115577062008495059406475771739819786170951515145091730194300156099976104904047166816555409144459289648303790370677330976098876023088086913672754642794191754508683260090426151544567909864538438706161528414034148591238357252896240518017259906345139733041174577980682744563265861297978869122765640935237127042803104519175470515877404806243122819869545793451032184301328868305605267049335421237032557101382873648828420403164389908116781628208615578501904213453535839929348279701713830326202959550733205671401203373365341205658247546767173451678404529376598489450852078720661447880874975037552006362877722981048813603724035981833794496574448454913776953079585195421134115700819453141141841271185748964717970435111779671716312866665049948113584708196762235931425449978106889713565504169599641976368161484267800090617155521000049172614453553237494714734297879810748809327646535688083279825429527884062662761781973776232558913069576253649055364166483940867688159457273355919421157193101018585534340336288423124083604119707542422786698609125456567918337266626258440889215627807108141324161899094255724016871096238307870316696186675855942179854402943734166577697905404337566668501031880986744330664020111207565427350267404195571288238545220546840716592823957539697227744789544870353152544196292714836817389941158179666572772915453647710543758704288302864723775205924755664564812669253678741340890247432765898095925320623023552864356714542449999451948000424421725358444097563275031337372417323128490472641719696336768623501349157464039724422779670282857661400641849796280183678004954557138699875347398526060194847861091938806660964576064938307856516033733170950507667065048285659821842289111473221590281225425534131018609863167510599974148142638003335507253935917611174584043783710836877124088830255973818447575796692106093235372996572586263661191438307985477899657442937837902891900662227460590623949127989657189604733927165917757900978935355457231239121854922667087530322289187637404282261282399395719359361981536622990893300155698518547432221720189676781913716508518442768058355764108879036152155552634189792844725725895556226280011785422090653253889243137256201853591936431402912847505920050446436884999585297383328415063148001303411662295011480249903572309051043480448417289640449713694380326788177229471471340352209980652797365443376178102414884569076913974197556845517094370851675465959188341464798634197860)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10304702164991035805212681543064066,44214974365898902536844484252674918008472383724036,2476109802076023400422259137029,44214974365894249751705042562472903095274088569352,2476167837747515529981718927881,3050406367162404153156858976778,3050387024349290319090063022605,3050387024349290319090063153679,3070244839271966386558696987152,7601558050696443016214319091137970288889610540590601214486,302264220284781517201021463,2228552017806835285576793922073,196734912025631659155565027779706821146,272040631477986096472168990,362686601186334227162307104,93912587238341600139349850312811684145558974011938,6302367045962306723143472164785910714648256716181304154662,5174388188365004046107196731675076593772894759,2179000564689157382078107884073,3783451845220452324605416938029,3351078359224916527,1198400919546586452236937337396,85080896432393562272676988942349212217,3070166259093691409269766527546,374785747035484401603123771,30830500685096632955841576960924220,36158356792969037355582,2476113429296366249257584204351,36159095574643086367298,295010370201167567222086211,36601619197035313535563,166172485720110228386743467371007908430,769323144977473801126099337948869937139971757191109200,696981373615926269470767868599715203160659,10304702164990297935546492332055127,3050435380791761079494198991448,284125314881608709078587993,51628402314331883357586897620945310414681050537225270842792539,550804898609266247932789832295062168526313796029454945,85080896432399606901774991719746804325,272040779520321841877621351,3723878398533872664338930375273,67797524626382444011397843746247809643,459410703171492704633395821,2327604145616478826740408556143,264782501767774641478081137,2268154009510857614275298368115,769333741711968798942711980294385936409645341195541129,3070196483124643542324197759636,24989077542822274594695097619356310,10385792160306032874741118528527032,769333741176652891585735066312153253000800241740061389,11329769548186845591846812948047777071921044188,769333741176652891586221863940008638982285474035047145,6302382007719140487874329509624363174418107717016941665139,1911583752734730963988171496326,6302382007719140487874329509624343830128876026082885278639,307094019379952797156547505,93912810202228136179899272278982029337474945948604,93912587194779475404099779622480662715071513402305,51629113407235198876666507340976593455278227311450255993150403,2592649582377914769239260180940237664679004365115220597980386438117949310951963089597954138120234305244511490526166358998,232516856225867188847668559373656288404019335369716959174072152886593025907711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 80800818166497253877120070432968730484142121515289934825006670240334762833876634039319275937893666243373091976803332911208683053235954850784754442407593787159650002626054933414153216994456221460641010647288465358549587263321397848113405933075338033812018398450939666019369606851415305200683841134026739177170768969115721479423223871312515197799477054576935827298176204666934058091395792443629691683161865610232655769023488752467762888926501829934616237368208595112064671785052698995119193163939565502037099501640744530096337386469406507810655800843220363310313231146894426730288317716728987427623301214162751982567267744334163837499190345922468064343787858559657309440971109485241328309622376971522824411165141884465287887189996201512790814511428595501756911912367813992543925718529556711400095194467919975467059371903507645173299235471514192099078982035760163216818204423241353684636369511373465600882548330677795237039502731095315560719112853047216489887936110227278351294169248262846118488393745454858725048456425183844764828279799477531660004466084210454908152345150178472149213172025471815505641503024705675790855910151968889250569761889272246017598543707836217361571388397102577672306275460545738096511198262018619260972621916064752114875678031824077434234848742799181918147328565099429746231941075599857935289633849540876692361645082342445302773398079288901513281069696315483417070889431158289576135042503827148259931580818824282037523453182869316473801514458541370366944478622502797163230133825125905242377542169605389287181569512521194285400713108998305412995437437373583086648276989628440704722974471918260485978609111810416672696499151634250303867278577483132797394532145996626202505544560881067419960952844606120428531789086655705972720278260983348347182660929683759949226509840642885206971138029850673226564081192223638161867308431106685356824006575626231281428452623990775496254099348870086481899059532771523730172894413817211102304674678111459451621427015219391321918218699328105505894686736393739344302220161977004582219741638633940941607453932854793205660169836632719492388967957203193098287757156631695330017278730601710464045085246164993287805581361994732500925590014864219084546161175306039035414367306028182337368313369461074625107208606716672893998731639633362709691797076001651697460474383008836380772682677891571972402842589295390064485299988752476323299093912958923703560863657523191896121018758588710496030149396505342814712904940537758210204841878202925914795414459567350959965569555229590527437309780403477871496321916023190093365315226097694916603725610064662063398338480414408655364362887023959086769417568564398988045884352658148199979306025972909989189968371771945040395032812372777727621363703311747613815163809243025322744300484502305014749500420127685335174412679633356492124081220540825561482549370742006637376710200235010156099755480029275221806491959357625731297581628500051122516812927760360613259372142880859950732599296011381480274905591642575346455276838942721179074552919904713507196644098804)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51628868219926763805993177075436025442178414151211693536615574,93912810202228136179899300085751998330813762149789,226094366260204621716725151,30505982130228099259251362005556640,2297850062753611581562071129506,769326433668526145377806599124697444370531885027859876,1399396630710763351544030790866205427801510,696981374021623979145520266242244528086444,2268149173217337386396398394797,243021246520722781740604847,30506011840789780536712614140747184,3109856503120181183866148920753,253908023169185270478725872963636600243,233348511491954676949622197,10304702158946406833337084407160246,1911609144309572031850236911031,3783299521305122776650427080121,3723878398533818623346989604283,3723878398533818590357076352444,3723878398533872664346716020158,253907698650631610280138872415893888449,4549776740750834836536948293493531763521232323,2060165573882382757501375618500,251485055405562098671295941,2228525421439308221874971844038,1687928825927061126601818815911286346128841,28383378339416203149094406745980514405451063137053388994702513364789927421,2179001770811017847711100739070,17850382539125298149991684312833535]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 753727911698978735126867334675124424756517343549142528397273184452098889640990886322280051054500375218998814117238541270189638104661839589001048992915436936764388381509799681370784295602683381263754598423086923401237623017783650490200128152394269728676041204328327183199411742492760378490519831780321173429189539783109896423348896129844978346663975822375444266409581797321057241961134770790930131148580603328376593598596974053045879666936969257630806814298621835226889227639322587295846499969594198965644237644375057298605330586650228648609896410733326385661556349482095215879562806971903618596145344486091359070066622051767395856167721871295529409186399513587125731987038976224948435171646724488911987812781761990483496590736745772167291258273580631012366722886336724591734215534033132163682429614111968924714692754185181729029064194390312049588997640263365791785461142797408300167372925423963117819253723713610002414468149331690101377134431985822016572370995511303659242361593573966408322290872111902641241377588827139067828080574074596985263638419044284719608065513480647763649873229184341341881104882881342486912767478119389527746506126695782661318940413848175113036055679234096834726005320404094531812856109474129410226863460489588452898526848233290631733275106955657943373031700090044727126249849905709435684786910740311596865735316277417280097912392621738098672419985460798849131872463303978711803752052444597584877231755715403843902957764560661167154269114515338682567793328153498339443869165263956461531532194002361813599898596423603496026684360108825252876535197083121053769924843626374227324374614955179562016421203630056050358603206710962484945545169219815699504129077963199161488932128546219931637916061172128646736338705613938644086035958122512130916319913061814739722999958752457908346365518800143641211079235519078670582119424185360442214986647715615189921145623559976743369847322182943196593089382020727373087065341836227616469107394299626471314560464133315626328111952873905988160588053366144589786441944208254549777321410816973753461234419925934521004068182900532942683510921295964756096581795210593670594318334412796862696581557252354280152307067242028615453556935381868227958370864679768539446709625365750757697362561688545706785125341177298646199118719980075605882403080665537168574112089906434933860016533832088939450660578580315456196566055912229268134277194803176175111161184621944279808526725578078272070755327765363469800948778945806263306923694596676834657195384486144127017902439514606474018631061910104656600839149071628092978897846682316094963325531910126576472115460067002921321623018386083887445679373882099548492038090609163447141892784933710603472494566447605302748292471658789170111523727190556160574169620064447730652969132922123713582986334572564708710149519908346436458668678825159344585246605889135022370800190073101174791241676845377079166743814761628352)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [455782891505949016371011250,5575845161403293275908102450942037030537993923,51629064436231061607306908426735088255144234144410863115050925,625363248862177752031207093051114491096197287082891502167722696633,85080734083975374691255843334925361082,362693684952237913229598652,2228525421439308221874971779005,15416473566350498960768513977294784,1911606725867474862646596968386,247857539806734889492553668,27585225980556892053241351174397893,3050430544645670673623737475015,3882326258719940343936451813321,37192960029470452228043,3050406367162404153155515981772,3050432971794649077610860650445,307104349916928658944434127,3549205980934086608,11463949755584996667263760215491923730031615953,11463851757588097386547020283890872529903591379,33649959941898096779220,35126834603619243171797,33208084958790971989976,93911516584762773219031296474183787581154795364313,276876482798848542256013274,454574999820961199659196379,302264220284781502705278940,151133585935835589569191901,459410555597586292834475998,287752830210208947914612703,272040630973543352835121120,372357417537512892522471393,284131661318247369256574953,272040041236183747312164842,459410703171527889005486061,233347625940143951204360174,372367600176287969400627183,302264662988605082016063472,454574999820965605759786993,251485055405562098671165426,411053227052551430178742261,2951402603913293970901254086646,3525789856442185959491767672823,2268178192159897108293098446840,1238086335987392001253194375161,1267801730861713414372449492986,2486073775323033812326495166459,1238086335987229865071686885372,3050430545678850488933465333757,85080896392775853795364032725237669887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 383629916625269558718283439988381617787560898047678080126433459461287412190717282375367026913829059913674874346913965226430518706710263367984700371615443547065699223902487288918109092754743918090127531631671589375189687197331988574545463343018102413916053418125302557018770921014323029810233131398966175050454041363900212785966927002678260514996397141952207748195059178170744721512840239453532879599608284172251699460370325719764104871764433051238268466176253473037825268635405438385162065399620142138641527411597229189658499326383479025594538926434948152388235418941370308240025649549599621545434184055297412393916067372226931700904300930285475000401781777166589654006161959963363555347152914089160446101655103275075773493368407231887314198958802782805478487023752849750237765005748233083317712233402962271693798946180161329412517883926659566963564991299400953433777640857586279185036277712824366685061065904369789374028308251274884359803803216905136095442223778820844225299002547656685306719034052693068494100974658349497554871574141930306228590991543619840851454107473207103049998691210505637771733838632002197235362711088859968959410575557334772284593108213074069744403481515000209193197359314263632181805557674031893632803311790176416118204241731705974189221990704816530050766320089480740947049127532512845840263821991896853446605078681557168107640828544963212014968736739275177515065801810093136969970297385079163491649694114245638135572033131987384792378748433868805958927146627977693541884296004978499982795284225751063567843152311481182454551317708478480424694295749248919875023301244553232893245405348709741514636143660359636754114164600574787127743121191720938310150139855994278087221628171566062019792445166894301279507780833018803597440567970373251274981524997173326692375153873781793892818167435352412606809188040449967931377679475333962401507795698626687378290406143533379273242531832465756499673240165379578094679907900921896732005029306004524119407373457164601047106722685337266939453686316072629816483133078818184399205740189062647778182221367233584147777317638650445451035799392549782557967332412157645936191481951386472974909478444817171606473611629693449986241770018251693004450520970152436556223922656581520070732812497794107978188411863419284979679087368153044487991554147419452569809847127778720705737308417122764221980426010720595806280328403918655612681879948038495849851209236707138473797680985874512797453861277433668258200812808488559532262324825485816113787553333595146193136670264443451317654729430331161501703126571349125913174984849234138013335262589888396681365698294117535549710272129792404231178426169346833594024850368056055334875979347787137895651246565855852633143409395646510585634001434629752629627104565442174274337110815386641675085115800457238843979491014926525498734358597821911279602859476680149766742424437369875130572969315887295591865208770369010778824379932580271476656544800345896491835402020719888)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1257893376615922043660958736386,93911516726327550640607095329074162721848525758467,769323143862403874093642003473522227097275193854959620,769324606791321568133139026141793836103338656142106632,769324606791457685067997106401061955848223764564844553,3050430545678742395942117089290,3783298311641415384663353434123,3723878398533908750318340186125,3723874771756359772857562865678,3050424504739029172934121660431,3763488853161210071018967539728,1238086335986941628096317267987,8600633083084024112648552952438804,20852614966144051530118307363594261,10304702164991035805239073043882007,10142403270453049909069244167626776,10385831803404904617226887637540889,29856964834787577992600490628915226,10385792168764086267347447485276187,7789386226204146541703005213368348,10304702164991478743359784409112605,33832327020622881016240913838645278,10385792185693475230774514389131295,33832128924828120053757393903427616,20608176124192823071773857920720929,10304672454430092956103678298136610,10385831800987052239343518724792355,6302295204386216230174181838444773313570894546365870415908,10304702164991035931339861804752933,10385792185695836269885367168311335,85080896363065285472934564519535353896,85080409565416877166995646704291881001,83086161774936595842370646887915397162,83086648750910034172654521025814077483,85080409565427757499354152972433268780,80427868112026271033429461185101340717,277154422972770233947747054236986679342,204716122136632397551486338315661910064,2052663664323876836022251746954880496640049,1241490983080968519200789682732888321466418,150908519295942633622635095421118501153317639135283,1248192555934793988723529972610682611881254232887861300,9244375313765968602896380110397918853172734368122965008437,63075383566513484944581720876392056029989186905497731722256438,1881862311311949374133654462519,6302295194520812536571791897947080554566505422055148265529,276871612173769171545464890,276871612173775768615231547,257528060955965180505432125,2436534410725430145565474988094,2337514925536680037839022497859,51629113452140934237161418294227480657846218167315179224342597,2505862675570295097027421446217,6302295198540209691740270926835296743367920731202814386311,374789290035334453138759904,374791651651070986844610785,279289906552890390252822774,1743228743095197694121862144250,3109858921414614328486222700808,10385792179645156549684050672263441,229723652998932800272769298,284121477454383237738668337,461847149182795861154799923,24340129601038615233457584094716234,577748412356550435810774641731773496124248493688955258,84415795537755828520043395090938601916,84415795537755828520043403888373801405,1128483882054815427291976250097356114758292156196823512,146890079366030557442249367263327887833,3783433712218764044866278072794,93911695175866551690083434333899274337630052590043,11463808176850924593961964868588030860104311260,3070244840157428127491186434525,307104350925728376260305375,3109858921414632362679431143904,253902993706008952314042989545632244194,249913362864872139486688504369450328547,93912810283914517003045033763937313577218313200100,212796772756690750714388965,2228552021201900888468440916455,374784418923954293264589289,430393531643407235837731307,1862074615858022673997233529325,1267796893830737750308275659246,93911516584762773219051116815062404762729572901359,210375526448060995361055217,34536502762275232358898,4169562199379942833079845462515,3060342538362442620125559169525,93911516726327550234849951233956867096041035047415,299839283726515937513873913,6302328134211785162452824757239870113741728562927212601851,769326433668504348696725990627381209226069474738348541,2337464144601003531920529039870,27585225980556892053177578963116543]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 258149479777700190622286064758219198078979854125630561842217278785272890085799575333405188140193984416518537655690302858567675654858937098401101250191686754389646429707644240883106511430857741316440836036023440123562376834288878769438827381336268000569187899045060129012327896415959127071568465705558106405864010331082244990953484057457097728633216396839634143717180655624355425181417027517294437053335002326623781515047485980077390022438940718445994280301733461212560631018375151878693381302541370036467077429267522966539139719598428268555346101323461280141033541390972753775774766764652943847907544337683067981978717442878638682779260336662891061021566556406052562696441960756062773393337980754398532496747537835005093412553503863561262739938205797974336327877309550746365726722250392691916323822195787212625568596995689380236269141320877607187913810681428406471458448099330296311085452763235462047796214747380327419664456194888102645553935304483824286159081014183267509840602836332056666262212097878737321461548882676408269783085161482933443395539976629920656156235589093622260386645227648574353451147066017337456557688151316478346065511635725932415763153386665674306157467219299629992534339939685363022321661759021005652479563722066651250887838436678740375530722797989895122912441214119683761984812668101602452401573953401590156596029217753338576815693514978002724656043282924845983208136367135371142344435112649145324386465624622465020352776434426062392300612075693114761863267962505182546642386982336909072933388855699112630275080301416690418658663552651291675117438427427278008211770552626421813078698285503641645982200617278372910818015881519498640092854703554578424001021964121788379021593776622191242992653624811171563407527746945289679463416467122357623782109687781292874519046706207474202422495446314510605060085162785336610593065763507736635553301989826860361270357169542785557963346986779823810028679150405381716731502436464131120868196641768625005962891340171503273177050052937609232879357951430566886672642091571490790314324660385292113890491372011187842907333942311170994185524101062204570982662619876256678742066040835246766417847916208470147812090064677257517589192091333933055484224825140980066963359858873168087959816961195021479836997126465497480057260016504167534210729493744541190156687426704585870822079703968458046011954609427353320882258090509775044605913160749047682603041262477515045239585528933065753217750244165083632334417192351481048995598645235865351320524298094749796173530707441746440581551670292103643528917596971011475619729627573738324325205868282099358093471236252014126755438865716885064281514257710793060409382660391970683507752331640925329151861438196089757449367607145327695268126852460826444440927092691547981992456852816120152333185226603953798675132803298630800867644386087307275089699379270481810887659876507573247201761438049232562082609431649567454721391743559446279870349620898667848580682416543640450002125776501977590704129887914771513732585083518635657284766227378312276612415243437770718260138312639547557217616501503877479596114733474649106178290493832044169508813768563735964918136999644178415037455420354082572681273967642654127876953983034057816166139011271959599266475079121825697044)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [372367009952535204732903938,374785747035486605189784068,10385851610443466391306522017341960,461828554846755158048350730,691528875508913310793031386910261880496654,31288920899224704033296,6302295203290089980394609610045039959872459949186349703699,2079954478262417324638456095252,2525695110135119790055116448277,3783299521305050719057461846552,373652600636671392046749161635465588340591245740982370643423089144500734665256,696978714916476429529413804364936370364970,265992165457110434103042606,229721881895328943919571520,24340129601038762897482166049317441,10385792183276066169276841876660804,379621450331966117467988549,2525681805457057358504417731144,2337458098201018027696659276362,631635859755516942799583328910709858902603,1197934844983480790348695737090046016692815,769326433668428125446535749955765271384270640055493201,1383072378205488852199352480541425993949782,93911516584762773949247573107465659367405840409175,32322569069099636367961,2337458098201018029895682925146,3050483746679000834445918478939,2052668318163444066229437635533237417288288,93911516584766097911752195685574318983244618048097,307103760629918017554522723,24502408684908899884795727566807652,3070244840157428127491991741029,33832128924828120053757395245605478,116070898748993955215155816,150905753736704127701821282953430936052896224911983,84416120086088964778120943507185508983,769326433668368232426400739010495079919922599413064312,227305653569578170133160569,473913974660849086315438714,1822452069906255648387078726268,225993748123297664182642430146966758013,85080896313483610685433767993596617342,10385851605610567035968202602881664,696982703330798950301011905231397888139910,3050424501049698372592063324808,3080149578991026780494838080138,111000923440223753814856438806688113292,154868611426354835881235007183481545357,3644748160043960787232238346905,769326433668504348696725990626172283406454845563642525,93911516584762774111506849935350713074886733636254,1257898212318245725861173306017,36159095574647381861028,272041074794409176534131365,3842681952546502449131768652454,146232605647891251157237260398805656308,1911609144309427916661892883191,302264220266753909519622997,1951220803582507877129393447802,3050387024349290323488914842493,459410260377623521054335871,20852545597974175353816414415070132,6302295194520857165290760163417545293425012053662322303929,10385792179645451697589230561960891,24015492190628864643013307981308861,2228539928253725423486414693311,212796772756637965832397760,615302305899477270910535196570884424836034,3050406366572054293003138376644,265991427082939928335197127,93912051998678764245972945452934188348943879545800,1904778991159231082321874661395222952433460399634734407725990365996056968823481292,2179001772729515266772325409741,1862055270388235384555915584462,2337458099824367543776212198351,696982702600533162111968560114199327712212,3070244840157428127488770417621,3050406367162404153156858848214,156175099959794391400299129441147660712767304473901290237089160396127604963750533657240540,17850679645947489401656219202364383,285334240503053958723576800,275661946304400851691807713,3050406367162458202950262367203,3070237586159788581946303751140,3476289180570295207458482758629,3644650234838854613822638236647,51628402233512668307185482720789965333550557303737444336804840,10304583310648117730904779124876266,139579116047406914187329197901857014482057622168555,3109815400085126236027799544812,285341177433676756256203757,374793864827864733374981103,85080896402679366139698865363563619312,24989077507762983013914697401541617,3525783811222792113366019253234,769326433668515237732467460673928368070445845473567733,502931885031655349085840374,28042221911050895467512,3050483746679072905235707634681,85080409565427757056632295203404030970,229721881895328929153262587,696982703249669315519380788388262011249663]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 402688467147295457500993455651969876288956427906014398453749053322952591587618227704896723019469451948168535840753386925563306426821224918634509816770367317514517965827880627889190331335134293219131543538023150642002655298304583930287250697588193334589645444880758869305538766494352342974381239791133768800145776306196031476643127928796631400090042039362590808163222901979315682395787645078522551700865857984451408347700404770438568048463348194491263718859057706930078592300232240203832557075076837736327941137299740790288403165114580707987111533230842657095049630157919745142944321599001459336787086671885464021114975832377578597626343336373819815169636012917729197210693595712224510483146170814130160560738585426968845555053923888529740095461710041986488183512502095154523811882911074465636176079538249674689326556333366093562515549000472595081171523887204838481389267292999149067689037902459043319613845066721515107022964684663438547413879852228617489738800424714038059161185348929696121445368300067472841493527184241999767059847998492794414211929819304433802187980532798782476182906720560693439457973824542490307424115945174767355938697174499587912295697859725566968226514006776899898803161076812860182388145739492050181370858362067108991060771170918392975022726607648443029161406120631501778768394402804064617772066053618643830973208083501208925267249081869113117352433625493347284002474035134370068263016002285842030781346381241592399671250483125387068017717783883394978853050744931743558452647581357738711844986885255683497483609048618830640198446000160456897254885202706572683417607351714953546100827508041551772764470826602114936196063801714870868283336767359797204390595182761240187684000337988237465724915574095990658002397967163526410284855672017170116055649333343840279551655931866347469071352644413088233461949995160912095283522073486380773487017937901469778765775423396716494856920328143203960897769586176446677303324926236515990081054883787026047073149191736005124579546646995884103461339170518024627234797073122645637313667256300063123068526283397791766265570166128854756093828647685611682623474148583409930520844257660231291149581779098424931932230472767637257280939983261647049579575980928695994069175491024039697925707500318348216583998202101817619417851956248923854233511005358623356801270470950170179179857645880183776711247174659788207338090038029708819535535643366315093680150084416971672313139552057862692294015216005108272535216194707390506199204471367216761537473043053029704284208070435812308446404747386273357332047852900790312052555562898064139368269920418088249630250659683251190110175952446045403844341389587909686737510278007900283644970245482637013254658458827207191741147465161316302193455491127368547848292085644095291990082199877864021000911209531529100456484853564252655952726043545141922530012936081681912876675390214474189877086079340655527723600874159107255870730673694860772378765820841192696557975647827399569598838114940140468824559086090726966235419156917780107425508938014895313671201384200401604186915201741604591911838376515916272298701857491318726682152699344682557353812194133986629343479782319675739414874955185229521163775996418186092569423362060971173941)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1257893376614985299336512185346,3783433712218764044851245458435,51628402233512668307185480065011568777902287738170248777573380,51628402233512668307185480064362472228911809652930637474178053,2794064042771025744916322845240981560850585635516485535724824092958491658500121606,143603999675938062637927677787648906803047240442887,149084630815928948581191495918157396552286555776011,144700125903936239826580441420008547493318758147084,146527002950599868474335047460903901267888673825805,147988504587930771392538732293620184287544606368782,142142498038607159719723992962755052208920876196879,143603999675938062637927677795471335228576808739856,149450006225261674310742417118514038881670970614801,145065501313268965556131362620365189822703172985874,28383014289621793994375338253664168060238034015596503811512999279721653267,46051916349210667687664400615373892663281392499869635622623659741740737556,3464723424026097899709136350891748641179429305147824577701951266038806,2327190338966166844968484731765666896553951218917786217160908761196199957441422359,149084630815928948581191510426300591895924883235866,82162260420089408799753436788999483942724657938528142306255899,422939871096935778773087998805308985602030593386763613082707239964,51628402233512668307185482723792078906228163551026042057663517,82162260420089408799753436788999483992291206892618876098651167,28383014289621793994399286054385650059065019601637031027133742621906838560,34236126603505222483576098213244937981498862604791527532216526124540372004,51628402233512668307185482724765753421540163429566431363277861,341072270846072478627480837026659065314631625740475228162726718014821805270077,2816385694548686008334461263758125628979206295597410550012139946736316297378931775,6302295194520589392974954456703725401450081706511010309185,40640947213326865678315552018813437806517665594235783488077414749746373699,29856974723800339718409384119149637,56377825827973983315019,430406665797251917004547148,24015492194255641885658020816921678,10385792183279755500077183667577935,3525799527258447132141183706192,422939871096935778772463452692574771240394148070003627830230066259,24015492194255642137883793501070420,2337458097758224101338476225621,2337514919485463383940321649750,422939871096935778772463474473305278327124866783387790494633436247,3050464403865887000379123704921,51628402233512668307229043520029608887339790025570843116119131,461842574390338143584494684,253900693147267739824006243,2228553225847157128277437031525,2515719046891646965199987909734,1911606726310214734813867058279,422944893562994741810029489992087046964431924351748790627805602929,2991069877462884628882885387378,372361697218184384223159411,1236242590072362033366382571112953186400325769807602811,31732093114755835896956,51628402233512668307185478733105958166925721304057810352481407,4040782583748739252703300101249,145065501313268965556131362620365189846896455394435,150907894869629232363822154123395178905048761050249,2085376634133427448864734889298414429512848,696982703330749432706229756585634296472722,51628402233512668307185480062333973758882517921854448371639448,13827638161251022980858019092080544924147721369,299847252377682208361981082,422941278075090592091717562403543479159381447218277363191222281371,222465965398034567656088732,296219591114641966700995742,85080734143412214383964900943617303712,93911918172426176480954662316263750323263520810145,10385831793732464285973217432347814,1911609143719132115099280385195,422945898120047543631159221126708768500063016784447643347685385392,268409573870074366037435570,769323143862403874093723024163539608565040562117977267,302264663042668083249226932,51628402233512668307250826909317156205812184649467956356654261,2525631030572381333703854171321,2179031998088632935745348805818,85080734143412216745436372754591622333,1822452069906183584194627413184,1208826539343171935518875293334841816458433,51628402302359261766138951419779785414875409643676115092022466,10385831793732464285971018409092291,29856974723800044570495393638950085,229721734285345357396649159,51628402233512668307185468099281892837886566712232939666678985,422939871096935778772463474476628997353694473319100867860305683658,275660767766421565703627980,18012661625412991718696917985305805,1733325223961614385396864787667,149084630815928948581191510427776403521197127148756,14319051190288410355819790976881922478802369356388839719972716781599670008659317889217921909204181,2466253429425947439997687833814,229721881895335532666103000,26861486124537537537245,2337464144601003520923533878494,51628402233512668307250826909317076945004097922518156744795382,2337507670653596706383847400695,2337464144601003534117673411832,304682955638128525574448378,2228560484125450226187356775676,85080734133499023252970383310096311554,85080734054256347578266549795394037002,51628402233515592425764221726580272818950290072607707828495631,414705920141245082912608993101050704468106458856780111860152411419,13827463931362977752884127466519889262379869468,28383162628575265561393452978352377297741502353763145337962596996828800306,3464761280073001577175663788121867617014765689581395687541752913896860,2047261022652468262642584663743435260536221,152004377914994441084034343135839829734564820493728,28383216559987936017650179445339195186494758642543826154188461482373195171,684581524959028942158095693251822398212328338226563589627908367789,28383405279613801818376097648617446234458113293913813835234615481100576178,1904761800289160862363325708762049099227088168748208235736897058915022211613402554,1047155863741514857999390086618931474478104684692017975627870955217574859192133572364003354107,51628402233515592693509291678359944003126881904259599605343743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1066571522495195939249871308554664746694414341767357341671122986212065378324390501562171664175430967113711411840891895573905790185895404586158105550438555937880025220546831363236788000218223852105396351126271829907506856937506253847068637109107284681785824929536108028644620665593543429252684215401650971610752709429184548050337996304992015060690281238107192074304890798343752932837677491960166756674024395279065362807621723549526043110200197719099596630024617204628924252118477104496607022888148592330558736023995465979135842241204809498191366203903516649918513189879045499500730097094704136396177197823049835863250184971359243395292516993313906917766650739662465188329760795616891456703709134581621969436263664263218954137860093214870003968289539443391060900114582021303999761065467439316743726709009138065621215579984369753392221219105936757248526376791506911677418527747773933639569613585897886605734768304864233204680164387920916081310538183854544117637488778211522052174315605817741180500208952714490300554780870458972599103060053458368583266540014354845990167738095104765493246777658526576231804878198858125109785432260444803387926520968777290473479966460805225962907942013498013263326818288275035127509447211771995218785415165314489398226373023260042515660414667353582015288937919187899472166485313365237351497039019147140137234233596534496288321043447375274008938655355528277552226367169255438670527614789257398253484392026785451691467075177251065456646975992274796262472738471689661086041460557417245459956235642910612013602044116860780284705194491503586568655550241774764725482035140519544176363034095246998304522094134929530056372817241358256092740519106986432445113200849057764560692846707505312059496469296743397542467449561465497952282388019050663272192186188866717616804034625918880051326646747745403106407450772343610393054339816747398062768849467946731245732835800993439934903342326369395579488835687783987205312512435997604026797882022475921778017262401261898077919446366890227759176166601507668749939761829165737028264503339759653078408868259005602450086900289559934248211276555983963898958987153948035237013645809740790858815755968584755712935096071763329002162549159231898129426368612751812811943493042641622515622651838187994070007753010823122388947287213422346450672319735688226032771025872822109658470261233736083462247996669744385280605241079230545274645623669629002603523685028872104443717788559605862755812070036721533116170417483321803225123000491306289398644542470694636619871648478500686754362074247797100357956911332140304396887432213212475074855997010710074048298967737089397746784573032197367472771356440794931746968972004113121278762898145094333359246305889222315350746706045781190965898670965983323372389783041419478455094213366399738759683514079662330854356017413054315484757287822002257288401013349764373775218161335126826161426524239402922716737771191821770299137322701385894739917876926536160883837479023040994121936286251234999789982097178665247028257851844113259560427970424384030971724420487290223011805710034120130006514789847662221026038994088063439208510691731738489749425483062386112492580046046645661089822952684102074142102143974489503173451010658082567964744350829382750873053466935051445486921242775542850021486478420555260249567491331929853950702291667143949038639466946468)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28383014289621793994411258676110967816654317341219674904467517971118564865,3464723424026097899709502350847182798952740843458611002422773453891100,942936749925456799483833129413025721303803449430517414,2079934112619932664508394110658281942754983,1197922217317510908366776504816265739445931,49819812197221849326951914746087206875783923252540755185772420,51628966332569741862649676027297703936272122850925813039802315,51026462504985913130026939301638707787326420380463266155636715,10304662541230549940045854631143405,70273306902611400211752816253254538693779217844286511469037824595310752463040359057545148681261623295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3492722877200109172555006228167081955583091774538674146203780018746219904715310800621320281755516515166748122963483117316955486664374124770356907826334138742041363114342705588876059048610092026112754825537550316630500046890953380221593191327818076489381224133118519305861588771737805723545650792134628239265723849276178860425132396220276421142213527697343962908842365765877830997087336546557340918407014381662016819912127533125381047352877304371746362712013575328423895639463059419373385824627065275105898949169845256993560862177502045686518348507346732353253448709686760500257419078159769655798847523069089627836038428447556929535247757720331196220515326971083071793875166408452797223539175777356169952394415919057778330189450189671859471067256400970210453677753504131929627554577568494788035422582414025982664874004165658254171865315550773416231438077063429745879587929297903238129075177304842673800195523338420910375162811610878654495555972296667428270999340686243914114323976419696125471285409956711801390104281137163875852831391133404533582716130485513023851958194404758286127379694258514913177267782411918935612637015842408622465904976631988081250752648878169034009079023613814956302897740348414625761816763778919454558975459039535416834453029548626867120481178383265936455423605509966467481928304052127814123457093115972014552595006884264778945962432042826010099792308801238472751581648658189672161932904324834570202264646874391939207870406034329347576148216298430030740504386252702946775199651626176250789649554897341887226507456577591989609273625153289123367976885415456475371996194608872054213024335415228554157747501682787811554997762340413062438899653493571052362564103769463868192682716566512997405128042812354495599693859675313318114071278085653265935006428251026161766103634477222171312326228420879666145634325696506801234590023948126805038985739622589198448016547981045155331952235149360523419014655741877364472561183806891591017943425079253215218079904097556027805765790215866987110299992103786002381154621921104296629743603054321498696298551004266980143933031578900588075403621753174266207182849677504072295689560045399915746315080097662164741028049983120716958724470478590631148311288854216573194779918340608811976097001711881922486988307185361148911329279465741805538279626419823567724993437065045618388616063866312535671267064611519154352498549516535770094029220194897418084853253197731336443027084192761181467939072804537285500108259561823632264642514993281044176183007042189646935680208054703879036033225673006349273582644015770378435959534505359750714721146773514722126323205301322873203529529405963500531093294492722843201078603868124030788466131893491828718958927234058303338307901413997729907827705109311614278352561934742496228303347576523139816398919645824979754)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1911609144309572045047866599763,3464761277058938258544952565929430377323615130814944201960195584469367,6302364054268767317217978030675989248557442502981418920335,769326433668368232426400739009286154100307970238359952,28383014289621793994420243258140121489020852989612941331847362339661883859,15603727121385763509105171363081767378748339350812450127542952561241878634138590980593,5709682307679341326540522897577921457736133117,51628402233512668307185482724684257304511877381783930208987647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 224894067778420058407697528706730075466713204720259228177995736132676087183196276078539309862808402287446036042906797048412328806969947048146003779805276285097580247581784528774292734729305335433332341020952471763851385956517066090242583651026838308503121944370301823236331223498687742005206794490376985027848269781955757512520910714541758649590235113035538318245365827333768730774214040351247806191793563280225017229159974604678203885903122479952821609283842534471169054437753090604395171787245746095150579487573367358002067300937071888862596338523020882816395186943807126918114653475956228946484872518521124287684870228950808074924205837209001237311161112196106069858225970744678930428905321355088532094590120964774737295740006768978418332854832908800648834519358165653945422294510361802523639706257590025319135650898659078634897050488893575216266709505793396370483012463017887771145614202510223870278637512003143672090845295110396784797275333967183572783738784294640566281338820225271887132014708629826177803780338282103676460636865065079213845435736564147401961448822504568238139333107097148808589490824983204825684222677972290225302620946218570864727364566291665401736470859919045878569240959506348359050627376173426342850601836943413961194573725347013257331935596398449603589281650544281841585718177770591908361231505849668399394034814547732675761479095233431140057181787608629575192483584761277828420628297265445738331423807806368391528254490700170491544956344642503652582342467040577983985761466681240363318947519347113654413729461363534578591766416811793667458880387771237997724285947963748933423951573115213271833539356420601852257361521047455531041587646741629020978678859339044764695066863931972108784958141606577681323759471335291515626728852310956454543309270018479907872442725039135484335770031699696240166186666499552099306259921089525663042088028103663068828753670247805583034358123137185961139824351208108182966473993166577928289474799341761481629261639815375263787730859368617644209284259049033514371372085341117752569174732640017679276715560577259344850455621189181684261810700734050763079223562546044559729111701685201459056596086795955687368687391820172400204058362081464162112687725151407745796752955915340860884922505781377801068514545721733492535575668686223889647785809717940253450865247352513007517267023550727204681134607317453215387236022827500770931963389927503361054695893970772248973598642247539415527206506678945891293876559964502544761871138427185777157049165752216725742535724333544131132724826069449244635124490671067693757582062673476539513942282861415722052946397244949340739762762181770932991461162035764909847504222121654592211960415799659871315797524929938534574540127968352327158747327249683071486830390424386806060770274466007761595928360)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [285334978318753916881775129,233349839945800144047221287,927947588687232069459068608325215063041869210066987565,233350430457776687796890158,9220421119245622115292469123201756593450967826067097201201,93912185841261578496507001068666021216491419642418,10385831793732464303987615941831224,3525793483219698919139366251066,168832077873166113074428949717641898556,85080409585223917500359771730263812669,30830530399284500387288126004832833,6302328133481212787867234400889478362326116722396999887426,304674839881480786274298435,307092691448610669678832198,3050424501049752415786249103943,10385851600766894692003453246679625,422939871808046646503811127433067668176719637774013585343754447435,5709682307680071542865517786882694772717398609,3783299521305122723869572934230,2337507665930563710560560654946,18256308061206286343356868947585635,26861486056367816616549,374793864665728548914571879,85080896402656396549126187409244203626,1260185640645902907242815131148271986925610843676158573,28485213949601381165679,2248733440337309546491374829143192973847155,11463868087816043107062781066107247888957090420,2248670961509706490331322045985120718826106,686227028805176432246929416289536545623561628013290287375415716475,276877220524476501689412220,276877220704646869425498749,272040041650622666780879486,227303882646116099047172735,308310325320560923475389056,305891439870876066513070721,308310767249662008489847426,153551437575069246501988995,374784861591768865961192068,285334092911086967051561605,1257898213499882300444222696070,1267796893239991584389442710151,2971207226689175993126226373256,769323143862403874093236325564843621723595301006781065,3723877190198438989235613903498,6302310171990751602312229628380656668024488658643617229451,2228549596708515042955090209420,15416433952269241792575318232869517,10142205125085246017967721440160398,10385851615280202633383372511423119,30994017786378045936772819428780689,10304662541229516724192953669790354,10142413177600879592720896381069971,8276074915343750101992632363330196,10142413177600879592720896649570966,10142413177598518121249085675252375,51628402233512668307185480065011568754930926278076614725380760,85080896313541645765621162123046726297,6302295194520589392974954456703744744263195540577805609626,2248712171553710565360928662068665895332507,1050908269402537828443061185261500811160220,4179214673279446103952160426421501218444685375352244687555446528158365,5068976840456377446371050874135078693934366887459485305998875967040158,137754380133644461339352569591962416345732710378143,93912854923509892045535356949646174256213719165602,26861305925578472139428,1257883704913064277951489747621,1257893376614931234149139491495,1257898212762012445133373876905,6302322144612387684416599612549127116499322875195132914347,10385831803403871311273408169552557,10304583244158525925768669290605231,10385792179651207171816620146731697,2248670961509706489121953486469736703077043,5082372886628992537073505431880222302165513518599299137425386607159989,1372184677047283867656652486919145144265432,17038466314380726829507958728217999091294251796,1911606724244071301171686976284,30507259758101234074321958974565150,991013917930120903529706707974234385885983,307094018911567440793742113,2515714203366354531083875953442,280462349135926303327509579809913252616293787016881855992447265517361761430313,10884026937243897532069148304969246812118625171,275661948358044484017236884,154185807066059050047375991877728666350155391416317909189113001717401480837444502975753114,2268149173217337386396398955419,31584104809011551579037,32026826666780580817822,37192960029470453771169,307094018965619447447628706,2693928004244625903118235151267,3773396000990839734438347647908,85080896402679373814427116549086620582,2416735833167861145132461108135,3525783811222792113367361432488,82961315465910088550997001943995430036201525187610367925037996,3464743178518264951250071602119957316402209819291646431173822505462706,286550102550648480237824947,37488251812315718527926,1911606722177801755742945291191,1267801731894731082500184091577,93911516584762774679523259980529262840775546940394,149555918778703749344625641970375338992,769326433668428125446535749955765714106128409084734449,10347442147229488059066255820506177569214140691265243266877065204158434383031412877774265745419260,112546510036073913113717910319308711795675862051839]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4662098859338458606576034645192801105089407243985601067411625090410664178701299807239347729679941920302511286279674662792523838767178178934173429847356178363227731334352680985665239147828924161311551554219350431384845090506477975811865005568884291637977803425106676415328751902429050734825473375217896069942818336358714838425365069500921099609549618604862323734881549278044946408782308562460169177509563040928358911659836101385439249836882815922627292987824658296596764758461874988761797466265127409347606832140745402486244274915617387279635078072440267812567244890013964880768764959901063431496212176143694185108317660590855784120639861290854012470066075838617105969291098885841794476878505118886486021709809110364884966323285977636276670382714899429622341516685904684686057982145666210872899059100761804709251225061850099455800414236792831267664365898594901658984154127209499253979707139299354728275076062448966608798724774475080280442107826500486536152235456805386334295043112589105339881579426864715941642081166253136165568675089419132703112916645509788033369787872708783530752261512162879911405749701245408140291738925678077473370633087083402752483427945096130962277569228253433238510685334771607129279772456113906697782052194664397752145641910360188739827922101941490068782774382532013302501642508841145906100315848352226196227177242700100539911244171068481437607586847904379691567470894747385876070498914746137757788798311156510988146914791785418703169754918643337484257366413855900119190368250447922748119835312463228611472685444183002620933128213776751236910757643347453254178865128058352249113331563737589404381963542417673002888794532531370017406796568613134657193738413427326510028399418666328503948067322153219218993082099181756730287522660668630654304136165650707936342563625123165029411818735256721528469242230840551236011745830524577820035739152667437897500457277355649935207442768474030377709378650744508805886666082513549422379224431103041449701927965194160218106016568930652105957438355749969208693145016633126581727774448585793144614284091646337432364508006564528951631364209945999564963804367961315597452773197430895722377418646698967243031869945146099034800336866875646241562151679693077360332832910330627165748810284746764802125767566334821067170207189495082289594693554639689201481791504169444172398690800288212379671718163735273877478506534303975343833420845990695908481542127239653049034056702221039536892968576832192896519238215458169401903033745717639600179762606533684120700138016908486453188702237558391454227945258215231197174968082874253111708530385533017771048628611157088621518899650412072893279214364362414117879212054848801102928493429291173475014256230727979066629560475229278777268822595007557939136055630033864988517973035885811334989672335315295944700766673825110926815209168476694789661903670780902246507859960357143760917378209612421828540936503160672888580204773786311517060311975149035943091408109649999072128543535852607620985107009152906573923591590732349504367494964311279327330576942563146489761506325023955452535803332071520148332329937260289058350120770444532811420569655474164191335625069505469277999671864120431364974972712090130932398737160714287283412330191434436653963582036578005531843494921599497495100696078277)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302331125540261369471061593266075240187524806192519621689,233350282631620319964343355,2179007819572727036320462286204,93911918172415542657037911473250455051877551353235,51629113452142030363389416471416133421470755379579921173753237,85080896402679366139698871960633388438,110348280337824833009084591246181799307020939505049,11463808176850924643496491696841951030367923610,51629137963086832225663172677614947537513749265010437566148012,286548627387671304760995245,93912185781361248987030143254880388644786960772526,299840464750482204120493487,29856974740725743986942751649836464,6302322144611763203659350172812584544554426587145171545522,696982703330828668123036808334367241252276,310730538034866047061601776,422944491828483675600691320110670513244651242793791336839718284799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 28952286211758687614728959580257729669938905980955907389548687574811962207538121098397732060995173087660246820704213227048318481295572294406320453085578156281035282717872002562389774926214963698071538591459100845828522528215273569637872995324086026720643360491510574376745917953144367134314399507085648908692440586894782707043633758498743828599722701021231359506779598231648353883366608426040439807007181915323582481187971375767039438944384364330520228459558997488319486038778255257301219329340684880565403235543811392886166165477917309853818226402813669408795239531159438922780068347724274966580975847809021135854223768783300901049198974964964474790493591819524353221519415208197892115302377968139801588865122164878223243795599741429345656392486240240040184205222296003145930530884637344630934629393153597895937296556509294088114753540492563133135704214668591451649965253903032522753975433992217398015826409758009910764520167620854891203344673614599038893277674381111190774933771891779074670978077047717327201451288277397190642588179425641791060157409113750119579509850120106687484107527300737966544094394821922839983514374334488447758791221516436272793819237021164123867862866678001152895083940813062694080578375165837859848772203366436485650665403655573656492213940415856946826781759929072142708227494953330366228075515126884859015277713657849363843367228629478029127661009700301596149897390022035653339227734431345897324982536221879062346535861733075697686440140854984106650486112448646299830494279293383262316671077216089212114566751072593449667866684581531614821751324004088727800206887354338488983391416983487220141824256990308875216602674565429656848395418286099641007144123293560115355035174017603759816521866845659363798909190058387264001055883262183395562903332291932664089332971707180424894148315378940118902141221780470551398912479757048032434180027350831888071323457209129224355566617146544789409230976131390367635465727262063934497298526653962191375143890051991321353344712320519122009606130960194763373797648200797501786418289218237667794027858203811872135843441057456234862333502662925144784719691596245183255321587049583317855737099065880712541555635248548301663126248218696821108558064552023385197411054778343383914558455851977450104611183408267796147560942350641761327150500048551548302018461716353689821438253468983775902208002204128558150623876873601116938091532061929922608848154783836396543840684215362806118593447925434613702850791635809915691473611133057300219346176319723937308712271768592718428099755670298269933218915532005091570442756385448445291624931380213814200629993919281092257164241035720447716533162190145769085657823596033905180428051984303480706623896490466332105280958758702037633029447419996442373593775402326644505698355264070814224194583874158114238177583155869156230328506154948631504032908064)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [295011108070930515604155913,769333010961150133491252878451969578268131115182763530,3060849016373802259172230566382405077339358037307984787215698315505411328701509141,265991427100954327108988535,153831254961658066811112062730285265558747093839488,36601619232219685629606,232513653060581736402266094879809522973558955380461191908850348968842644106941,28383270481525971186549484518695340730631975563157890059920283096955137768,1399390646588247637145567834087149002206981,168830454864505578771565722400439578376,208709403989753979929376268988227956489,10385831793726266125914656277147402,3723878398533872721526152507148,295011107998866309462503181,276868955662447781113245455,1911609144309572031849968480016,11463873532335942300931725925407026173095620369,20852545594347693079003287133990688,6302307178834506269813121371038554401392280573580857225042,24989077562165677968304131447336787,769327529794596226615743026296667513096772960221048685,308310325320560923475488622,10385851615281973592885236000534383,299840464822645351274393461,168826722782243069913791975946475450232,1383072377555996124912960612538766478192507,299840464822610166902304636,422944693161734599707506550639409607522749181851918399120485298060,139218647145058385238069830888149735989216531951508,51628868219926397939869446665624986677963635989313882641051544,147559724025512351499067132704340127642,2545476757565206976544391212955,34978215690567396077468,20121992589560949356204325743538079,11329791356830734733852453841483261337099022240,299841055298357802517049250,15603779029718083651920377501982368132549166611628950443015857193525111646754132635561,1904776275956963844219755448300103530100494538768384541714406256488549400102743980,2297893584083135722607916265389,36601619159651918196656,696982703574227486887171208517129172660151,51629113452142030363389411154341722623369533502460827107241969,33797804220431612358642,2228552017806835285576793927668,1047161831863274347862457424049091116743159715141553587380096614099107351895222631240822337535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1324582701197490201047115451081723890578175369849714313893568058744693016068226533837654090137667180653865284488132383590263311090648108611359991432473413271685747529274378808199623447077635943130881785217713488086961821568236726065324478207880356796005102737150381530750061482207369251559560786569349449881725807340477751804944250759445487673745099693877719270483632869462772572070945641576692545880169497008038913240052881810484953672195300906448209586322663846155670581475835075799560768669312298241058048635588405646663083546273105014345007779624250040543901836024517824755508015330254652310988730630420025624060027294034546344073045711999592265393668970324797376502918603955317966476688818540433701927908221004154069678025535302247756362106545289890542987549215926130072689596348521525492139984219855361179085964465287018109591716244318977112863250877883089424807490101131183395771467496578149866571747898223714248577761704875592787353674944032280469691714757036106664279795766198849208069604376485605943889792952789603620449756763862705871329275580386459546012384270231539234747330481223114145290271125302122506404111456362713401085730737941132981622346772532908073110982475785764981138940183595527298113232423461342210322527335111630431820057380037161039039562862570415021072739711262803906646856474486327779515953999669484149106308773784851572289304275567094943337802748630674344542277906837906252846069425999561240542817823460441113996401660898171788492079991833691285221180856100859965631152776653381298516541894201047632293415448626622790273772262446468009909553485524455478653521641675193738956566430935440841753982320263197964356791715330134403280289822325340279387686084093410923176287561669497224801152137601409759808822117500767378511681498165349668289858289022039124931752301813734109286985437275336543719254924221646656300669483175790515332941992369877877242275659587920991278658023924536497464136735965854740201378633537391526016315931476259573403295842686401287768443165058311939931929992988313730755559180087715835540842279624554704897210666653099721905834528991649444718868570789024859543878830248890552328558306955202093845669612735774695111537591193527491819188680365506584844202049103381210085198369883384015627522370294208080028937488564924159541076290215510413411779428345526175041016720882553708631164362291778646376960592982870824374298107000215376837545643337633197157893438878138116527225120856618476971517397020793257684778933101077800325384099897093627484722937532277152882861867810086010907418650583334474447864379738048184350632606633066443682207994397364916948434645034806602034978721785686042139268809388631621032761581474399922562615815116372295771194136212777741691235704182339610685391900401222477690405217217889570367279250863411541809053718809467971311560520941851532427462039081227529566033699458176877287688191662412844978815169269321032719775428000598773168808554583200911939072342940684297307785983741942867594080139868287336101480)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2456293086350975039905994551394,210378477620868030871777391,379621155166037741365801072,253903155925727317498930467992174473333,15416493386689754300513593473183872,168827047380080501885423518936475283589,3783299521305176819833069088902,76737593995374503994729838088900829292439040023375085571846281,2109692848188682590625582428313,299847253404458927903125659,2139382855178826843498389614804,299840464858430055638315227,373576822404947621430341857,422939871096935778772463387353043248237228301016271747515662086483,1911605516941655248017153765717,1257898212318335824243342094678,1881894954818214500703236731224,307103759801312864211087707,272040779574323240392765790,991017908940453151090696271043806633406820,3783299521305122776650426036582,304685908162022014688342376,307103759801255671084265833,1399390646588247637143501762625324457832812,28041933645486076703086,11330150702989303212666671397215421116844519793,20447154954256502023191889649480052,17850372625933577273983861078012277,422941679686939149634579633075656233708830129689268422564644565367,85080409535713575534448358878604603786,6302385002336619914102819312278413650049711645569880600973,6302307178834506286146675307762153097135168901031600501173,276871612083697178998059446,422945697032016868381807076371541392065775507647524747671231705599]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3199111785371394265061153159606977371287848705242189761116001460381273866635585970127857294464272373735609969390109946236129248088546959675591208463150708224813788630850742846475201152098426937142348826024478534711227002034388297397603636224336452493469866186648729995567651826320498259098934900103957981593641094410111489986628854072283917726703664516771509421627372728123728247322564364493004536654953154322711058667314907325570792006486705493917752205668985714859418949586745928272552647245612836958037426087163304310379212459672400009827180660927329171724439235534616730424011468188653148981023508075342211816167426245593699353419151886574600615251345094271501981227571738859854518686090596035809939205761985871109294897246898014186243191940891575671488753073353630496328574117312601211441750801183007878323941659723003920572059621170274065386935873241469660570672413793960099598986932794958952206539158951131345673854929327307914941401283589209731024422438476140686602177382733441754213138952386209595557399639692759453805890087360172977553899523178353511492911120761890288557698349270733998716933374476837511147004615159124329154242345048796418030482953909518254568301411114080519855007441544943897960952699291556605356282813857385082625374068768183567878090604170636441854189619895825930361858938904044838936446867335548885634887064686832686623883560592420472024138843027668878768492285099091694469987787724685298899020932322939001387988661250356615728721787099322975001774092712704596896002981975962728980009743324574274613540717402941018706756258091146764162842400803957792274632513162508334378360900522167354511678287665957605729884136037920597888400939167751654906098861434213325165974285643999832290251430159714698331240296644166681226704860903517257164223368675208464985583151316892162940604504074306698539475197487102164948367110480513058020893334250355737779320042669791389625245488708917161420152243452217077959588638522629194467163204785970846637610869933723167617935555147813052606964908567676393776168371837947007935336935869003216413522711420101069627969483634980436446764923180092574219590468930326161380113376142525953279385485026901183017157509501773836320624294785983386355627635875543227645873591564961655327051301865387127403936063420904719386302380376906353323733881862970393839036791770499400147844521902482472565046710879211860040366671945851131570959712706990355481037788613318100841866843039087155301951121380651779246432388630357782102562537447389727379323560927526601684809621218187528634330885570254642201340019620863935682500638575169960136889271882247048749601780126670416575462820214890552565643547536222170284992305457061604362319158215542530757397069632968180653303700932016221126544774156542123738449931396290182887749337617245595767520814141793155675229027760271840059264735165693843126006431507024578942020191296131636464125145670627925721713237395722115355197033920790206757986189930164756313465858396685025253796180201723045572921636158724434)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28383014289621793994420242527210896874610924451077211780079967279503323725,5567651926637704077331891278800765026803218358897155685265281520415314,93911516584762774679483645899272635075135429587539,577740738759210812852592736577330068018700266103190109,25475964284228668315058909844976222,227301668748563888369742460,5709671410667825758235521492866316734339265150,265992165457110434098885286,93911516584766762931507234656332131800246038213297,10385831787681637027841510403781316,93912720999235378112998814711278604886322751910667,11463808176850924643479566440147357044145828620,302259497341767516307960589,166173297392874088971662289904080106255,34015270720407924442423094317570030317259124280085468744667421424652923679,276877220794718876200481568,2179001770811017834515887469345,51628402266441397794736299432634750938596296594547517219844898,20852545597970632786311944556458788,36454045257665012642597,3723877190198438969443599299367,11463873538318036328082033999956382492590256936,686227028805176432247598596538505693907397034858290367647519322923,295009337021345648611603244,211586961295182409473635117,3723878399419406447471489757998,2228539928253491229706305450800,37634745028551598256946,227305653569562776970375987,51629039859426975187123093285992568952553887876104216806863668,2495990595001978371718526415670,85080896402675740247755807804422828856,3464723424026097944617428581124665209139682386786180438023103583138621,2060165573882382726713707868990,31584104822205691114303,51628500409022141791864192389408790208915986216594200598033219,6302385002336619908653648251062796570881107404439449940807,1233273917235684896955936628448438720541927457546449775,206051191892259932999776314911794541426,6302379014562984380134751958322242140404340817517180498806,6302295194520589474663990733687860279763588832837321896829,93911516584764104069798144484051215005818304213898,6302340105006320994419662093232916327078725633605237093374,903973112527461032010420971488721299923115540893709311]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 157920495592517582490000639315972611877947920330823266287296546994491480824299602072335846329231563347630711592793449356968458330833173698066862525295791607451239672579729517506326180123476059798358456560629429975040167997132443155591657102903363972065613049777891722765896125327437705709970141044587838695413597369522076179184165925124105631576292069857025539735515572819261276764398813948023030801494567457470509622474234265104592591123864472618173962629547364242006935629478622125364353785023729660458871797022075807241726785651990619046601281251864420565476582032602322083543612532503762778617691850092371364881649834887730281391362686226085188013803763061695033585075000438174864248807166456736492607045881983860132808851714024797169462262205786605444167630032230093455710982400648708267136405288858090722577394571061429085907463863290233966695928039790808539222344207647598746064402797859243869062267539289362127832919027184256143337481391983252097059919414297045572261966058610077236092514275468657006345148796223796185479362180371865466585103516124469221914805622876776599710493928994499137739841839709890292367828766944913059896610839231197407563286615580717787902644384751390947942733997433586612283615904828695447617633673080195893740340166409739502726036571995130543587609918351567297893423955860060615490506399902001798741600621393427531643542956076260399304641781410195795658934370848778330641279034599620758620086177871395671193942599421646481423604317055476888113655666504932862495134750175189854143141358223555967889249829550343783778285415210235719737837545589227445696580460905802111770778023800308596491862835236984427159472625717296639693114902843994646032254930308859289768682559514432098038140106687024228234109778657388947369691151285581504642117447390722762869210749788402136183884685444993550607316148166479582401020349656049094010278950460462772705184372891349954662814786060318224467682350410205641158275848731511741351079890487176046240003868356555330155808937740320036135193984954879535118014792854287473982907327607247804216098087302975449600685749798094610210478670443691488087126618108133655221547033076671280446336328578375220552772999681793208131205533770119347295454989825064513074137304758823280796183302615641373753017815865393704310466086392351084395628893823355642486338849177242560396172041290393531065310480436129096630057994349955467370524321769982415544438231193482830451997691888303293576626013100851648133777474746428164866805284978627867335013937137210863653572691523597797884234775665116560001805683376497765134726918247532481641373824966045157987033511556372863382335507876670311697427789392234651794934943248606574730006572074323151331682291003637026647243591780873885220347022077730566261617192459091006242855710939826323075215641079438029755492557833373484056036702223665480161950056573135850272870923232705470328537857829671176926823512382611524637115821067345723313146926609462505463237013954988425611508)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [903974209010588070967430214778590519933714138139243520,620406846512328186906976555659985473125684735614922310358932534316,2228539926482603772239761650775,302264220266753917572789374,11463808176850924643495284246761835893571859709,3773396000990821726650061567230,310727143257449552709825791,1904776275515090298599101578030653674368724450689073359329614656606409726411290111]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 33550572472742878806383803814110010303917288844308574563242986634862806451509575152205868533647701239342143276365014146406568289806020976279371396054275550966327928893461924988106784111412724234546264600041863801447242145695729332821230510016549609771489916595598438552222912502126091104223588123624138056000396072805610696065105639901685516250033110301639988252483505919489312998804421595802301211035964547839393955146132420239264093952541665007650665835512544784560930931722685774415780458184546364237797746882520282581720290844402466160578590728302569820575558090060508329605076530990484885557981246161823944733833631562460351242937789327853894846158178050179699764903305609099833413999979682930046984299477196229052428949895569147427119806678881295419194215459436357323545118577141126927643894299796839288375940870592114076568504735982481631425738241757376933897423315189188386220002942806070529112308487678102577469816619128719659812774441321666785787581651984878701689101059525031338937647385062148029213101773177207156079213037584603065766915400296285550559062051480646010830354808118606996223660503233488155621585303146799590083512749179625231587854630774547939133126471678774338874949259246808662112213781661549700569601910424817814094845121833114383724243912982321631480173724697345104924433625748127402208023977421699915168237395116101357394194231908607345414902178410390810528678964467533099520750989407215589714824038172215318912919771341614302314242676729317196894808385875031447554424587353215831459098522806527312779636383042098328008439137363523734123683896558943576003247729954328031306717972707235961744011559027327255359392042124079627122367136209081976386221486297617879131868377163443069323398037870732564302667439092985515867615676493029790601573901736516607946283658923422250516598969897571788276629142221361084504334291456848510881656786492310400669877815136270960080988988404367343420637647384811504601355952365242815889412108890658353425630993554829873423457228742366868616937941473285980188496471793159901370430494508275050214123542838196794732040568310224667828098818359536614205636786195102168222911850632576201815175493445581013856260555091208152046229763209205845142451244050148308332287472870088222160596156023304513330533259410588752262208966271235285954730096924164134699425799126301192873444686516619372184405550978122035702346263329788779773966394715769807256226480829951311965509597605639170248697620416321764828259405194542958979485400563030957828682134403850990743378711983584890533957884345804928170475640917819237523443356574003862350565659844944742902684139849229251216427703081567849929053613662595542281315573246079165548818306673005616857251657346248171172758207744898079143471649694070825094481478164040)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2179031998089119331102979896844,24989077542822274558659703529977543,24989077542822274558659704872154824,1399390646588247637145420224008989177165605,10385792145795528748373012304934694,17083372730348448375021613381320270106566735661,2139417916241204956589602846510,81963158599420112519275520344205790344516221245000662671603504,3070159005391055660314035697457,295012731564574960190142259,33832327020622881016240913838126900,167502525477800362327216089487285270326,2416735833167969238120587769656,304682955638128525574453049,379621450331966111025313597,37488323869908682716992,1257893376615039338133457254210,3050435389646198234879079266144,11463808176850924643477143275125126672448468839,190091286679259428168296983811959535466,11463808176850924643491655993563554086320256876,11463808176850924643477143275125148665902249856,1911606726310358865399400904608,11463808176851086922588823723712279480906266578,769324606791468587396505312104283236322492976268490713,51628500409012275273095219777069847442911698794774905722484704,51628500409022141791864189066176501837579731909489546005559295]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 428996707156105760927104397976418333473473607737215903432796399050407363117253734760759925644450489377073886483880672690778366132173940103308804338049270162113772234979359866889426915748803798151156121464413587134435778725289340214936154145736178553755161786209194038429084428330347228806858700259750248169183567143795169538272322053705439823873308663457606631571005566340682919803478834207799027774904674601629040248587187503867653923995853523586667096856657837005756381533555831587406098958032303471374127888593578907754924249242860336650401585996160727650299784847838087620564636220573933278975288803348368702092352455815857333616216971283862475747557691333712361571844821429952024798486753745102588804644009787391364857899505345815374362187226686508052990562581006755662639211841677022948997099750355753930797606773790503571997455025195269670073845057404489995348138931205475290658193649770698966023864609839828188906511416349670107517827809547037321071584293061544032563457066484735568989001099297659717882217221160604483950421564140131203001707816732569620086813230362653580331994188561212762813287931570260604415275687323123746932123756865206137347852832192518914229313947890250634094437707633758913537300755479915515585891208654395393290295322399268407333642403725708012972054770858676229096276877100439128956935175509045100931041160290531255565977339923891469163975368572823241314252484495204364241614420526329873722793294998616989586570791201932739379101803029624025032780571522830819885481338436709091749681606614267261184487334910278206909316493360058528184733149101572990666912550174458072148713893762405509254750139320618454455205426857944002094322828832306859367727625412870361605423769392560288291913476011173817150782668562168974143830320707337851690404166070257149281144295100954533131105044302322898964955474911944222469534338499701318179321538209420658066059675511008115642518956378735283362022695052154409995813763674645464997159342527210491686978386125735861903534474889814611831443816888286222761290645196311771456757729080143585106282801487961316569159878153495663730590363672754789352165037030925801152751172133682619561536163791391588091788807469572890225976497301503051441965311006029297351097924958790407807033254910790196977728508727283416302541249099863124997593793141564749179030057914574716087844300869106715590931379984020576060856939400474964108085419356921030694894211982206414495140547717095714346063284360889682764542820119462880255402346228703318811957959267218716297861998828728695580357229346901308525870653394884026036130554890487158505915408075961714141967115121173202298847210949215131297984989009084841359519719883542291401745713566589008217505601513586630128523141624057892880052381079465280896857643188433633443358120393512559334625283044241615208552246451531914322136797359090471055836998416561457310221404132148217697268)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1399390646588247637143501762713300420442259,6302295194520857165292090121679129278230969604833369536661,1399390646588247637143501762625323383797910,11463808176851492620300919575024626589146429591,3050435389646270299072333756568,170824053538604447893457741937824217242,3050406367162404157555710802288,170824053538604447893457741944805046643,93912051998678763191287646064080343879439464413556,6302328130921979067415428546532839898125679289357676460405,6302328130921979067415428546592268274599619143230278744438,6302328130921979067415428546592268273566295230327882660215,6302328134577160435661969001943867421114815995839597918584,6302325137766625824619276058870018565555395353143265343865,6302295194520857138066841825135603380005228935980778928506,6302328130921979067415428546592261020011377542552834423163,34535439787401395222908,30107680711777067645309,6302328130921979034746991769608408831342086385691627239806,93911516584762774679483653153713068536042574199167,93911695164956245704334316158676922886296673073536,93911516584762774679562893406370972735465923688833,11463808176850924643501327104756305181214652802,93911962773898628477480027000027628706437136791939,11463808176850924643501329761303624577503869316,93912051976879422194304583146840044638245555157381,93912052031348530494282076680443747722789876283782,1399390646588316964206652436154359288838535,11463808176851492620300919575024626589146429832,11463808176850924643501328875859909039445391753,11463808184827185064044050421630671913825483146,11463808176850924643477146226964598380784138635,93911516584766097911841343086504592676471566645644,93911516584766097911841338249620722597237456517517,93911516584762774679543081529153684477012780398990,93911962773898628071812021841736556069947851553167,11463808176850924643477146817404523927565646224,93911516584762774679483653152827192474940288154001,93911695164956245704334311322678496522600621422994,1399390646588316964206652436154359288838547,51628402233514861898061911911420253623162186769797166346418580,6302322144612476827503708823912254584422441372612778408343,769323145066742123447047448083221764180023320648235416,51628402314331883446789878415230111769210079308273362071337369,167502525477800362327216208232658155930,143603999675938062638155511956468259281452224625055,149450006225261674310970251287333391360075954796960,145065501313268965556359196789184542301108157168033,37192960029468032154018,769323143862376650174330007394963914621895306898717091,3464723424026097968562671362487341380352791894741590220343706668054948,33649113238778796226981,769327164419186897213245932110271250522780061125720486,769327895170005562664705033952686575376405783714871719,769323145022075294847853394260417740998678517298641323,769327895616216494534888372607426178463964875481037228,11463808184827185064044050421756772703391857069,6302295194520812536576444926099071073287190674065069586862,6302307178835621356077032295687019561731703519569455233455,51628647540568512315198984594717146541127678521337122299197872,6302325137766625813729575297734093742178235171616048167346,6302307178835041536702535113483226046363968492554566384051,6302382012104448400938696542571618053548551937478041680308,51628402233512669333362802376649364202002090420539590599653813,6302295204386216230170858606067278758740259195766797908406,6302295194520857138066841743996060236158444583363406084535,304684728561435151879813560,6302328130921979067415428546522936377811396247158483466681,93912408788802599089942857714983377484025962052026,6302328130921979067415428546592267064640349514909141580219,769327164419186897213245932110270217288939151277046204,51628402233512669333259325296108895932711722219037583242049981,6302295194520812536576444277012446154714856030558443944382,769327529973176436703010369158899351691850665388554687,769326799222357767928481277854193310894506419512818113,51628672078456098288942850063924161928282487171158218206755266,51628402233512669333259325295622118099805640085736841099229635,145065501313268965556359196789184542301111110515140,6302295194520946341047635866488626379031571205606448970181,6302382007718337601152167537691291994400112665411645094342,769323143862409318611674968053996985623453278060034503,6302328132384907979665614624638341380965994908202760026568,168830454864452385740336607405479999945,232515751784660755960213377177152231265337143813458760013066940425650742639050,34978161645170424461771,51628696580425821138706936572035688367617236229997248384481740,3060849016373802259176851224340578909171452619592876878092516799744195412279572941,769326433668428125446454570797330208522283304814524878,2495990595001978371716375034319,422939871096935787178060392815092280052579211393891044834756671952,15416493386689754300491601089575377,51628402233512669333259325294324043873080903860811081227319762,167502525477800362327216087286110665171,93912007375389025133058298866477751784487406418389,6302325137766625813726252065376398974863862063801182861782,5068976840456377446371051900127253497135750732664303155381868520323551,3723878398533818651929459997152,2228553227175538874366638569953,6302295194520589518220132482395593777668098894779771927010,51628402233512669333259325295784565556820927250024999235500515,341072270846072478628044882185010347476348837128491211867332871761699164633572,51628402233512669333259325296109262399232453499676328184592869,149084630815928948581419330079155203425052642687462,145065501313268965556359196789185425120998828194279,142142498038607159719951827123752859081686963108328,147988504587930771392766566454617991160310693280233,149084630815928948581419330079155275491443847379434,144700125903936239826808275581006426432476049750507,142142498038607159719951827123752931148078167800300,143603999675938062638155511956469214167734100343277,3464723424026097968562670738028360208553962100612766116838586431650287,83767947852194388702142994196982668640073349383434142746032625,149084630815928948581419330080926289065094730660338,51628402233512669333259334602247003077389205734253191640037875,6302295194520589518220132482435212695218805332451948378612,3464723424026097968562671094878398997498367983007593460785708018055670,6302295194520589518220133131541659163301113455912271133176,4179214673279446103960565398957096384953123410087116917522642243828217,6302295194520589518220132482435227204395270611781801392634,620406846512328190561756641158723062783780943208491120517633063420,769323143862376650173356134782648227763104999128480254,51628402233512669333259325295784704203685704685942257989499391]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1946058257288958809248138748680579260323792374496954418700303139732212227544046283806642050733280243374406153741281617974806203222142377265711436205176446651049933554290474607166866493859199647343419352996640589440061436480442413632401824056171803676281313346401753104619515831775648150833395311842410413903273758928404908144091029033213402478183755477900586146030612548838592042735244854513991963703232243424445055277272242332883964607842705017965071003351219379254065262443090385854239658709799960538425677444717795193423201962698277334965097022902310150640549796251360910173111774068308611036328899933497273693754949942823621198926701084765823015256318563791145145881971881469888134761179022250527615234944332813813900283797713249789424024062858376154255230936222835861650674331326876777977444828319345906496434406765523428492248253774815852977584725113042299474309663691743688974091957480170014827277204629977651341765530959309052876890898806864904066025353267509243645358026220964079729985212072764821465913845496056435357614935328680896967902955664263445048672548950890561422583441093206049477498310061695006672291962113749329115700193007532103046297822873712304597888407863176960854540554674239931835499807980076517026042997119388833225229399097115841080730168683450299055864295950323079237122930394193556660751733590933332964628864855218630299231370790807352164663460170530977528288791745587257132289492967863236477983043385536995330350991344467973738721039098300959154093351093774537606010847168208268486201977093690351198132292365070532468823704206147056848761925127648673310546431685874950237550772334649061085924631725153585763702323791775485703909107282304264739000372333932061580848939137503026851763062826820460283884940681492285232497726301292177381543621347452380171558664837867446773558037405792247334078327033501930884957628821050275927914888012733193618346515930047988466898417355099876974667436147983231381759573688319498822034461880018255048982133513452082674109759102781022993494404269131750149341508146407865234694004889939709603638588522842278001707227654403276114350234893805589811991191280161796029936107262171619212216936077423169190592161335763396914995653978827215776280410670473414411069216977065149026198621300891406321677402478565618559435861099393515497826341600459456926517303326955120481878005740581420336917977858989209488181945859762247704765075820043610147776846314025983589728889170969115834421591623027860484302210936539280270641152739336880328579728879220928210972373207432913638198402001944685778532656061397933047060906293562293902363308583800032187747048936413759935859348517220580717573022162593664331397360615520370517596243017320541423252181417829262361112759325100040634521554188488729568618702436401932584711098345210063704896632047282236375302576814837497412305354905766855940700679762832063432608092115065450941441570414270295107896177073834462848669820799797095984256976909050493812969458960391791046932202115429304238267150384891221589878691098175161156762241346727797574035437166508723300084282195176419981328324137024943202998725142924533669446803742358017042900405191708616636770364750466061864442101475153717598361700432806786348629045737744676254869810380894501354377738998567812050431863679042278033097410001737653837056017971233899390976960669585845163994562579025987953111608123265)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422939871096935787178060474507454872459267124837931546279033453057,769323143862376650173356134782648228051335375280192003,3464723424026097968562671407154178620989231054841290880324056840059399,51628402233512669333259325294811049514762607678487615185762824,273225343558582520372046258153559139356761385838961763597709193058547657128457,422939871096935787178060458164595365981751417846238042080099318296,2416744296976998177245586831898,51628402233512669333259334602247003077389205698213398967204379,51628402233512669333259325295784803282416818751180724610284060,51628402233512669333259325296109321840911539052241552128490013,10142403264401188930626498035759650,3464723427842845563854189885477190222041124094865050379037966236826168,51628402233512669333259325295784704226657066362257061526452798,144700125903936239826808275581006480475665403918912,3109834742898240070094595471938,310727143599769303879662147,222465965397904807567211076,51628402233512669333259325295784377379052705124386474477894213,696982703574217583366856853408537700710983,85080896432399606900838214405924567625,84571416874323883839913976574734034960514236925580269700561483,11463808176850924643479566440147383448531286605,3050356800613450082207563692624,11463808176851654830042010083051696747494160977,41524370793442118027393275030492834103605316377539574928547597321026812503,310731423478581585657084506,4576211425201863261,1399390646588247637143501762713300420442718,30992789678531565426005931521194591,3070215825937757376390993590881,24339961177118580614623372737952354,11463835420710522597656078343339818292898085475,11463835420710522597656078343339787506572507748,11463835420710522597656078343447926674187532901,93911739766460601119998593788639881527413541976681,769323143862403874093804242933632910264088219129690736,26861197825991664908913,769327529973176436703010369158899351133404311594613363,1399390646588247637143501762713300420442740,93911516584762774679493555464215872075292420225653,265992165457110434102786678,276876482906941517497285239,280504588657459513487669880,20608770432138733086240888505940601,6302382013200396048730109858617344174258529331695196715642,3464723424026245094129311014452392315389938033541815489626117386484351,422939871096935787178863470134596010356017338838528005707560303232,84415876746694950045612314105944193665,75110144763119784046696184388976097922,3464723424026097968562671362530906829375164205884048404115167241878147,618771586969772637496466296402252624162078946858435437172982856324,373638795944067658590924221721262073873468337352646103282187525746327535368837,153552027870888401300798086,3070244840157428127490381036193,4248752881947676631532667878079,51628672060497166169420715005037292608594779398045895868431041,2080014540567569833150925644613477519571655,15254214270175963456093280316832458,3070159005391055660314035796683,85080734083981415483323042964798683853,678009751033336055014045186974317242341457438021244312253532781262,62476018765762767551211996473462224546207206332077101219101393,93911516584768091753835013204692923305437431216851,422939871096935787178060458169912602206125619668623466746413890262,422939871096935787178060469061607449209973582300803748345295846162,51628402233512669333259334602247003077381974502478910785043221,340173277405336731981182215502581393053098482948368315204297182704803151002411,626988864741613014730376517888952789401499747223618260215440325442,3464723424026097968562671407165070315592499334124924528938865325489056,11463808176850924643483193217480141939651820496,85080409535702688561225941883231550419,70524992486200782791893515200403143206188139232212,46493628115405263770129078159392921846706789101636900628466900302167686108,51628647540568513207354025087843396004385723062434450806324194,20852614922617703825067464128052195,20609404267112320477770657461386213,2297547564121413898944671291142351017383737350084232786099189718564344366470609896,1614457582711157497350012550124,6302295194520589518220132482425304335806826749391385279470,277154422952948685914143639314405407727,3783299521305122719464814525430,2193797852164778587845151688550617389277871743022448204200451591917333270558292985,422939871096935787178060392823069514108038880160460629525718514682,6302370039482856865868911494288215328143384172328876948477,422944893562994741809984861277771404017567835663264863990595632126,93911516693660443010528990424301344106779292384255]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 592272471516353642923039182097329587872538436379473157633291226311110019782939072415186561630629620076113513381319196504434929389874605558726929065367927155616525781522997500009889946481113441326938458284425178646010920462386262845118931903471895309230512742521860841870143833394708150581194045279733389432772468253929903115251852619806362644398074539917441203033918277765190091142947757815765129979342061281644787080539419530291236394632393519591823213290481782984080536366880910745308557465762666111771014390070005065317975338846364027350183292889341455994559235881448304861821499489206513039076450382139724795171429992682353978765964565604291874947598661269182823487233936437001444092580202512197008167236572574108988723269759250478262225424038196055914035248902904234497342797741482811154996142727457478450965420700696586920937675968962150523149116802670519987164344874174766165283486746295854255677344615381642818297674706095946597106262161706561165789979996771883818146849668380860037311490483004344061109503366612747944366191609627764360869664770331461428264349606372117070189324311756784575661124615739112985614867725192892374114911930445729981894711672885540398018685177035181575903407028717457686129363261002321753930467313545990439258373998722771084364799571956434939299355906461569627816025134797788787810300953148817003774186518150172566676801331811746730570412616587447283926289519812492932544083124964285408656775814995755911831422895078652705986078577374543187032426450341828248461963936239866571556531007204948871642926850495850473742797128076047443073481246121849010886158074763361923182844992710529475254401697692315903153488097205290767912587412328664219718867304907251781083005098857769534255989154840143959046613211552383839779058965822915260520151231493850474874237655208857134688577133733667080942760279644770174059118566983315403115850198281814003408270881235222137161085278680178327113067849108023793015351192062977621084469552492061326857046297852308345469471848648108569745288168527124143317785987173060965821402013694859217169012793767502824810929891182896587592468752750588722000276782864794477663570186826080319805890416027333876662961452364260677498276070219268053350869138298592929078551015574641803831383185334545653894028416742519901772265415043138054837781414419500746830797001121996638720419657581942951341486632071843006563193383917555554339560175489814749951622819413922121855143585818038632896554922289380009418903584464035000113253841536298819860121174815427803052230969539682195770932166633615091185222206098868831839401779884092937740180892416864700984780356761349170578735870572122300321024895135181083296566457189654464897919013477443819327769618889324740160588544421970194328298879880404718597592110169016761308463690499238927374856033423453888715948014667724945318620072606861782419386386396069746905568605768711466004088159863748855317930686006144589115937051542305278427567830751864659760335970640181031736294408758139628756851056250432180615843815044103983845983608894871417177131889179365997910060575123885957632361666084530093412145457223318876884973082115982164247684480558226724556511974772244479935786439835539463874146115027608413826351298094518719776271353631077070837874)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51628402314339191088786451962107872606581203101316530271075329,15416433952269241792575319038180356,11463835420710522597656078343754171448848727047,11330150730903740616872350250669736778671078413,422939871096935787178149835379931860344472270203169237272917490722,36454243479822439201908,3050435381382128947448821464181,11463857198782330095885479683587999034806811766,3464723424026097968562670738006575487685421778160590508247263811386488,1862087911828140880508190342265,27452034149688306285692,422939871759006788465351865312113616561044155792723434685976689789,93911516584762774679414318837597484899214174862462,32912270382318639201407,422939871096959734979629689757372780799259987947350493505766734976,93911918172426843123500548451021026482796751404161,11463808176850924643479566440129342645635661030,2297547564121413898944671291142351017383737350084232815810959882435033968105569511,41524370745716057843176053938865717517177573339550040588247915921166974184,2971186667128732985179490139370,3109815400085126236027799715051,271416092164249454818552961512798301593573248206048762645720127729116419538158,280462349135914782586019444718429144437820591936494763797916448877896410479855,340167645148905945851298233867188136350243724466455562197171316820917234613489,25317308753662404241041697968150956302050669198836458440233305598941417100975140650232,85080896432399606901702925328810687738,769323145066676785909528638432319008317418380310494459,3119708038295532744567067098364,769323143862387540540192018080351944350481077853928708,10323659286416489726551999093595463252606283944555875843335,85080896402675740247773828800002211102,93911516584762774679384608273850442443038203231523,310727586555814252458949924,93911516584762774679384608273998016395627879644461,25680894418056071527727,769323143862376650173518710980591750457217526863150387,3783299521304600310704133356852,769323145066676785244914640539861071865514850170322229,51628672048512852654098885763773849391507645441191268874337591,255111833098654743228497210,307104349664727077663751484,31141382964436661779773,37488324131594597612862,769326799043777564487516381192688815839157711403367743,642526221317092234733374724950148107418944,302259497341767511475600707,24015492190628864679039905976958276,1399396630710763351544030952995792013147466,372367600176287973696126284,1904776276398716055277294244823479624634288306954043509946209536452868357253119313,6302295194520857159846242860490959949008975003337438412114,769324972166845239721838049254239048316453496116919638,93911516693660443010528990424301416170970400079192,6302295198540209691740270926835299162105057657605993151834,3464730012472618907776265579309863079790072853405244047212395195940193,51628402314339191088781004121004799717945770341937619400015204,6302295201828588375734137473127674284716359919242698964327,6302307178834506302484217171990794145656040532199031061866,3050424504739119251528302050668,276877220668591686543392111,28383270479881873018811994360758498726529915095665835119856048886726966642,167502525477797944032098395521333771635,11463808176850924643483193217606280112613539188,6302328132384907979664950010640433206994104187275462458744,6302310173452788566424236222448879099795096071184976625020,2545511821136540349701912444285,116206273111978243481154081535433562220902006502259148920998036886740813375853474175762736288031522183,3464771154707013733671454914275922083218380118162931134803052990971273,422945697203764138264341458841709495207738842378084423193345801610,6302295194520589518228112231925460644954523969732839095692,20852832838750539553575362157526413,2228553225847373309856448691598,20852832838750539301373798058868115,6302370035096924619067222514932154789048984191673472269716,51629113407228621628638556468766865946510512411430270370856393,233350282343354756218895818,1159804610209438575586468366589166977465805,422945697203764138264118342492055857881456518316856404007191330259,52585180800719641599643579885801961944445079677192576031451375234401317250592441884334678254595800072977518707481515310337593959516223331250145636138495]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 518948573509885184007525759892446839374450721515000139318657765872550110033154220837717149294266369815394927739275437728029915107245927801458248423812210489793274511574625749839529928112946259282949661888434346120268930154660416430007157877267166935400508434127262807026581960446070017107469134087485488100163945400794438724409140081148673502122698359797923132820310377369062162668547659703360321653341578705366000001230914110587896398041858791402880954120572832267625828620196415049035966660610012238544854470451275377681863184565789004214036206446123716211799359570650198647287870149337465685537941606177492450165496807241319204733309945470125393365594373373843749081815804422325888429496102738724664064182605899587802177810787309732011830724181134688686972812404974949000624535152214378562802661013541287439055551439475691380829634284651582321093135081439853009995962387918994294837516423612466640467890632266145998461664786662181182096538876909397525748486687956917155366492261915913536880740170476195899510953133162261608881443508718464248367841346181514376342878744139507774772511052409310986550421020733002434290007614535836182013921209985349133616528751059410302917448492246633696954071077407643258241158509233967270470597050390580456946458697447748678211924828129323637913295150098228004462359089684317130566642972362322006961378601236623254912996134958525549568003076017122304590244513778010947938904714126736557057216371784791252831045626729586200364941636757620170893809848422674158037880373263981604660070033893741830762798634909027793891124059784337451329865863357067263880353699671694475845378419170873082431804285609706851027511408705333831858498936321511810247161722942499263683935550065006028469323596461890838775740808235787817474905858856843037608909679002119580498152446872708341169557587178241946861077733606463276788000620511993003668701889696184608384314797819494282214269939858116838873507364350951475719185853569428745215122851647207382455747047739396078861863242052692374919643854997563718276902276910099443655509431980822437901285202486950607232429869579775160180078162693392182140672646667557708849563672701793038056359554347144488338153256150944256824547443674067110491125664632790359042205470474746882656748624605823688887800210941337804822473377803585163455144628597181619015641864853727202216016177522832873506505620890630575781823489328447606673724831909735078811326942856369918830884510798681667351861188303791707964606037884891011718560029776750178239619742796121746210036263899951001230286576401798821826423929711845221553357673172418796782197621033856292746576715732850624943995686414299448540936087904998519573254731485525389751093683534532432413358945736024889123117377795627573135620643510200836016441615400864053432855785569464209889805276634886326167723740870183809374840665485423131119487034443445924419973367281869162658739354706935759511894715031801137150602913218102326689510728256582157976388464374247924243356305769956046623678469280130760080605963141773367106901542361540881675293437069774546261117309940693640940807784519876873931243975030512015811394015516720)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93912810202216172235491378431724543126697891610265,6302352077993287998719182474947289919528863948769806958235,51628402233514496299634235506186999779996085291264039636582046,10225579571801072839617064721311360917977595682569338142389,280462349526886667615126919909078392992111945438096949758905721731145063087903,93912810327461351802775115197181208329647211659114,2297896008576269410524477964166,6302295194520589518221465280353007618563853471242612162453,769333741176554882953145372115107227754941971453394881,51628672078456098288942850063924161914983269885527590417350594,68697714047903646891481162340115259156244784037829,6302373028253392937239579900576729161884289412246179332039,6302295200001711285502401022460954482023799184078998781899,83086567591561058623177678062009892813,25151356629110853625134670737817550,25152030183354346113871488442220496,28485141916205460668369,769324972345311104965421225370110072269196259950772178,2297547564121413898944671291142351017517541821275416524948404028200234535238156245,43843883289860270569410967133476937403704233431835065672002613716170883033,3763492480381408793662777606107,25151356591633120091309050243629021,3464771150086968836578638166583458272011705964569457246042268554903518,11463857198782573573932406332180466194559188959,310727143257405572244062176,307104350097136416519602145,93912542593273789868013680001185801042022112215012,11463808176850924643477147849917656949465038821,93911516606548157078768747405192917326270612291558,422940072748861963742808989050966672780949194055418516709852987370,10304702155311216668300309454012397,51628402233512669333259335267023299860749938674024255742492663,769332645541139310366433780866201581745895634208735226,139587412920971526744002568364074438639161967624190,696982703330719664109763205529619328843775]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3472924465632626503774499316266550982585066160044569240477866832019892059983047372101023445665187763759531089793571990485136173794521140904949250967017926417704255097019431777708990828129331931401894164356569707981529365347447060942150460449070857041519099651861416431607397990709356277439542945891452173837953608842944046976485151134365969413408256102532647336455454304624561000557042407252558317028555564143036153529115025492666629607753466129530306973806715279059010938915267794518276997553289328085177736408695550434185091306705683061751634727448925135128877000070577320251960595197833332192904871134003160773598778651270544737483280651539092744117807800538758544899417505451553206210064379385218449698356941010994964966702900603647768912514868476149947580672466575972453007876991821582903380062807358221897448417321758722936827434192759334386111033515956304782234217931009918125934939918337879260755588311020025835017043215605626229063138626179546520608665410317029833437277429584790314967497372322076972041338507180471179390702762640540674991787219142996343948717594227649519098893447669956539125759590643548439923228841828774533125330528465099748329175934769532253907630692095272843529953574016273911351637187879292347223879569174459938311070910051613901349481137197120722450257789711541268126744888512703344012732999093641475255453035702700252760797601598102990706090320608558356964284818160656037549674571246709133263028343749665424458338749382729337958816547907655938509470640473823804857516497033334978308796895871637215453902144362162017389592064693832137936288004654232803875639374398141028078847765461230842329855963119592670488639797428363920808700425536445111690265538532096343843144494528494411834236798365742873253869835472652197464478556637865892378385707161547469656930857310243584237168193506479126882763974318303349026988611767626155967971407162086116752444548983623031250035671670194312332463084448248592807726693696432187107528642449760869461215659136683184027226827056220170623018049898402112446243225251023434052677408523705923806811896076815506746469787143017623024837316342766231480811124520612102322951116621195664662700144308693516365384166564444839358588093454638003501936019468976320297410563149584902921606939844467440096686819622940949913436091721964759588490118143124411245341623489187893726183913643718248181617256844964447780530915024777423512557458247390132072452574559889433527142031208312869199900339341396884801482151195537405007804085018597885283700893972511448034307522546850742121193276207848609121043812290467724577423936559754266034481874623412021616635716958252230807735914891353263363819619615439029021410551017716649418355096897167514718765942924602583484278202247390413134431503357309346821373328983340433127440314000092533778593957789081409086061029963333414710166976902614931118955702750609739790641116040729890504791237249728872)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [11330150702989952705340759739331250743233921029,3070196483124643542324197965830,2476107384224384171161225379847,377257298732733789697910815002783481834497590311063336897750413072006707560461,769333011094998160824266682486702411162102119762673678,249915310332793356762895686434809462802,2466209908539145156716038897683,20446580490833971136570384234528800,322075131205575290316365267454099261290278538415719856556991750186930715312315,6302307178834506286146675307851304123809919794417310777540,43844045120303397974909273273331080791588855148077658133084553145679659210,62476018765762767551211996473462264156654159715812137678291196,93911516584762774679374704753240795190931315704062,3464767862091034708568604784528824331320182471587564945323551280742697,10304702158946406833266715662991685,51628770134225470879794827068413823859073034958690918895403432,6302295194520857165290760731374542677575215304090808893866,51628770128227467892552635191075623106769240620145242924859882,51628770128227467892552635190751104553110813893362086904283631,3464723424026294148953126418503275556637171066777873905736518116262399]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 44882426746745415391058016940839367147326662273117956194618164914691451571676644788055203307764427398504510205785468181301234488027308041114018715620056290555541114109952331469593129413227587305833709293993458654812593590904800523609780079506195333857314352709118011501363173459963263194602534970688748286292521628293601158528854051425466798036789863674584931222392866501436174710219969251435268120519404918166531845581515137950946667161647015617777685735718102205142553967956831363483491557590877391613058065418068654516173694438554176805623838288357497389156803620613761672936948264361025980985006883604979517573763626265600723418392752113684540624873907440363805032776703406759081006994793150816870920151211436318452637468139542287074451967524715809777685126006944546473035391054151394336380458056494895929470437778163899360646580508705867397769655189062531261136142090502280932937603613779300939943512980948965775719111930810435687878442382683987105491265412927332024403126675708497064439417983820081480206511488023221976969620189978507518508129805424749665463400723322660497662826856614706110418196966108848077435001635433089904851277359664289249907212565857079661914196141015012443421321264833965210963775496130869899901767167192890291959546466207335779257943575788444711784702794141600628975939681232527076213898841502993625469546215821356112841714835371338888477508162541601683519343198647016384257122726512356519162923790909723149141795172908990045471816515591347947260382350112885530112970054595137442517002001946865035969211178715068537092715801315509321909433708377143626140022619605064944714390260541963405938514377343647205105314917277697702562940495706210104846720273144605830135534850168244713312912602888267399122771957275738341017665496834139621044075290255987713206924196751118293311940519208354227067921721913917276876079003162565494353303901104597116621782066983131515347610258724077972669859022391187052282989564106814749282291622719640381294598143411386293300757832579645502660395926884477677144433103474737230615012421362061715051898823472788779427684857683506287028709758496811704627985953634367579318201391717270135397628692700043251353112377818273951035423551689795470772382503371475541836034130015218885550941855386103568088812410793430054645709807702342124135533790527057777056252372109999013088080330640135849923344770328288798149347175667995391770010313837884577890401488542398257729769574259835459434781624897881374279357384338835176618072928572521928775820349222596191526101527129046060889943963111219703715243269686413313406402720384178117433897135905568880661319543976660275898428067717563042224749677156504766526257142566511401265582452375956569732705465159814344958663155578515497214221566166880813226935909831939024967719537489026295178305855767932769281266170993701988307848984464546529784116252805081694172039955356464975741)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93911516584766097911841327368402866363037355000384,6302310171990885406783420812347306194146815965905494393457,11463808190144097047183714651403972660424262258,1399390646588247637143354188672733706928803,2179007819572186580172700566180,11463966098445639098433048201632431842747138725,11463808187486533659915528223323802782077207206,304684285785505571028779688,769333741176554886276540127781934568137396121532514985,11463808187486533630204967280474676184498225834,93912721064590861994732377043005625812454882067115,3464767859881421293017509013447829564229821068778206161802784660964027,422945295371167372589534005657715022078230753734040075243359716028,9342862140262320857202656996219265375090290906358370452157,6302295194520857138066841257158801372487532729293010780865,41524370745716057843176053938865739300566860896784126244681788676221092546,180784175798904427588505267738562020035,29856974740725743968921741038109380,3109858921414632362676747092677,769323145066676785909528638432319893761133918368973510,277154422952952320513886767148967281351,769323143862409321934907315841617208254675006208230089,11463955200101974867309425476361336006323946186,769323143862387540540192018086397163870493959301808843,372367600248352166950617804,422945697032076735508358562754840191309279022775993690151745503959,28383324386609763907893053813603708995685208314371889632338049248350782178,6302295205118171441538154230272444496615014354800168583990,6302295204386216197502420368779640831947600368210877498176,11463966089137716337340256156702792242601575357,11463966089137716337340256156216374879436850148,1904778086091619897337347835812979367307954438526360230946182480262026064439329791]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1347185608428672102054837072581815172186341408598001940000417547855618640485683699673714141964950325546971427929967028717985187309462957531963385272587658937097409513533431187128118252827545609182076700326729472948144159410479492256193235774069956989843662837307345993994092530440486094724959549544718633164185862359763915802572455150195295650847022346533754229180863346530737475468855831382643419481203254938435882842828231417528168617147151024861892823608037646891531234557674602826745768719012856535273477014619919660022067790409005975281148100251750599125820721559783295091282653738299287234612655697203323011661578311083495399683846264034747405178025921727535568119892970494927840099486665966593674466567801881194065652350791199322811071166993179149307956042050268033780792033484398381004527589100914724103734608424940237586669507642736040647783777753244938131177487940915535329833053798315312602733841174795151037712228734984675723589967385420445954061151083415740141406662863544993816877930513596155435790647862316761360004080356510110269955708259085430544157544644339965819934986990685090761338810124739090276503287067910813525540256583583347811698323307846993337051806437064138538771391846696156611593050396854460793476215866621649825800202645828165327604864479142956051687562357796626634261785024654569961427293088174471965932566405628992460536003844136756639089631088954452535357207561795515072383873649331386172127303338450734922765692373909402833773503303219418080468059815347057397507927134165781449953815970746322355573783892548448609730686845451648014033862873874774932172971976094289821914300992303204775343049585646141266464805405718569749924349411112804814215306925618148740530426540565410647146507835371591349327144590838980067788175745482649960485451533425011483613869937244952181255302512015860092910910742052805753547688011691099967908715937311163805965172294141929114711334779755368397782529031698280104616863092014670774186418726504962045186100221570364505750300353520904755839574188886645614929493074045852648539302030383971840426789436310774825304149142655569098424858258334992412810095460108428403320096715992788189636598952189147120625798241212423971524428485719094750188197680281332193074305600479672736728541849794770480456171335332388151082494160429432212444074246294902553037769288739095220622162645018730047022632814784784928332292770790964504901778707149181764292107925892790826243934224736046567956033904532454420372015890725060704915434188432841647607488711745367025466374449200343499539326156596111368138181327446128036632008693246868752240025466420483078819084346327031474282414589500327639663190280848063065602533149734103513013923602460064986051671183373204205632974380755547121501308818579894365183868666522128904217672060709059863639732723258434734952309862626061239594651701849176311188083741934728334959511269476264)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3464723424026097968562671407154178620988854686009761432065902367261735,1399409922990443888835480487819381699167340,41524370745716057843176053938865717520501779421264419599631346374614860914,304685908990675565065716855,2069084293729183241472666051686196764886137,376352673035567256921164166682403107554392589083973199187565627125484185896062,769323143862376650174330086634008532222253233169908864,422945295371161374586591386735635537179341784124130595354808042636,310730538034866047061607568,6302295204386216230170858606087089426589150156399547434129,24989077542822864854470062235632786,6302322146074201581186259951464011275301158494795199825050,6302295194520812536576444195863000699479572221574033851549,6302376023235935556918844537223608663350287263695464219807,51628672048512852520294414572590110548338850653334558431659168,6302295204386216230170858606156410441421232622969858442403,33507808469375222360948313726895272,769333010425736217501686389149993194414552875934336277,93911516584762774679483643476550334702534910199062,6302295194520589518220133618438354867844497321583581775131,2327190338966166844973105463307568277459709376152598140109598391746229515890705694,422939871759084612331458131164128708537322217782426794405383259425,15416433932924067207234252601509180,11463808176851330311504069167755489250853438849,11463824531673077276459478210229605004675302836,93911695164956246110002328570227801430951802357178,769324606791430462478643431330027448816192756177880525,769324606791321568133139075648515075141995999302174187,8578349721152659089530377451341856105863839839736422168249161244091798895461945332399431712818682,232516635396944040025024755556298329882681294592701560403891116490949645485567]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 13036947033988957830591676301644639890122844501183125231325166462147540588406334599931540700243670549591022736196289174182490159711490602821711293250020657874785394579517429080021615777143248606938169446041707050106387560258890031873846334112233109777249258088936991992900992135348448711727364601732871604805832110676411187479586438809585772126938433980127626805382658146304971628327136329469941316533043204392521816155256738150571798269033515987018624994609270503752132366965077425706717869848146536399939839039672734059862965268406054241952175539200477042757836959713541480096908157462337721368699968207941511410390613480310894638328366739292377962622782367403400474019271042365106535525920796575694824749740560696804022031671774337319583239722449051914367905211411120785122904408234193367784038372217610417214236717651604078737651576924120818401143137874169336041645020956361619534855816353729293263026844788860046333818489163316220282042489718008028135482563810699779605429343555902562565997060276781480472783948435241579611696026770152739650645538290539443571572119608838514845769291996738822234462284279120579622493964942459148192233162187577237743455410434308965203808910680199574290663309794273360631767216312175372342607033449103678552212661937150638927436816098584992544296720124070557515230634337604020434095148542603887540582975665005325942715936661126361200315598338478046320259719084499187696893932776560081289884654924045852471634315031403468558711443236737003524430998069949833232671939834349946131315199598115198924917954406718520617875648065838388665633076454515891548680571245632227829623950472486147214516085114808137894581582488689125231388401237700215525988552922642300325514929781098751535764120360003946916579475900531582765573869765972707691265366444138971361953078501704108863146075128663398716787617310396191668301757623069199989710971520123544863677993411529752227813691639668423823779861918854378798396727090100818395426181970247162885449113058742834615391776306745603528180477657036683900348450346061724650092651133922691382923476310208639711376465626715818479161807766965401992371018605070010904891344912861893477820860579355030827457672092370879578714614137448905043831037727310614392864153676680497389521210466257633509372722757380376641437508553574666742851895146648251680911059873409247910264128650564049277366010416241046511222518232952883921919662976767410976475605298367680622729680222160574068711922262009057729409498324587433449619839427489384362762805955710911148882444807117140779599154996047165294843624444547524801549335976991654490219316179751004738247554533071790351000549745096729753360343901956210869638179603569251084939985791450301412811714482149663232644134217539413156688314477447644166099015282042771157004479440588956535564191785079208859757725584567428633226902195000643429563698145927035403871845780617175005)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1140506925319001265624455111705036121683624297868805807,51629064376362472483682097127076223657657496598737566765139640,1911606726310358863198767040185,51628402233512669333259325296109321840911539052226158965704412,1399390646588247637145715371980155334084320,1399390646588247637143206380598950211798753,11463808190808711045076171849878020254055712482,6302295204387331294657362661882523110076399816861596436195,11463808176851249181865652937183757452659312356,93911739766460600551982183746855334554486735292133,927972071025228410142453270023775172860199642707314406,170824053538604447893457741937824974567,6302295200001711285509712506624324291413471469409972963048,769324606791430462478237763316406381786266883916711666,769323145066676781921682164014939687230077487879177971,769323143862403874093804223126598186313579407647065844,422945295297505806557598364593574553064121083854494246421241710460,769323145066676785909528638438364965725239411081922429,11463884421369655312109027012904439851133880190,1399390647886470420301352771358863017035647,372367600248345565317449600,374785746981441208491034497,769324606791321570127386737344345949881890153273116546,93911516731772068105674092286241964362506459039619,769323144353052940886182361715013066147639314089396100,372361697308262978403551109,461828407236815551720834950,769323143862403874093804282562227771926845729493370759,769323144754466354459733578262655109539536689100638088,93911516584764104069847658457074211928253161719689,769323143862376650173356154594525740703662993797728138,83767947852194388702142994196982688461628614110525958129371019,51629064367371314187842154309429051123969542767507638240823180,33832327020623619678736363153409933,75533640987521073913142858447540603535409584016043821734086542,51628402233512669333259334602247003077389353308203582293198735,45941488407662018667134297690723035590135570203162663615442966931720816528,170824053538604447893457770541234177937,93911516584768756692371279662377513119863868671890,34093708813911246161813,272039746358558318350092186,11463808176850924643477142093632790430832117659,11463808176850924643477144160568864203962042268,11463808176850924643477144160568864204499109789,11463808176850924643477142093488670837192771486,11463808176850924643477142093632799227462207391,11463808176850924643477142093488670836655769504,11463808176850924643477144160568934582906963873,11463808176850924643477144160568864205572851618,11463808176850924643477142093452598059708499875,11463808176850924643477142093452628843886528420,11463808176850924643477142094209246778108921765,11463808176850924643477144160568934581833222054,11463808176850924643477142093560728431767439271,41634798687264706863775010032349895932171488907286524886149032197473060777,9367382068916175078936390386097280629240978419654894208938,1143479256459494028190477342054100365356863470525990827,9367382068916175078936390386107190194331933487589637146540,113277840701321827085429051679672502869946547357613,9367382068916175078936390386107190193741637712416377325486,927972071025228407483834791352623588592914346661955503,7601947205838671114107574610820123239604734790277951965104,51628402233512669333259335266860951452238339485117252705372081,9367382068916175078936390386107190194332023601363089344434,7601947205838671114107574610681402620169699638753165625267,33352703071116030318853302997260637128510911357295137157923485480779302836,51628402233512669333259335266536403154169489717891046136661941,939944692438243164189759377509488934097708709399087030,422939871096935787178060474507454872538564204536511927473541728183,51628402233512669333259335267023299870429757000295291974633400,6302295194520589518220132482455033031079944196563974539193,422939871096935787178060474507454872508850016372671451286482601914,76536726653028932462204164781366307299987762112258088405223355,6302295194520589518220133618438354867844479309384632682428,9367382068916175078936390386107190194331933472198353405885,60668213465971403491227289118361363038136321712639100001503166,345601694870476469789133834559320453738025933576306429671057084758372430071743,7601947205838671114107574610681432844200651738821175101376,422939871096935787178060474506125319944928550538300956062732044225,7700026920454088001042508820419057467655601567547755415490,54642195800000189957944931272081636837545361749050255204435907,82964478830064893564372013150812107145852581304721965898713028,187009140617201163214242917581072979597247253009697244713123248745480191221400165192124363,284080851924580913693006038001412143244593429706127702650097459929959657719756,927972071025228407483834791352623588592914347466737613,422939871096935787178060474507454629070348254092817620442853197774,51628402233512669333259335266536403154168456664132540678031311,3464723424026097968562671407165070315835888219145156343788334360610768,15603727121385763819192277868392771307861817634974076108500929044381039362148982671313,7601947205838671114107574610760692438786226056773260396498,769323145066676785909528638432319008317418380310497235,51628672060497166169420715005037292598921601755539402749528020,41634798687264706863775012956958867807737890598715940605553764428370593749,21614488973575357327877958384702808150000880996272701403530322636594723196562767431650,2297839181092961383601331029988,29856974723800044570451421764798437,93912051998678764245972945453967205924696531290087,7405787776607837340237706191206221073991250206862023903208,51628745635248904498365251123517270084100647038796719963424745,1556451664237289699961019861702915399929667889387884234364261552941797104819077606989566134251,769324972166730898865026632898394516677035009441974253,6302322144612476963620643276274994717390995766500904028142,86178354918582874115455937335413213580803684638351410168907760,74126319586640447048891221642935712831979874471042053342709750,45941488407662018667134297690723046479836575262859323131752371612951431165,6302295194520589518220133456060221284355574991524150265854,84572667486477894213066395216959643174596975856072031432656895]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7765711200798764032767123730619902586375066426466515729170870570640816264911615759934606352509779657818770534764093833980971158140987970932445625179076781023124076559952409863480875784925230064964114691831141006070070166346426818323750268857903556078661997355581165627255324686380190892739071085102024146366705372191220911731473045325558654585942995224667005835261930191143605551066069765032488198197487177890451363365920277360744563916471288157074188687243661741876561945654425570711713306528254346515949766985619051018270525360836786268284467611989614891175785620544359946853169606009052288325703298260639196356710600232105073404041007444106404391091598242547360651600735853192240308852826928833675429827054700181128737756338056497922513741698827129419389493060714959672376486854980994886243777266177732623864037190693298205649275365209458223282084584912510719278391705324092304915543916364596167771961814589948219953302871984077353208898795422297616915493979433987660317230638864134219134154833110199886573739631175667754211292895352131851069910186711417963234886643703354358990568887292653694215172506579403573263131091417051816867644403126595664423020802622435338157367940976413751460383633402515639548835778535787022536548602557976588435311444700103496789731479579005262307924983473123766972857372780938114264828575913869610105708532937681204148847800729501886882501721313153666907271233820944537453458229308453011027928484488529006790132177070321320514547547022496108256832115312242551412919202227690749857249535509627363229629190646923118119873232333886357885355003674917118901866615260025305540183302162000954851722582429632806678007544942223000407876184305718340347810883400737311406248912888770725663034675373084471874070807242236228131513553103887934236510978092336564306664662904959874642425388043022488595807926329480119398110616009874665608961987069533022370619076277013503240543211407336246797913246063870520503213601452761763265540775223264157950646464570992855200964845265842000113631389468051830784920805394058850439591570922907723120427336311609464805630391225400043403863760688582818786052724206335071669461373172065354528606549374017770574494450022646575555646278333977305945613509982651969487974539956015833822381605820297197385550147264937245815540341648429294208737110977734888257879242761584701318577620532758170590059481122296818189723350020716443402640853584267106182972221679380546380956138769242122282621551460689845040880128488878318711139366928758368217357622085915030007159559161705582722880478185967253959463286583722518090840674940783575337974944583939550477459725083832359055450483243809071369788724794078016403185046482736000637514598004848731839960676891861642542806996294970030699805309666090309527903936986169102391688660798704801827015727685366137624903880505823936749479442761921761240889367878354463571907547471359226813387758153541575669044508941181541860375760516320989455223703299322250202371058028478553542547655480574829336805532305852450605774998859755607581315224093868531977899490810987578410997106694633175928805084239594192737120677160539887055599471830144563925539403875161388622556389067753883189335179466472450526917722272660082533461150616139237642023289153072486459007340)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6302295194520857138066841825135603380004742538424929896449,51628623008655544767222232789517796121691644997347080007993347,10421739001031906613486933140638029547352928799319352985604,37193103907136902580230,3464767859077167561333169587018484121275564936124713195127226492143661,93911516584762774679483653152827426662120911423534,67236926099763944901485912468204850717068896061489,2228525421439308221874971658290,3763491271455481086051918694452,10323659286416489726551998931048975870025988585466427656245,1372183341814516190561818342049954072545337,6302322144612387624523579639955965777500371830190409926722,28383054782200150903788680052598059759473645600980059230546300009002092619,1154358758729271498817843401772709583308877,769331549058077589672731789860816239994366582924691535,6302304185679153005233579758048072502629361023601209002066,6302322144612387733417259800107351497447936578513423190099,1399390646588247637143205821967862357870956,2060165573882328683518179428754,1399390646588247637143206020244993217972680,7601947206936224649689485431882092148774355937553108224458,11463808176850924643477142093506685241071553003,769323143862376650173356134772975049742269745810524656,310727143257480337962125809,93911695164956246110002328571998652736457770682873,51628966287656698503308160048978260352365197348568566028618236,51628500409012275496113564120213695459309006677218034697161215]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 46582469427972082089425485991998111059193704983871263916194020230995479184473503689344270212303059876902553163207889190169586217436163074304191560510035649985469616763638644287153025571067942407416502981196087838557231767051193737199304008628829023182273162326243101202187569217877726893801724379395265194295897274232949717888020241329771436011941041776184843219397644671261230316490065346092278356183661042847090493715539642233676202461198024161557012679329055033319660677196482000511521437057762366254588804353670009445610979837298102933841252016096324397682678300373471296971996319510461028549725695041571536928935192564289276133532904194098497714952506223865238430519431190352030092975235437798845289300507897283133113837145327464889450828881629892133237363396043149298300465052792538841965580824201389113189368607475648160012544371669889413945749775549688327382450110040011605927621482816803012075971051815706762134088558185758954741991787659909766872527156649401309220011367615003789325139434273920326752812754404378991595163886489867796965947240856361132746053509741057675037652712197787267949478400740842459276851390750514275464977951791370497263141062467106775929054416111008640546129618774556896156188066042721965326530777135508035479654794521378658065187682432905372904580482712030722652554700858471957931095655560215202664601162266272935554732794315997822340410136938554878916298316043363069462779834533045668258254715786368581490901945607818217745053273823428374831283678215622915296157784073709597411511646308955763729178995280699998122527018074479462159730706366229556258783945535277122615602894991068152088081800794057771435935431691500210659793635745216117832960403181729639488418020688176938246463200566511866110583420094562418103887899388224547796699552487554163029283223107028599614175805972980678514541970226060187409025223763726598841796638005357596730401658468205540690129408914268685347305882232853963763614014158369002953163200424706211452438872486879236917651322369571023861780747938449055617876611277662947461602841708233665132464610090549895416091005793216242862498591769711395737885569162365983744905276105527592758626102875290127805283654748439093545123135193701222268400583913874854453331277136769677625134957177628685010955156900823442818468983951295305436158276133223112328763254447297676309429663264946179955793197951630695459819710417744819583932164298249479719980117432796985222237289707047115048835541164810592295293154195041497041229619391705468273722227705755166691002342923856059185713336825178071498353731722231653805870413590534982608546461066830315302239711357867812754857540337341671294386205502491390747233822491017153520953732754019827995599214552480903687843610793643087043498033977394430898652531121983143861632920201947104519812346700296686269792822523992129788058108239069239393331111582)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [170824053538604447893457741937825336074,422939871759066653399338614473587692393113215510674981214586555149,51628623008665411062972860392556974232623500202811173239147280,93911695164969538876738008217482337354233583160251,1399390646588287253645709587027761709894627,24989077542822274558659705945902052,11463808176850924643491655697622797653141539833,102809362414532162246289030535325768702309915942900142430829582196923301926089218923821102226608933887]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1116075987172870147687698760679845059377496064707342414566992240580834424679628206317469931843057343797929170627571308047500564587472138635534974842463698832692906970390300585686716345828515636998518780587626156617423190961586864950248209323444264056070898657257425298533602395717302883232141110892799836300945676653852939952841576326085122877810223273759432819029103226596112535528598979702027298379037484408483205462354455050857749228124888213523819711969804477149101723337827644886253285537936413511001658943913362813769352804299812217769960532487666722135838485513121655349284546279661553787238474442800821496161879178400897194537788123428602790692013310669481306606641328338507186177706545457660727581417776043203304053540507221139598339933453272895129129542010865804232019975598117412485348136629617858047236560649415866354696195446727866875079127342480706989982242007958167871983642039302643141004185523225505266413828636550233462144208882719028861699946969277684037438694586851868733446629664087737289193405631248849222188914365482757660519978210727770923530100193631584034062470926480606960820228494964244475094016199854945677759475628986922981472149167730702353085555983219712452961368206780369143174416194319063913441762885231959962665464290346925011303345224031475333847009884565615991681775726741256302462225947900937159616001831663273829658171142954983314337088431394150439528639211434114906594591554099623676279558743745932329429079604402935580175489455052629145990059447907476892995846109225239790731257086770291446567472539432506737155513537003949936708593053177387208904895662862055777998349177499502258583243126641304441462029256501476104230544465398344847279811108509018754898923461914248861490999352783107679831587843292839009146528309673904317048792395173764216026588554503034789881030335820142105091188766298299567668528261318081425720989310381429706229021455566346498792403780921064264367280714038740878242407033684617521364724411510862782047706190171430065355915350409156928070324028108815649495458563683066187580068298638421502805416395425403349254228993684697140559055584545852843935966406599011199902857563741305556064167487110721252318772658739249972145793977617107667115839696690953186344939370045869474713806227445574375479018550692540888048251421068415686088524467244120534047991004058579398989830794366857042493786440789548937817430737486567737197263268340260657933961657280023891247796006985772965138313982080108802389566571053623401617414333975481438652631871132782165770057111899694670071845868228650363436504494247894237802290627779517965445114935734965692051971379376483351823619198768835036900588626494831608302971156559416549338197757943988604256372815706229646610382886430866853221148644111300174302473125029116644517042507694373872822917961122264955397406234998790224500830554585783427937268607400602)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6302295194520589518220133618398731111048665505648434007219,170824053538604447893457741937825467581,1146445737222262715880103822028268005509178877082684629,769323143862409318611674958145640968206138135094676697,11463808176851249181865654708611638089668546018,207399393480477320137067596437313126845984702553498244187778872695906260113722747058015724,310730538034866047061609965,7601947214243732836344000022732150423269431090216080952814,206902070244067533494885254242499130846160926693123455551311763866156465700891043330149887]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 6892695814816130092404611717231788696694750854620231650999184176374550285633027110921406592175257262189109413711547180669421861298903912941997787167747306236653282368160520953095434749645786645364922676352891870911292212052072299118879596744685363307666574327702051853671091843664043643466349982362308573021188740092674294739082073720179228106332436843716526886681373900807823436336354261841758224168679430431432226822506059119525408052560938304596471698579518727025396051230792461420840588591393935281567397322463517071432736572809647069189534494191196875837226374751540895435661682900407116669845422532922751762922135850689213821479818632234578551685102680435690567021128741933694637850018822949949411210432871264330096621688804749725705384677918490097359790180319005329340091904550190721281047337255403585346596493084945076508477404715289732254365287367158437301168570596460020034091784621016891881305782966532994746684212912595646705408992884122330148062528542064190545211602089848129783844704605188015792859427272424382143920944428890113653212709168688949374861248041073010599948979764010403973875823352798244137570302561002474777658820245734421481883404302783028840963364614339881281327568433581696161280937811723075817203513125132368499447763998466058963699007058294350383942043905403271953750441633333065245867126277845691803968445140848893212224596255281597755584664211854792611081053670659124673530773092361051961925985063556338161388281585295439017832284937332334053523208117574345063084166580957077225550535706452374601984631981816708504321659593477722907220871796601444753382485946940428471743986687946803169600531305579998926118663937408602213727743788181915631914230561934773493461486052449698672863355305179533265621752701678855645589441200431904026938458265941439602141671976485741665465539962285786260260270513696727235189011137867395334349974736910475442034340696546510342940809441990668517079226146880599929658139884505024829893317515506629064714530391191580049015463324064722254994525455820152189124477650780023540978117680392311099892708209718580255554601583918313039489026335827055355032611513414198476591987980314934330901919742896745726491649982040238911011284085257098165072094052095864197143277841407027649901624975141693505892210330164441744658254243336427630496619277261774751254425138403205444733718851380711503159071797103208422357072130944278556611698208427506524816745580633605965954622510516062906228371213492433398665966784743507946648298022874479431720150887104506736072897962164749488967189038848538053746863760908071725170161106042286293378720910443106383784517430808695027505491916514493996947066150001158535771892209674416890148618696553003088561405379247536241358426084116238234553827073293860752101684346268316938480578723325710645489830252)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170824053538604447893674011493068885886,422939871096935787178060474503466214658791306724452393146685935491,6302295194520589518220133699587805158782933483895466545029,170824053538609283892298533572724838335,1399390646588247637143206542662558314844099,310727143257440755542937540,38632957131294659362001641786507813296557716853463186910869269194623633332254724765783260904628579737054787948528,575675921608432128060227348760889401282505161001918705254830055463428630394837945296223324335066014044155,8578288609576045959343896482821785956070156066382328451297620912449034929764823766707913104838655]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 65923459453631412987092518540041796739488887086593366742528573427046443486125007813906822352763766664988527905787798907907034160874226313742511827083525956589058732750324799021640605396662924659551647423060008815142965911211611043018089036364905106337451188439459883524393977886783207448521020300345362606809816834835150656322828645249585818223039720908295263482195743602916454337954527041375187429803151705652445209504737838569422273005387963858065764909756409902301330732662223808642101811944286497439278308529979426716608623934364472148574464675378768935900339686398871225985204168596372827082831672854912158590906037557378199471984649133349896749678337250341249061937230063627705336067321572792146198857272293212945427040740083812846262413625689135489281686571640410225543612978796738211030588247946020514409105865193900827598847230961793289455610434275004999801423945771705930415460688518210884618788540610025534708407634935851210602390434138232082719632111510556943801103773640046453797192364413379776898713210384036899248080936783981573111146592100014055961808451683166830130125429448905410434559638874581115648963916548496558522960590018221743559749238008559295140419903022287995630434251988202170047131324072234448991283976854795417027093016753417879975258453535892388998140876352443184795005767639555063542224922609399055092781567959332364076793689363522813488285180660698333047381470595192325171721409789761107111550929163766471469666095445587964891180374665534764975194051827040000898769721063443889452896922384480334420809781891121021621388061817521986430874633809394696707612724407116798826680181856703208849512269473162731590983539572112779529589321629130775158662544601692365051292657309385079019665483938866688279471654841524958957214052101277057166015127901840678496310506732127276532945383356089296677337305365359873358528253121005675779590532003971112572281624743633933526616666960469470441701650636097646301938657441511463301877146672349742521233639047689505595173922492664595446742168240204309638585056185723703517027116078783134678145092899541947170265542956936804902630122318697545728700797425153539639507230038173962424563981914155222338829001405866867759640636278023064407924937412933132928837375154143732019272336549546312041727874076162913452992381120294669794783163725782416929095725621880902354105882343131426999112642431380497376951293386214091243876063489669413429871950069088954044109245761708194270853395072828500040727420202852483284077218756617591819418024713199725118843357288557880826857006747293895058113464619048048184413541639161177887587536252437561962682531770622207804804707966179611378158693682880745856782343182070838930448325789485059501880093103662986396463268415814245475884716657823406868127297810221948749221108)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20852545597974175768244353263915082]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 75 s32 20480 (Replay.Compact.unpack 75 20480 409473010459749227687537469811675693159625969662538730657860774842989356182301226652187546562591770054570582695295745793625467804100605297158052289925658821106960306543613703994003707077127749809899905786568563845871894621529585387980206268311699578439004415885560405561855895595292390566325836628919895517682758419012827934904995073826825862573945823624241432517352440995824071289309283640204)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194005115555370224557208974509475678975863919008221371564032 := by
  have h := step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))) 20554
  rw [show get s33 20554 = 231584178528552284194005115555370224557208974509475678975863919008221371564032 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194005115555370224557208974509475678975863919008221371564032 : Nat).testBit i → i=53 ∨ i=113 ∨ i=157 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194005115555370224557208974509475678975863919008221371564032 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194005115555370224557208974509475678975863919008221371564032 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194005115555370224557208974509475678975863919008221371564032 : Nat).testBit i.val → i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
