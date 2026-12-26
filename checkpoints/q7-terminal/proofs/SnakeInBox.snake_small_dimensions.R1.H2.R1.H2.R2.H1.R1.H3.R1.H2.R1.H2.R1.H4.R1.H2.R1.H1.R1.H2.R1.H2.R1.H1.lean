import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 88520417992845) (leaf 97316511015049))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)) (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 6641530511650192507012)))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301523) (leaf 118207768879251)))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 31337759285257)) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462601) (leaf 119307280507017)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50029725442067)))) (.fork (.fork (leaf 50031738724379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 102815008776339) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (.fork (leaf 33537319477275) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 51129237020685) (leaf 85837127537679366701088780))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122606218043535) (.fork (leaf 122608365592727) (leaf 122608365592719))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123705863905425)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 23642117529603)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 98417767637123)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 95119098552483)))))) (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971)))) (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 96218610196643) (leaf 127004935774371)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 6789194545579406164104)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58826892337187))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 59926672416811))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 130303739125925))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 130303739125901) (.fork (leaf 130304007577765) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 96218744414351) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (.fork (leaf 97318524526761) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 106114751766673)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (.fork (leaf 8855234388183685070992) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451))))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 31339772715033)))))) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 66524279021593) (leaf 94300641436780481642561560))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 9150418326558640242840))))) (.fork (.fork (.fork (leaf 1531963) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 103916399648939) (leaf 103916399648923)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 138001394393259)) (.fork (leaf 138001394393243) (leaf 105015911211163))) (.fork (.fork (leaf 138001528610987) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (.fork (leaf 106115557187757) (leaf 139101174472891)))))) (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 139101174472877)) (.fork (leaf 9298010295745849426076) (.fork (leaf 1564735) (leaf 34638576148527)))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 1581121) (leaf 141300197744829)) (.fork (leaf 141300197744825) (.fork (leaf 141300197744817) (leaf 141300197744801))))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 141300197728433)) (.fork (leaf 141300197728417) (.fork (leaf 141300197630113) (leaf 7121298999747529801888)))) (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933166964805) (leaf 48933703852103)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 128106595147913)))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906933904) (leaf 63227757764691))) (.fork (.fork (leaf 63227623530515) (leaf 63228026216531)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 68725718605853)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690034719)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018337) (.fork (leaf 53332689952801) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 141302345490641) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 8302034753247350751392) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681061) (leaf 130307766132933)) (.fork (leaf 130307766132901) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))))) (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762365821102) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129856716849) (.fork (leaf 62129722695761) (leaf 62129722499121)))) (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (leaf 141303419347177))) (.fork (.fork (leaf 132507057856721) (leaf 141303419347153)) (.fork (leaf 141303419314385) (.fork (leaf 8892402629997261095088) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 136905641320677))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956299961) (leaf 141303956283625)))))) (.fork (.fork (.fork (.fork (leaf 141303956283609) (leaf 141303956185305)) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224719085))))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224653501) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358953199) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (leaf 70926621089889) (leaf 141304359002361)) (.fork (leaf 141304359002305) (.fork (leaf 141304358969585) (leaf 141304358969537)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (.fork (leaf 3227913) (leaf 3326217))))) (.fork (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490067) (leaf 3277077)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3293463)) (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3326235) (.fork (leaf 3375389) (leaf 3391773)))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3440927) (leaf 3490079)))))) (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3309861) (leaf 3326245))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169))))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (.fork (leaf 3522857) (leaf 3195179)))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3457325)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3522863))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3522871))))) (.fork (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875)))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3227973) (leaf 3162439)))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3408201) (leaf 3457353)) (.fork (leaf 3490121) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3424599)) (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3391835)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490139) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3359079) (leaf 3309929)) (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3309933)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823)))))) (.fork (.fork (.fork (.fork (leaf 10470088732) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12483354682) (.fork (leaf 14228185172) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 10470121500) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 14228217940)))) (.fork (.fork (leaf 15033524320) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 125353990062096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 123155503644696))) (.fork (.fork (leaf 136349643374616) (leaf 92369446043676)) (.fork (leaf 95667980976156) (.fork (leaf 98966515908636) (leaf 100066027552796))))) (.fork (.fork (.fork (leaf 102265050841116) (leaf 116558702215196)) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 98966650126366)))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 102265856147496) (leaf 11274936360))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967589650476)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 131953073193006) (leaf 100067638165556)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 102266795671606)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 123157785346106) (leaf 131953878499386)))))) (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (.fork (leaf 15301640271) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (leaf 125359358771296)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [1, 19, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 29] (by decide)),(m.upC 13 0 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 0 [12, 29, 45] (by decide)),⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 24, 20] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 20, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 63] (by decide)),⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 15, 63] (by decide)),⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 31] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 4 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 1 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 44 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,151735020720141,46182978195470,151736094461967,81369497767952,151742536912913,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,464034445496357,393666775060518,464035519238183,94567933251624,94568470122537,367281180872746,376077273894955,499222576205868,376077810765869,393671070552110,499224186818607,57720213553,62015180850,53959954483,62015639604,57718050869,62013018166,178140481753144,195732667797561,195734815412282,178140479787067,230921334984764,195732665831485,230917037920318,512426380529727,442056560644160,477244156055617,512428528144450,459649820430403,512430675628100,512426378563653,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,204530908565583,239715280654416,204529834561617,239718501879890,459650896138323,486040249208916,521224621297749,459650894303318,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,32174977212080062009445,208931102888038,195736424386663,208930563919976,477245766996073,543217001664618,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,208932176760944,204533591281777,208931637792882,490441517404275,486042931925108,490440978436213,481642737930358,34536448719079703908471,244119770468472,230925091967097,244119231500410,512434434576507,525629111111804,512434432610429,525628574109822,508035312357503,543222907768960,525628572143745,244120844341378,239722258862211,244120305373316,525630184984709,521231601340550,521231599505543,525629647851656,552019000922249,525629646016650,516831405510795,31947657356,33021399181,31410196622,31409672335,31408623760,33021464721,31946543251,31945494676,33020809365,33020285078,33019236503,26577834136,26576785561,66311590042,67385331867,65774129308,65773605021,65772556446,67385397407,66311000224,66310475937,66309427362,67384742051,67384217764,67383169189,60941766822,60940718247,56645750952,302267762492004626020765865,274910391472298,266113224183979,266113223659692,274909317206189,274909316681902,547622564827311,547622564303024,556418657849521,556418657325234,538822176313523,279308438048948,266113761120437,266113760596150,266113759547575,279307900653752,279307900129465,279307899080890,261711418069179,261707123101884,560817778692285,547623101763774,547623101239487,560817241297088,560817240772801,279309511921858,274910928015555,274910927491268,274910926442693,279308974526662,279308974002375,279308972953800,270508584964297,270504289997002,556420268658891,556420268134604,556420267086029,560818314645710,560818313597135,552017925607632,552013630640337,379611858025047785011482835,3723878398533908715133967536341,35421856273850892062938,374793864665728548109258974,295012731564574974149791968,2525699939344351588941450088674,311907879299243541086212324,23909610725211147210981,2416152807,4026765545,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,3490025717,4026896631,7248122105,11543089403,37853958397,38390829311,41612054785,45907022083,129757137703172,120959970414853,120959969890566,411265404080391,411265403556104,391704363136410020340699401,31289353326164871090442,33650536567599693697291,33650680682787769553164,394124871286943072905269517,33945864629959086248206,191337842970895,186939257491728,200134472864017,472847183614226,481643276636435,468448598135060,481643813507349,472846644646166,481642737668375,235322603573528,222127925072153,235323140444442,508035851194651,516831944216860,503637265715485,508035312226590,516831405248799,2525699939344351588937154498848,229719520423821942130184482,110874169635,37635807919851809476901,2079954478262363281442927644966,2079965361398734984301899256103,116241502504,111947911465,102821105962,110876397867,1399406601705811616492400286812954677154096,20203726429766389912307142815322422,114094936375,4209126706414113260082641113400,29856974723800339790458176694391097,461828554846805744978694459,473913975381508598435877180,494455678061052546466844990,2297839181240535331792960917823,3644784427818549221701916823872,22068380863841420033864592079065409,2367220645020199975997378335042,295012731600610359648588100,2169130895921137032381904654661,2060145022143449308805405741382,2476152119350389026210031046984,2139382855178826834701491671369,2476177510334592010144664064330,116241895755,1911609144309427916660282003789,102822875470,244588337016604172855012456372895224143,1911609144309409902263651832145,1911609144309572047243131523410,1911606725867492890238977347923,1911606725867474862646328332628,2337464144601039569515252420949,301056917940763964056211802,2416744296976998214624686018908,3793203039553154290014651683165,251485055297462513474867552,5709682305685905030576451060872606052309700961,36750364204313750999395,461828554846805749273661797,295010370147117758516138343,278084965896596592349352297,33650536567599694778730,2387025268239992790898769662316,3268312835528038054057002471790,291386101679666085457367408,126291426936989628764777006963582243187,2198811229291259190165929300340,102823137654,85080896402689045516132031130746425723,84567363965,116242747775,30830500685095895032031022117589377,102286266754,113023684995,102284235140,110874038661,101210362246,112486945159,301057360662582140735721865,233350577779496884898763146,113021522315,83493360012,1862087914042038434918423728526,83086161844304760700203810415336296849,478750269027835068952154514,484784271504135513069195668,3723878398533872666537954611605,102285480343,3819501137640591769,3070237586602510439716137669018,101211738524,2198811231504886504404969623967,113022505376,3783299521305122794240196153762,2466236504464184582819367489958,470287788290532664729211304,105505984937,3644777174263631533926868586922,470277161668759962972721579,67797605706495997883648211980384342447,301058836672367999631790512,3070244840157428127491185906097,302266286590364541470970291,24015571433298488652639064568369588,85080896402656397139494066357909393848,3723877189608053071708579172794,102823268795,461828407236833154376339901,10304702164991478401066422056653248,111948763585,301056475002715806500065731,10304702166201142054406405964435913,102286004683,3773395998924588214412358717900,37192671763905632932302,111950074319,4129922732009881355041239863760,3793203041324257920268678074833,3783299521305122734857978089938,25151445801896717317554086385226195,3525797111177821447951515521492,1911609144309572040648746340821,114095002070,102820712920,102820975066,3080149578991026791500423827931,116242289116,2228539926482603772240298643933,284125610047548079492993503,3723878399419406515654096589280,1881880445346907620353327534561,1881881656486534708601947722210,1733320387077744279796490441188,297430878405763610013012453,10304078169458791172989369094705638,1822452069906183584195434549735,1733320387077744297390018793960,114094805481,302266581756288516842918378,3733781915305984538622387294699,691534197451538212190534726467527252087278,30992779768966474831232562157818352,555392668548685884668290331002590109766130,24339961175909654795021939850646004,24501695552863879513411458949485046,25475914766626949163754738743677432,101212262905,3070237586602492414317411734012,15659803042330575650679773504082431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5587188523812963392237148248821384435035038301819960106799411281501482974587807692593303325495710752251523388707183433735784471180448272180936317200247566717559748378931361143804023218656460714002702591138649937928213452065558019761628841806851552692648065719680520519735070018655042409835091819979445135106602578030382307258025061960193563544651308570655380948917932604327251460232525180761643926334971526576695417087021197491307645416639871465979544688702718230042858327922452271786873234133056908266020928930079161409217889143409185737782676787226078925689591828053491635811108911883929384242869377382154430033619635097462381809302971338029270556705183246795241188900844294305935907997243309380698286718901484776426718384602285432044068541360308592382136685854804654265243696915055385995338752309529036247136105249529682470193376634800016753701956555535918544920701590477092380226264532193208585273443182763234422864192612766393946404082621799421565216751550566926664138063904869093902340287742867134287099719287152836904354256515307280304312061883482667584163938301571701479331894797568733337915699953848441328962716903033462695925774478658616992681136868740236758021297565814165960528008315755037821860090797871281762815643364189245715606683173823485684777982488897015490065867694971426987676420476522851482897754515436380395026180133552662682922678375830067606495500039774146892518472378978466802447212113134534191651533575174014571274911131735894149826781543226995450817243921651839215782294693714211137298069574604111607352427856106437439005958153888240263538822358973092540351878163575077431594893774208064813811199959771287646801417361120864997624840897048437544368530351559745790784012628705019395521091748762349059223510825262451606832893142082684688393327843690578161836540437114329029241601868210550259640922475585568460365686065434378862970136580349387795895756743717695404463706198083734267822515108003215954846421116946383805244693745959131029612805417933322522886733286686738645931041948654069958921318732619237965188420327773266003065895377081330725852256120532700700382472995860575457820671435758274598571545830601150330856986903924386423291821865634576367694454950506929651218111913601693960529149527291899934775151894785487916262582349933245309947925782327703832095441125319699049501587595196280700030416986732349823029556895410392841070841644028861178882643832613044055270195805734650847075205130715836786123069948609486340926016839198946627274954422704809001640100905881407673724934481181221240766856113561060758445818493687020395761907564476301259204277997606514722003364482741857301018311329085704839771500918313457991362144715602092209863220973962763390094379270107892566236901750169143104435980177554343615696178932524624699949375054531784100523797481814910502168469590448014886247198345995891813555126581467709926710386491775657586593085978781646781427582504468585686020935153763042012304505118957347756250810148924754351807390424222612161015687332094568769872586422271641992624583847917780664884141027429400772986919229825170771503163104067007767115732080689380970263717324799706922112263159243657792172453472246070020937457483964908179223128591366476375676005994237540691075209956066053417682268173804319646355023644850383605751109856145143167784639301111420748968232779163989675167735955598263069919815411112194783233166612478126873491511229846261332971266133370630856443232933033050979413820099716508846650941951236713359164984193182335009445695006112172201969379237607652324873148388041777960981814792571800889498197958742486234268294340532519361844080777689222803150451302655063460840302680755179568376166233772280950010661606161402748474317090481839261404415493246009200730374933646599143134823263372319348531486441595775198556879387730036989021156209063321554919336189083749898493258541245850278526236182450368149730363130110510710811138990831337498806465767309148249263134463681512173697977845045343662738629068334918947375913236526553944750581047125767067994691762964039518823414025070823991089824683803362451998358186931022472810270295401766778083623504592788502110819650035672201410721314559918868968108302061848636240674586535181261760799724046410440643126138479407043283946768952291669491094928656594238707557497766385906176781053484911617439759041566765185730627874361459378294359972435196673275941622412858099714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1911597051065744082589133181440,29856974740725743986936139547644417,3793203039553154298817187156482,696982703330798953933988280747377105998342,2060145021258005580073207796231,251485055297462513474933257,2357267558304590876233798455819,308312391481982579375968780,301058836456188620449813006,70456386216624323759461067773664432658,30506011840789780536712606355067411,23041728506159402222755218484400660,111946928661,115170382358,461828554846790351815905816,24177890131257704209623073411109403,30992789678531565930422283925426716,3783298311641415349487571767837,30992789678531565876414272769593886,30992789678531565930457468298039839,30830530399284500837729454481379872,479948568225676996370371107,70452816175774495827795735522111001126,479958604479581744309408296,70457359891139638563532955323616924204,696982703006230821012279327862065770959408,3733781919438559667073520112179,2832560357779561272978568679990,25475914766627096899847914417197623,28558900509164714169720504127623736,30506011848043778176258150432543289,461828407164757958756635198,301058836672297609680687679,24502240263406274219370601326875200,22716853402797709424417319644860994,3783299521304960605267365433924,25151445798269497118827035401425478,114097164871,4209150892753042071183292895816,31073919300019440015910396881048137,31073919316944844212372974356173386,29856974740725743986936139279012428,233350430241601706659713622,1257898213499594034883698889305,3723877189608053071699988222555,27585315141253940271372237661835869,101209379422,3723878398533908723922275439200,3723878398533908688737902826083,25151356598886822673028008880935524,268405146651490075718423142,116242879079,25475914766626949163759140548285032,180783851349675411066701948989110227562,3733780710070000138483015848555,29856974740725743914825768682164845,3763492480676610742045980365423,22068380834827200363113491885986416,3783299521305122734856098255474,28558900509164714133691705498047092,3783299521305122776637540635255,3783299521305122741453168022136,102283252345,3773352469772257303688145932922,680641837828544599656069614922436250604156,3733773447659456241663342318205,25475914764209097614608468057952895,24015403004544226548948421135438464,85080734083956028483959120700346536583,2416739461273719756106645017224,3763492480381408725488492253835,2069166696128345225447508863902661367042702,2292419178002394448254877134422637060821650,3109780340941191465814249509523,22717170333585490824875045145940628,3763492480381300654490599133845,111947453078,113021063831,3763492480381408776077034001048,374776154674522877107835546,3070166259093691429063660081819,127895220370994013727906730510039206600894300590750,257527470516024240295744159,33650104151658132509345,2476177510334501825987165655714,3723878398533818651929728488101,114094019238,113020539559,241814238730091270764696232,109799772841,461828554846790343225610922,30506011840789780320504639868670635,4169536812676645655884194386605,24015403004543193405155310282773173,3000909317625070300434263118518,3793181271361012626553895588535,116241765048,29856974740725743914863152077509305,85080896313544063617944993504364597947,305895129976429694563029693,3819512132756869822,34831632655246777520832,3773395996563080669823899800258,696981373615926283982748220930853237166787,111949288132,2416744296976998197031158059717,374784861591768861665694407,3070233959382329738058779628232,454574557099129818909020875,3624823851101936661010415194828,301057360662648111433388749,84416120145519756447639098199015985871,489630011036498777707057874,3466348180898822679940456747732,3723878399124258614864468775639,3783299521305122770042350179032,70456386216624325530816945786311742172,9317956058027188911068416241286539404453251273538647954144,32470161148251430589154,454574999821002989960434404,29856974723800339718409370964759269,37192743713720954688234,3783299521304906568672933286635,696981374102783361978372380764608531010285,2228553227175809090343743525614,116241961711,277154422952952319776017004200585204470,4169536812676645614097652257527,2476109802076023400420111651576,4576057476125528828,295011108088938300936131325,29856974733472189105270564448539390,127895220419994674564521869248765150071068923040511,26861378024972473799425,20284846164662158320711406885868292,696982702356688631741398027796764844823301,33059484033738884518663,20122527447360128641001240997892875,288967363785980987213878029,3773371812585659403318149387022,2476113429001218344082526769935,3654553752791684163433583874834,3793203041324257920268679123731,4540129834176254741,23909772878986988360470,32321614270791040504600,3763491271455481050852513190682,696981373615698460698393135481845781009180,3763492480381300700669818606365,302259497323733320948093726,307094610216265481500693281,3109852876342722328979213030179,285338963446067922303619877,34240472037204135482151,102822351657,3793203037191682791817545257770,3763492480676610709047746138923,3070293210325411401241468670765,470287197922664710911759151,459410703171527897864082225,26861197825991664505651,696978715322154376894088127588318923494197,22717170333583424789525594193957686,680637185043761743939122031412482794525495,30506011840789780536690616122512184,30507259758095331026126583596061497,3773396000105323967916474635066,85080734133505069652937873131429991229,10385831803405642649062245852812099,1911609144309572045044376441668,1911606726310358863196350616389,304684728561435138729612102,374785156793719442012574536,3783299521305122770040470344521,2466254643221779512487256396618,28558900523671824005096054224491339,468280382616925646485327670351186534470477,2515784337298990773604500247375,2377115705658083171548561806160,2377097571032919189162559148881,2515784337298990663651726857042,2377133843235266637691430245203,301058983453607876630287188,308312538371295651678524245,278084522940494462989243222,2377115705658155273132728521559,2218658173032152656622277759832,2466258271770738336373847757657,2515764992124405432542358541146,2278072040624450910164612682587,2387030107042252196196579414878,2466254643222374047011697202016,3763492480381408751883483222882,3644650234838908650420291539812,30108185147923100734309,32173968282603196322662,32174472685761461818215,34535655966782998516584,33945288098829181195113,26861594246142497985386,34535439789602838221675,27451890065298370401132,34535655962384952005485,31584104809011551474542,29517529023204852634479,29517817253581004346224,25385530408289024742257,30107896891158669955954,30108185147923906335603,31584104822205691007860,33945288085635041661813,406215605132538870822867830,360275538129065881879253879,360275537912893099765470072,340930363327552033328272249,442485446296811935570006906,360275538129070279925764987,442483380261475680100225916,336094069753274360757031805,319167042135229309839872894,319167042423477278177629055,319167042423459685991584640,324003336069812544786797441,355439244338615427194229634,423138205676134613663028099,20203726411630140840278752526734213,285340291935918021595534214,308303831273901293110203271,233350725623694065024930696,272040779628476411782599561,253902021312832249476518794,1257898213499540007081870234507,3070244848864345375677988148108,1257898213499503969488221246349,1257819624170995367112986006414,3763491271455481050856539722639,3723878398533872686328894493584,3723878398533908730530352501649,3109856503562975099229216084882,30911660032861337989466484223644563,84415795567524424396280674722102875028,67796956609947007405797159546214552469,454574852247050402700891031,10385831787687244639828752843969438,493256788495342665231176607,4119990192014934616617689289632,493257378863210619048629153,4090272371908672979719595070371,4090296559280619463344416560037,4209121874843481996410426233767,4209143638755366494641562391465,115167761322,115168220075,4248709354123799555275068380077,4248735956100614165207198208943,4248752881947676631531862561713,4248757717651027156438692467635,4129915473879630650048376542133,4129915476241102157048018441143,113023030200,4169524719433412293938318611386,105504936891,475112864947218479671546813,475123491568991181428036543,106577564608,106578023361,106578547650,106579530691,107654648772,484794307758040261008233414,108725507015,489619974782594029768020937,489630601404366731524510667,109799379916,109799248845,109798790094,109798921167,109798986704,109799707601,109799904210,282920816586820938068792275,282920816586820935921308628,282920816586820932163212245,282920816586820940216275926,282920816586820934310695895,282920816586820934847566808,282920816586820942363759577,282920816586820932700083162,2317687330660261145925316645851,34536232493508411921372,2317687329479237126858528920541,30255578934535570723806,34682797512225863111647,4863988760683451362,4863953572553266149,26566446318966466548712,26566158057803989259243,26566446288180140970990,36602663928806581244912,20284796639806441709950702827738100,423138205676125801732084725,170826001184781784651494540172781556728,1267804147680352996499180033018,3723869934872273547237672063996,2505892906980683546669371757565,295011403236843491831714814,287752387290192793398776831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 225092661885985706031306969740757451454770378003945468497344617782422094058619516467189351703544599821249588868650013112006351988807578702948025430362415821543819655630058761352217667017954872424066520641741672237936085777598881458279787264429739958930574816915534504700250460104044308989109238044268863791693973078046854810639112813015175328519814565014442597088793564754962065663835794141328430713402848463131026983060602264808728247664707298322316497213674010722499823469867345514615927828466196059953670983412717457182225323036457705429200173679284195696366249180070734663740127335928664904020891551907204326966597015984164063141920295540453920283422112682194923919124211929135926749777128131876194953994975157781386077070357262601614780790833672441307159451453376682408259979190488345870041763575317774053277072459861595850835305296698154329935167080069546517983933040630703643193312647761545733897674501308509887444697057460331123793097947285002640465405494975194156229813055134270937305325972625312152900914882061970697307584706383474780668914204534465730091109521255904741282593784997544444052306515977195738228941448848120316332641477150958596365932137597051140523303476771886579331266066739723237349195127887609920215134341963236505562224391648613142803488034610146620267995654308126896201327321316098577571878790697451468131646127728658043598595224047724796888487795538095313540814069132497288181102250580405750286978630950245809842522327484236748592951494478088788325922416792789962472178746896544888327093153516269813641820450322658906127560516020411507383552059370878065042491794713056150011507216743418313139549236898069425052437001958124482151501419092270139770115468236581043497295960069655204352133465990956617426975009646563322548565679118280490880307693337370617855768681579497312602138359612178647649748301780686341981736775760771626524213673163271614972824317307748009919822400100043984802708878480204644015113414710252465589073936626490596297903147289631827909608735197319012432337217628094122291372684896627901727327880472723885809075744006245867679572515530452693658627553972592748432684557796354937370390346663425815785526086293470475306334345195706220682375687638910567701306461183210698093019008514728629596390197183639846623245246155350054441509424721769414136340252904987781492038957450899630218176891641877389608106425114458955112056464890919123105546037740705556522852524932430012933466482879768037389892781831716268227599495174526151322095113077866692533152142381543471174904200645102800951088267634508076437908417908305716992717629895394908554132159212787109353659969224302867080995445842157662192046877508889569165317458791434974503705655406296820691010977742413363332615454076859947206092435724432984247123869926834458249104297308322985794533976190074002003888614421142487187686439099076369412666309487377304107735648559407693846269589003270342475527472325331047065660706442736661675166637027141972358508335316053496854271716591696424720141764759115822827012946718248796159610886509853191106736794235992520550306296306995348043677996237326173291984192822015238255956196458804310037096792170879947957515612985566390160672563156637168913801421052448930175647597211625095254791038472738305408504529676056617055849076109430693913061926988207647894285070821595585288597960034687131280794252242999508564804109265073216087887762184605015098365612355707329584714345605329604081161493275941037026276707089070276052282325640018401026705076383842958244414304893821853010010917211986020730500540199463053259343064314084247614078064762143774770294307150413497490460153228301305421213839470329002040897710017972743308769228303125192575225249163698162726894053844407153791395843938293927699946491916637667805888600861582346596751049000248350019113036017075155697532597351227962247421952940543683533906585503398734316466788415277757065122478465391337665408941898652606424535760507596467368399414291630181157773210543716246350852841068931483050705985739856813271614283420377058149735189762174661328569401465892488095410947166448327808785656)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [166173459780896683451945461498086233088,2416750342639167902335458448389,3723878398533530386369204687878,3070237586602510439716138193927,2060145022143449308805405611019,30506962616218127946426125511300109,2525695107773648276458404779022,4576066273292424210,34240472021809630516245,2317670402009005334650303419414,20447046011897116604632826269275160,30831778316589461103425851427263515,252568654483616644405089292394048394270,455783925712684010339963935,85080734133505068915752721102109676577,37192960029468036305955,3070293205454462146271476519972,167502525477800362327216208234809529383,155537688445777277236280410644284052521,302267467019820483630142508,2347406355559875410397355840557,302267467019816075650634799,2357271183311054189456251098161,4169536812676645629494037222450,26861594155954623845428,99064255541,696973397598874853089400212353379520746550,2416735833167915194939288753207,3070244848421623515705372251193,2416739461273719753907621893182,696978715322273227600782983254887592301632,27156778182317086839874,2545509406679948920066556269636,268409573888093161519682630,10705582859377772678389526552125586087375148103,20852832871399654295545258106131528,287752387290192760381084745,94230647882,156867889997223168094216690581917799500,63810651965122397204138449283530167376,1049896470536797712518548264020,2525624985795799388758018593879,162184639830051325739460439622682809432,2129510768264001333967905723481,2476109802223759500195002422362,1388516236492808304884639103105871231194206,308312391481982578569745503,3723878398533314149815147074657,3733781919438559667073521161315,162184964348604980624268238839980659813,264782796933714012697236583,308303831273901288814613608,34978161647371867460713,1388516236492808264988463652206658511836269,2238410805652363463629657445486,268409573888093128766493808,7601842432611695933899420826577002598989982170316887233653,2357267556681259372352659100790,85080896313483610685307660606423372920,411048357058066173695497338,166173297343346817027320409715485774971,308312391481967185406956668,3486308759976618446889656783997,217629671319171209031488641,304675872664733015638185090,25151386309447765522154606459917443,85080896402689045958799755536240186501,25151356591633120091309052928169097,3723878398533656513547049145482,13381498030712307042785047651804324161397888142,24339961177118137820708011818652816,84416120135610193865603353880189965457,10304702164988673919436088834692243,2416730997464582686614689027220,304682365432396758633714837,3842681951956134581177951196310,3763492480381300674281539540123,3109856503120181183861853426844,29856974723800044570495395517994141,244588337076039802588686110220977738910,299846662153940440689710239,392916535835196397548016800,27599572119661793907878,3921925832277013384419533460648,34535493832798366831785,27585225980556892053241344731944106,10304672454428764718536550725424299,32616654085183168976045,305890702469599640033039534,3793181271361012626553894802607,91354468772952370909614726412030127156140657218736,3109858921414632362678089487537,2337514919485481402737951380658,1285051119897362037172889277633969427977396,4040787420632753455921579234486,3733781917667456045622029194423,2307797108824709400086336640185,85080896432399607344587011642351162558,275661947511497510402856127,2218658173031540118692564702400,45677323562231731524274072920384882694458347558081,696982703249649489134464017534816590238914,37045314008291889779908,295012731672674566862410950,29856974723800044570495395249558727,276877220776704463463421131,1328615238961551985239647757752367322895564,1285058431381376831205612551995172253734099,15173025213057470253266557074019545,36455018197933184128219,34831632655242214118621,2971226568764546171632350467294,1328619227943772032706666946310245002646751,35126023839124121130210,32764840562511371801828,20690504250582622850997325603149029,20447154954256206821151155791467752,34978918342278345528555,276876482834883922386097390,696981374102832883207163850541287111136497,3109856503562993133419739550962,193451598171349688572155123,3783299521305176813237878625524,28042438110221288936698,3549179592655148284,2357263929903800535059519706366,696978715159984189434856885181354175927553,227305653569584767202825475,17363723542421162508475751477155076,14929656121781454110424799922885895,31879811277092125316361,4209161768214361107529833321739,3733781917667420008022474757389,1285060426603059688532028858361087620945166,295009779833293012843762959,33208084954392925541649,3763492480381156550297638573330,67797605706495997293460516603259196692,3783299521305176784648696468757,285334978570979689565918487,220050179325580277158221080,3733781919438451563077391979802,19230042004891512850163440184595739,30587141469531504705757496295855388,2357271185524969736273956115741,2416720116099134423836301366558,2268172147088005049414071227682,2297859734160186512993977931043,461828554846816746537981221,30992789678531565876414268742538534,29856974740725743986936139279144231,2357324384901914691888170341673,304684728399169200084915500,2693894148418124077380078540080,2139393737724686547822037210417,2129514395926921905593511449906,2297896001934774965064701187379,2287990063768852693607158781236,20690514167402745472228194331530549,35421784130496021435703,30506001937269466199600823354561848,29856964820279730287453196325000506,301058541308287839143499068,2515764992124459475737886987582,305895130084535885419648320,26566230119793120908609,305895277640419090263315778,2099772402322809215653156361540,10304702164990592849198520632841546,454574999820996384031806796,3892234614885201898028365321550,102820189519,3793161928547610526922280998224,85080896125315515197526168269056841044,4143813095423579477,461828407020607583086941526,273244834714925284021343575,2080011867345974132072969990744461946951001,10142373488557809100456557798528347,85080734083981415483268999769270228318,304685908990807507532911967,3763488853161210035830299432289,20040902584573217726409714872489318,3070244848864273304883368334695,2278081712621303637556715984232,17525824341162468728607610947966315,261155133526676654541411693,222466703393909317098968431,20203587747833760903694381546607984,20365421138231644363140675460994418,1246939493909741387893820588122307192034680,152211778542599223987270755192216884602,2515784337298990663649847809403,25475914804104092455817591959491966,1236242590072362054636626701689802761447978099730355600,1252378029524249364648850002324708981872020,23909772878988867474837,34241282748907394602391,696982703330798934589699265315005591983512,30831778246471320627713809648096668,374785156793719442013099422,303470489178688600149726624,135596509794259296782033000378545083809,696978714916545803743622939935099366970787,10142413177601617588666006243120551,20284568800803837126079475362960810,2822654423304230979103673423275,30506011840789780536712614946051500,30506011840789780536712617361970605,11330020030572722020701683817109031339832251828,36602664199304428950967,290175846811662643952752058,295009779797257610433041852,301058836456188616423282109,295010812923025336249750974,577178715886279451109385750502753301632448,696981374102832885625458337764288428250564,85080896402679367025142574303210149317,395860426495432,3763492480381390772662366016971,454574557099165003281634765,696981374102783336583550101968689448752590,3119763660248158914107237438927,229723357652873638582654421,32617194543530491057622,2515764992124333300174819038679,305895129976429699126924760,1782829525430318214067821090266,2060145022143431281212756727259,10304702164991035805212681543063010,1782829525577892162237975369187,2476109802076023400422259135972,2416735833167915194939288622565,2476167837747515529981718926822,1355848464654430051047490965408737945851367,1355848464654430051046900471439995635897832,3070244839271966386558696986089,23041778062448813709110373809427946,2416724952687964710671736804843,23041728506159402168703226862933485,2436557382677474330519436203502,1361275700532760972760074446187065226434034,2476149696628070683185024570868,238184952586128548187149814,90989450219105611911955673713073275845765475472889,2228552017806835285576793921019,2099763938661282206735015777789,229719520423821944275047934,2476144861367676229619079419391]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 222149297473522231127733706620132893084240959749137820949880487843651631571499447843659929026260358999331090700402589758383159766897915093627298158095429766541341345779795633374054989211661801095915182448276316823165051683282140575723597590262617667843975831717564163947394237473992954342298631565783498138323374211413790350825602760916509252700370238363446458535286042131738454912193168288545225947888764007036274331603705218560752137787091682885707541082714140471117244228228973364899824481662205055156593023190008501486901542213518838791009374059340788544620734860659150787406766445251697510118116980269721370233270358172023906120643040133461898195739047995974158664468846247532275751471517506914625049930516107637697436067758592910163118836167645273054749582149483251872663986327749916197964890086423087277948773089897452375638541921378935782664833919606093330350569065620488023957349539537557533054083140268036025227844497822562647860492365680951893250932015332221665206070486675171560399627902640622806046627133205046018212195075139187351682904870366677821233144459094010683337894966222847297566126798367614932230070529500296222328113881528171900711562551362876444335949391048809913276494947641922117853230654756926056272953146455881025412222740036840338530548005796549481550759989202028224607254669088277001035277208056292080158837208365880072515381964900083774360378508621860326328349635009016220732007711963826206188325934568481326478785221601528875637049924776633716204542939722036163023538242004134112682551160087325898133577181645742366104174501845791899190020774679885992337101370523767552747989125470135462117026760447974287648592717705849933233849724280447457147593070572313045769297475899303987439216177239062589419006672137064161548391583085327886574193112938486770511821712914985489765498537975397589830415038967188249247809353203421601293939510501202342291664420892151644933581631408395278962555923843656193018419585387535480390558943043640976468707571856558029938103465602621657220994766680316477031709529194171958576338507066554830360502175392925770072417853667768717528822152243531762482726643295253662274381787007245146697027445918102470870308516012618062302802855097362271362102433987211848502513703367976639400686178149464847181934132922863241168318235826265805850594990805465235442603061202612478733854386283329939083858849139755228403189719371441737299676784248629101265113573852060725381949820528600714201371929511247637662292368494125779884714339452167682268464804389524550007707141344716676438636022356913317792836387914524836973116409885159479569048403096251568821450765707509025857723377492359660462788408115803528148754740479596899299058466413975793661796549932597003164116377604213955503882352597364541828262263290606368187835989136265843293018943728582989802901355881213927368988252833437494089563062864243151893676358196285845025441161531793773034147019847964329337916651299078165808131037599937749356476472629720532375554572392712636848485383850058133718076313360795016199759433603497828341494740849427059734397583907234655236935732919598611346436634484317157380303770820195893165817866044870851199689626109298995775090107192922675095637393869968494267244377341000727946322447593565755683492426945828797848154211188725863818481764103976333554484319474101828230176720306909443277507452506705316344768436337982278034803681554194909938533838777546504130552161849248028901639379969321774541879095393905830551339360374764024623712776881177990590225042725002701053346800452673065077719341181738541994581962428965314358580603294012399619073976219161133576649318584981724673214250548346424152024165496844858217221234891595344787203460437225519629074834840576358517935184165855511334396221932243343979025080279425108190703983737100541547830586488343073869464179242241451216458057753846486177950614182)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856974740725743968868964479964677,2466258269556516533790123365895,165508034338011656914704167574158579211,302267762492004611255801356,2387033729982914386746694342160,275661653210286653181662740,493671858133208324219337674613453370904007656660679965088390714905,305894244658814946071385626,217632180797026935816590876,17363565088512509717354553282827806,3070232750013770233668269217312,3070166259093691409269766526501,374785747035484401603122726,295010370201167567222085160,30994037658709229006177070963365420,74445774203715786664649797383481398832,10304702164990297935546492332054068,550804898609266247932789832295062168526313796029453882,3723878398533872664338930374208,34805427028982903952681496392341057,67797524626382444011397843746247808579,3070196483124643542324197758533,24015373314535170207209913720804935,11329998277759816364416243569501965019164317256,3723878398533818623342425708105,10142403270453787094221273487939146,34978125583382422361679,34387757689040325973584,1328614575402279006252855588328451545372243,307102578200817654910195284,33507511276721658901699567054591573,33060384775652712027738,3644650234838800546445638768221,2297850062753611581562071127648,37340732067863076673121,2268149173217337386396398392930,2268149173217337386396398687843,243021246520722781740602981,3109856503120181183866148918887,253908023169185270478725872963636598379,233348511491954676949620333,10304702158946406833337084407158382,1911609144309572031850236909167,11151407181958173927523536506173738311996511862,34156845574283226654767691946825336,3723878398533818590357076350600,253907698650631610280138872415893886605,251485055405562098671294097,11463966107086756984969322943039960651551184531,1372183347169914200115863681324237954094740,222468326869541575619483285,1911606725867474862646596966042,3882326258719940343936451810972,37192960029470452225694,307104350061043847020549792,680645826161727554313344410589044968658594,281713661888824564560565924,29518339688731844581029,51652612997558112589478,37635645810052944598695,35421856282648058959528,37340443892473248224937,2545486433547042891815368398507,2387032527107626839289903060654,1782829524102062568768185964207,442483380261466868974720688,459410703171512495842432689,308303831273890294772242098,454574999820961199659194035,379621155166037737070302900,287752830210208947914610357,272040041236183747312162486,233347625940143951204357815,264782796915679820830971576,454574999820965605759784633,251485055405562098671163066,2951402603913293970901254084283,2456363213789078203247221774012,3109852876490368361153159927486,169496610751428861382365099865065264831,2486073775323033812326495164096,156867484299484476465528875971943995073,2525696320241621097392370751170,3723877189607999037300553324227,152212265389762817784071263996811548359,1911606726310196707220949702348,152214293690152768055455036861100725965,3723869935610413561351290263246,3367348035571725408464978876111,3783298311641415384663353431760,4248756508725117450018513262289,165508034338067274143522561617041168082,3723878398533908750318340183763,3723874771756359772857562863316,3763488853161210071018967537365,10304672454429650288379272804374230,10304702164988674459868046803375831,8600633083084024112648552952436440,19797969280835568923860868998010585,10385792168770284481460194453001947,10304702164991035805239073043879644,10142403270453049909069244167624413,29856964834787577992600490628912862,7789386226204146541703005213365983,10304702164991478743359784409110240,10304672454430092956103678298134241,10304702164991035931339861804750562,10142403264400598490692155161220836,85080896363065285472934564519535351525,85080409565416877166995646704291878630,83086648750910034172654521025814075111,85080734083947566003203784101304637160,85080409565427757499354152972433266409,253907698650631607918955630976775788266,57163132643667681455728475384666265323,146232849007118906576016459992380610284,70456386216586847059251190246918002413,80427462463830570631743914838069909230,11107110617132178985172921622281200169293321967,555392668548685893131951695983097139042032,15612209517943605191394862202922440310777485041,718439504150714070632344320062203231131397690289166069,150908519295942633622635095421118501153317639132918,128617809089700860333219428829049656055407378110203,1137445807864647083870656279453923267145172274601891580,1881862311311949374133654460157,124297422654317610506259182492243859199,696982703574217560389443564147258583029506,211586961295173613380835075,276871612173775768615229189,2773168248785530329362929555206,2297839181240535281210862245639,152215024054979786133231302857736197898,2505877188731221021286993630988,10884048715314325628370259342148831695450281741,92815345891392464109853992568869066560643882686225,1034579369467819038841053241083052052125458,2436534410725430145565474985747,284125167091472341098665750,2139417916241367092773257385752,2228535090779325331316591236890,1383067065512405380930203855465059253360412,305886274782577214113617693,15173025228775276867791585988450079,374789290035334453138757452,374791651651070986844608333,2060180080992452322434877003599,9545753527664131330529032125200345077878658899,279289906552890390252820324,27451997894371758937958,38169339796712547839398329046806206411855770459511655730124662,3109858921414614328486222698359,10304078168249422613473980783990650,10303978863749071702000592935499414811181520767,9902565446186700534591874487618381751128823682,3109858921414632362678088963971,69429669232051677124416843215869969044058628822927,1225142812748003264251351316212283625576349,284121477454383237738665887,229719520423795541232424864,93180765766102640132424378775696844458654346909619,10036369917379020236948625623155683936345659317,85080734133499024582000645545273890743,577748412356550435810774641731773496124248493688952807,51629064367371314277017911184564185009874891159250095685539830,18662045386171222071058801415034871,769323143862300390366555799141602448684868001707857919]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20908409545624348576827373583143230016839767951347529763623643892363846212982724378180970477554712263509562282889930029093467362833250552789215084753719886089660724630493059998226862953033293598949636196636979457771742771401705903053833988910727705651538094568143392101580036984531609831824403400911780563947028245888338225761235453961169171940221999067246723771985303061173651244152515262056715308778668288743024814151676648831114575901342349852543983258550864627970201182741571682720861533457881797042533003519045722052948642043978033399233501341433544850042110063891427382289767652623906087655344619939084365711531801777333744428998639284761379006321761565912377088583148105515437479507529587672361615768906226235359932683518244270371776575871415934554219697579403883353029352702725926706643355940992973350814927279256793739423527041251348028504147481217674356793205579117239424169890867669999329585144950657627264213639498433395959221502782941381615145824076731343168734602249090663976986631062837419906122654817950733928103475431203950221810985095653523951132795537163626682909249326940461801831856098257166288520655135021362346724966981114246067188293128089837485915662833103464549185185499924839690301085046032404911152242787416766824203577230118847268289299886914152550711998489181054548060977446273923736766640927736554034426809368933361653787158913594923492404603587206469249023775104600994779516833682305271879190508200890523620729901076233350357481246593827228944580883238940346530637920591683592921781926903727464293894311518361033689523155541001125890448014570578469799159392721553064796027525630235647442246040445078292268894585202763205451450269109532334942320328779504255943301414272842975442565649327776996699245387596387049677020322095470586344059025274455157839535131987733963906780215330446765780367460125969808328590931514459830238459120916253764554537745789529397235442197619564318447726230359543586929578346702801475957064880678081630860895847249726438786787195952218648962619111764740053300810419576544224949442485393265267049634045408760871485027163918001918831707243017702507282565375846028371639276103038280282184647355949635715566593977073836115729940463930191403459158355721219263923445117685831099838267766099087063255814984458601731805670034905868332079775289688055506069315352631903002066993210859918342131787542626447161227225921717884768836646754018457288901675272462161034924649924962338275782865381207663260216105677631266297409560155222565593061241814614799421330707470538054429423637312421975891834303920881384624272254291874141085518358086297422834889666636279943363937028438180713748303982589119001241874922682364013997704532213338674570506460211364948136413269579083983570663952651698354611653393327213061935391701708494253534295824318946727051123098807357621705115197859976516068216155251123218331846150688399734782032613591260495591334130921515669479885036728485814807850558288545108630241181081593025249564546389258716349115250745733230289695683694461561726154597813850617764298055424535835943477049061683734853343115007202286914160063004650619699630398612197271185275153994527702000500508745439970617354882976053583518346317396017767856603223661725962364032170389549991433762338846335701277351166557490444943403093391205327983873865659729986308516280759632333209862113845672195447806519247803097589977786834848091939891911034843041728866029431730410744191350554104217847141499146638592861384876936658667077886115994071311805621003988753168821609307254744040052359885081829857584589826320888226040482621016241319986814)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696982703574088819461061451322750323267615,3773396000990893771038685632544,10142403264408420504685349713516581,1355827192138204139176572763836292007598124,3783433712218764044866278070317,11463808176850924643498909548463209854297446446,27452034198046684846127,3070244840157428127491186432048,301058541308290046489270321,927965128758554053046877837863546392833130854178592819,299849025319003235060815925,2515784337299044816800028694582,2505874764828293120124231489592,430393531643407235837728826,1822460533715320677875035838524,156867889997223168094216697181403486270,2337464144601003531920529037375,284125610029513888968284225,4090296559280673508740310440002,1065605694123323202886403400936096342299163153603369030,374785747035486605189781576,10385851610443466391306522017339468,461828554846755158048348238,1328615239042711351140158763148775758895185,14929656121781454110374215408588883,144236167178978112297647542906740414550,2525695107773648283055474546775,2525695110135119790055116445784,3783298310312817347042902775901,14605048427976389681144970784413791,299849025319003227543574624,36602663981590121453666,10142324031407546594694035724638309,2377115707429132776201392887910,1306833179064160693308016429454718853060713,229721881895328943919569002,31803828511904716340441233947301995,1101550599175946048341196394358428996023211274939144302,93911472070385992778062734750339470909445559162993,51628377713584746229959744064983103075811713921063878856939634,3763488851832612035582506211444,3763492480381246611295070230645,3763488851832612105955277445238,379621450331966117467986039,24502408684908899866776931010025593,165508034357877941549547489902951274619,37488252056408373106816,307102579966246305322244228,33650104048291151485061,233350430457776687796787334,696978715322273227605948756215245447370887,31288920806856328878216,249914985735011543939480790806956742794,34481364113432920647118142201960588,1355837825962170399158381372958099461773453,290175846847588086878771342,24502408684908899884795727566805135,2003751407858846420722367051300829188855954,150905753736704127701821282953430936052896224909467,10526975422710952456220912895759447642076747940,19960089892662723320120210279307431,84416120086088964778120943507185506473,473913974660849086315436202,165508845664166816708965244810104019116,85080896313483610685433767993596614829,85080896283817784868445319669868370095,10385851605610567035968202602879153,7601890334790699228873423857256906468077818729433862314163,11106936357996168308141738079490894631991384247,3793203037191682791815397775544,696982703330798950301011905231397888137402,1916655063575693999305181991629208116861123,1257898212318245725861173303493,36159095574647381858505,2515764992124459400963311671498,1911609144309427916661892880603,3644782009966909996848057424092,2297893588215584686489217571037,233350725623727056544110814,20852783346542314029146860440721631,30830500685095895032000235791358176,3070273863084070169973710461154,3763488853161210035821708482787,459410260377623521054333157,10142403199118751949583155377510630,696982703574227486886433140666165929941223,17039457251861961380442787706499941785119529212,475123490992455653476342013,233954512971094263882655052930997033214,11107110618461406980922778055868146856412977409,19797969280835568491471316520966402,2347411190672137388043544434947,28558900518836120726630940724336901,305892768649057676350331143,2614665985904472213940546443529,696982702600533162111968560114199327709454,23285474029140240649479316111661330,4090275999424091667344141687060,3070244840157428127488770414869,4233007843075709099311572899658214302619492580108766418091450712168731,222465965398034580274714918,10519863597995758516022368382692601678967907553985371183402,29856974723799454220641849069541677,3723878398533872686337485445423,3070237586159788581946303748400,691528879971449522330355999681588249729330,3644650234838854613822638233908,980083670035276188008869594834051577026869,70511664970919684517357372668566515339206536627220456187042109,7601540085918316944759636296580810372331460348137475086656,1328619227943643245838070093899788701014339,10304583310648117730904779124873541,139579116047406914187329197901857014482057622165830,3109815400085126236027799542087,3109815400085126236027799640392,165508034338052766886113233477268281674,8028845450187478844739818860929165543231134029,33183804847997072886505027500448080,3783299521305122741461758974290,85080896402679366139698865363563616595,5163126003092577832680248748034816606557191033810830639250605152082266,1143431753061891645018202707665286334998234207888677216,295010370147117773816502641,473917517606792294112369010,10527193208743018388245039242128516786050177398,1377619889185985844709109853239239274797436,3723878398533530359980925163901,206045431262065399732830724170244725119,128627310138254399668458335252754284172585120602496,1109328481019049873395005069700,1257893375287558382342231792006,1377609916649365523254032866912956340377998,84415795567535306647334745246839347601,2060180081140026275020795025810,1236219568611255471001806895837006494341994658791725471,34831578539474889775520,28042221911050895464866,1377609916649365523254032866943748571535781,85080409565427757056632295203404028326,2505875978476785488786529622441,3783299521305104727055732283819,10705642750403578650400452228272532886887471532,6302379018583318150254721758438487614699599980400554711517,217632475836940282111728094,12489626120434094049226986790827559074382256608,1257893376614985299336512182759,120974352674708059759776098612885625321,38031932149821595693856234974087663089863348065418205901976118426509022949125777798408532813659567964151166999033,228896365545490768051112621087596411642463883050667212645333655600461493443071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2928045484569632823062561880731576846660844514913055933797002932831592443797598930291763161216952852639402420308838619811711353405309448408520991544305168474494067582891344595137156577544603015310130176736265764155337089986059994386944795669221574984037463819738240534897718740584304296915698975354432700925393477842102938411582546313248635796472610844650243226179182503314240624719809651046038708353423621397229050399824709187500810589372431339661151522713370671944026539171720019219082599236493591196943969177274702267592479942972072813341921421380148607973853991546800066008302777676833523249024071215722438348771421067030731341486805532162215671286254227046140190055869898989470215208450677362228763160152430522994339447967567207983513898529591703308725408820618264170293871982777441284993947122881719428079509169638832625472264614517688589806233961912338339654771851347619630093964536152682149249175608566257552046839540018016888858254547092356345571436827578620418220303934775655022929148233406198202876617061537639289494518565699119924123779274640676306567472805140849604030375182166672506026035299693933518126816562794521123306811517444337489301234689388396177424319382470993822084166689397593003257631772185107058636291045723553547067367294656410813651448517053437275878240983489146742659132607747936516634297566203439936983185139800757606764694469317896322554745480841851364555533843197706785586860878428259004976691572699487751971429557586657453102380082784023007051640010012093138542678588408592003472904914925210952994489320620685974104510420987301761283097543712047398277475290944622841266205530494453953975207134068491350537990537108970349893539958686913749681430971430562065462764936854000626342724325934237235159091658727010656657003934806772397623928395895247514848993566504586233416813021776405882404617112218288024347314390390120408797484539693245166132903930805731298359569543076567209683145483741612375030757137273274108757081498586960264376164107992040353074179566387205994833820169736447818204469639667487363166538672359710123671827563770108522299287450198800499412635580104517016116651904356461118419012093616088896027912673693872301646540553159509558655032797778193821119525678402812767938118400410429477827167514199704058217142314490702842456181750042220591819959915293404971773036829088990297984202675919710661971212836271114790657659463410351384638351673743675611509241241472587763333239098160379817857586263486149299705540934726101200469506136970184019542832165371501032944973014739289530242168725849844705272473426464258485235479467330117572035967418642921276261527584495972706056675867348067364787574311572663524623509040037718763706746763274973010150917360131143976299878938922623954964912890359030152595630527483683696067397565341473584122918716754628156386432899794993294604775959067879131688293791699707911913141714120128371562704926219493880177138786073588813903156795642873758826551002027550525132912902415809810206636834262533851729485837490351551355177555172837555903812837636483874976902221608490685005364556517565287650526428041882816286090596176942895768424465090410496181524092979969836785193094099030635602309070674772607769651177245744270830839352997430416844159436550724299100443062498966936726271756553146687043774812047276050736649561604768661192820187529811546393613074665044173631258257259092477241117875775643599835751213919372136)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [67967944587237548472000317863712138610420961548882,84415146411566400552751388912343620183,1399409259268872018938217822892277286705752,3783433712218764044851245455961,980081014338009270775059137010055346526810,980081013688912721784581051770444043131483,3892301097835224281330818882140,3852687016578092112534046906973,3971529260349488618924362832478,4011143341606620787721134807647,4040853910519472292437958466144,3922011666748075786047642540641,4011143349576623165840379484770,3852687024548094490653291584099,3892301105805226659450063559268,4050757422863752956517906782821,3931915179092356450127590857318,65773149525052036559830401709649775054762383972968,33102675257948502351716419676805737,31885730681728368820354685453900394,980083673118519399100934949865848626616939,980070379864946442457597947432342210615916,1053656457583983062156214042146859813224137335150680685,980083674092193914413082402358827340208750,980081014256929157218530591559188425611887,4044288211383850632799213004425651172355947078259059319611488297163376,8028823664139573016859289009265265320235506289,8028948908656068092696797700184838027505506930,75731369306032903785680146748160051524461134940717264884931210,8729633411124053611116970388258514287452768296729502161547,980070379864778078983854327332998620682920,84415795567524424396280674721834375849,29856974723800339718409384119147251,47376013505533782851294317408803896940964821287603193764283617935743982328,28558900526089675608294316799990522,628653450584618431662417467968427052961312079707029649742803180291,628618900141627578023066586296307836997226009421298427418969840404,19878755124345300678802205300058144663017952192526993964551794116830370587,24015492194255641885658020816919324,299840463885652532904368925,3525799527258447132141183703838,229719520423821942127827743,8028823669456971748105579980835895673098541857,24015492194255642137883793501068066,1377619889185985844709109853232639789112100,308312981921908126154988325,2337458099824367543779434044201,2337514919485463383940321647402,1388477019642057945423347517201267591617323,9099754955253289049355420028574185377814190894,217629671805639133624310576,220051065219783322108566322,461842574390338143584492340,1116250460923332469307008718452369332509493,86236982700962406315917021989124600292341467192123,32765309057824266591037,6302379018583318150258709604754506704221127080687643007808,2624650505576997257953360354113,2684071627462695511148518316866,4413970327987050792398424290036118081414357669996860218179,156867484289585792887632056601137158984,2139417916241204947792704412490,37488107906035925949260,769333376291761948583260543143799045714368670153186256,310731275328139656372558801,11330085394031160402913868376670231935988669399,3464769507595788087423076560258032688369858920608670952910718860860415]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 67902776590663630464347105654824390521380666222637336536703289195024563287334185818825466682878758462800183576857287552091349343773476166150935000944263988294794708690796966205946284612177904077215952103970082277157445523042697691277350465565960610502986517290082715919327444167128393459717319872087572775578301704992657831052356556207330630574899282393389447254188430080219629673307771976494089497239095465850258869285346426075437713681993109551642089120110565097552623496579881000040904251778951547363904350403083586272063991678990957008554675844894846464055561104051248182889727887770262927340972183666096109929324002950610118813185251239531996762559156051569826352592495686352263567245639329971104309393339202892131579403343566702915562088356285843814452054143220749425943130680673697812092121309267793683599164833465966046011828312619688929806678892603374636468900301956898400660263427762881817913274126318071316824963594023409481069920245224745336333597945234107378716910144674861003492822596957902103840094993139667846849258323061837650614341313008044825182130289197154684590827229869426298671132041752459101541858801384546021071489829318145532219729094360492922206480448964352089611778035845898983846770335253842634432749809100540325845821596092980794114162421953236559830483702830897313126569217375716667529190284776305089662329776040721193817129031146654572118415502709335048593747377703820766483734565972671142430047605939354052972612784962554522470143911679688136095394735112751395074362291823259983401073251903035805067180036974699035269594352177538345132685659190551367540422211982898343989581043799151430322098969227589983200094562319448792166004738555139048376537562871901018239248881092277640730526584600921157584595210598168735146580522047659053030321695941758049919733997279296838675355004221806324276874021225648605700757713694955606687606883778440336259214733944207590911990617161609092397815276013135402090797907816383072792564965148121331132840729193324613468421048249373910393330766853830720742907031266105603201364079875981910318804344598208663024839592623316064225364417222979247224319977458444502450330988760938760676001645790080595020326931227394534161851393300329833629340936943517759375038147782772736602617939271543546518718359046402847499152164026884355363159851106581035621677210397825774880481495670883499531155553857150197097499604092934293968087270259807980963947365486098538120786097191061749889873937960853631565480013505157571099795008709858275962784303335801265972540818610346195343110818146745557795423599128648130548775768619592074331993824919360348062591147187948037914598165369740039902198893532919270738812348358338457189777587284213302387722550858142042114136624019529579235999499032604071774682736796498410995798338709173501976661515409442233664137745797964726111347801347001034484058283165900825017262149015106277148893868699456909658511735032235150586550098554318920275568434415502624327884825138265348035139925919198683648074296924446335859640311908351621041963526448964198625)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [34676800250477615527303552137044147331628445653473140556878656338943253511,1911606726310214734813867056213,5709649635920062369688077963029934654043495510,748375075385331686491218332281213680407027483005295708,147559723946268470292438333953582701663,10304583293723303614053386203897034,1383056430633753802210972291456324597325005,6228807255615748338992417467819951562101166816310924549334,2466271568626570575576516304087,229719372543494804548066522,65773238684475358244899665073127798061118022425819,85080896402660023916952910240332815580,85080896283817785163665322033730821341,200723731946823275881030264663481588958,2466273990020326920764349258975,1822460534305670535827316448480,1236242590072362033366382571112953186400325769807600872,2297859734160186512994514803947,93179160041660308606364491860975300928003737525496,1822439979614915722181572041977,4040782583748739252703300099323,28558900518836120564490359022722301,2109667457499555471868984696062,233954513050315172841965647566342200575,217632180869227491599457537,162184315222353895374032518914072780037,2109665039205212408040506629382,3549170796561997063,22067737062483081221959263700819209,302264220284781517737893130,170826325594344728874294167830305316107,2085376634133427448864734889298414429510930,696982703330749432706229756585634296470804,705957613967862468991450451074962768513714237874823216676240301336,3070215825937757376390993779994,29856974723800339790458168908750107,31879288760580645821725,2198841456863986158979483737374,296219591114641966700993824,2456363207295680167516313984290,93181256578514938653798942281712299000790852967721,93181256594859127388044482488644417746622052179242,1285058431381535300828825096431280531840299,37192960000856573123885,156867484299484477055626486165603491119,276870284008211258962713924,10527204125030692258809367972285030496936271176,93181256578523579933845758868593080879306757512522,31436620943808122166604,8028948916632328681618710944196503638963854670,2525631030572381333703854169425,85080734143412216745436372754591620437,10385831803401509659648809564413272,9991713963189921563013983524559325590004342109,83086648750906405033273772788488641886,3763492480381300654490329718181,28558900518838481963915570269691367,304684727534383512554184169,1328619227943653189253969730189225512017406,6302385009279421833555304058179422589923472394818500042239]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 111923426694448663866596218689530959381917054310606386227009704271005882205962180812310128496469979545979635243857998499740845953301588194456314830785108633252169508725871495730950914060893183953330082914821084765496390175969016733749664205392885477236740075250385276596462478266100420099497559191013946523081561245144784702361684483237227066192455575100020632610140768471989958100916575024862549650241391952461154464695053483642043628606464717230220868712091277829701420108525035941695965340656037213210819235874480670198901809731662983242793827725193268210800068957284207562461614995066055209528265127679344271945675911275018387532133494874336949953239267304056730625915377560863238298325419124881299335837816427507981706785217910439969701545145222023341801533832603423910239942471701571330505245342159354367334399842911447584588591602671981266702353316446550321329016115294311704060502503456115715187545887341812053093370380672934827946425263732369330122884150695106820522833477777284995761230118375868312564925013309967070208446672126189033078853433755974673706963858569594461457199080980825610628130961507571905481761489517703315459956037522995477352967758689536303277668173919867364613872116235059636230717360725226421740114172619654108399845681516244563452087667055975635585192156612440842813104071676281794774308683323936917035829292474461558516044618281991074504351677592520495220726158954408342586755097409560971005070229765888442818048890601288007015956066979864500519564343566138295241500449023038319162777381974369281449829375193092660963933960379488885872831766209681008764295118526835785007910738861659350542960318362461753893908143947588252403845753667014329610138164800827056611939811768690847415385112034471414549778705397192203949637061755956808490122044126821268071330398001276206581989541259024909076892557758436473213796139377182478053246181729162461273232134316690443887540103385049439723018675515655524923997829365763717861564122375091321431559348105573606678295310368000736521512936138835119121007112164488722718463118332887633397056939701679842560255365055713391571800783378753580539675188426302607701335153506227122416069041019717197301616493941642380290963783781278636124903845147438950937627816444792499077594910022720004427365395891283718468368585207862407472613441000024219271190577783206836090956235142959762768957115996778014601594021742735391790368722827957317104881770608126752171202868169897765699223838524080311703915348307966295116536533112548127428160452223374658387004849572176170345078041401950234757280760392414227195127647258482553017993696852773775238712069309149676989600664161347839416856366771784697154496983952610219665775256798280716134820063372202237821881562312001205488687539972860472872534625146520188834325782635993570706629971704199709595612790722969142975410292328969163716023039903558361471207083078962762639030390540387820823235176932785456125448440961361750250125310748891639160331803136306903209839780629365930398618036680468786729362573290288084263203379971144274408103905512863860717451022251709825149)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [12667999430200911908685639786850486378564591114,1208826539343171935518875293334841816456715,81122975828371576209706271206728159903589189950989,1176138163659433873485695851937959815814788,301057360662522765765615243,134469123864362432314888735851289656624063021850256,28558900509164714169720502517014162,28558900509164714169729298610036372,2297839180797813474023931682453,34481364113432625427155368542772886,29856974723800044570495393638948504,17526131376889907790096122354638489,16414736984349035624076921141804506109635468958,9024387426292149115675112204876121785485342576423749033632,90989450219105611668418170605099632236240385482402,11463971543628285724135513408101946591746334371,1355804594369740819814016977929560787656356,308312391193675229086326437,33102675257949978163341691920719526,3179468055944427976897848157253654274004529095235388531398832273950333102224252583,2812779912781391136855170031272,90989450153756107446476001067462677499069895155369,579274657343784501690655370805927760746330578144090486994442526380,65772301993278017486587938438274899053710615453357,229721881895335532666101423,29856945013239101721368796059967152,220051065508081867981201075,1822452069758609631605758140084,3763488853161210035821440048821,3763492480381408787072150281911,22717170333583424789534391629160120,696981374102783361978372254567058719940282,270825949715664147240853180,299840169602647393511808703,1034578039103859750015131912709067482209988,706468342811914708940375424309115160046067397684764363,36159244926871381726884047364421209564845623920879515487575785,942936749925456799483833129413025721303803449430515443,233350577905635057861271376,51628966332569740435342092294963794828427521222221687162544028,11062476454307816903487172115473092876136718242,170824945964627008567244720570092887986,11463889873198280023941480023053060158130888627,2601931076343014494279016651747795650632050575431920503911382133252040,128285755748112780249438364815137185738,4233221777752610015229958733271624130837318810259591473469585007845327,2601931078954534126244855858026401667397022105703036192211448735866837,34678552755626736073615861113700397406735850916520372106038359883139784663,1050912923404522830494838658938134435864539,28383216559980703889120857210640263269052338414904733102817731673592700906,21238985383765729864472873657132098791779366750997344080358650955081379383291924667438877115336668307789449273987766172950527]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1918193468700332457731092593625940517449842050630911857512204987935726551711777573342875794762877368059550947174918553832412051504633840674022180667270407418381975349996804020220990501765031717061505613583291557152061171683412947872584949654151892374141853872589640595857101266156329509749746011531672628063575283271034055923951386440332684913488706896442636440088227804179860853347123410370198035495229435953389710231132454402418653335865479445716973997298907359056298267929181549541927136265283586340676992032394803515416844883579285366101407913506904016609385075427692985740651945474984873532748032504238438772494283397212245480960091095109489639427368664206537074783102283017852064650965732538083633623145972228085793380242212646006320912533085008777362676611787504108586791850531064324635760982292821937894466814245736297014621425031416638073997210201628795359315167812940285545788014352481691173777520709638790691640706659734801368115818887328552203756354468293882852851083352896759080161001802642233769424869392994794911633302549687114081761249737896495224585489945022419090628119915638022702511884107746923121873611687733506740174693652047009512272238418326841673796954515156940515109294574016903939771603382854335484567541258858616454664166881090621798167612619638529307509201068351173199840392883540469089446179020530520295781871995191416149061383572593972332301712159327893985926841344833623631811335271749905357920764196413004548810794430472172569604405463618684697893213865487067003704372853588505291575856194861113874944022191774136780563989287899737781502847109666592666926950249985954436780735770393254823296673364626036639438224448478795278389545774126023217588049966967863382933914337312183663664900646995991832717956964265105319147825705141019334392895370669606521166205320499068934989683794770640184897466114401125587616847862088528424715614896587407268920840483993521665027378479629791837935689368462305581893737390446910586770346101439528012419416406907813698003330315506326878618136177087880360285924663789925851324161176248388871126139389691190426399689808343335879652551200672560818864468063576291823246826581201312720897755555252394889710318253394382155846187465611249056484007810523296609058754935574504031410467506382715287034896175927966864843133473085544532118188274016618301232259462422089864887447726062435174155180298646863205264015092985518968756577386972086655146019550912581361408141541292908637697148682265333204605618393761341945472065751636744605301476540088705506062508534106927886813406998204441913685389343718221001467449755614213825961626523753653303541451656534182614176681747905357670007151538922458582061149331192915529553789352093521786572030000749849554228803412074074550102767230627095812883007662520038573076899592380238077191005131694475547369632223732700201653839670885126034560382896025313876632661449436648455659220646968654044637613370203507900210437988543834201055117901467064268971656615812640167310535270511564104034746)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19148506262900014286270827792375854,86238811378407557243698171912733784185310958723119,769331549593355364134044830426032778465650507687534778,89526610379139208924393833267252526167207373381830,345605889379646495312498408996276613310596375142059656009736417791051598864585,417994316804513206088732151913686259608891910396612006504711790825,11107099728096193977638982820650152827620565227,927965128758548607199779097153650015034580146392375534,2248670961509874850176664857702510758207735,85080896402679373814301015759250825502,2074446389646354356883417058697445433942336,939937018127372255671706914337405762911942410816266573,1339498958034477301999706242413053505904974,6302340107562521552163680475756828090138515120940517695980,18421450109367996951436727599666511014476194286,225278967049738199528068079959268142739826760304545579159915962380446380728825,4732914994024861170161865865215323501954923930563513131519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1981092517653867273812125270791056195939643111963112188975186501801347884601518403112359670960644610247132500936160890965789330703505566106350975561993561932485010959774971537457285445266643450658284487854985611982330478550995385422952456757196485199380659150964967445694222707220265821208717610520948849528299288772048289209702546464089133078532322945750853109134228693489502716458519797402174787713092858134684981471376660428388359522221783847147876707203101361343665371729798146031930706908052434239220780102840364940271974888027849147124797579873605257561041312952403088737523950570294938613883490831775469927259604998021261719450447258835917438060498186757091269550756657541941295267519132266364769532375823476112863074386954913227588294786416089230216972880784603138804974807744907477855542977211253459806094169538293269632851840370648903360957883007194704217579132226254550951319013483278727561303630646797860538419625208425162355651291432793529691305591193379707988925415604639309686788153784566137537960388534853291153750269874554893374253472915097022669333285687882280059268200909989313535982661603620344539031832788987337877362385854603759117422676973179179432917452033356762659242010760150130773585040956203544157284301589097989249153507541665346228041720419596451521122549713274113870206369828815261231445320138289984229475113155355392132567470959501353371550936202914964631277987668954018786021511033060612020241053674169857453593306473889856687267516594771510980694007648194042454681818910891736466056694697134441016727163801065988784232561551457326771675438383462761665575998432180690277133588657551842459330705655601490545474864571511581618935898545241342163937972737264101553747622920150169552903502773748279355512481707194821895480584370933597320112069410063604507289837967831031628708202490049653205411863694665445986817695016984416036867568114546192288708447175859009818363837032175883377806116433025370532201890036047343558984175202420092585748819435139918391375398528001075590518954822555067811476216084920698835080837234342016319397782984235424395812210415198072280422036007812266862509582396590850209271486482103481571977396080560995148157131848010979721399222195567309118895153175869656729823128603644348817774160034721407801011700997610644501108281727334091368906173514673521187936863167392399421131121390990613821595022211213904939829576808657162267605517724884473466362810341348802573093503018851571842574090159150659534988171633333026374289684275491603162204421864274264630098188614623816340576235780145640316041932261148729906709741345039715427527359817667785629877902932683829244747110480635306836276765795293436214445878129108445589373291238052375130602229983154634715741935262892692348189373499386826990116804641400916028448809604567501157397533984287016326534310633074464448641886354139996438180946020968563976662157949)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8609045998098420575199168276534307601166082562,2003742102289320208516020390514240920003203,62273263326058971285492418757899700723151775569439770823631494,17525982824085045970497349838447267,6302340107562521552163680475806349322619730172067949716296,65772123456620083472649261347157403913348205192013,3356908319925855227480483328333425022530252472715239828216663228982157,301053965813072863680897936,126335219870831986577402896726210945781095883627582365423897226376125885016589885217088441,2466209908982101217058854052794,1904773562079858869584605255944039366397293586918189740806943526144528453238432733,4330557709677975263515330378862973970498324636505983439216671493807488765006361105243604984728806549336531967]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7892381397905947079130486774118421368067364255749997318385566534200371706510472296709019724335385289868740043710618356149469388046191852234102813015610346550341263065150456783764918798665486805667035860523950847653873338989386510773465099993906531502818891191654563979837775938087191898933391293316875358747399817673137753240092753680934722218832863670506195745891410055352000661399290820305700756465283847659132396885643720326308474043158732164341240849060100817286556414278341965116185539284814551000260422933673580624668744986147868894931795804855925584828580909826948764218434147868049090127141602628876611723638174487834220402785977080791300919909693374718505042187497081851793609430703915182755106735346197891570469718728763174984036667725182904118689531894437675693222585716953374384407490127354194944036408357795263647064705131886373322757573203248490168254154914665624880057824256555533420228533279837919222810981138976607943786109130842225147143417625883501872065260535969864904707642735725799414238669096925990305007468770340736450268953353065099620691461700941357005058528909803965759496700034005457437004638650879096667471436753116892517479571876733332005557682757715322158761904778341095049699505361362610357842856482771554008729416882859270425254302428574461996053283375821259870468513633471256940389599809338103238266007663186397234228944981197642923274005925591442835535149123151530380445358562049697652692176862422178953366903434367529718963655090173663633531503563176484738680622383346805362649858677109023555339712756771775665846444912018832015683870776067475922421969317654462699047834578833689671810449758478112364943041089311669316886323817179771650941500862173961824122612303585801677400502341277007969096758173807606151663388691693793078787832803299533584013117180920989181424107692196717735685686514115337729132512503626543820602087352541651720484304456252882373677561719818738477130078408775623350675475470016981425533318647520923387756659679914926642589039243235765217086668566037853077085349982155477814325208692860888072700805576638111343642208364736428486310406041898134647606268085521877591334401820328114600116121884236893299244973258638201622694979221427398900609283579241162214956776361573981431942686836978799170129341169166183104016892258864141880312212594626167224988714426718755247489678846212459709482565546390446196720549308400609011628292085982780882698728119570292170129349302345236738212338583656384564413362253554097723325179320854603164523006680844018696085344924111342984123271236141268545838656182102144030127552218598624480943490212567542613293676470654906099204036395950302342540850836514468144880752866342049665091567566403855579573157925622717084089029008357688868277220448932781689351643188859446690087529727505198389135336)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080734143402544896157597950016791644,10304702155319186526508251350574177,10437957562170899342706317698651979155748037732,20203617472901813588220723578152039,253897152253200856861582389739869840488,164838876476189160498285034775504200810,10385851600766894692003453246678124,30506011848044368562140501685609581,1399400619286899416985043948126594255168622,259945322245334287285593199,30992789678531565876379096182629488,252571494337902819915676777259990656114,33650104057087244510325,3783299521305122723869572932727,168829156730813002631898220388966605945,10437935793404823847788996876362874633628296315,162183666145628870042725544627421127805,10304702164988673883365509836874878,19554580369215869790295792583943297,224886768570308230012085379,15416374529937692332867158392153220,25151356648452781277227803432658053,691536856150730477181341939651066033644724,85080896402656396549126187409244202167,459410260377588336681723068,3774757877198231183867820337578310951468785880582156320219911171122528,838164621530065755355331290880129776280983986422719842,93912007201157142353232384646959344014329319662960,310729504440708580255606142,16530282385046878004622,568757984276022689637035027582944012510385947773150624,93912007201157142353232373766183687169731188106719,93912007201161794813546239368556950099158535644640,1399397957342224454182868805023785010472418,1399397957342224454182868805023776957408740,93912007201159800971552561994747594388568115127782,233349249397757391156028903,280460030108697405647564184888919737692380130089864533412204254192607019279857,17000101942397900495857764944830102676919894210988822173373845843036665836644336444927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 137394743134555308863987190023873314271978734895819986324742322030744291502969443289234202473173005716417416715718609759385784172756118293211638054458882171125088796123568694082959786143103569895767029385580619623951147407828282474541549702220815876275504081722296990821646763969507341335353236903598454321836301361473876178454945569863812423311330619945277837308627151727027073238814192870224280203799505663566440940855633358470844069342273776773007137688544094067036755843285927327076593401916843501352106292519343015616885544189634724040778782777980901111845865500664041574232353338930871808524729793347463558149822783577253210585133701074509865642326501254832225446701742026930769818152316710050399486478518216054309415519586705043308230951040500611149329699676410745980058217726288933448395688868992779257240054367746123879351703300004744147818034269699175286384765225110720219810376991467611806357015084789304660067343073911110558510787828647296814161512413912783791286282137641367663235824528710746732324690258888248819265765401870560837930663164629937523010856869541405051340619904480348469160721331820431752986746643017805947828367649817660628369315477075465125567064671969231137509822316979399648452168283607360311683606546811107015137807291948388081576118348935783488626027448167122640001257796914298911269875543556364776717837328750548882429862097828161079690623001270667524147569474116074019043134024606429162561661460506106775488887737952474324044492197628612989074521838829118155669482042086296378982412111596414489362017072011971614977691975509758601772825597967268663764366719430040067596837010345714762342070736897157256319190896820687654062158932517489285169105283739315402354819130781892136319538498447218940763444367319462802768080241043520707109044877664153618304734380638880653148429115938776679695697203583004291291498871456366848781282083181829756817854007805209740772760238747387039298276117578485455003567960249167913811386115606240212047935464674090915514698738274429560741161470534760952425096222233235057145498950175673771718203391582196584977825649920422962947752981456334170877396747899934114124649748781171632565193750906345106312424696252759290488115607209063637363805591546099266997171926513509364812865191414817718237238303112505956052314483287651468597632172803435470861430910617651086406492013872521251968520804639947477608285853172630256028089888801210730453065220014533650935695870369555169675095440432663355690380655622693106153512998277185476479557890264962876553889128506382711171821206941484868694392534654598899792693100833095290288372341825529218472377126663225370311554673656837701796896010664366366772341085370725143562663736337631178477559200623479599367074840173834354925923593641945633049178686094460312066031058191276893504727799538118367352936694424726654246222215575557367250914530849847218694949640573736286621265588641671565423997546749277684988105617726236)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2248733440337309546491374829143192973846114,233349987609708149311546981,1399397957342224454182868805023784742037096,618772793472571689475932015966715171001461451925697775195465655923,170826325287335599131519859655322510966,170826325643862330445709378826270287479,170826325525020086674312872435954361976,170826325584441208560011125631112324729,36750166096499361031802,217632180797128090886350459,19148862829526913631021810740504188,308310325320560923475388029,153551437575069246501987966,461828407164722774384027263,374784861591768865961191040,19148862829526913703079404778432129,301054999191141123334383234,18661936446234559475358073909552771,1257898213499882300444222695044,1257898212318317783456016443015,162184477422205975480976411516913460872,1822467788303400159957789877897,3070237586602492414321707230858,3644649025912980940604503008907,3723877190198438989235613902476,15416433952269241792575318232868493,10142413177600879592782470374499982,10385831759876785952599403114964623,1355827191813645970227963049278296416724624,8276074915343749669611879468181137,10142413177600879592720896649569938,980081014338009246594919431254381796042387,84416120135587216452368126997285971604,85080896432375420562882314983457564309,85080896313541645765621162123046725270,244597424595864283266115636184684471959,84416120135587216452782504348130518680,2248712171553710565360928662068665895331481,1050908269402537828443061185261500811159194,150905709058991146362525255839478331828855159170716,2525696318617298680638604977823,2466261898843615301426420000417,153549960592523462425421475,1257898212762012445133373875877,155537363788557407972016615822722737831,980081013688744358310837467717489658209963,1165251121922266321714640356100152312243884,568765292498072773884719611317833716614334902838109870,65773238728022194910968008763648487260831592162992,1128485341415368852363993338862499864867303967491827378,745380458396592631766509658840703737151293982303200950,139267020214362136433375153853796509653182202770616981715667591376021543538889902839244479,408133343948075421289036705056668962804825112808727664453951039186,37487819466751491221247,310731571340764565978359552,93912542419041907088187770623422717127963180672783,25151990559603158686867651887507218,37488107697127642933012,3138931044100571780500984018766552178211934074235711268664,90623851764167396660668343803746264974259159541569,16993864823983908972181235327724694644591044432,1911609144309572040646061500242,28383405287834896583079889298837953306938009994327633685095263351342770023,220051064661196229483734889,220051065508013698260281194,2047307549851170875816844137228422386165612,62273753745586693426010315813398132047208276038249691175528309,3464771150688883952380885101418866446983664765631876190670088201447296,6302382016124112947234945280368076006563971374465557342163,1383072382911067301363555416281803103283161,422945697399815798189620424161597849791953854104055306420114565114,51629113476071194753473412844907775832508989873639476814292991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 109671694132269343988842289362052969593130416475430815262174170079187655222097287203348998642253045675133782489546292441032894023478147125913103373939886051896467429833287792461285553937647755709834176670829729045093809438105075344742968168865575239239324157090315783584703226473405090451290021828162919327596500188385987090948108929443462709513699956796112283062136995765274579077995755956180740528572313079031578826050796814578377816346061393200034638785172177073631690187908902260349419961792552529611427959098896204026871304414250135137523706125290906580514269304315425265513698784417865474052793817375378615310018314125458056772349043728012525219209291372742328473384673044334885685694928914530369292592738647149193533873474479745638034261442188687626377652903212046327914388712568500592683725649554127246171698464557695555260779931101086397469294603725664268232984993603410049398269733243395527229137468658513283087160276652486594160303853451389009200708271079977988482082159472878589671812377548445533833884759164896019170829973414972360793640052193658644381522075272935615922233267569347985565440374316408554802397205558558612431675933494700610280699187855593171296360221261225216199276579778630466264990780235666192234340704977723764840573419313784498058172509466108333572258499775003747277982176769806512369000433292823487273129623030872783361234526829206404107656796656740480866685215260116511386943995454618146051663373187364588759098273341724462257539967327278780160090917587719914615006422591080171319706403477712190253446708393474246367901922125417457652554291974404843049652268592523538741312407802663365423489818417513210499112576651293627586367952218999627315711601210137549942984383239579858840896103472526138390720318343006252451591765994397553614877433493562135793133640918834742399794205704796945569675027827138039180725143280308545627474909335706678576314351572013429301175828055634586210115092786585968617720725054716375888897486106027228278987734730682421167001253428972602637146541377052362019110413791076967089032132840311481358709909656460203609850046221747144090425673802862492633613240073487154453816615179894441012249224420052070790445697451838780073926619379796935208113817675091983792176820248024002510392374091011627614268029171960283675041089292337385995605023509177876057400656439869793117596793852659849383113807694454543769032885457871423872111273828819983025101368455856706258276510694540381368901458212911037657929887516397421622673531602640995152521083162504372136792897396394584019400289104985133420972129782247069887122049780518190830994126438517896032529957956819048833843395207479486846698850544495522632717300116442743435239593877467534985075301184820579333802598995090031643660869431300120070011859974828993194331614646404222586807300988560362567352921141051715801006594510568213370725041968012602130043570488682062648257390389316786746824183850258640336970125077639999802364279846104767211602446577329604564259261651524651304005705715301748981438338439198198279793853226198114288)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10884026937243897532069148304969246812118624292,1306805263329078457326110034751658066061354,51628770032442477146677927985068868304306739044419230902265923,16414655301957681397006340959977501430392760411,2268149173217337386396398954737,252573928345897506019594799045074888951,10705577402894659124512088974725938448550209789,760349160396449829393781501139822178278919978576652549,9024387426292149115675112204876121785485342506050709399814,37488107906035926083847,162846651523735206438309422034574206279595650189829386182446098263121709967651,286549217611344895998044453,37192960029470453770557,29856974723800339790458168640317758,29856974740725743986920746115443007,6228732410652633486786229238926904163050186075464159996253,11330085366116885634357470549836258352477907315,65772614225492192036158816312672763367331555649909,2003702218634042034229354121795109291272602,3773396000990839734438347647387,11463633944968144817573809402332774085563132317,85080896402679373814427116549086620063,2047307551474239027597076276749690472114592,626973395584306373442413112862595694874280567954122886111117388228,90623851764167396660668343795186975724057927592395,10705648194920556711776279578727990461875235276,6302340107927896961496406448855124498076409908891953539537,4468072241212074451,286550102550648480237824468,2060145019782139935793348880853,217629671319171210910771673,37488252056408374028763,37488252021224001939946,6302382016121972015804859966508541543292883346681555986929,51629137972070682790292664143071569593563268454128986869082623]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 323026729069331481979450292531439536218209551344972199426949100794599933767320354488645652848576170764849546414791571537897897051859292384886462450612712402638356021028461276734898895839525876225894130343495437382303646162152854304849853219150075893645181194138384600062853971235993590919143000773874774448312612094351574446244716283384532296050728758224023742635791340601051104818198933903261970206807478959328392244198170638651768383032158230298610857298958344960465133670805582515222088514188248046449347357540104653205468889560049322711276302065251534821113800925126394217985080986759729954719485383816128927883441412679683735806131518136926914585993577145342580447720562037218308852092204909806644112518477273346630578257244946884673964332951248067144436978864611976417939058108153444065173857139299626937368764874175022385251085817044725428528544835139474428232268722248012613827777433995956614210791952312510061439280060274997408248492179626686428616652099688123932940915727209240961412947525107115303841305389066717680520907885588710957659934953199141355191118820217582505986334057874250211735754090361403397136377017187589821545544643649467493592021223645687845806109473854944405769131868971343623984064275590348830170972144739144508490589273322081698617189937779596940981898466594244511387662752495978412972326923793271290932456133514110973095313532500929155815016677948582454966932183620009980569134493657432483604316654869352678875011202597904283635978201805160621195823526374837188011482026425856759589111009493797096857998058050393137097448972631181179439630988865078459772151568980749212864422169531731603529813822662299341360620737375002171215331177419820389637635040562512037018041916492832837301513360731314235182221595363173934338222500815101901176907929368058453535286551545116485385031247583713959552133871982838006909634071188118869315704988999131922320009738545930330476194686075783943490841730883903060285380816625535367493570902493208225804544125979205932843860530594335838244042857291361437691857424794966145575705159907865848862593363452274440888422670990011005676157263090591901527971605122854281654325506357668775978120124416942364717381667915584986802091418118601378354301953455092077824570257965129213776462673983799437014190524997809252530467203069992751086437982905948985215162942330992069098242219043678477105097897356790071463431621512134296084016239593174610186574981925118137672884158350791864717203368585269447743111053919381715328758254998924659673996431308136649192178976747319687865443246902217042254850975462478215427893674695999842771321796107910641871294381329345103945597139902192267362309551483877835753837576836815977389701504600184438435684553187809606102778792156174688390308879799577033791649381337306196775539968318372839364955703787870763573763351101666149452852801579495789298104194277774965605744351064398928)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1399369378047869240425752481683868613225202,126291426936989628764777006968146012915,155537363788557409153094671480452164399,157532098346906628035911626543731452722,233350282631620319964343092,128285674638286242564897160839730703284,11463966104423838288866791056387967235623889847,11463966099771540303619585501224642524642683832,760349160396264712462863092619247639777249167287135165,1904778086201616474802808774211608874716845738671417571242172747144974956806941685,1034938124035558201080184158663809182316241183936038167161574981109023721074060368554348162047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 294949665900914655484534296170024978228697695176751912713392663029647935084249247779826662080127995346437468618014837057663214816014229360555789907286744594255536948779507120447209511839337246003423256752696545417234836149910446697267863336271314364283216678992722563462717611255298261423724108534248425074237972117404734129927449735266884183924095334977908664762060085587301399467102654428128775046789985388089245482037783111684166568530448973427899397637063204556542869014437384735695512005331576609013247056149342385753515789367446055718379929587784638182453325289316077359442781878247281338089101855036864763500998573410294970064761256838322265667250616731998798018084451148539569880427207247678832957940993143431619552033422238702650393685097956554308167843741194107689908387809190749469684811348795840388188761969633101675601911586040044173185103321207255928076910709018556263090462054037774818616110471016178747506949190439233688981165912900111397704607451412262821661568141179503851071805316017432284327741161188168598762233860143627061480718298715006940030447998119926464796042628419236630294338573366855799079234106437917722039233555569002906079291673155179493542651529280824366475738264730124128762573496237894871718124370158353566643039587616881620807920166468049413366313635906826444492504064850587403104740075503786526621435643850378418728425701590417638978287811771640812067269750605058913609935661132018376878166407277059337679725884943847767781330457623765206368884490292686710304776773742501499430606769193980420967692591285214294218488736735335576933388078534122505475647047867902527014513463848166796662755668105805643350402578641402550961425475114839884419440115871749994001241895925965611307327796590098996770176179338382569745842544583322506296930619220291362773591805353482613449937116491986734596810554372353875787752241798130502530490039809241311607306287887254448918612421771053446547256880962393111436684360107809592752950891591341664476026254048662297697735089372095965529102868115803637070158584310618374970977379998348892388836079454520535064603941089673288182307027673767739385330267608139786981622268194423263322026070401507083071197971821560868004717753691810425219379951107412769452535868462158200246353893259307355468968745136961244392997665417089122473397764401064308903223192538012029143521480867802325229053697575600188611144657838469722632713839209414246123001813328999904553017472187741160651127961532740918007921497693727612706894943453332745765647020539281624670603164690431996547837393323058824063235643892561342297452260755813026115570726834518737696250722506083788669518879003281872317150597257828278529899143788222459746285456991315923602202829890601814606598283019893501696765776665648715604571394558727147054163602118344922978155482921668315239192993)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36602375751213432482850,286548627387671304760994880,170821457281234038137909238486800149693,8028883572447777348163918006918061929118510270,696981374102704114470388257062384223169729,155536227834967902260249052611381701827,696982703330828668123036808334367241252037,10520321574518044160742742027072053963873802529840810208455,85080409535711157093089782210996251943,10304672444757948457363901308775721,2357267556681259363555492343084,150911373867554620100909562257194798019431420800303,299840464966760539350510962,170821457320850538279950512854180441510,170826244038841642274151859799834897850,11330128960807625710948565175403497883130539451,11463971552268349232446811623138508758167727594,28383391819388934343359991744228662487150628666197047626033463768884325887]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 396171877373767923381821106942612094614995251256219786095478288503397911884556039119377072545959513747794834591534073170170927161570300272964167386523914315164262155188216597952830249711553872483092017184518736684431370671419352187057082645279741641204481042906459840338627123791403166054466431625631056736457131087846156533426108637533759180427126732944587459870836256408609913406390731697090457042025201201493197790861144496983400456812863242723770851717112189432930993197654226662897631245191143837038415003041853597719040563467707647014451742843467742844950403342120326039147604226543406771113748029118902650827502031238881817864755211253066552294868915988251979293153958592253542874209742575786115094943164960657303585076696657728806622400101895686497074579600285521085711953566275275250309958821485577520173236633057302683510277003299632373786050367146574385362823311862038750009376164119013674441209823001701852811929463486447635839065335049018889096866558069209781243982321072130243995402082626119380486885349176145607912823782645403651742301394489327934030365335610986132012767242780813908775842480236440806226905789817484469373955995873792733974827759459693501905327252414378041945494124895888122216942773891455287502772090418385565283185589944416734442872963946966724453133077207362280936169619090194718269351547251757692242661942989668035486350723050537822315101536083804300261195484698212546547844161263509679728919648239017154068848342872343895582371382621766026233055039510200834075699471881505459965936865965663274263376783439831192106143103777120311792428218774953409034854554161826125592573141722181713888193852457870873563434462819887196796932094849351130591180415104259587614996723952940972777180627932280554502760785321376760752962732577643465841666587619167180665945816916964814577172937460534603448510848564147290703681132190095039849942638570165744017794137759167522783067898843552483784054269546122210657627724048369627983408999392517592147722596647175644577665257932188201717732462991271237450229949523551553240804665575310585947695608115051110805841556082615045012473837243218965376635749882429109727971298859816559547504617483462682751594281113900826389531187185942312071101181795525809973558751082352731561661415722338563115492343160994564776853908081363390249775390867295657361955400312942786598790911783175147087653544274256459720043392624041845067719392097951065787043374815771010513403389785815341785465966279233803297463271505620458028356883840977468495561134236323313665097730408314831005621711723748887592643591912663550398442633156085528015875316630767042813770735993066130894680800227079065103466239839094955790800724578125286241335446119874327098473803245993285810665422324434759777763484346121013559618833677527990662410166380127091988649923455396606737511429941788030403854142621450188251551734546035792567089734646369457980084692)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20852228672025639421131498836340256,299846663072683562106498594,3723878398533872721526152506916,1911609144309572031849968479781,3424308195433043641746762568799785077928471778878642767758084240191026,19311151792740029461037665420946997,1101550599175946048341196533011340173444645951165181494,1306841820668726063553323938116390778187319,8207654363261777781195366443038117396167142971,308310325320560923475488316,90989450186435845987719397835000312893221753204287,745380825645460569129475695053995735221885157926121048,180784176036588914836150370941794528897,22068380863840977474162800867192452,6302376026890224928020563145773408934369740374421817405066,10385851615281973592885236000534165,128624811605365618902198601116545898379157202054817,28383405286195619180429336878843641516791463384676895320648708026553642675,90989450137422553834270954821220696315959426297533,2515784337299044706847255310014,11330150741542270745991976080089706784093777625,34978125583383227969242,304684285605361614123314907,3138925054500862064803404914891714894053253584497190416093,336095397918854265183121149,20447016290455841378974566117945087,139218647145058385238069830888149735989216531951367,4044288215200426600555101069975472791747828238137852683966439447736075,2545496100378284687272273653517,11463873511065373463664551259993509449518690096,251482546468226288100486962,6228762358285271203919090327221726855598339749497081048884,769333011094998160158760149630543082790785199514464054,1219692975449909734762021542517753649114937,2169100672333249103243466747706,760343313542287065989384250525203404472385644885847867,92085487222346917742787928522953406791521666740031,160191203098281580467276774178917822276,1101548406923457380891829640977314503966432852513926984,1328614574428545062567481795832653203255113,11463938871868195332192809490286562283919912792,1904778086533655266823128595190529277633494396052693839448970358975019085895184239,1904778086533655260240507445380035487555406891501184112540699010215446244293750649,28383405301009781026016647830003987711053826053612813502535723659996835768,20447046011899330520223620681314236,51628990852498759664973158754489159172351216279208185621524442,3424323006782232676221835986626608724247558944454400106583454293569499,3424323006782232676221835808177088333607027596451288449126554156838877,8578357880736456259380987980871765428542287477109383937658704444154708633969119308869611913097215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 101221850457535021236760097149937079369831582564590442294325906645013633666276889805939088144609233424969644457355789034567135015210597537778978538476033809655361949358013166465314507061391357612533218714006346812600768769790786600735831763808340209473523483107470260113127032980586913125886451027369154704409316067259726940784244877335410409133395682034742010364066347883425672150108597107967245555479123112511975515737476941668771648698158117977183254871242623950566366168169681378270633435435902869341861602285667594382041596444904701172117529629418939593198154363312257712851914376346935318753537647128025104210234588831833848533910130609546477664876281161025679219909498690309363512960586796179664272581085551230606235207680519789024877835444331098657729593061192774249030781144575213687348290473245580327156865799583105570159316377802948190779716404474083189409113149506071130183375956285324348569541062176499695149527901782048307878840904722523914336190944309627596803702145350026029844860509006656764592977770398016696054438271959730785975280880685836958131009489504718354142295406546001643780023236470132389869164127764009188388550737920733673974063658459565867998672192738671479994733736449870600690157752708690964317437844345293200549419035969196311843181311564133408217923808689698073208436144240844475971752697926770345943204009837988264933148270896561296802377484804579085204928963637446146754176445225223793023794953249776367774189885239201842538377687112976597463051465177554333802723613208527713395682885315881465162300004177710466689061439832245769060528626551988062776854423542902548744397638944188169614349225551191709088298364413134504188301410613110092067796871693088513007218110155469689075321106265422023235495721553861406458732195958811420018061918451668652554942633475183081308642568804872140900082204484089823410100082346009038200606687051618730254066072495123119225155705617273517828637006775962711812829173645221484620140856857919220527659319793451700533566279844537451212597381249941786795058436937185031427878393308332604321019403420220008804181730595159962742764039467223607436022527599931909130984700156486713869106995668232680234257894233848515709279633161344543875895391535590891745726381376983481930308313045388332247534079143856052902403066540524433191251471150188161702625690387371683613501497002553415617766839708398440740757252467939351709155742105293729649986868416350096078755974581972481628535479627728095316514308555792998352255153130762994482035333962619701348936385415448047614238550509465234999581840716368498858841622647947179998630979279204700418675411196977015326083457993004328162576673272657034830567719999852380935253122337234217459266670370103715450127630686270789130340054797265416591755500111417715034328876650038455125890080169772147573390014740091998261152958856501681896490457996249729814994815824020111993012263409798231584053320861969721555219422769971941695826982348810813601627474271494873199491156712656651933194258706438059053)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11463873511065373463675432035650490370449092744,34978215690567396077705,1219691647520107026066883084405067387580557,51628990852498759664984049119783153439231586306304307535425802,11330085394033269753671753171228113974270243092,1383067064701029768621327067719077337903387,147561671156641343425593460808686711070,92816059547900607402360120194631214875252014854437,11463938874523730636972674619358986223652319604,28383378326251563304111464897992619721674359318112089916846778333984862622,2297893584083135722607916265887,1372178030095919432084833139194510875668925,696982703574227486887171208517129172660670,1383072382911087122918525247768974581182918,769333741845816805006292870951771862633386514772013528,742390227696917752406180111260423167247215351471682024,33797804220431612359145,1399408595628895292806360406923264173486571,6302340107927896961496406448696664545827538358458981691895,769311451358650705589620537893412275871990244467847675,20284756967689808503890059880903167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 303511738530725816756425607728928749410774078189577445671611601395951208545874850299419374272897153831596024117362896950576255968371185126636045525802185712431431381906960132330335425148870698864247558266977500785314145666123399147606038919314658448399090138996290779877563342507709505667910772108130698151132344999856500066153052997067219734743152077419732680666709525815448670517519971363853830436911386487949717465432278659757658588048804352584747607853096534600628256086718765167029412715525542942093370169614669048347287387404774815293505790952160173556773878084790187394366569948809411678692182811813132110003054348150910715356984785615317890508292753058594759380884565739897843688761541782440799617640473780653763077408828190673930349335045817413743511954555879138671499425879981375236456491135238840938053761097001470667960808507825093706699244621069773168378885140730857894182399390400505363406159071678359556029837778786529791265710186890062641310446087009902902683095876159118669740087022812265166573795209681247409435268626634566240290799654808427968148227631013880896646509604783834425385707739199300319468868807042069527846963237668043830737114076337922847756938214894627781596632687218400890433237666041719854323749322141367455690703555379271934574347009166837166413212257310417576740191421552746491437227645052550793463997956162905855821527786318763543219821587651447136055705861193448393853968342548503934966048149411216758759931211098211494021028502366202975093532186424453050167769302862176791215765527476095238746692275713923906664883034054568349564534093575261504024762452157305786013024816091853210865897801539596738215187417893480413951395278120603950985435418257238727005986662884676445006844361557453554447191510318491561981706120872091543019049085268314555182167632780264250033710991593752099091062218436113984768898663101617375304456231366677746617531059841032434465442829093621691034661482115480645834307260652898751698401691124630572525426751483339355103248604299296628493856366503782187203240833512255938455410169968735475280571233124962262316853093685844493069120808209638576540596954733136760008195566289171592468273820610533149490923820988367234402614539979911055128526481653980283206372479903668547386691813732337141260577507909206661696923863152288933612495905953274700502322540246050611761001220997061513194295864072275118748643731749756339744853390924813657220495704410864978590000505770806040555059978954963458735783157817238337701300711645087974388976493383008302784879178848020471597725490686720095677678973238161767805409942371579506790895767618413836023003050134199620667652307053044818877890887826177636653639372692850197221198473781648110413097315620265203292167071749113072688459477447511294382701940109117348273194496157987760102660934968667985289100)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8578361954807862486007453503286332404375884807925208781154975613679654055062007288215373203780126,2223434295071322702647070859437675708373441723853078972718311032778566454344069667,299840464966725354978423332,162184396292547004707944552948542616144,51628966335563261164032339445714434630492082364662103674598113,1274160090313868608732950761117977373455075,10214906550054943382480309348584960171752174309,1399398621956222346638739167479675909452525,1361294975150035880075801785645643016581872,409777240562029305762781395231137198829493726277986315999762854648,718439137972330885513240845376500542594887677218796286,92815345869614392626933739157505221008811013845760,1383073043468622901684690758219722881905415,379621155166037741365801736,718443523547847454392939032523296751230839962784641801,3070244840157410102094338929418,264781025523790604961166092,92815345738939316128961144894844752780942907159310,1140461618768244000989230022403691457320455747999085328,137390655028463069319748876069929999486990211625746,3783299521305176819833069089555,10036511498106285177663404408539437300270641942,1263270388335708877114534888688628291744535,1263270388335708877114534834645432763298584,2971262836539134610507590677273,10749961096624207750961932613382264699068494622,85080734054267234994841383487504134943,249913362983767583667993578095941137266,279822615521325076032396205608071213941,422945897114619719882456464738194027658753439701353359776931263350,2109692848188682590625582429048,24340010752750362258767647353647994,3464772800212036933523016425686039102468959154974817735718483558577144,310727143257467141674906617,252573927910079743473566321696944305146,2727367799370331629521405544698318855528466526423637157526269045084062754005595135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 575665024964377968953167170479328642626078362929860805293522085615220442782474310293497500772026532483129919985285908043635684798632135780852087213223000458355414588913592029648012401381221905756504188456079613724867041471879481410421012551391532848376321740595365020214255037219882203916320178917617141163027192658153852129377728194444115173941266166964535120252985467404790195042580137204118162005663303357649518107859680064765034485425491603253918951856327503314560326378948280358399641888493556330692799885203755987386401597776084412653607297453703869837380067214740660963076829136835322397644981055768557149600274814516837392454645373308664512485366295235391112407502945441491013529653793908416297349113188288335603415882543543084661022512028863555634775370098411570947277127168718768400172715701263298592735472592888246986859254980294670462449863537895022186352715808142928825877474924457676880240358785013393089102204025790519106920801812444053536425247906902828450240869775401697294472530248484557829495305785441066963897829010572257088294308010088289364326795643313881643554605953750702144965744470977854144251585032608493642091287651483040842275947130689842627143270805280962332895025739097273254362608849117270668344247199058581258984123424616898110138736321082093798127923639488737232291604260638788354503493343794549297024607089766070834839168704130328718540113653281415038861666796919845696542071982409809265235011735966981195069785930514549921093450603905416450770222939228926747569077675885951898594327371342560998314221964896659722317718576348713206492265850648032751562632352205185067627111427688298179275136687177407710531805468971512791133522107614084152930737916108361842835903077614377957404520622703420534695191957919379246439036881203194101475677155896154835842696457499004994246003378626346399049387978457319437103782534684401549677178386359403442600241557759901427257878374803071966325234099311281785712483586685589722713654102701269299127952176063020080844482877202114354705332624690769727658369458864134010605030630068855011874603571086477054111830209391974508310994646080804873173225009635492162679460240115756486230721349205809843148715506882205625209093820028061972744401829815859535069436454208669735622620164108455094596648448007213984260568099123705619383175310102580651918288115485529235419482228347966416510141470378533738207983388736900601306509237686695403000478419431667586848953989043338101961986369342409309408350455997598489095760084549049149642819753613539651526080964302445961491092279832908578425215011335751560820143824823119598113294172933616674350294161384084876819352779684277996729806515468323942202754420551515068641812756163103003251411651871090636276852494230921538699050890196466562970029396865599723734979760922597305537036239402646438797212871273366378689221819894229354391593250956321835842008875321324)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3464771154707087389241676382761515142341994128652773698082162630636565,3828709030297694393470443475047673015973154882258197471751535116858409,1904778085318664797428451153426652913300238227344567199825017487151177918586467432,232516856212382279602581665778423832048978555653058244839453280843866326873195,418006371193955870195472058197240166230412477838199296929817867413,40641526799523460932039981725839351109479954095928266923285409795970872486,232516304018752999125558114462299780367221898761941110418531953460823910167759,51629113452137279055804059460285633015172944337892731157886164,6302352064472524356670796850879283179232445914941373199580,2223434295071363142567071585397366977922208022242900267693084783914756776979248351,1904778990717519314481773948100446910793565501453625621469437817721719870656525575,3464772800212037074203510504083775083748608033875382275284407529420092,51225883066772797149903130943633443142868532397791103178913097,51628377713584746319184503595445922512527368223181027705238862,3343402016309773899612662159769754525486436195279049698023198684755285,232516856212380627067596832173871599157442449595226156561356615391031397365139,3464771154707381532602358853829921610827586914036593821139011454285207,51026364518065325670498236910924221040872469066716591028614565,28383324408003532692888568670057752855271171887985646871379679635360363985,3464761280272814362031999198662450128185007265098959305516029142545883,92815345913170536160899597166720484800995945756127,1425324180707928068749985501611923174057844118561357395639323642321031086140726373388011086350856560633398751553112484832497375589887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 195856486737281016857756263433538925852735621894772272240617757062873390328186966479269703395803186016971726446858476938600199072336721426337147583988678412829191215868051037325862782524682336368861128844784526351037350063653750739327385927150987730637026171886005846909949205087227852078321738977146011131687125768595266905005417725236029493885018405047800004069664130714202871092407109100942648319489294805173203264027978994953092354875385637790352377797882909338809068719700596554259698052738140931459176462588852007805261635405360130365745257175938830787914244125964552600061354882700962058694946006666799517719443412345003750555906124681968330195040027778666773932903869735681982764218933056506879436356370598124664673532496227497597832050601607667239508732123470678160081517999710935711840606057750398383532510112273101918422901791022882194131507031307153387134628088019613986908279838597505258972378952981365017457837182109971060201504033281363382993855114245250476135751397220801373670200624559466097955879079040676018820331047253181894706739865884645568485471516536731117873723232501289395712942877087906527427142796688568088202770649102712081738379558866564258636518177931480070615428270144082796499903509031463658736011958462871580777350285429168146493694812196290907138873503944956112065089474584185889155711412962079948886023679958359650547064792026265755617319150621765418403229232568558191055663583130615055473756388588055183923346457653588829570166418804990131598176295114680908912198341884966740693180653704805883568305306962653547452923273304989209107285701438517608626733885086390468086351316283054268742376959499789958516833305556699083725251906459688019267737341503893928033349453180970303251459922242372667742548190978617496140009266944080715796349478749025717103142471934923274495240224534999971045518746879445390080074858742969590233551229920592875478939685241209176302027026378292286441500138085380052184973270987945224674851030081513102338803035173106415028636189781363802084232628011380139481236161814544317865536417576445526664537263173189208523051201987271308006007144721724079625387326959083252599651554813671963712440121070818133329206062337695846710930753321510905663842244001343231193074349088859784901696906269049434440961802647743193765779875575462287613429223288100470556659522204680015632209200152719655239363916865353183232796906623380756225534554405047209765506629781087665768311141193483008926223269107502809571529470660721248122665476840200862422482611672687779105760031856687416493736518060444425150951826332714875667537399374079983169845353979241223408582940133937931891942114521202040600992424437985779083059527949510833031497949277605801224505468801549963175078097933308466263718270112839201791838635550530708877341145173936)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20203617472901813588196528953636380,760352448195145664721387667451809738791175819550668352,232516635369984094563249285453064868663987935559370322294851821575367246362210,6302292201365325478416077017864386920982616520775117190755,232516304018752999126318250210597596204978680681684502960571895113241712834168,83085918475215905487503445102160295659,224886768011721136313644787,6302367049249079546586048912075345132796559169060855232271,139216506197295410277005617969200617221144828426000,3464772796997768526146574296268252322458147946181444414281734898202400,6253159554049413714587784539017750662237897197411548935969,1399369378047869223500348231178095072786417,290168762271016664864045042,422944693063630928156090836901160927555279034408185058345604265978,115104717878653884468049729117254388530470570145791]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 300361093371777099441349546275224103860865688499269098051265932690796806272358817451428893409398282656295568818599349095989684219509418141108438913155143522091909166020058768102012386426125459582255226227555424743157540374018219394265785824559552754792350786458045207017777812948821259475211358357628556965826554834539118273319907295771482609456536434531367994272496916464871042087227556353804972171402696693089286610924117030215707677513178850915279318234575627980934910694929076124994122997663181619669427106236718573398321044321089605184085578083881970480767642766620717761590905790904261005267390785228467925594447532489337902591693178176452667370482461051846480060409327310172164312798108955227117270602549554287590734218911840534131417014942707058045906512849823467585734967834003826782750351868870054825692660335715384521615759514181845013119583021444030952491662859695054132987557771790180720562835600861636930891567499350325238600919301566436464421624781845945204610721312712484611483692155144159532289584877192537861214225366095944092754338227701467986381419173759725486691920234553315838376113762214948659104081432841270032234392681674620443500213973991119495172129827676358819645620778545853577732973817638984319341668931647680264814172626005853658265157896615207918016159970019132741086029510387542697534316485285739097109620434969059243871106068597088367615643596286771081272739797251526617485635606945340767300249071056492601170755856122672055805513215494748037403188855369017821103872553030951535738450193592752210388132588946601240025419921371124623679966923202211817834437083855412533025434013327451200813419424539133035480740031278395020643106281328967713359093696943810029005496662981160086684339292353812041783474217384906803535663128916805547518442043881686230626526208718133610503312662306749640524152568811108273704514094097282487824554325292544209983731923053994730608160440625248435825268269461415547262529661534106628578742939751397936725336870930153475535319585104922878412170264840291082606327039866024925777647408264834588500199064806310098780978918945948326603192540745229415841459628543156382222650878830963786844463161965547964063092688503385856390873862103701119413434636204547239027389978500986099527326459287634941158306477876271046116512066145947294865841922323567321914003350585928947076997387470310855729855526655484748233009934044403415281894935259869528965196642225131700362070975073481100198361904794116565936769181824547120318229156550893165998221996147701379084244398169774946640144969958302963871148979610776145710761147385531313326315017254237568734854562097254991540572832946976860980698929512411372727924914445692038219140231894419728137107993241947881735744670646648979137453467007714526759808601295546841908760461305553103746169846270749211040620937188469254776187164576752)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [147561914545556587245638548175702145035,168831428420176232246686773836221167783,1911609144309572045044108015784,36602664190497867610285,307102579173612771977345199,1257898212318335824243342096560,170821457281234036071819790847827392693,769322778486978207814462526594773646437258421333538998,3666848958847235217732023874413960951862928639337375431318643669153979,85080896402679372190807408674972678336,29856974723800339592255804840261825,157529420613245574764016620398859958466,170826000649926398453854564230041843908,3783299521305122776650426038470,28383405307591196530842433561447915210129510918219902776374844683370248484,1104541561563000100793059547007528528434988252383295789,40639909095752979583813981281805599537168604291507831141969204757972334898,84415795587342339896392486255364323705,93912185607118730598227421661945627708497631558011,23041778061239888141703923253000620,774165189411421072715222588798803993477653227562119652016777854928619625122501360975933389275,57050714475661760880578127630897546105645994999745460176304605,232515309479718136603134598599567925728516100070370364011537356513943007705599]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2627628086847910028883448853572121308271517614345544495361478062587551282614555465904862421033196889573108354260786527473417825770341751019543908730942695552610637937740864252762615341360456409388885555225675174045680684656151327692533657507393663402110565924212548716027216976679227847905181269098223556475041761577441769512643418703157722391479259496790611764387238577931992417746057349083685641351593785426932167927163673561534345954258574456311981851439449158310990996762745292056110909111426713665841364183073276507148299547314909511463931542348108511135208283472814508695236995053210104137587392106417801034464886853398122232027892312278203885341523225167941617741942404336059389038904738483206771577110047897109666774278579880557063515698846953186445865351885714393617812607546343979635694762435831841377150402754027296635101208399598585958475892949801707016507757246751798580756092138332852774428998817239155211556590688100943832884127825558584413462615231167395445915429450765837266376314225239485468938628305231544975790769644224476283824704333656156213318061949137213690255020843194057123878486374255993274968917715693956924603989439562628084521231801626550455089003644297077992695490781477652334831061973366532024436790624333541650447444549073158301484537833708915139773784439781588775962886980673826774709391751665800241567250608124646860177990282337510262700113007433595447710989263148088564349607679490568448953418004631031956246308366058139452716850355771536327683003822353645138972537691577866715061506620180294767339488743489920545511036070025436225265350616086914061219008096634156381487540994960795330003785368609677641375354334912208725229493129354632557499051578764245471893786945415839246382163584922862530734515610090009613697877235496538251427823032868688578205823769779928161944895352568771801633361440320545045124661113646789324911238888903415177541349831999664294535671227953243920807578115499518229228602612458338051742606647740992434775880271316786636382993081714332562761984357237814333159569123010208280292214622332158949812659183566562951815061128310524528578134661576001674397074262728914168573870802803058592200317621310191156431558445711443305768804695400389302618102226601928836691744953554504325073016170175970850886270778086355273294547705821099745471831750285846182626909023198710337168468109164134878437446785927974311056267608826808233880477476403517840581691175548004214667185739670531453936581256280404838600798222017489561422137752019910920563714032997446612008752410392071834652459144668278110172543854825422501322997563199489181344535741565875415532568000382009651916973232002540426281510863236155137455732093629392735352448170794228560155626682796286427603175387747264155702622451686288708461723693093398249034503153642500869601061594288782132864637190823139306076445235243308330209068897311792524)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [217629670166245306378140171,3109852876342722333381017647631,20852228672025639168923296058718738,85080409535713575534448358878604605981,31288920815652421909358,11463955178833434488907872171375950195303300034,24340010715273661904777133165001667,82964478734282826134025963322584064873793225579853796509105094,251482546378121307784395719,4558181610442865609,9023872558990013642954920219376562813418910072580937563122,6302340091850888323569082681382163119451442785362365561855]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 37659193560389063702788292034200306504345723512863660144728170566723577320200331104758395557876944142881153234291987329689069818569028385947137449678772365074628848753192989043065089000099327874522582927353224831521160284800679693024829822764137886945636334686367884678839882559556712231444196466585773964129735584115471718737751813661390577240845001412459038118956669206355335164704113122942364289606893192263385080673268198695501126774085968353665224283558682943203924220507376096063844514685058826120828939887713921325739093571277658601514851221554233045090045671776886977156717326968641858325961360075213763648992597391027051802353397696202809669732289044110765007712708069368484864830978723022852710969366814230646293178935552327332665277708559567623059447545631327813648297534272238638838304761705100940401545720998416948965475768638015544428896598221784786079849222640140572368206307322038605072706576139140849809259873574453614992673787656360905690928191432676209041407595893567670051798110611692141213000313317301626573178580296468453439332128784222690739372369307155124077172946586156143162597704960584141410486573777359071685113627525826991494408168439050689183833344572116467492703560706732954156947227437662438995928185778838901811505614311750899583559686575207304758391587318671463388440115161738850052553788808052682141511733785465173176462224425360113508816538134299684706746430105968325123932276239392001923848232131550112834844208804070920202142231556270089298427263360056430097975400522655094585747063241912796073995240405949504305023233923610369553654793930467679091333623165532835309180631615893405901253012894572395576668634744147553579870132572556693502235699579258414613083565558285232803488367584241047877472649752118137648526138678128837736044436224738985618369597781367687068196138951975268229870963224970048066931810842387427124257404908736929577569679540231762944100281122474467068134843281538045624902812483698959661815696638266600644611194586722086588750520860097014215464097230298533947104351792851107117930311069894256709654529876461183031817611123999833656243310185564187704671226276910232544462462004786396770862005846744323986529886992929293468125905563013396374335883905250203533887496612611471267285209624557128008285859186808676688744083938338815713204044063148660412239323727661618004750688642081842847039515662489212592048568352361690567835558582269556072140774696971696653833061258773632790193434700488289828656473597218530797273644169357167907518590590781176962715013924481731885935975751492765236212828384866565258477347681798203289986421002853883658879055731050440175843876348890474324304849599244867335669858736752849379165158919166951281126646706737909022227577983259590666795336404275574637285717096761184133188651980843184190111755957151126346634017788220367733969138982646909131595712488)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1399369378047869235590049203286922686282852,85080409535702692103018822832827579495,76738991254134389039796247067680256345210323833075318873898097,980096967102476984972884141669454303411314,470406546418628743031284236335057997807620466969139809974536612590229348327110401544254769020512242837986391223385244,618745872797694355459564095519715109581135390416731932228891917470,10421538441719040612388050029858603770456521618486660840612,51629113452137279055804059460285633015174272557533426519522472,699378208901155592199980883337446942212103155411737222302963514541,180783526831121752049679355474384141486,304685909206980292867931373,168832077992073646072199106100001914116,3723878398533872699523302997294,3763492480676610742041685409072,1399408591166190733507785946094199320788451,3486185447329408450459689598452,718423791134599687684323098319032382045641894924303865,15603934620809456166534803950647596394918402239440275220870098177218644911080724151805,183032193519260661787676953126909722701907659491157369458847459120021278115137114702298623]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4281760612055624343943360618718601274214197075853754827656716075863370751665100977939929318036135635159450603233521765779395879364336264400159945024489899808974051216832061833090804649452144793558279206407492267599333033069913870237392403858848398704200910609696467989369045721356101439635728979067395550925468769677367678602980361411722064410282061231943860717291849721354180247662172438383972461120769356243069716280989771882213992356029152725062686207793224472793565399593567851534284798909859266780509645271968912180412396936376794782290740362692323705296461546051193648487808070818159413009426722748034478833534998551404675296714790347944793198208583933749065638455106118039332880969877798054581585943880999692883483865041352944279963403856768195025315063686384323507774876639704307246925562181734389115507643931145171399926740177258107661913909233210972434663328003422053962141497514646990680794967340673446457478680248462225427145386467160191689804992393483102350555378067180196458017147458436243458083262298748520397286969961416881578352079165599527147876048160949076198184951185436601576045463079343014323705945808910482787168844194787272753747937201373614170369994954866084231198913581807143861424541640306842784942374430784321588270671257207882522626180823910398870801324864081234980510053473032927793848262723636846158538603950346018658646117491252693134775711587556077499263880523479821516087907233454113028015908218599320763281354602482717260703743642991552525559786985822356747136954550382393809930266105617512971703833477888031191252872245494259946826476720639574376512601940103827959029538405594575649821104938215652475585684751511044035375397689840873799608297116530562226874375624789754689241195399841778929324977757042497726606327558883789875958728726983267700843485248611204987718431019489397946395918670727740231205709264364306788484095914709447993031727560585650039848903467265541870495969215182153953110788798173573586428033741870862454457464799042794722692084026439725564353364129353680780045500144258306101872079883614869336113941288078130256417898143802055669196317530349968734764993906840491943212852252226325645824886948800616876619951183678476103871097849074925375502319028616478448825126630732776336301126235079193526979172232478506639353976401932787181205626714426829793748784135701674363312370170372122859514884460935769837088176314211511108232050117310317420509939784994594767832581215452884494683785802333915441010113005089477549401079019091300320542811703076556122587816823149239591970001719766708195124780929915124788258792886630469420363992176879795493316729487574144761916949517333854451470493643184771839825040304714402717876418549651746900227602670281464114648931890336107719740353506492169912693842593649096786322176605225802042793489782572990980093106143790705652098905939901)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [302259497341767516307963579,170821457281234036071819852419136143082,10142324016896008946254645647949558,10304702164991035066639934303813367,2377115707429276911180678053624,167502525319324692124102191981284441851,3723878398533818643129607962365,5709671415984738177134914958935709228513509123,318459610712834820581031082523167530579791838785658829690872180212930781691655,29856974723799454148540266781785865,28558900509164714061609924083760910,2971186667128732985183248465680,1822467786679834455706182008597,286549955481107835790180119,85080896402675740247755807804422831897,30992789678531565876401078630072090,1238086335986473258133654650652,31584104822205691117341,18256298122621367925345027650797343,2228525421439308221873092345632,85080896432393559910628975008767983396,27585225986601521151314490605485861,84415957876310391371615899266912567080,10385792145795528748373012304936745,1267801728500530170732697534251,8631865006590219168569078448739667117319476770460077276974,658865096222845454934085231954108244082484,12133042815827785082950561706269047261133061948,3070159005391055660314035699519,3723869934872201469844639760192,23204007592448571530990749651615553,85080409565408413800796561580231376708,85080734083981415483359071761817648965,769311451358650705589620260586379224358112779837128525,170826325525020086674312835024641474382,10304702164991034832428563350667092,122303580690350797787218416297498263381,170821457281234037547613428135610695511,1911606726310358865399400906584,20852228672025639168923321828523866,3793161928547610526921207005019,20852228672025639168923294716280668,459410260233473144847777629,170826325594344728874294130418992430942,286549217377157682893832031,19148456745298885701237088378568544,19148456745298885701184311820435297,15254154868398661885188400215375715,275661653156333624854232932,19148377512299782606586272462290789,217631590501355115576180582,276870578975884460879658855,276870579048012423661764456,291386101679582481231527785,291379607542956411434975082,217632771273133012221837163,233349249685956980983086956,284125167181539904188727149,233349249686022951680753518,286550103253218785179877231,170826325287335599131519822244009623408,233350578031751238979567473,233349249686009757541220210,226095694732297583520530291,226095694660222397296557940,217632476053157044691550069,247856358944862982683115382,217628048294081428417036151,170826325584441208560011088219799437176,217631590501289144878514041,124962604629010867034767789058711502714,470298708078380384830766977,489641521192214451626065794,494477224470672968324890499,19148506271363528239632839819542405,19310765548192741602976039318208390,158193547981879695539703252382345740167,152214293690152768055455017039826403209,1372183347169914200115863393085038865596298,217630999034364760025218956,160191121948836124641733104437915172749,156864563384913542767911743978888118159,2426595827282103073077227569041,19148862829526913342747432380153746,156864157726817950305754063141833424787,233350577905382168576016276,154205377147356518125620858905945325461,217630999863027091461390230,217631590501317732180836247,34977837320018503057304,20284727257128865654763457466515355,15659694097567212688447393966243745,119639607180137822701957342467982639013,14604345177679506323814398453497766,119638795556880679665791541238651043751,9318111703201818168067324189628110344495778981382804324264,493268299551892628330659753,479970115536131707408891818,470298708979214674011242411,493268299623959019535351726,478761189788583469438877615,470298709051281065215934385,475134412329739581914759090,119640662023906837129871710303372853171,4040853913323791790981007425460,14604384796597057030252070629949365,119637497482666045959010526994978979766,15700704717397437425795406731171307157810331576,14604384811106233513545798992412601,119640661905051292370212030625057521594,3882397587704823139659402231739,980097632527682109337302000930388875722685,119638795695526335664981796457906749374,119638795388517205922207488284266119103,119639607239563780586081959359192448960,54640307409275102879584191357810505509883498188499552324599748,119639688319679757180272311075300065221,9342631631490296975021154549960171138949990588566303719387,119640743193171422546975552369268834268,2221615859183688139867040161457960899985373,119637497314302572215390427651389046750,2416734624242149630103517413344,34156746505225290970786595963879393,469079747752499587907600354,3109777922941762106782305402851,119638795794606275704866649553433804772,424359527833858765372407781,208713946784002256839533280177427562471,119638795695550515804903773300941996009,3109834742898240070094595473387,10385851581423638838244436716863472,10304583307029900516083010196455410,170826325168480056880527200835098525683,9817805476541227246130353054203892,10304583307029900516083011270197238,119638795358799391276956813104376856567,305893359197104800443908088,119639607219756739662440036171584520186,9220031988586401275687874786849545085148644314661967413243,696982703574217583366856853408537700712445,85080896432399606900838214405924569087]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 997336578965092527216405050673188893262124266527638367202172562617680993536512473916235640260359876758219965980473736458481802991723685751897733255323808970704042628023512056857302138952447048630667029107247399398678203502278337150824389056875812534699377647241027417688715629592939531635396460812099320728396550704194194073711735892515777894075866238288565760478991896872269322603286689685852671096737685728880280082690753853734186099011135399480815165008255584529233621952761097065058475177076507473315599896944692699799527873703761362571356909153895332306082569723520854909768464856632742350723888913434407452037974452179309731587200452044493486605209424549282331630934301840924452178417064610750663198548637619671628264973869576398731919255975346620807719995343211612112619561970251374096105970577445824924241397934836420814258293498030830972291555953429024454168629725427250269875396626922645096902717396586345448831138518912638459745374803432044578246960967795301959962545353934351915839453688790917676699208714166872659376751305549031521993335115083565192307852978061281950507543976323595328935335784913991704253607143282740046497061961497505832678307803075989677779569732688600988440217687204820710920599759638832131799172486098703440073565781231627663820066375769248549663352195277517352650413762017429161055902905612607553804942211962811609215264485442433277217601062216460321694492526465886358868270288343726133310775851466921965104085939405573990987981461821349156951805704391376420576089661283125174338420442006139332192649349390149601195100545043387594985004002384112618028492823355597723107896875382494510595736243661176518149687127568736085404835183717948725578677162892798694261427738177728666108336066871496873269833069154376587954087230856034446176854173423530169041451213619414716752707558037119237548157553545712578233600711117969678270776465239953687968162707001570193634460293876868722003496291628281441122233450293895340111963081938171468520766829583072081096111480567505343857354731642240588757968398933404593009624779848590322029863717754816836359152866725475193842105806739665475150506672324481378368080556341383173335873127009594653440786274366804108380991726313636252752167911250777373900354764709824345407760453903291456669787314074952669842799391487681114207767416327762952616559097278164426591284904502786274002592337326591652203323958167713654124034347629555009987016605743208945259580548666482820830668191432363443950564485352035708554243717055385428505410530431227234859376346197266782083460865133482991759104876703286194051830455975247177043799778279905597002069124532788040100456753427693201270401369940287630835737811139355556676208047820647966032470241564689676906972656917548837709852157097488835270857473155420665472843230488604887895982715715353058725571838102275083954337380902896868794629548142630526473696284782668381012152917756792122190124818102223193951504139933685644754808288281777233435979435003751994084000319839627319943192961412267237425509409774754724078900689736612624496520208268807647842616665165783220637538052302635679420241488483705273391744192731580694345913421111336132217829846754460469268851255899077074046217818722483591281750274907238119975654697666811103913064542547508627930519907299588337487667436170495683862884172361570984268601452774632909976732559799594303281564078717902959274186099452537281973470838549879822479504485208192946075267500280)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [538814737213903804059396021885603044267029768149385240,245252951054120384636087392799660195866,170826244038841642273899651595714740338,20852228672025639168923321828524147,154205377147364981344227897870271266933,2139382853112665386660533649526,30992789678531565426005931521196151,10304702158944044785323150825930872,3783299521305050683868794798201,2317687325936831727773114843258,3070215825937757376390993592444,170826244038841642274061787807287492733,20852228672025639168923321828524158,278084522940494466478915711,278084522940494462720819328,278084522940494470773883009,454573966659204268369428610,276876482852898336198148227,14604573003382746444489550315602052,10304672444756324963756817030627463,22068380863841420268078161786585224,6302199409530066667304451301474759273906790134728762212489,84415876746694950045612314105944195210,38874464198344094309207895815816348947728495945514993858749045435343356043,170826325683476411702841510211729375372,153552027870888401300799629,119640905452436160435206673298692292778,3070244840157428127490381037740,3783298311641271234289026449581,980097631878783671861605516290751863603374,1285061754857093727030797693759514410893487,23204037341696174039784774274171057,2990994923619346664105025159347,2080014540567569833150925644613477519573172,137389182874357719357061706710151667140057963479222,3070159005391055660314035798199,14929656102436279525083733486223546,2139417912108918082706025365691,1137464807519753190356228735457623057146392811688575168,3783299521305122719464814526658,23204007592448571512971953095622852,70525661666468363728276729050879262823523074621639,11463960623351305223907564760321944735884755222,1257883702847082989287178289440,305895129976414305964146977,93912765426493892394270629542767212435042259681659,1012801298308932013391124041481756356297092,769333375578138102229956064224933930669989578969432538,310731275328139654761955803,422945496066681621392605692244170169275840075278051559697271996927]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4804979503059246606572751096391500369907933933689881138798683656627426096864963135653572996952101456459320979129175511830844161077059117327536994172449589709398368406399690395896724911538803596335351363509094893502496035372402664386092685981760885697031586427475189589667690355133176463999171006243041564949387776463600498787897684236584028796017547078871014090456652494941755689366592666798928781672353470135914300052311754696628416380601684078556018584837408886991285880261668398232032450777416426965387881399360516154430668934821257101448138114566528049395894980889694174150380969579759059042234236273792817590368967571837627684849553791050450321705717233185014715463689735364418234478863913496639660320108450072694356855913007433916135562429508138242167216273651749508358262531061045712870740537991919778685204925267810002435721996156955587067617079938282816815391109168465870246829228311064625908264298773744261993006625952006860535492606925151656974193587081635637129220952213536337442609450262896486424905172767878324577215672148537117084042572662301541915210402478731092991805172437083075443815145171008831813628893766201028156960623788341193933243568024959043610178537829737499814242770584096858135816375088765070348275324470137996557512535472658580670470178058001425749208894212865871297121087830835294169119994517446433467643767473762558958909693232687454970311370555822388622847723084728947346078890855853271831127654580783194727209320950071434356829108266474356345114635216111179704345524338304903364360550209593706594145424594422657882389166403056843295213697161885756018273474308139365200565036987230246002883982846647540607783499225277532904333494951122476286126111445609573599719175597289551814581277988260804438777229801564544379195372010770338958570979111155615391057078038861134923086325996752210305445429299551926368699449224651209901587748046584712096421753880645372722249896186483200255154470910318248299420257037704096921202606464552066665446750481116279253519617004188966358951082395970238486082049237292855902928818691677639298265213135610560639334784325187792833489262847935561215718028159262264942659775713727055594556560017322256385921976251997097316632556539190778758264692371763594394879451426839975023427973001942767892173775882628210389758934809411472322528155197289153739886385332615953572456475276298605798655026531660340083244846406285713516223678957480791268732060663979053539138783404712789503134866692882199495510521748985426048348525542322887459724286350626048864942858805782522777559319443463378257113081176214555429782558136544400920619888034962648663769985457899057105302402659179268929508396532230539753400155459078433604478036326200519283811383878156949140290924940386463003743001205253756537787707525090311081936736153305538574318797529379404755057155524886630149197355322691411277100190211623566912424760292675083822854155467291587219206417957532053345237059909043130823684891948889014485607670922213764475784586380675055262)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170826325168480056880527174446819558015,814204028386931388504388329402820298062649266901631621,170826325168484892879386013461550613291,1399409255780188625965722397927372796609480,1399409255780188625965279604012009729442795,65773238728032829708588984269054728510768086500348,89161413381229869112100419523182463909358532215807]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8451397217998143558875006722518114000923838207696783432529903888838695538484388153056104165946310548156963089536941124519324649586949747263132005391396268379993645529993402913768205887747770981303915303691814751287294118080893828497817205376338507507545858533964419639829962838414897240992284440814051532909364709760054187844857703776093876694558349209543049184295420352980452921504279522840002730004773393203262583408656450440621197843163911283118608063802916586455696112163663369602028298933155624690230435246505686003782061600993444289951501773106694071318294954488406407288125941809616766572223815717109402048185851590282062275166725033586192730219248712825703259013308882711577058002297729421895781886590372905134248441560221723437256220262260581389998229395308580944854037426318451090948904265623348280901829833093878753475833908094156120440226169710769302558292954217179936519178307144011946423952475892644794242402385669222093847527740730541660622993502679586269086917091184403262362233091938050466914566242571176325513702446257395318051824834556571792257877770771839764155603106455646107323525739896931962387193043411188533857910714110327730704011129440797083480343886791036722808769296998474208138869639830948099398948159864869505816428694458577792884193363932537296497096703137615401691089597340451790075056213672791994084508135929814382903100356064969093027240980530772737213105137924095984984144118462264832032219873236724381351768416045257573236778106466924330551718019478070065604556064939396858378379464244891010518273474960043289135036724140732507721885287400151809548639550855498055747702287288940683561147094730256380738717241861899359293139502348366206905068079528265109418862252468900086017181935436956099174612226838262163682934778593163000871217222726911968395657349106215618086768736320382194820326275959181036770771501065963592774606394252352098761357438441535313600752415273026988059225541211097613425158179342558915448804501713283365732631249894842778641469872606497719663882319076057622797454975478602491014721975824845607933772419984582604613002408352259703457000630730817966648480046245506952229665522360757482993344267495667501209300187660917515157156741133830782660919106788432602259370639138482589730241539881838712800420801636573020334915084497436068242790325977577273562055687900882704467966553302513443342753915129199191340022869736787459579829834059218784797708790850270404476318766491443103021222183873869055403700702408698904599406692266230633998530406050566738288913163235545476686890685120849316304108618271815497228971293079696299390844088410618562572401957711764209859613421651637530654398510394592646989566910539968764017235776597724776961503568231390088840983909730419264817361865412323091166932069602045264984)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20284737160649179937807856760144961,2545510607488156212576137135298,2545510607488156212576137135300,769334107220986571634793637123281343497278679542285519,980083673118499563045053821504796542256349,93912810283883940702184636586760989708730641302878,93912185607121389216537696699821208441982404937106,1399406597324197056136338007825446403196404,93912230377396492568554685509915020962879675975167]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 867461871637848047627460327784749703254678657503738446404433207972109469070113020405503344696153705362983163874781842632319925573091112929536988104341184998842233175382919456214915404810337575471505620315678279642579717552169996172269333428542327798914979238188700232724097443962714490454458982013996036147360661377493964420646141412522005710262368391279708435536097706915240218353846169343751237338155291797255575105575227209275799765092540927604436280346948694304833925686113898113438059143445345205153836427339152684293480939209699881454721311100399528380106217281877843319750791112628915645612390053201983817627850736322605047216053356394209174418674976084728399724480239552037546992527120863332559811269031636016175397515322689209778871450906103665413786725543836592453179618954306559781376586608309487278933571778659815527964333650064934686051479432569721442705226460429433736754511445496050837584572100726834366596824856724947998649122181719154940653155001252728520794175969883259821384060159340534746466649219387122981375933652214140063837966063589414695435826101929967143961022815256409780831809916616493009777410082550311464416772963316652913696707808961807520965975853583708523651143517317821356869866267438718461228597088082811160916337576939335554312531086783918516780595632652464996227254590548162857944278301809125802047029066350605251502616350380722963103186745870267249798107571504855804891958804662249038927509304051578958089444359822206123140119692340288361366946253930568653095135789078854989267862023303374235256796541446785432936944066280110446905519941726428037573026210995847703428522973376627634908045532371014938922838675192664374390906703021842057135913535222535977925200846079926371935542690928065000126687262796167423557899517156884042102064358079136078781966378727619135360206193114242103274142997812508238501473390099633048159199099852323825111366804171916433832539063765738536415899698674960164982589765786726341662039454054736594916630909074757158289390143660705912356580796946974920687100102803127527671667309602635314177557808942546249741507038634426896067478636984924762413848829863282570645418710160960691202464915612416782808532802885383794360009304181756285180546797872619005734770579380863480511531758638493876073014474983565502945734773945913626269972291734436308005261751030670269800452199819806509178067931514322462599991447723295767613135811169617599478533375487663781418097035286208132613147949195478846535599373316928791822038706865701110936127422389267054721064759794974043811338845381248081478587719909872454541047154421850740434994484583926371535193750533086271597699507626631986417009272642681073876139552863309310250402763624517233774859069315369606771920269982361046777818974320423989533761550890903531042170211680)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [36750364191114240083511,34536232493508411934318,8028823669454862318083260469774322705457399408,3109815400085126236027799717492,14604384796597057084334857435367036,85080896402675740247773828800002213509,3783299521304600310704133359239,1274166737589563431077962462785821694379657,32174923050122514122381,642526221317092234733374724950148107421326,17526121473371511968435389931472528,156867484101423743209828470891423876758,28558900526093807769041019041924759,1361255759597577621156726717509292595299992,1128485341460003015850859265400956792211215393911260844,1252388665782233568778472269795966305584813,257527765808051205059528367,10385851581424229206165167360886449,166168915966501174162496365469445277373,2416734624242149627904492619455,8028878129923586278207476042441556180535199424,119638795695550515804687576325813880513,10385792145795528820441601459144388,3763492480381408793662777607881,1852175930656235809802617767626,10304702158945668765415752420280011,696982703574187849833224090367023396144846,1238086333625290016694536685264,139587412920971526744002568364074438639161967625969,3070196483124643542324197967602,28558900489821015503961362915051253,85080896432389933723465926091082090231,10884048715315299421755619078514858701421430521,310731570476044831967299324,310730685032329293908821757,10304702158946406833266715662993155,1176157437789950729546460656189249169278725,165507465984884341558303162402076247814,84776194671144302197452203750416683043945505507084,124962036681921838163553624679804978958,310731423965091317998470927,2515783127635229228463757608720,2367224277700688978851669886737,310729210085436931561899794,19311191453972049817268203862771475,286549216926648186575406868,233349249685884413215655701,308311357419375963055736598,310727143257467141674911511,275661653210269060995630873,2327604145468778777751693444890,156864157726817950305105430446282786587,249914985616113689284297324587409622812,310727143257467141674911517,304675872178476213652309790,310727143257467141674911519,2545438070019490991894544664352,37192905966481296639777,310727143257467141674911522,310727143257467141674911524,1399389981974249744685122498818435784001317,2278072040772619397283830187815,137389182874357719357032002193838438548146451269431,9220178672199971618672776347305408678843871568856853661499,2773092081736095763897082103613,2931567749578026538715784070975,113274405842062937554876825920213468532493383321408,1137464807519753194344155626400715367971743638185953089,14604325329531267549944119545710402,277154422952952320513886767148967282499,15659882301933869511480926400825157,1023693657120886734517210747452002252769094,32322118764118923659079,11463938881169140449151522671352802406976603978,4248712981639218249496684775245,83766059671015023797467908719944875251406678011925413046863702,11240817055096566275859583434732400576023643996,13827725268220773033545479928693613296663971679,1252391324725201037084668785638070961194849,156864157726817950453328013532486584162,3763492480381246622294750414692,162184071833435024333266205563623720805,310720501114399977167800167,76740512034484567636506414082227651366523414091931071380506483,34156746505225290970793199476393844,33507808469375222360948313726895991,1050911593851968862122361230003684871948152,10393394198685379889885592000350529287773374333,170826244038841642273899651612089665519,2545438070315629774757047191540,11463955178833434488895782469827352027547191295]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 55690659060226705172168998582696010340122705367481777860261301125711864490396477191895650610668883307511621073244078982133643560633413753304146428496293166724744054003763253449755253293027405146228600576288138890593044735334259599031057340275878429388746802559477256719347542031273814233515953760011941012145990104131353350083056107957466427106975563792666846582568642490897645092444438787620353027647554896095012129609337524182527299924941786826618973323120964953794805288370400560028871467458950188225265825163130625025636929116978703698192068787504833234570369311564661861158304376128798612338710421731183890551550310749510448261502978312723010144789929884208602540774457016781026842275733652366331182072513340869414224919967260641043202012256193453647883971733271082579081683110800906875626719185275980839726050243956081446138619233768770363129864300239469011164117437930372833582858375917710505897377314632819918067141448735420480145040950016645847208659408086706238980975619548764541788181521442382023967698503377146515692742401099627211130140710052611885108731801038196519309002770591198957330215954242798774183429263936318383886451223154525664525367311884445910099007850652667340851878260009024487522754332894888693671713968625732215603168604157365870732233083849635149585846923379098895555841774467809475664233299255160542013157001183738971199042168046947832319689914842788004404841408491407882456358668030369075722854484711723214110955362334344994371720688208448079245442100976628909148117561283459723027235021416412681125172711816311016547045824962177228484062644316515246332690350960246300571590100908899835497904400374712923030623535495435485005141847356689078363588482209597650580426231546668215555502908514082670142604758636476768919261964060779083914907874624280658738584200678435389760938853249047116805059335878077100880352469342156814542830248426775097632152300248752154155065128783353772170035949694938087097469278706728036678109196729937786139663580682697468768362744390664765029516626474080616143459071810472511628618535566563828270724824450218932903429599576981372300681454649300484489401947766128750429681665873951654303199822699727083421779673055903897572026041576085092942830098019813199065454079334834579008328812983387374371080848033740793313992906171358504848064226628483847250001991996130213279800929558379520033582973711771130995212663420297867958174505625609970809029124512565778318754795276991721079348787442018716087110437172857195152833991584864476390751342425103043599205657899900899560320309548558870351579295577436573824392310318986659497441611495657369450524630308523688231565915770771898387099079795195858069022687437488665013300640467209196975653204942935154015028536966302738064440856114679783659644814254384265169955890388580211169156781316326768569323212570659146423627205094221624452997157346868759222836750211561922810618369730950509763472455577946188183537152962272343322757594433909414819323635064608931347728254623607301175591856864527671207106847474313445111361959916322348983432938075586839979901778101750402075921548362808841003714059465866012252155257729740010149431171580007121722724692288661617641310962986901350134514388317591562059110560098499190058302015307269969745493698127913516673327661238806409125968284992300414426075408166538332059213437)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [83086567542033778118141325626223937544,2047309543449904398217586240783874874722313,1911606726310358863198767040525,15879742239070273469092958095632634160932374578,20852228672025639439139296786401333,1399389984408495464963575782907400228063286,20852228672025639114853735336658999,1399369378534716406439024325047203374188600,93912631758142959544477509993488060702914806171705,1399389984408495439574510221440126199416890,11463633946297535141961405761974896929571227707,11463835420710522528318137664411049382333007933,93911115285691387492326563827735960668439949494334,93910089288069407882898313564380850076382958078015,2545438070315629774737719117888,170821457281234036366967757622916827205,170821457281234037842905448500355024966,20852406948689775805651376813000776,170825919520287983847118765886912743498,14604572991291421312218901728774219,11463862622030281110003053560586999518293805132,374785746981441208491034701,461828407236815551720835151,11463938881169870615897254131452035711003936849,459410260233473153438730322,2228552016921553686429570746451,128285106602042559061043783432477788244,16771559795230578447884191822835010419258181717,29938104376723679621023390836213846,33832327020622881808973414771345495,1372143466029852895551361166880176002713688,10142403264408716156993687331850329,33832327020623619678736363153410138,16771140485598328407616037911614833341800695899,139584869999046196833101070752748356881223670974558,139584869999046196833101071962412064301785160501343,37044431188388063365216,36454928011563774920801,36454639781187623209058,233350873179656438196881507,233350873053544653514229860,310727143257467145433008230,310730685032329297666918503,310722420656678344150632552,20284846157406093961216479318394986,2367224277700688875497576876139,310731128745075742011345004,1257898212319074416781253986414,1399369378047869219868995241152014696892528,154873642305807102656191195178564470898,170821457281234035627422440084446103667,170821457281234035628575379181238995060,170821457281234035627422448880539125877,170821457281234035628575379182044465270,170821457281234035627854785648672884855,170821457281234035627278318292051937400,170821457281234035627278318291514935417,170821457281234035627350375887163738234,170821457281234035628575449560452319355,170821457281234035628575379183118207100,170821457281234035628575453959572572285,170821457281234035628034923031597860990,104508830703104526796212594864149836834894609074303,170821457281234035627224233316155181184,170821457281234035627224264099259467905,170821457281234035627224233316155443330,170821457281234035628034923031597729923,104508830703104526796212556177047509339698851432580,170821457281234035627998894232968087685,170821457281234035628035017605167859846,170821457281234035628575449559378577543,170821457281234035628035017604094118024,170821457281234035627926836639467161737,1143479255032186444456763971606514539859285058174732427,139584869999046196833101071962412064273197858179213,114739342164420847223638422542644099411515093731470,13827861392467034216972013733032470309719820431,114739342164420847223638422542791745428297756887184,769311451358650703593425487587938830619117186649606289,14006267354055279202104300069509467560473446546,104508830703104526796212634763866972491280324020371,17039168701055443949353158050710419783128959124,1143479255032186444456763981516079630904466766101465237,769311451358650703593425487587941192504902570082814102,113277840527089944305434731664855996460944795682967,769311451358650703593425487587941191622186047196416153,6302199409530066563838006208268789099167146589877649721498,93910089277179040966004225730325500470992374253723,769311451358650703593425487581894201485004248640833692,447630274849027999675311066232681321955885369357501140614670502045,422933443075033540943552076665189157013913795419894068221098379423,6302199409530066563838006370617207290584625732522830252192,113277840527089944305434657920233371961783206332577,6302199409530066563838005883750216097484584114879898208418,139584869999046196833101071962412064251209504671907,856136341119832283514573606876363508582165608863156389,139584869999046196833101071962412118316393386625190,93910089277179040965974510335450260316954213402792,5149866564131922473924039785758941551313857822816364218787651650799785,769311451358650703593506577568745685520122699274045611,1053684594434575769162329585357718852255271014378686636,769311451358650703593425487581895825465096844598724781,51627617562870305290960948188096132394570811348695530731489454,1053684594434575769162329585393991644520306695409158319,114739342164420847223638385066386503303167297013936,156757514237684306121994316752391560581205210024113,42188542651715390576219368602404946796914249424899161964472118637597870258,1236267070983050808927679524175561856608347195872790707,769311451358650703593506637004374385905846265175787700,51627617562870305290960948187852693912154000399415612080441525,422933443075033540943552087556883760123687188213983765034592684214,769311451358650715558830228978085154772458829379324087,6302199409530066563838006370587464080085285659155087444152,1260212313809080322339528597403318652758668568365254841,113277840527089944305434736501444736655996473690298,5837251394715281240059204165565041696609669050834569927340189742155963,2079964683971340371580113515688781692946621,75530502050499799250380620422379320486777826203284848209840318,8028927128590986508225071037390770475136796863,15254224197877745934690625955186883,856136341119832283514573606872736731123321722144344261,8028883572447371630642366331911634587468679366,2297839181092961383601331030216,51627617562870305290960948187122368753623711362195415379232969,286549217611344863517100235,345601252444166367584280102183958570311839195534315903512058033337460527352014,1399406597324197056135452329854532230727961,904026826771891310338272109950478512158706273964575002,1285058432355328686188561462458286502988059,93910089277179042020966827321987870558280876443976,93910089277179042020966827319774261269435730250057,75531703682662167500167383837125957423154229086630999108503898,93910089277179042020966856336355115261970745805157,20852228672025639114814139496286569,93910089277179042020966827312100343677178518850019,15603489974664429476496932269277953485903317430944333832178494288673268745815707830783]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3795397719365763611551643381473593729191444914536039652160790941226424533808561210274424060736539984226245731098404821903517791428003702991003423100041399233805483655916229268030795003962925187363714055385768068747215026295292252391240118120643477695641730602350300803168864580287035990087319436445968842267903008796236675424124051664125813931545354131263569597947793361270279157126240472210107719313931428079168313639862906597382645061484621908419214677428641265262529988707820777759179867927103802590306251493185193094530884695740409312161419963692588580275831723791580895302649033155304826998566047323396996278635820453164925535744283925289547937159740279345933345573469532316410936344445039013989785474854538483735087378851245590929183707817538951634195767703401756601237159374153926261476493096378300658341977067904255502458676715294662684829512069811763359736844861471673436508900150442366041961623636602860257546118972759612423326600533910563985053075684826290488671864476698190109336888307448101558542376823446252773077280639115352865881631348047625147083980802630289056028322526802022245729000785563666789930411341991594158248490990020069972089872560996253994614765392009704693984415311643911591210952434477085435471158612201030569665916473553890927315934210166832409362474605177407729177719223586863060066277526272954575587417568375109649579642197031370784220636891869543082038486802698970873504762870915608667490115634753634671243573907465798685930799263205813361718788202221877619728904867072298873244533921651084227857142536027078795804905930762014213167005994544829135671923597764245273284761143898181269918979580444042924215893381179496147800007921014675933145414795197232273916018480526206274013639121466723758421731327879778704793453126248988897941396597182917232971305609195121470783835634174540065101872704094671751974522426997699664344218732794714237532496168057500018659375928397920363877877868212709290808562271057447995520564138819020299621339983935469404090161016474622921972946744396563045009660661684910285744708726567382860858854666046275315845401904631030745320496142446650492331966428321872520616996962596423145760291368751423027156258770457817023447965324321613460980672174005343001238919802875593486127180381903542938428596965970390862449137430154868191707873512304387374676393552096136130907403810569698023592982800936844101713752049240635420075185062286056602924105799906804044778329952148804643033107325858278857839578308625467352574344088562902447506966317853091928520825228535865810357728159468158180791470978957183530209625358563517854676057260795412228293824721893536351195658031134471183788891431706888756020574582294641674317298003766895502143735193166995467773640676735167212953089303362218457044895374776103880085740255430622095258128653531912747326984313842963765152655671366150678636398489807443685799702906681248985926434991301467665471066838562856441107010394527119501319293012357959449655123085182401906309401907893633962239799976396568568612181531166891199885922088741312704213502470635781697470072208007419618746208359662706033243636301370471331690501636645434154590180982732865384112565343056646517076647617427348847063131062109613175187856012758059049488698852600717741898708617179186948211217375434242442980927017623367024793159811937298488544324042085739034606992254777323072054472175420265123592070847904878205)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10661030348370654532974079759801305390766508631,51628402233514861898072802276795427058148288057707558698633822,124962036681921830046175406191644265146,1399369378047869235589605976821486228753278,980116908848917123568808141919401455045526,769311451358650712235760497010951159488884365847874559]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 22397507484314491551330053904916122981149590170094001396146855032971773912638570735500088297164882732299628583773589514628830829097297343248225686303931611368403539811092744519489315507940652645536331063227685829665965889557937883246323526132796040955708435525384166116054043644070081289044186433670857859539315635726679717066962220868556318747628813288641573152651270887301562672797683601877143656163356676290635709522342317456974663697853428423846584744091792824806320403862578107862849895175153323322062559113050477897585831644744148594062742347004855130371076189409110060585593575784771910606252346304515373153841546560173876282484616111634917959255544226618395792445131465177850426688263659541749174676029151594836722831345460352624438323987636413221571215332616916393451760594224103507799808252804445974607571060071185588100603306797723103955115539237495525591754336449581318418706782331500836345456091345009569538632063993198130736329618453707644296290631973187501253166845501122125473188710272451467413773968929635268879110484107127832113008565122399399325340527229432294352479548437968646529766720832864958786456226533207525112833329139106865700780690975843890050531325316978797796587880431265918043189651711864556994124589253064828527070148315875844078230547635145368868828358468001909899331472469881432906669274043091546197569209341406906056567586997129715949807242560637588998701603185243869078844962655992298573396188734292169079054884638154917621975852034366462886470913851519871711064330414221485180247672523502272747085308376254802954409630667311131925027692418045803517089612052151041549708587424252072521863897318360090696193299191544480246524592330956235168832639134808422083156715355142787795906336936428266575549002268197684130397140011168191535334023955542685164409919074585368614537936851042897888564977857152507181226772572227132160996296171006942691765764802354493226387155808904204625640813162469738621700306220401692220659736789659575939926618659560218362785326494487890538826533183026500312212679107357013866389168487709846889972671224414800001317730374408052881192667934622043021073979317997130444032549971859029116741102152368954984044890834399006773779049878333350111132408379584902309424095410848546706101104980716155043734037482662727303439278777399375755172585670418393573923695635786954391450577771187567785922333332194940260765754419565657053727436490966947053108961314987469423735178015887370705881818717473418130344134712702513328034559032577035298573672745909869621316904005066729270631958991268957999476922378301536510795797963633200374051383886637409996162793921683665995247192525884505932003036815132026815383287802537624463147384343963121775939702858385926686572429346953123566267807250495539463709327058)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [170821457281234037547559323342466600063,769311451715473531760368724819910912083218810057411749,422933443222174074456230380749646937693989847312019779180000070841,15659803062890284117932088705305892,93912631758142959544418080408088174887304940637479,769311451358650716224418069756577814487812231061196082,170821457281234035628593386982678678869,6302199409530066563838005964780810849419267216663144451553,93910089277179040966004222106794686602875093274094,93912587020532304149265656367796870789349947100660,6302199409530066563836012041726840252580871234348257693174,51627617556864993680489392698817939363558210810456773265706490,83771037458985745548865829774916602426763495366781151489609215]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 51902754035939941435032595221377081723705252554982332515336774575344659413041323710854821178924398125068250432911325429964462058820420283512155590181929740124529079504543853766026965340861378718150934727963201105839298837490242591580886740851046131893120826192783971273059189096247833490407015773649754973314717795021089868081843561359036353679547139319037719077117658123235649328778358759531419567231672361132558803763294216733028394930407803330307291608744390573178727367622635996654750153619361021403727196109665749398537591507197310630135501958286343583646938708382346761679906127026046437207314434833227872989482862525510013896062365917592908543413448223221451634935381655202983644828646480191232044276822475997935967591038044123429769322549559019286981115442497810713753907375327244442152675636238091998425286784982646186197250045049364474105116127604244683859023011301270302401645067120267535536621121686811216044990628056019851317316505226934199539723512246478747623484025040185794355217491031007182628933834041215862825807517281812857127888874291862108473395958441154656037077051458210780962113947705396098539024691999366932849838344562699056914685868521991549775890962523623351154132962320742834188726311534990222421128615925920586789802301788143267082678115240902236715263500645934297457385272663361422247838784298446417925509754857196558785056312011019738642411816411321552273455442251866157006813263081761508646457508751851362315970075518600004028432987340978478223008991362580046919661409692930781176621655654790265979908222455337630161700789780416210953596162131164950393974079129401498351941376585613049288911453016373160800313515250683268932759332734399693554035958445298972742223994641206090383732773694449011257749507615025463105916858322247961239764191561508018246186432188932869728590392955470669807592819005377894374998636853733931310264912348039525446972973947979983707729426279666006424812037120017334118010673664336657035503951799469488981269660817399199280967711711071743938294265737687632565829388834208721703894971722507238798550148485975972274083494206149672573386868261939479618252961951543663282053859595946729367462221652511570972225143046266073956375414049061843037844359102169748309178504772207033910897124336709580942150359988085582927475379327914267466564605699290578378605326200874844481917454736320477044541983510540986023472788582796992252342471624768507859270124091016314300374191709793966657544487799592595649384354136749048109927836093650388811415502869508245859664442714160426258172390094739338642302088160876147666285763246165759896719633037517612858194473480463497317575259748073906769344388197413712730937070719631373767717516944845802633503801322516813176097871767632468843781752433008111713896504973745200021372422000136046534062993959283527582118147465633)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6302199409530066629190830092517923033136872239625775074896,170821457281234035628593386982678613625,1399369378047869219869438233278540074864281,20852228672025639114818528684428999,700468878590665903290656029536716349140574442895068872,2545510607488156212576137137865,1399369378047869235589605940775094875770787,20852228672025639114820745692860327,769316932480450665597667229270994406002938449527197610,1399406597324197056135452329687402167586795,28382582912374168013462148839837738507795389911233281514491276518348345343]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 930768852097415072596427426359695473805700716096374466899432136644635484244139128380838510933765945626777524431672275514145297596070482169662990343160979906523497177522984124140099309649061512435218453747971698247114257907754239377057039386078107695046497225445832250987157786801207109899688596340899140464059123717350338293137248855772951076698831848873999901228580980797101030768044919983861086870712734453703173699858377058515591630330072658774070949917768587784029980960314219805610900949745741946337444505022177662760594354813819653283109535384514999363075574001058196016243581887391163153206591243713397145506664090619230036473665138629412756651745848209629438903678536069844776467099847010929526048874893260500476380295676213853328004032758770500022340443837584240263118371460643564241150045894215144499262486179482329398588298969818214167547150911871994461841450485565234063312484557115267708255005653035924563336223105846347959538108834716816483754494368429471076060669964884898559584633686140076413311281772504629751331493788121384999581729208649778028279176147699882024721876555014397975796122960131476825204124876448535147163160844137382230038588884611072655101844718001297620775082032944992394186452809880129584548447884071331292459170389168838921678394096822336711402166901910736327206864853983933852965278963790185636088735385108594481273442332834803939652603815992357406386428890296637558197421093244840859562677163482876639781722251981755281435520363899008641585950154879726958624894788961095772770125299431487265877056942728341815614351648779816762452762311296082132283376931376471598678580788292710455067872361432905488246865796641458041512142116801017492933102767701720054914513299242523256683633659460223205233329261599204195665217320652520650536970977058124318768656090927692315767523316879400031142412289170409588510643743095337671363921414692249003550498423018156613401121775854162844047761439008012958694564489054052484137498209335054074702053388870069014402390014711447860219159288653028575818441872358255101305744092460862818926316402155500129341778996061222979418691830376359420206661475016716792112358640796482450064687815875123784946114475453289391261340107394205243137369624724734818717248250557615668972162564498582001747927558731065083682784655130962717639640517814610357331972471354996708842975608393898311623923960530560659242746008199474048238727600472054131333858847134080775531438760197784029692393185763738376632012185204865463521039403116822341467573877209922027167054032598196827060712214279426998194492579531580017343870544176810738993103994321292532115833802642951226960887695137598528160884631969050439432629528108071030704254371025584413911992621218395555093346422975565121525916281815252661294632872862553846420866669872477)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [10437799669158806172249312661635716654057279785,20852228672025639349067279810613621,170821457281234035628575506726735466870,20852228672025639114651398889722234,170825919520287983847118730688313577851,20852228672025639114666793931559294,93911694990724362924339992521067706440559925055908,51629064442212986381534817984142731503929976351795094899315110,170821457281234035628557474733891703231,6302199411722631382749534013479394708051300017948568474052,232513984344416261404087303494690094022734148094942204828802403172285815247307,422944692793818921859141831114115881496519344790744196415340073471]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1022482832877764880273772024246839466912528794858983167260457860483848806160413681442531702172386905812455359721628808966755185433873695183999327617633250662504846374789225220807141682877331625787636341132646582577939320511707922937683283415635035071332518859880211813277509136399578460796197829800491402220119314531902796471789603116633157419381172716995081397471202662454962480762088275801320217217762908860833452183186157950611038599777727102328247278407295766146317827354082567197489129496917276189859291698979096898316325938806829039782898588005259476172118328318214462696209884844490859817803618243227294369066595333590059864324758609010929483789619223233622170254723553556715013335298860542921864307422125452344187898031473392648390732623616667952100644758449202276666954830501849647814203764274963376453049009404296979419657117850565302036463120209308570336971643341600740979067796178135688326291981916807751527470283915580321139431978581796357382827463677805526133188838156340044881328888412127662587376433205404450864344126571579086552497459640401260167009454381983415284360112341286303829485023572380648157931308776583666765652993456961094655252232162887836755020679201164229121257092124076080833740721394748063880641086554186853230011587131008606562071378691441567006382647099231694867947520996223470947460599203648258744964116911914060371130262151634266299277430445580473102726957554588247906367709508890173621686419180940542907389255355254855150255940406910074168409733058590996310963509143061003378329556971107059487653471894755269997993337911107028497049198599112879291416121921752534594492141999539018439486070348482087895186743336963659175643899378456137575098236122136211034065894897912849065675008205208184652314278917135596704181986336505999478191211158178831125315194736797811992827828348560773558279519460406156218823472541327170841519838968232629113214875612069268142558891815549514127014959581585405368529202866651209795818939435246892164446914486973562140272519571401440806766934314469027302873697654243209853688380124483135367371495718792369384367626672831119663726502799176786017570921493989546362518294081881086442741769507902280967855936569597694250750027994378593048604218900195825957955313850072835070926672518544757303642506666026812874969460001657443012282203643283387701009067461124664128884048089191018093390302039868700366091703363884242287597398564601496428534191739760461632219852076341699685383674036314095437854074940559800284370395321429651712172055760427262159160408208141463364727228789136526950737604646729200564781887064942989962084420916813168480916485760854669888305036201595880622816028831918330282480347506031925611933048201925030976717179345126377495521316363368387085834878537173081797535647901239264735700819875807675239514792)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [310722420692825900236559118]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 271 s33 20992 (Replay.Compact.unpack 271 20992 298430923804303363011693376758464163582143164304897574756322223853100393521282118906978755883635405358788524206704490532412778169668592935391078565251331034258875984214144699863572605342229415075677814187929128719868911336213030474603181025778884997101559365382724957166195869972091517324793455449275042202830195871389828968851116094228457127341341272171127706340541302640050396533011139101366003274684485951805765054898213356079897002030104631337916311690687023010581201396940479210037485528159566054823449251714969727526338816869239390777053594095611591777991049576826964405374750611696900778339940760740359056758689166664867931341570691934203345861666517852713173164221677975426094602507399980353412142432322478998587711875132902622871039663799458477722678977047992123864059963520456105591567520786194675551831648233008478589056215195544474800456324634317857534947518241560025679565058272761810947746393968506346620522774438250664353477053891799602695429497047756303188756458392623763662096771486367667083919520966355285685276000711089164396031997353135573767484049926152086882264419650049350643919141652867191498912640832337129784926941519486670851927139716360771187267783886364850510698471228266518819870464944068167935487032694330971310279395414167919593118024490872954062962911321963958300123914192471256846727673206828184890151108956190085392420092946041003682587951944405832389340632804866250120004056649660752186247189168628712200)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390859703835965944850530836521345219942759082744792693369470976 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21262
  rw [show get s34 21262 = 231584178474632390859703835965944850530836521345219942759082744792693369470976 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit4 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390859703835965944850530836521345219942759082744792693369470976 : Nat).testBit i → i=52 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390859703835965944850530836521345219942759082744792693369470976 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390859703835965944850530836521345219942759082744792693369470976 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390859703835965944850530836521345219942759082744792693369470976 : Nat).testBit i.val → i.val=52 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
