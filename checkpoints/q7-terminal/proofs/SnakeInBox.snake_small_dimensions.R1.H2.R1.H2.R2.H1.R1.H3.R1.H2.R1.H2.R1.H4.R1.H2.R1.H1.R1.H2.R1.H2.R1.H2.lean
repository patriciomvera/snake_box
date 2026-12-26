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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42334217707533)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 26939175854093)))))) (.fork (.fork (.fork (.fork (leaf 26940249612301) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316511015049)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (.fork (leaf 46730922074117) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371656237074) (leaf 83418980840616371454885892)) (.fork (leaf 83418980840616371656237060) (.fork (leaf 86321931657363) (leaf 117108257235091)))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))) (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437539397651)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120407060603027)))))) (.fork (.fork (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (.fork (leaf 51129237020685) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230797)) (.fork (leaf 121508719730837) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218043535) (leaf 122608365592719))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357631633) (.fork (leaf 106113677910173) (leaf 123705863954589)))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777)))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417499201667))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 24741763391523) (leaf 55528357404707)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)))))) (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 125905692565667) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156))))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 26940786663433) (leaf 57728185999399))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128105521160357)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))))) (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 59926672416811) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59927477755949) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 97318390292621) (.fork (leaf 130304007577771) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 130304007577765) (leaf 103915460010125))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 97318524510375)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524510351) (leaf 105015105904783)) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (.fork (leaf 131404458745999) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751783081)))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 31339772698647) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 1515577) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 66524279021593)))))) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553))) (.fork (.fork (leaf 9150418326558640242840) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178115550791936065562))))) (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 103916399648923)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 95507501207548606221221916))) (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (.fork (leaf 103916399599773) (leaf 139100906021037))))) (.fork (.fork (.fork (leaf 139100906021021) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 139100905906333)))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (leaf 69823216607263) (leaf 106115691405487)) (.fork (leaf 106115691405471) (.fork (leaf 140200686117051) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 140200551768223) (leaf 9371806279240076607646)) (.fork (leaf 1581121) (.fork (leaf 141300197744829) (leaf 141300197744825)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141300197744817) (leaf 141300197744801)) (.fork (leaf 141300197728441) (leaf 141300197728433))) (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 1613893))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912925767) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 57729796874311)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (leaf 51132727140427) (leaf 51132458688581)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076883)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 121510599237829) (leaf 9003002018649834406084)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977949) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 122610245099679)))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332689952801) (.fork (leaf 53332555800657) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345490641) (.fork (leaf 141302345474257) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681061)) (.fork (leaf 130307766132933) (.fork (leaf 130307766132901) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203773485231)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 70926084202545) (leaf 62129856716849)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419314385)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))))) (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 136905775538407)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956299961) (leaf 141303956283577)))) (.fork (.fork (leaf 141303956185305) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889492573) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 141304358985919) (leaf 141304358953183)) (.fork (leaf 141304358953151) (.fork (leaf 141304358887647) (leaf 141304358887615)))))) (.fork (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 141304359002361)))) (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700960) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3457285) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3211529) (leaf 3326217)))) (.fork (.fork (leaf 3178765) (leaf 3326221)) (.fork (leaf 3162383) (.fork (leaf 3211535) (leaf 3244303))))) (.fork (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833)))) (.fork (.fork (leaf 3178773) (leaf 3227925)) (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3326231)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375385) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3326235) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847))))) (.fork (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3326247)))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3522857)))))) (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3522861) (.fork (leaf 3408175) (leaf 3440943))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3178813)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3408201) (leaf 3457353)))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3293515)))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3490125)) (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3359063)) (.fork (leaf 3424599) (.fork (leaf 3490135) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3309929) (.fork (leaf 3391851) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391)))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3539313) (leaf 3391859)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12214919222)))) (.fork (.fork (leaf 12483354682) (leaf 15033491552)) (.fork (leaf 16107233392) (.fork (leaf 16644104312) (leaf 17046757502)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 15033524320)))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 17046790270) (.fork (leaf 86871082516496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 139647641436176) (.fork (leaf 92369177608216) (leaf 98966247473176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 94568603549726) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 100066161770526)) (.fork (leaf 102265185058846) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 102265856147496)))))) (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 98967589650476) (.fork (leaf 125355869110316) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 102266258800686) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 139649654702126) (leaf 100067638165556)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 102266795671606)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 116560715481146) (leaf 123157785346106)))))) (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (leaf 138552693194836)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),⟨(m.upC 19 0 [18, 23, 3] (by decide)),(m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 29, 53] (by decide)),⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 26 0 [27, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.upC 31 1 [27, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 31] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 0 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 1 (by decide)),(m.bitC 35 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,81366276542478,151735020720143,46182978195472,151736094461969,151738241945618,310099059052563,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,59379802542113,332092513292322,340888606314531,393665164447780,340889143185445,464034445496358,393666775060519,464035519238184,94568470122537,367281180872746,376077273894955,393669459939372,499222576205869,376077810765870,393669996810287,499224186818608,27651706929,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,178140481753146,195732667797563,195734815412284,230919187501117,178140479787070,230921334984767,230917037920320,477242008440897,512426380529730,442056560644163,477244156055620,512428528144453,459649820430406,512430675628103,512426378563656,398961164933269543421546570,58794086475,63089053772,55033827405,63089512526,63086891087,34536232497912903700561,178141555494994,204530908565587,204529834561620,239718501879893,204529832726614,459650896138327,486040249208920,521224621297753,459650894303322,486039175204955,521223547293788,450852653797469,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,32174977212080062009449,208931102888042,195736424386667,208930563919980,477245766996077,490440443531374,543217001664623,477245765030000,472846644777073,490439904563314,208932176760947,204533591281780,208931637792885,490441517404278,486042931925111,490440978436216,481642737930361,34536448719079703908474,244119770468475,230925091967100,244119231500413,525629111111806,512434432610431,525628574109824,508035312357505,525628572143746,244120844341379,239722258862212,244120305373317,525630184984710,521231601340551,521231599505544,525629646016649,516831405510794,552017925083275,31947657356,33021399181,31410196622,31409672335,31408623760,33021464721,31947067538,31945494675,33020809364,33020285077,33019236502,26577834135,26576785560,3664450022650534889795930886297,66311590042,67385331867,65774129308,65773605021,65772556446,67385397407,66311000224,66310475937,66309427362,67384742051,67384217764,67383169189,60941766822,60940718247,56645750952,302267762492004626020765865,274910391472298,266113224183979,266113223659692,274909317206189,274909316681902,257312835670191,556419732115632,547622564827313,547622564303026,556418657849523,556418657325236,538822176313525,279308438048950,266113761120439,266113760596152,266113759547577,279307900653754,279307900129467,279307899080892,261711418069181,261707123101886,547623101763775,547623101239488,560817241297089,560817240772802,279309511921859,274910928015556,274910927491269,274910926442694,279308974526663,279308974002376,279308972953801,270508584964298,270504289997003,556420268658892,556420268134605,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,3723878398533908715133967536341,35421856273850892062938,290175846307156131593326812,295012731564574974149791966,2476109802223759500190707257567,251482546378130106297258209,30506011840789485172599468301488354,311907879299243541086212324,23909610725211147210981,2416152807,4026765545,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,3490025717,4026896631,7248122105,11543089403,37853958397,38390829311,41612054785,45907022083,129757137703172,120959970414853,120959969890566,129756063437063,129756062912776,411265404080393,411265403556106,391704363136410020340699403,391706724319651455163306252,31289353326164871090445,33650536567599693697294,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,186939257491731,472847183614228,481643276636437,468448598135062,472846644646167,481642737668376,226526510551321,235322603573530,222127925072155,508035851194652,516831944216861,503637265715486,516832481087775,516831405248800,2525699939344351588937154597154,2337514919485463383937099796773,2476167837747515523381427867943,2525699946428766109927489311016,110874169641,37635807919851809476907,2079954478262363281442927644972,2079965361398734984301899256109,116241502510,111947911471,102821105968,110876397873,1399406601705811616492400286812954677154102,20203726429766389912307142815322428,295012141304800008190693693,114094936382,29856974723800339790458176694391103,3783414369405650210799482769728,461828554846805744978694466,473913975381508598435877187,494455678061052546466844997,2525699944067294602927847412039,2297839181240535331792960917832,3644784427818549221701916823881,22068380863841420033864592079065418,2367220645020199975997378335051,295012731600610359648588109,2060145022143449308805405741390,2139382855178826834701491671375,2476177510334592010144664064336,1911609144309427916660282003794,102822875475,696982703006230876627884922821027457634647,1911609144309409902263651832153,1911609144309572047243131523418,1911606725867492890238977347931,1911606725867474862646328332636,2337464144601039569515252420957,301056917940763964056211810,2416744296976998214624686018916,3793203039553154290014651683173,2060145021258005580073207730534,251485055297462513474867560,5709682305685905030576451060872606052309700969,291385511383846930658562411,36750364204313750999405,461828554846805749273661807,295010370147117758516138353,278084965896596592349352307,2228553225847193157073919119733,33650536567599694778742,3268312835528038054057002471800,291386101679666085457367418,20203726420095426365493659035701630,126291426936989628764777006963582243201,2198811229291259196762999067011,102823137669,3793203040733890052314861670790,85080896402689045516132031130746425738,84567363980,102284104078,116242747791,30830500685095895032031022117589393,2416750342639168027681126224274,102286266771,113023685012,102284235157,110874038678,101210362263,112486945176,301057360662582140735721883,113021522332,83493360029,1862087914042038434918423728543,478750269027835068952154528,3723878398533872666537954611619,102285480357,3819501137640591783,3070237586602510439716137669032,101211738538,233350577905599871878304172,233350577905599873489179054,2198811231504886504404969623983,267199172274832460008264113,113022505394,3783299521305122794240196153780,2466236504464184582819367489976,470287788290532664729211322,105505984955,470277161668759962972721596,67797605706495997883648211980384342464,3070244840157428127491185906113,229719520423821929511358914,24015571433298488652639064568369603,85080896402656397139494066357909393863,302266581756288517379789256,105505788361,3723877189608053071708579172811,102823268812,461828407236833154376339918,3763492480381354750471275680209,10304702164991478401066422056653266,111948763603,37192869928888724754901,301056475002715806500065751,84411008364206417289128929221346529753,10304702166201142054406405964435933,102286004703,106577957344,111950074337,4129922732009881355041239863778,3793203041324257920268678074851,3367337155829698741366790689252,3783299521305122734857978089957,25151445801896717317554086385226214,3525797111177821447951515521511,1911609144309572040648746340840,114095002089,102820712939,102820975085,3080149578991026791500423827950,116242289135,99062419953,284125610047548079492993523,299846219936483630902153717,295012731672674566863458806,267199467422737639361155576,3723878399419406515654096589305,2357267556681259363553881133562,1881880445346907620353327534587,32616672055589132177918,1733320387077492071620287926783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2394466498463979315909204905419300466675896405246963670715073410335396185510204459089928774538394122532888456215162778988938066344517190421684022326091136674284942619106129982182442172642739527763841704689333862375050756623585681991234183235999512095345820956286759974094414529259587302838533348095357852594343879395708713872627569241013943342025711554459823147356413910895544585843485369974340350806176910585873567630611955277428482635045490490446947771153362647245248495699598034216621715324457059565728072728274168666233854044389993020337153278731404443505822675491818070841642339859703668559619315298914975608517439201981902978085379410813986096646695185507277561411181276883139001796107788652357031533580751777886513975197709931781951164244017680230305017956723354527520985502282297838606984582419667312165975860991375260413436709932322800149375924922608222330345724214652123287040715233235985560003216203377379532830471999803913646642981044456625787857822171703576344213524321592837761326845033208730781669591700082126464079693353736043049699119766060140917027752108533430655579385736497890561372245898084243140011454647133910534208222816734311925055658302993149129355775928151205743748049464617733093968347156853790017276235871856486989086353552495617735670780206536326055644135284324824086211998940124435676773132320664075897413360087784911468544639536176755626796037646875101305412033486298747033183959622527330154451754822286307833802701790628770565138301647837772335514827444263454715060644952475574830775915578029758133463276697555374117502160033041336369342523474087838295488958722577019632753571409207629241026150351238941921940706731690535782046480345642958134097367793472540759493624271925302783455444103152780567645836372216631835490320294510580208464646457022263900452037201069222399386864073935142516879071081014082409220321187505302991990931790615316204255759358945667245215176703562178111131479474658615437757105558627797521510361263358688684218929425033317232952237894570162723085580592120482254881737724355342772312803202376093177618172890210028858285025923141196229893864468194502755322098112809269458048510534274555356938949830654932960623594033519176212840050679157400402778886603497935584898291502144191305319955939430600545875752840914922318155134253873759771146945663134904716047410715033139422155886946765100884615424373260558290801012834234445297129424264027762014465027537223100723090600034034883779214628302393940358500724906564981640729660013687980877441508012130039448435017636935376834410416369880559561367534542892815117744384875206589227574056734197599628405058750203977477438718379975761676260848387398118534467264561028734116691618166859447226769804809949008194458542687516334627438976528161825002165877102083032517600058902518299670590587060812206142821489408113795156459482335912612637396313188788070689997271604591912967365114006821738667870727432868367063727790146415141826724302381977956935126982147915663128268800120465818923376485437213689913210506271664983546944851047656611913264846870684686095186685635211302017005024973281151439096884269198372086997869907102667095699218764462013100786626826905493032726806919107754278369149245725497622757947150459684366461160141190967874828351611770034467951476773914325118326363591119896012303076967951693212878526101010410840492725137908475322285264983652093823042309277841480097006637054574966542245892743921823632199863814004550018333328001990674086237332387815883751581011550399764452785712702276040791282911121023873231277606919003133788305941169300946690501631620992700595786725004311266055274685479041849179071206090262432307958387955687870772161513190621504135914943681189596942283522982541833553498320711054260952315390512366790922817432187538265003591145636625129636635881630354358245432403586486581997483010407677154582668059380680063194684724836120744195528710034708519403875237179665870448523576932959452146598706331966551655752448435561080731706565277737182459016486430920117508455837442359672785276343518008624667423379972628999706408876128256145385468696849060743645897125735616224940972738161790207523342869613695630303090298237336556075068682622309627947942713684622438305476807587257557781690101504118524638881286031446150545005629352124389023766226762719328186678659963033137796999705271867911141843298645332693809129070080490070036162616536023201455571730434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1733320387077744279796490441216,34536232493505190302210,297430878405763610013012483,1822452069906183584195434549765,114094805510,302266581756288516842918409,3733781915305984538622387294730,30992779768966474831232562157818380,16815420743458435572145318164672261282710884886,75729922594317519256485578309858745209281148339661022053995042,24501695552863879513411458949485092,23203690671332491853376231406244390,101212262951,3070237586602492414317411734058,85080896432399607344424866670119424556,29856974740725743986936139547644461,3793203039553154298817187156526,696982703330798953933988280747377105998386,2060145021258005580073207796275,251485055297462513474933301,29856974723800339718400574870819382,2357267558304590876233798455865,308312391481982579375968826,301058836456188620449813052,70456386216624323759461067773664432704,30506011840789780536712606355067457,115170382402,461828554846790351815905860,24177890131257704209623073411109447,30992789678531565930422283925426760,3783298311641415349487571767881,30992789678531565876414272769593930,30992789678531565930457468298039883,116242420300,479948568225676996370371150,70452816175774495827795735522111001169,479958604479581744309408339,70457359891139638563532955323616924247,696982703006230821012279327862065770959451,2179031998088632935745348997724,24015403004544226530929624579445343,3733781919438559667073520112225,25475914766627096899847914417197667,28558900509164714169720504127623780,1911609144309572047243131654757,30506011848043778176258150432543334,3109912123005168590539379774055,461828407164757958756635244,24502240263406274219370601326875245,3733752895034952956850416652910,22716853402797709424417319644861040,3783299521304960605267365433970,25151445798269497118827035401425524,114097164917,4209150892753042071183292895862,31073919300019440015910396881048183,31073919316944844212372974356173432,29856974740725743986936139279012474,233350430241601706659713667,1911609144309409902262846526084,1257898213499594034883698889351,5709649635920062280498360496188272608982209162,83492639371,3723877189608053071699988222604,101209379469,1911609144309427916661356008078,3723878398533908723922275439248,3723878398533908688737902826131,25151356598886822673028008880935572,116242879126,180783851349675411066701948989110227608,3733780710070000138483015848601,3763492480676610742045980365468,3783299521305122734856098255518,28558900509164714133691705498047136,3783299521305122776637540635299,3783299521305122741453168022180,2060165572996939011176186253990,28558900509164714133691707108659879,3733773447659456241663342318248,24015403004544226548948421135438505,249905248999747463862172501622948336300,85080734083956028483959120700346536624,2773092081588683954088936247988,3367345621852282965716307153589,2337507665930509660763399033527,2416739461273719756106645017272,3763492480381408725488492253883,2069166696128345225447508863902661367042750,2292419178002394448254877134422637060821698,22717170333585490824875045145940675,280497946928776285615526596,111947453125,162184964378319173067663356096038965958,3763492480381408776077034001095,374776154674522877107835593,3070166259093691429063660081866,33650104151658132509391,3723878398533818651929728488146,114094019283,113020539604,302259202175810550217937622,241814238730091270764696279,109799772888,461828554846790343225610969,30506011840789780320504639868670682,4169536812676645655884194386652,24015403004543193405155310282773220,3723878399419406482655862362853,25151356598887265412911167240442598,29856974723800044570495402229895911,3793181271361012626553895588584,116241765097,29856974740725743914863152077509354,85080896313544063617944993504364597996,305895129976429694563029742,163514598081719703039442596497687450353,3819512132756869874,34831632655246777520884,3773395996563080669823899800310,696981373615926283982748220930853237166839,111949288184,2416744296976998197031158059769,374784861591768861665694459,3070233959382329738058779628284,454574557099129818909020927,3624823851101936661010415194880,297428516934256594264888066,374784271350003903954096900,301057360662648111433388808,23204334447303388507430738125689611,489630011036498777707057938,3466348180898822679940456747796,3723878399124258614864468775703,3783299521305122770042350179096,70456386216624325530816945786311742236,9317956058027188911068416241286539404453251273538647954208,32470161148251430589218,454574999821002989960434468,37192743713720954688298,3783299521304906568672933286699,696981374102783361978372380764608531010349,2179007819572186580172700783406,116241961775,29938104371886057809117016161915702,696978714916565614411619260651752140182329,2456363213788789816722162225979,84416120135592052156078966266611766082,696981374021574484519590694426090201551685,4169536812676645614097652257606,4576057476125528904,295011108088938300936131401,29856974733472189105270564448539466,127895220419994674564521869248765150071068923040587,35420667275173707649869,36601258895891119215439,26861378024972473799505,2476109802223759500190170059602,696982702356688631741398027796764844823379,2505820363166608626787749040980,168831428945062808904354609130473395033,33059484033738884518747,20122527447360128641001240997892959,2476113429001218344082526770016,3654553752791684163433583874915,3793203041324257920268679123812,4540129834176254822,23909772878986988360551,32321614270791040504681,523482737404368250154554219,3763492480381300700669818606444,270826244791502937268196206,307094610216265481500693361,34240472037204135482227,3793203037191682791817545257846,3773395996563116707419159270263,3763492480676610709047746139000,2139403409131531717223161402233,37486702611429177889659,470287197922664710911759229,459410703171527897864082303,295010370147117757173961600,26861197825991664505730,696978715322154376894088127588318923494276,10385851581424081578169382155883401,680637185043761743939122031412482794525578,30506011840789780536690616122512267,33060384698677232178061,30507259758095331026126583596061582,3773396000105323967916474635151,85080734133505069652937873131429991314,10385831803405642649062245852812184,1911609144309572045044376441753,1911606726310358863196350616474,304684728561435138729612187,374785156793719442012574621,3783299521305122770040470344606,2466254643221779512487256396703,468280382616925646485327670351186534470561,282920816586820933505389474,2515764992124333300175624344483,2515784337298990773604500247460,2377097571032919189162559148965,2515784337298990663651726857126,2515784337298918606057688929191,2377133843235266637691430245288,301058983453607876630287273,308312538371295651678524330,278084522940494462989243307,2377115705658155273132728521644,2218658173032152656622277759917,2387030109256473998780303807406,2466258271770738336373847757743,2515764992124405432542358541232,2218641246004390513975471248305,165508926833421732786123997645828133810,2278072040624450910164612682675,2387030107042252196196579414966,391706724409732243803739063,2466254643222374047011697202105,3763492480381408751883483222971,3644650234838908650420291539901,32174472690159508329406,34535655966782998516671,33945288098829181195200,26861594246142497985473,34535439789602838221762,27451890065298370401219,34535655962384952005572,29517817271173190390725,31584104809011551474630,29517529023204852634567,29517817253581004346312,30108185121534821667785,31584104822205691007946,33945288085635041661899,360275538129065881879253964,360275537912893099765470157,340930363327552033328272334,442485446296811935570006991,442483380261475680100226000,336094069753274360757031889,319167042423477278177629138,324003336069812544786797523,355439244338615427194229716,423142632894712303955416021,423138205676134613663028182,20203726411630140840278752526734296,285340291935918021595534297,233350725623694065024930778,308308554216915279507526619,308303831273901288814711772,253902021312832249476518877,406213243949297436000261086,411052636774753270960886751,1257898213499540007081870234592,3070244848864345375677988148193,1257819624170995367112986006498,3723878398533872686328894493667,3723878398533908730530352501732,3109856503562975099229216084965,30911660032861337989466484223644646,35049271596843900279592537636475879,67796956609947007405797159546214552552,454574852247050402700891114,493256788495342665231176683,4119990192014934616617689289708,493257378863210619048629229,4090272371908672979719595070447,4090296556919147956344774661105,4209078345839049337029869605875,4209121874843481996410426233845,4209143638755366494641562391543,115167761400,115168220153,4248735956100614165207198209019,4248740792394188442878695838717,4248752881947676631531862561791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 284077254559386380419402576574205199894563172315459845040092208359306713091193794943270638675201701127272888142769225035166010695491694473971641349720508907316118763467105394653908197209956686180279236580832529143745920450167868826568746217099512776018283353635894987112039346660915321713851755349811653070152064645714720139941089796410594865060719153308112984953335203383008797713252834547513928366816021565606877739563749643589866856708700401505672057840061697475514255630774327180217844589922126596841685664032325340294109670684641497780846428104992930051632052183419071226451686295747099157221185166752741828715028751465935012690784822639942700644625962567530788040915566284516423339175296184523498034209271906700184376922218061917875437911715166293767110635367139221840063082727172886937112095496240231695152578949395881188568205221452740415448003690742843317873422901527712065191266878982678171825135009164285253884751593847571380693885460570012809501993241424729535894981332064465039666560406984534245322417114041649263076715350384576462703738100578172594159629146142827077231709577372606376196502180427507762109230144892284785635697725595378267102706484462225524237332357956943772576392636011191639532222926195316377722888266655809984523388982177589662347279065452566953276102508186716396778377932656363995764715294577244112092645623408304940841332037029123254840561105506839797727736679533966558729371520872239824502954325056960313823623336004681758883368714325304387837816979451269591375575579142244146926668846705798012631534429021882018577412617982092614695592356568286155029588330656778314392823537667145409633244590719410935046199495833584150186952189734576006353469865724273500957486727824940935784460706678558876392514121427930042281229527108320330260268570861284024121688319491132747160770673258065087492633383867372332121285051378087670753460128958711483740383984669760043833701027652789676270274423534616435420706938716946286784863079848426430418873701909060292531138518501288026700654818877473795210445562711464999661955495920586499586952688494163005912828436153342714507817088690437908841962621611740517397083365328770006793762309577322475435154698207428334602349752206403764008820816213797211843148497868143326086311579087447622414051403400389667601408914452865294635623688931526548384336194498647337361219016727227598281291809153499437904456002608051143585271515955149554274195128170297026318343559183569438987352659110976654053355167259465942700981020810617787795289768061781655790053849267071235651199210542807968710932699358305771303555874049731136139417611729229885844871139595515510702556690868019503118501223193796283991276834501692905736060469383176936975652604618319990310162437498309390264638363487141041731054561700319640395702059844281258361894529712844159440584716542786504259338521887351506411376733698328316362715376522971670295278192526752131196210060873345861773880884581384224039198401610006981508445586546294337880128023034088260951644612246409578129280189226028680944476609201485480522219098200342968334668627131904317126181378478223184622802620648445135963689028051809854627499094604738821174792898787945024498844078473638686607888429534089121324967256751265020831677346442507699755382958598676606501713385735870406765244531598580433384429217457836746678047639858400880069683439367940961063936927523508094288740238899785624898963240652003901846464969980442149995917724984945909165181981430023200085286702370301110868419956264933656228707798046218177276834304686830165735432461740114617938233260157715183231990828833772121488960029079034352640676560832342423849224225578066746096179645043963842648049947260218121880795439886324236343730139549248536666335814841821448416550958589325630180067076419301994094693278914953422233807941137927808416114746987390602802605083063299237133200444124888561026031099013374436048622298089970498642488036946177364362059809940154493910448915658914318632040703775968686467402747983174944)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4129915476241102157048018441217,4129915477421837873158001595395,113023030276,4169524719433412293938318611462,104430277639,105504936968,475112864947218479671546890,475123491568991181428036620,106578023437,106578547726,106579530767,107654648848,484794307758040261008233490,489630601404366731524510740,109799379989,109798790167,109798921240,109798986777,109799904282,282920816586820938068792347,282920816586820935921308700,282920816586820932163212317,282920816586820940216275998,282920816586820934310695967,282920816586820934847566880,282920816586820942363759649,34536232493508411921442,2317694585100622549241644586019,30255578934535570723876,34682797512225863111717,4863988760683451432,4863953572553266219,4863988756925355054,26566446318966466548785,26566158057803989259316,26566446288180140971063,36602663928806581244985,37339633152164432024635,20284796639806441709950702827738175,423138205676125801732084800,170826001184781784651494540172781556803,1267804147680352996499180033093,1257898213499720155471990953031,3723869934872273547237672064073,2505892906980683546669371757642,295012731564541987458782284,24795342688717003560019,166173459780896683451945461498086233172,1733320387077744306186111587414,295012731618624756815860823,2416750342639167902335458448472,3723878398533530386369204687961,3070237586602510439716138194010,2060145022143449308805405611100,30506962616218127946426125511300190,2476148492572930182314990343263,2416735833167861145145346495584,2525695107773648276458404779105,4576066273292424292,2317670402009005334650303419494,20447046011897116604632826269275240,142242811982918922467914589701793059945,459424427603199320989242474,30831778316589461103425851427263597,2069045076716183586076532016149632875369584,37192960029468036306034,249913038346299138246847887147439756405,3070293205454462146271476520054,167502525477800362327216208234809529465,155537688445777277236280410644284052603,295011698492852656843920509,2347406355559875410397355840641,2357271183311054189456251098243,2179007819572222628763344966788,26861594155954623845510,696973397598874853089400212283006481110152,2416735833167915194939288753289,3109912127876189896508756792458,3070244848421623515705372251276,2047287610133179675142859125244639843718289,2416739461273719753907621893270,696978715322273227600782983254887592301720,27156778182317086839962,2545509406679948920066556269724,268409573888093161519682718,147559723946268470440102367332704851103,170823810149686785779267841507727119523,20852832871399654295545258106131620,287752387290192760381084837,94230647974,156867889997223168094216690581917799592,63810651965122397204138449283530167468,1049896470536797712518548264112,2476164203885642158507327034545,2525624985795799388758018593972,162184639830051325739460439622682809525,2129510768264001333967905723574,222468326869541567297983672,2476109802223759500195002422457,308312391481982578569745595,32764300128355721909437,3723878398533314149815147074751,3733781919438559667073521161408,264782796933714012697236674,34978161647371867460803,2060145019929785945975989376196,2416739461273719729718365951173,1388516236492808264988463652206658511836360,4090423499148424518974465578186,2179001772729533281170834887883,268409573888093128766493900,85080896313483610685307660606423373006,411048357058066173695497424,166173297343346817027320409715485775057,287752387290192794472387794,2228558066273847025726294824147,101209117915,3367337156862788462685952021724,2179022327420179975438831588574,25151386309447765522154606459917535,85080896402689045958799755536240186594,25151356591633120091309052928169191,3723878398533656513547049145576,84416120135610193865603353880189965546,10304702164988674459872449950356715,304682365432396758633714924,3842681951956134581177951196397,3763492480381300674281539540210,29856974723800044570495395517994227,244588337076039802588686110220977738996,299846662153940440689710325,2218658173474874514391306999030,392916535835196397548016887,27599572119661793907965,34535493832798366831870,286549955535151035076711680,10304672454428764718536550725424385,305890702469599640033039619,2337458098201018016701543388420,3793181271361012626553894802693,2228553227175809090344280790280,3109858921414632362678089487625,2337514919485481402737951380746,1285051119897362037172889277633969427977484,1285053114875170652351192177085605920511247,19148892559436573398894741836928272,22392978635996709780170508754621714,4040787420632753455921579234580,155537525879462301551354471196386792726,3733781917667456045622029194519,2307797108824709400086336640281,295011108088942715088803101,85080896432399607344587011642351162655,275661947511497510402856224,45677323562231731524274072920384882694458347558177,696982703249649489134464017534816590239010,34978125556994143294756,295012731672674566862411045,29856974723800044570495395249558825,19554580314809042693171859540841772,2337507670653596706381431477550,295010370201160965587342639,276877220776704463463421234,3763604910925408868345193043251,3793195785555478722275456652596,1328615238961551985239647757752367322895669,303472260534549017392715063,276876482852898336196400440,144902403769621935339899124595428037945,15173025213057470253266557074019644,2387033729982698209565729756477,36455018197933184128319,2317670400975609359755822896448,34831632655242214118722,1328619227943772032706666946310245002646851,35126023839124121130310,32764840562511371801928,2357267556533577324573147829577,20690504250582622850997325603149130,2179001774795568621825156584779,29518339723916216669516,20447154954256206821151155791467855,295010370201167567220512080,276876335278945732292908370,276876482834883922386097493,696981374102832883207163850541287111136600,3109856503562993133419739551065,308303683537808117436683610,3783299521305176813237878625627,28042438110221288936797,696978715159984189434856885181354175927648,227305653569578170133058913,227305653569584767202825570,2129486587091277894771578180963,17363723542421162508475751477155172,1862070986719092325309359887718,14929656121781454110424799922885993,31879811277092125316459,3733781917667420008022474757485,1285060426603059688532028858361087620945262,295009779833293012843763055,67797605706495997293460516603259196785,209169109619915558012523890,3783299521305176784648696468851,285334978570979689565918581,3733781919438451563077391979895,19230042004891512850163440184595832,30587141469531504705757496295855481,2357271185524969736273956115834,227301668748550679466251644,2268172147088005049414071227776,276876482852898333780481409,461828554846816746537981315,30992789678531565876414268742538628,29856974740725743986936139279144325,158193547912550217488707451504102610310,2357324384901914691888170341768,272038565550731833475995017,304684728399169200084915596,2693894148418124077380078540176,2139393737724686547822037210513,2129514395926921905593511450002,2297896001934774965064701187475,2287990063768852693607158781332,35421784130496021435798,34481304692310739782954165007095192,30506001937269466199600823354561945,29856964820279730287453196325000603,301058541308287839143499165,28883300220580402643788181124978078,2515764992124459475737886987680,11329998275099413162465079456500947202120226211,305895130084535885419648422,26566230119793120908711,305895277640419090263315880,10304702164990592849198520632841646,454574999820996384031806896,167500902667128020416826783050263827891,102820189620,4143813095423579573,461828407020607583086941622,273244834714925284021343671,2080011867345974132072969990744461946951097,10142373488557809100456557798528443,80427868191265314913304215336900892096,85080734083981415483268999769270228418,304685908990807507532912067,3763488853161210035830299432389,295012731618629172311758278,165508926764074113763365413123700430284,20040902584573217726409714872489425,3070244848864273304883368334802,10304672454430092956116870290118099,2278081712621303637556715984340,94767125973,261155133526676654541411799,222466703393909317098968537,20203587747833760903694381546608090,1246939493909741387893820588122307192034784,152211778542599223987270755192216884706,2515784337298990663649847809507,23204334450932379557535878146889189,74445774203715787254945616538280203750,1236242590072362054636626701689802761447978099730355704,23909772878988867474937,27599482034482358162938,2416716488878863553430177355260,162184639830034395465161396604795721215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 63487355779111483662374379416475897841122576112734181890256476642883537787143760731800880382429647096436008841807166693651949737207507445244032838825536299248082464490179481120423670343562799068333107693381262854261800339312959249377025124404573664129021996266078941015934267869254396493085241172950809720233334978842145976943300856021080869300084523607474967160026659084475931216230670726352195095799270838159704765181300405607353980802171584571324557886342764143050732301360707576134097167106060757239943530754585140692932673913379951865667328415780688522106075835300820006256273279297190689290738136856947917223404620357818195505853145314582587963826584600096190163104544429739009072631046049999066730836601234983341181367975658594631766048416483999759373857603711695882621040689369016005135011100888891851124761824818772968560876452410343321818444483798459535575921644732127906990200544169943146469579502135504902584379824572745154704518232333784488257904176868544774874406816837996264743507980919431885084972225695106327139171618510007695382026833391960147687408102156509414699880087563031139328652938200941284646479204011913632759677925556144977007347451225312069783313204298394088552115613037607549647636514778629312383576605678064318637873559207590045350221238026711885311407889598147575299476405167070240405141566729679773553359271138897606631364256610461962247422819550933291040811491199534334785357685350490157517051949691884807623899698677756539966927094785259026109815673581754166938986691352870879307464799179244715867507439543556584030602940918917082031270488474598579892574744322548070910096478932312919973180481937096887934126225485776410969315036343208231263722477223481533745748877003742157051922321206262351266707806667223834974700924179391251047037880005582758231496208215000968182901683302368075417286034407781890617678741431111319782199600000891639217534094958323857938052807381098886177801917762604003281336632031534113142899755893065637475247718532483179861216890021224450319044726840428801209576825943806461412205384561208436176311180963836503419585040756930393192298102551126959765928421476085037643274947111355774387673605035246208870827897688991976805639097855561825934783504021714631555304928274105519543273499450063787780779876434722639220313191984177647710071441780685529946282221106294819365945427796419065877307925486713225893946003563219327656054196837321761531094991189923590158529805674109753703541437796122730468041226687615903891750036186428236311257877885885835879097133509727305355078472201936121181341801341797213414628720538273245217188724539473084850665907885540148779180145872881193714872696516787533203568332875388602354032727278303944143647406916868636405480810475737274390954223965719314087084186868812804632577923467853253309035494468967052119070910489209072574169705838284193026763471067997333294251804165609792962489113382039285114547880555946815653289133368746066922639889535392024812027834023835355240161636414653003828383642435734724356479224824551283389704808075452680596806171910438722650501607529768843248520858308967349714439165155584484448885847038832166778383146281088543212619676360835953951252229467179157568211064510955395932932252160478531619098807912457097536960030863097333556214479506908226406230534496973048385299351475783700427495014448563623890778149882896745538123456456925197095176314305614518939598664964418356537564215722801862109286779141922646469932752145020603388955039081350917243085189854338168547397871213495576215394904348687029024860815186351812179558079524376271749808402928420533372596786550137210343749907010765572344995919482410946382543950223662096845980367979025296004496792245832123095348031343775999827991703670954914131417689218715625751014731087570075533949307081189626052261610680526309694347418688599948069419665824852532040146497848633670605693559496597857605748921298198590234161567183600466202203030467118497082620998266015199175731969924326)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080896432399606900892277393736373760,696982703330798934589699265315005591983617,30831778246471320627713809648096773,374785156793719442013099527,303470489178688600149726731,135596509794259296782033000378545083916,308304569143664240955299347,10142413177601617588666006243120663,11330020030572721584938326327164022909195163167,11330020030572722020701683817109031339832251936,36602664199304428951075,290175846811662643952752166,295009779797257610433041960,301058836456188616423282217,1328622551581698688971666663012559541114410,85080896402679367025142574303210149427,395860426495542,3763492480381390772662366017081,454574557099165003281634875,29857460014430069675618542331401788,229723357652873638582654530,93912542674971469777814055067905874104523786524253,2515764992124333300174819038814,305895129976429699126924895,1782829525430318214067821090401,2060145022143431281212756727394,10304702164991035805212681543063145,2416735833167915194939288622698,44214974365894249751705042562472903095274088568429,2476167837747515529981718926958,1355848464654430051047490965408737945851503,1355848464654430051046900471439995635897968,3070244839271966386558696986225,2416724952687964710671736804978,2466271568626570575564973414007,302264220284781517201020536,2003805897119490486601946643012169627080318,272040631477986096472168066,29856974740725743968868964479964804,2466258269556516533790123366022,165508034338011656914704167574158579338,285334240503053958726719116,2387033729982914386746694342286,2179000564689157382078107883152,275661653210286653181662866,305894244658814946071385747,20609305291146395540861064503236245,217632180797026935816590999,17363565088512509717354553282827929,282921259470808294220240539,3070232750013770233668269217437,3070166259093691409269766526626,374785747035484401603122851,36159095574643086366376,295010370201167567222085289,30994037658709229006177070963365549,74445774203715786664649797383481398961,10304702164990297935546492332054197,284125314881608709078587062,3723878398533872664338930374332,67797524626382444011397843746247808702,2327604145616478826740408555200,264782501767774641478080194,2268154009510857614275298367172,29858074032689555152161890063914694,3070196483124643542324197758664,24015373314535170207209913720805066,11329998277759816364416243569501965019164317387,3723878398533818623342425708236,10142403270453787094221273487939277,20122368977741343963661174185432782,34387757689040325973711,1328614575402279006252855588328451545372370,307102578200817654910195411,33507511276721658901699567054591700,226094366260204621716723415,3644650234838800546445638768345,58491062406781639478676247560183125724,2297850062753611581562071127777,10385851600772502340019491095221989,37340732067863076673254,2317695794468731656300786226922,2268149173217337386396398393067,2268149173217337386396398687980,243021246520722781740603118,8337122985604165219345747296945047621543321147994722670319,3109856503120181183866148919025,253908023169185270478725872963636598515,10304702158946406833337084407158516,1911609144309572031850236909301,196735561181581219042491285537764316922,3723878398533818590357076350716,253907698650631610280138872415893886721,251485055405562098671294213,11463966107086756984969322943039960651551184646,455782891505949016371009287,222468326869541575619483400,2515784337298918606056883623689,35273525725333334071050,1911606725867474862646596966158,247857539806734889492551440,2386996253282290156061313079058,3882326258719940343936451811092,1862054061462415769924861597462,19148456740462739556785849406527257,37192960029470452225819,307104350061043847020549917,3549205980934084383,26566536406353787361058,281713661888824564560566052,29518339688731844581157,51652612997558112589606,35421856282648058959655,37340443892473248225064,2545486433547042891815368398634,2387032527107626839289903060781,1782829524102062568768185964334,47815762257045511870255,19960278086147424687357187027769136,442483380261466868974720817,459410703171512495842432818,308303831273890294772242227,276876482798848542256011060,454574999820961199659194165,302264220284781502705276726,287752830210208947914610487,291385954105702490733385530,272040041236183747312162619,233347625940143951204357948,264782796915679820830971709,243019918301084286475343683,454574999820965605759784772,251485055405562098671163205,2951402603913293970901254084422,2456363213789078203247221774151,1238086335987392001253194372936,2387033729835088219379450681161,2486073775323033812326495164234,4209143639198070324804252407627,3525793483957514632296224036684,3723877189607999037300553324365,124297422703840047780916821010744481614,152212265389762817784071263996811548498,152214293690152768055455036861100726099,3723869935610413561351290263380,3783298311641415384663353431893,4248756508725117450018513262422,165508034338067274143522561617041168216,3723878398533908750318340183897,3723874771756359772857562863450,3763488853161210071018967537499,10304672454429650288379272804374364,8600633083084024112648552952436573,10385792168770284481460194453002079,10304702164991035805239073043879776,29856964834787577992600490628912993,7789386226204146541703005213366114,10304702164991478743359784409110371,10304672454430092956103678298134372,19797929666752245540180834546456421,9087618921352024811390322480584550,10304702164991035931339861804750695,85080896363065285472934564519535351656,85080409535713575534448336886492698473,83086567492511346599498405828904490858,85080409565416877166995646704291878763,83086648750910034172654521025814075244,85080409565427757499354152972433266541,253907698650631607918955630976775788398,57163132643667681455728475384666265455,146232849007118906576016459992380610416,80427462463830570631743914838069909361,169496854308714830139764693340192053106,2052663664323876836022251746954880496637811,555392668548685893131951695983097139042164,680641838234351290371258127511000225191799,5709606065818255174862397303896967981438637947,150908519295942633622635095421118501153317639133052,1137445807864647083870656279453923267145172274601891709,9244375313765968602896380110397918853172734368122965006206,1881862311311949374133654460287,37045548195469024040833,276871612173775768615229315,2169128477774349893546155841412,2505877188731221021286993631113,10884048715314325628370259342148831695450281866,30992789678531565876407685096511371,305886274782577213576648589,2139417916241367092773257385871,2228535090779325331316591237009,1383067065512405380930203855465059253360531,2416735833167915199338140571540,2228561688032782552100571256725,90988870247249385587947681484948158317568133306263,15173025228775276867791585988450201,1146449026225405697565400387889060248429251728704870309,17083421740314368055436590083911391997027129274,1143454774121497694153476592961520997231281315300218821,374789290035334453138757574,2060180080992452322434877003720,2228539926335264039821157898185,9545753527664131330529032125200345077878659020,15416364608281867225941056737023951,568767850348967339003222779624406786408932706791069650,279289906552890390252820442,27451997894371758938076,37191987010030463195101,82218566838482329883022275965746624308399300024297,119643664177105689236664722014326101994,4659325276144212163664287913342125261515239516344835250156,3109858921414614328486222698477,10303978863749071702000592935499414811181520882,9902565446186700534591874487618381751128823797,229723652998932800272766966,1274163412085684797007119280793845585549305,3109858921414632362678088964090,93181390361210052521209009369552202179271502469119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1886036090598293718647010512954954991594281098087169571798626447601008847858731107182698934141920337180970973896610912290488829295682324636648007066786717080410503609556166586735515384839940691133411262621882592667863418256180887900374840475977959884638798025756265496048065734123164147732918634251290426282241576172084345386490940665232779980717154315914002630578611684084391454350403523754423425579591912087507636243308871295759454331262323116922802808976908244409056513575473221128588728032899958088591059934375004433934777169717654014379517288663260488381463889211916682754396577742709410753570401826986499836626973191929688763977161685566843423745275981456756498095024454794352061240122556425750415878982953854373747418482229936893009481078953590209572174304670401860900820642230197321908080167955326991004930719727006597315241183349385435292355917228875725657492470069385364777029236383276697124407718720657146661093941804879955872095756723705771708740790452111005798961198905698171648239071670598555823350548779978465840812030603531441765378801241703700707508418537627429824000106353244871774184462975788326076638939131712404259086576276676320056729654783077941183784170075606071922690921018083648863897375890193129760475908050874690837670689342645754426623184688814770496559575716334551838595264314616532302734819800895521575319240248872235347799889203424035550124179461103597689673658676018530714558243374080302236685626987535246421104765496388226719591537428274981318258537860554388317973151375517842251631614323625712847299581079532508232940427426493641955918565841406625662323975141126272699773849023672033962923637967588183490026661196010442737567009657652864221520312785443319344136196700449087862192597125744983984625282752243219203267285387457906893407124392646387545378755584687890781745260591535156315011079077218991292084101292836416656542246619684829498014633591587228300619162430572278950132235337026747809485373335326671319438296744117624201661502404764794993419015563884651742276500325016215382634538337070867436118950083353564292370042193252635231634981495598399697448443610753659895172983232850002405862340630455896523998383483181448679292900866801983625582218821384423557273610576930060891710573969341954033076389152020226788849035285069601913824382993504148981755731750559491192012843689585183066946160295359039342420659512467912842113695927368825031351715710573470757029091050219762556744758194895867458717960779389611886782477952748941579514162954874114608102180324011942624104228392828413694960200045643354246433553240103424623089386941362531557901098980953761841195949191623205598593916413845271317975804776883576070978093326813119869518226116714048226122793383717245569930856826679553563588705268692117487572500571440134512322650779078202897954318907088291327541333570227592016645906107373656498553454026298275256258054198266329616164052214172363554916009389656779043312174066526219803718511457451818556949792451899744504372379998214140329366653510929506357370555059432226660514971571060809460396677800449781593276457114585466858420929910546761902146143107990244584722666403157349567143791136305906721568155039845268274008694860496828918839652771817077548960664845346871914923598703827323532975450708924610794868531907491018922725868714582590579480846933170309863594497945525818236354158410883018546985087344352275442748425376401710347472317422874402533596358470551959415094382288874747640232999830453681076705266194387017179401287517508262030904224969254351728130531746963329922072154360344446552236543460602474400650803595636597411305782481824309302701154772965244851567821114517734559238040582153563156214766268702458874963209813194540710391757441931451063722745865147377156729917427274)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [284121477454383237738666008,85080734133499024582000645545273890863,577748412356550435810774641731773496124248493688952927,10142403264408420504685349713516699,3109912127876279968501304203427,1128483882054815427291976250097356114758292156196821174,1355827192138204139176572763836292007598263,146890079366030557442249367263327885496,3783433712218764044866278070457,11463808176850924643498909548481224252806928570,27452034198046684846267,3070244840157428127491186432188,253902993706008952314042989545632241855,2169088579385361824649339082945,2198841452436749555895296792770,29517817299764519409859,168166490329629850858817112440116484295,305895277099934347951741129,2515784337299044816800028694730,2505874764828293120124231489740,2228552021201900888468440914126,430393531643407235837728976,1862074615858022673997233526994,2179031998088578885950871312595,305894244640800547561445589,19797890041790804217986280237177048,3733781915305984529824146790619,2505892903733876423708277283057,2169088579385325795852320119027,156867889997223168094216697181403486453,155537363630088990733758688359177918711,2337464144601003531920529037560,5709649635919088655512741982900857830319364346,1065605694123323202886403400936096342299163153603369214,374785747035486605189781760,10385851610443466391306522017339652,461828554846755158048348422,10884075942557275600637191778385389401688119561,31288920899224704030987,144236167178978112297647542906740414734,2079954478262417324638456092943,2525695107773648283055474546960,2525695110135119790055116445969,680641838234351290371258073467804696746258,10385851611655196043942966307625235,3783299521305050719057461844245,1842265156787323341012868405526,249914336579003946905232768219685198104,3109892780929924519420967065881,2505873560772485989748025465115,3783298310312817347042902776093,14605048427976389681144970784413983,265992165457110434103040289,36602663981590121453859,10142324031407546594694035724638502,2377115707429132776201392888103,2495971249827482979497455229224,1306833179064160693308016429454718853060907,229721881895328943919569196,31803828511904716340441233947302189,308308849382854663074552110,3763488852275622205095306238255,3763492480381246611295070230832,3763488851832612105955277445425,379621450331966117467986226,10304702164988674333771660383983923,2387025266911683102404143880500,2505885649293406934004113479989,24502408684908899866776931010025783,2525681805457057358504417728826,1285062420282774250598464612253345570298175,2337458098201018027696659274049,696978715322243524299593896481140519770436,165508034357877941549547489902951274821,2387033729982698209564119112006,1197934844983480790348695737090046016690506,37488252056408373107032,310731275328139648319494502,307102579966246305322244456,93912765709647370339341726625570156435577595632043,93912765682393543640938353517390732020204265150959,33650104048291151485424,418006371292092452935634482914332503379554565062503679720630655473,155536227815159651672665508485105588723,1399409259269149330806234871585894772414968,70273907710099211919498498493713946584208954829434099445364890972493254206005177371329741094282467839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 121449646126501577862638438282582420579464097352298653169098023356902342064634032891746649676238854673341037649346156001466856167928302915002767123258164304728964307966168570376480634090586026027665602692964562439244646475156490862752748418797087158897803468938183116326194586780982984088961837564231585678159451404280690522449945397040197166754738105023402666117158328122695179953595930584824255625807211693870342572120170468216575581372204042436862421510251343702255011723681208919321355660260978923949727939558839949070003809934082009681269904826311211077035894360989871659523678696136002030031887333091237241043513038255314637410522290086637987357090890717826393473369600076097805855418213527005159850196617149945324726726089067870523044610454550411932069719395533797698381479882712857081080810314794009281574495546368024260784940687820116893523240688472735308715707334537232500715332602894148033551761262103284190904717688123000851814909380694602112226739032047156614359245267351824925318026583510016113974643267966171332884803150745280370397755781079945360543380279599088431885104690271879066598737704514400621023966889723013269745325820792465370466135619502913360301874385747669776613976585921206408228597401342231313814335370338154812951154357801780588852882257121835535397981700126257665661448757540156144315590512627943925060028233992389166849119655749105635767187915529802699427908058325718567329108807198390216967362191329190320786900511285282695853918491959755730295516424275033160728502709199218641712815283018193910994686923191987468770229030457902300325364415033477537012858221329710691874647448052324771807414090920912882692877229460146454215520218354933386226911417814961578931262164895685309060441838364247673184981757905335986235409681404050610364779245200473240902662571699201330286759171368917692333733826810876010063452449525974752557229026347433028771193951219527570774884276630061132744005279365420314835058329628057907368567155661380981156151645713476265575408856110563214441904937976432169200075945291281070344985355161362567517854749442281908613201770046276526876154486330756209675406163379577889147535039688018391511203243916442541504640921275054725741100690905720299106547128706753236074585828205942339160958767236034455331367112675483937682920951361657293381155241841763125652336169907458930437630075465674873275871978070648027306856960817256768638969790080328762336473667029663827005887031086508250921349031753614442701258397980006285038989256386314526669587087832398677795240124645703184954066409475148828530467954190664933363865728017387281723894216204418327997079964016060135401233130583440544939006663448810587369940977255496319291002641276295835890078552719063150326260833752661612235862605653102854181953161970076993773619180220973923027161639882381132809474789527307819510476981879205894366913107821804839391139058395362668882079441628958129627972290579684530460076021610560408383909206233840309402216569339360134047108495556025578862833308678398848312282123830940669862346536933141208616477234461650157800861791032176247241817107150894137111112469170465568505008060594497147533376031226152935736027975519236)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [217630557303512237895981731,170826325168486101805205665490226780897,696978715322273227605948756215245447371490,31288920806856328878819,2337458098201018029895682923236,2387033729982662174168150743781,28558900518836120726630953609337579,249914985735011543939480790806956743405,1852175929328268445478144318190,34481364113432920647118142201961200,18986494574078658125252746366556913,1355837825962170399158381372958099461774066,290175846847588086878771955,24502408684908899884795727566805748,2003751407858846420722367051300829188856567,150905753736704127701821282953430936052896224910080,291385954105731089848113923,10526975422710952456220912895759447642076748556,84416120086088964778120943507185507086,1274166735155674272595133130038199681948431,227305653569578170133158672,473913974660849086315436817,1822452069906255648387078724371,165508845664166816708965244810104019733,85080896313483610685433767993596615446,33945288098829181295383,10385851605610567035968202602879769,11107034378591972035460980489060558847237298972,11106936357996168308141738079490894631991384864,696982703330798950301011905231397888138018,280497946928776252061031203,25151445730569651220407800007072548,30587141486457203185341765692726056,1916655063575693999305181991629208116861739,1257898212318245725861173304109,3842681952546502449131768650542,2515764992124459400963311672111,92815345738944634501277776021847078476527236160306,6228732414307814980287257671190362748155763526070502562611,146232605647891251157237260398805654325,1911609144309427916661892881207,10527002650617542632990100892215115890707536696,305895130102515090966092603,2337496788550188698825826802492,302264220266753909519620925,1257898213499792219662293146431,459410260377623521054333761,10142403199118751949583155377511234,80808024899,696982703574227486886433140666165929941828,2179031998088632935745080138565,1862070986719092325310701673286,388114462911124956307288678124899919080918688211765864619040713829518284102483,17039457251861961380442787706499941785119529819,1023693657120837216916524992155740240747360,7061745375082158945,170826325168486101805205630277668707170,11107110618461406980922778055868146856412978021,473913089847716669783808870,2525699946428766116524559080296,2179001770811017847712174938985,265991427082939928335194987,91354602577429544268510364347988138595059536370540,2347411190672137388043544435565,2080055731869835063319260601358853244459888,31073909396492041102154636983475057,305892768649057676350331763,1862055270388235384555915582324,696982702600533162111968560114199327710073,23285474029140240649479316111661949,4090275999424091667344141687679,3070244840157428127488770415488,92816059341007598599130986479364467143741556431747,4233007843075709099311572899658214302619492580108766418091450712169353,227301668748550692083178388,2505894106460761250687075621781,17850679645947489401656219202362264,9220250531315687582083143507867694913117311126665759595417,3723878398533872686337485446043,3070237586159788581946303749020,691528879971449522330355999681588249729950,980083670035276188008869594834051577027487,1328619227943643245838070093899788701014946,10304583310648117730904779124874148,139579116047406914187329197901857014482057622166437,3109815400085126236027799542694,165508034338052766886113233477268282280,24015403058946036005546125238115242,3525789855851890215112350800813,3783299521305122741461758974895,85080896402679366139698865363563617200,86239034549195078104023057181379991615321082043318,2466271568626570575566047321015,5163126003092577832680248748034816606557191033810830639250605152082878,3119762449255853519696972192703,2466238919954514436863683599310,19148912316906225125729595191335889,295010370147117773816503251,295010370147117765495004116,473917517606792294112369621,4209143639198070324807473798102,3723878398533530359980925164503,206045431262065399732830724170244725721,1109328481019049873395005070301,1257893375287558382342231792607,10705577402893604399594988839627562865558952928,696978715322243524299593896481138640722913,2060180081140026275020795026402,1274163412491412241423249417287812152695781,1236219568611255471001806895837006494341994658791726054,1377619889185985814484783699188597093178344,28042221911050895465450,85080409565427757056632295203404028907,3783299521305104727055732284397,1904778086643961875446734226224312413464494012958835088584924572826776840443304959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18898866301821208346188237295564573648025526685723396424396748507588193853970980145128476902117565354269323210756524381220574539285070307091912191308252867597466780631209807243866200245304802200740255809954613974695740078668387145803626470595200079506019477954246637027326866463781337684184742282382909534014048722311333734827735123820178555813339487325746463984527025132713867341431928160196078298825365163187354552098509014929540643523803899813249287919414124198434994291317437314000482807593228921148619078189959246679685102950042086255564821370631215843608378227787052468824591187210137695964041367613107149924795881600456788947952146418576351474563898266926966159693258466170801932857144723215976195424786610588762633528869023019688750393757085860211628455552650076535474886428658739198418491212876737298320716984606351865819433862918147768133526752179306315282998448696199710564767482764481428312419812677451863836264720706907422558357682835602119249439172988193210887666957932298826250141806338890203642743421932256753461391593473217480884123215196267377275855181248905841254479496917614023268656987938517003604015590281714063707667811640208049482849499875144766286636692242223346720419309830436226827222450445224536013734632541546157961302269038382848457616228158883593913203648606686824860538830635605350506883382319959641180012500148429534171519526416020970729733314610012785292916269784664357935035865784652611729745899462262358392208600338982903840361220417801022381402824540677665137170534329297913818197523504065223654446912649382522722568341181759837785171413275496317402635913995934924829084591002546983043105724161204477287150609015568888058991194389646763308122149339052607825642675050107593760235239506507381858448490094184329922550859549505560362568002753321138931908354319540578739603104147235701745962872608068235277493218449546476822118223106723230502875714231077556321194426783784899779190329616661462915652411307703733689888513815122625958521681388161252312044351715078974977634889557570603522540225148831052209166253686255147078833616801258182886491127468727140687165102684515899818538835786141173793861982335343536554051352318314603593073441939762928762862812914387132529917236925764287317700645688259857565250040282660127017655839145623957755260497296887541759675678701046050459897016043288728470957851833792371834537674692767078150260401950443117509499682209836508977734078639299886262036113265679187432913943444415149229485704823975787136932084164926427018134520278156852097541760255563439870469571777520161441251721266324302146269654409099870173451633634430916175549007033967574868689247563445851771375333504550926499644485379004742603027911107205779546035606618305761029505863609381904011578120005170047296530918795193182989471686818977779406520883103214702441247520717960374224247388142771138901480643885047461544149801634147412225854035643563303184161402690365516502754475211488754631090465018056346409549690197595507842725017804594187025817769612567109400656984743752349116676953686558898712572166658814244060875708431699769713183590057173842456421289612596571887864176704724609116124074857724883975245754233080102580800621317829778572169777661582085235387623672596398104)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1257893376614985299336512183349,67967944587237548472000317863712138610420961549421,3783433712218764044851245456495,980081014338009270775059137010055346527344,980081013688912721784581051770444043132017,75731369285073873421836314471858107788165222838910489519660146,3892301097835224281330818882675,3852687016578092112534046907508,4040853910519472292437958466677,3922011666748075786047642541174,4011143349576623165840379485303,3852687024548094490653291584632,3892301105805226659450063559801,4050757422863752956517906783354,3931915179092356450127590857851,65773149525052036559830401709649775054762383973501,33102675257948502351716419676806270,980083673118519399100934949865848626617471,538812178560029946016358260045713290353234522702748800,980070379864946442457597947432342210616449,119639607239563780586154025749323390082,980083674092193914413082402358827340209283,980081014256929157218530591559188425612420,8028823664139573016859289009265265320235506821,8028948908656068092696797700184838027505507462,75731369306032903785680146748160051524461134940717264884931742,8729633411124053611116970388258514287452768296729502162079,1862070986719092312114951920823,3723877189607782855722345995453,5783356173502280657101998897267876849621926677709211111825328975322303,24015492194255641885658020816919744,299840463885652532904369345,3486291835015143842081210899650,10385792183279755500077183667576003,3525799527258447132141183704260,411048357058066157857316038,8028823669456971748105579980835895673098542281,24015492194255642137883793501068490,2337458097758224101338476223691,2337514919485463383940321647820,1388499616842504820890506043746549250006223,220051065219783322108566737,2109703727635435256167126375645,461842574390338143584492767,253900693147267739824004325,4413970327987050792398424290036118081414357669996860218598,2139417916241204947792704412909,37488107906035925949679,706453362241682542143012167110380143162758162628091233,34676800250477615527303552137044147331628445653473140556878656338943253926,139587233878032587158605801244021990807002137992617,1911606726310214734813867056586,748375075385331686491218332281213680407027483005296080,1383056430633753802210972291456324597325267,217627900215646523422809556,2466273990020326920764349259221,2179001770811053883106263670230,229800991094382527458154968175021746777038589958937494252160134155817222544862,1236242590072362033366382571112953186400325769807601126,31732093114755835895271,411052931922660649335397866,1822439979614915722181572042219,217632180869227491599457773,3549170796561997294,170826325594344728874294167830573751791,229719520423795522978684400,2085376634133427448864734889298414429511158,696982703330749432706229756585634296471032,705957613967862468991450451074962768513714237874823216676240301564,3070215825937757376390993780222,513810151120622790387408383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2367358399367346485417149610262630909408951266222285030738601571054881554430762840422208312751810187340897262499416633320175028433768067681559561148382659720998761781925707984496341676068671495254450997989153007570724087805602703519046090020760262210357218917873600535591251789742429121808858551621868707048724819716195984378054844889549602046409301922431277735190129480045873293020776223503070186800455814119139281197070867795024410711108323799176277964209956594654035458056798046935872535664654822159528091615951347085274866047794654974891617083548285798961814438378992759786177444677073153361882516762338733785398508477359654157134074864371596834215545732558681185160449009947701964563163974154277081147336932688171418704638607431233532846376819896003548040238875794672814253306824417650511264100300520389901088233485371528682500836025008659625741963034273618029767592429498389476736863344168282333823681366570212397182013158816905936285271957350282927327970115671551920899280711544687257208724201418400482121210362035051670604454539454066064534369756452375324614353514727965400597035171029330880125236871881731339586026682589700305115399676164380836013880661782079900829982734121295231321130315696048743161108641879285936489081229348359789185167744062936335706360292354392329790851301213619934377255420737521843382609934072083783241885844276656946742995089974046206387962499990521155844553155321679012848515156958748850042365500978858983140002663446446508921379273395302388900404163134195289131884509627236408231279014197734067001367481734997831079324975927001100506430127377102864234723160105306591997784415819335567949107173801450649915213028648903682797840793218582304830488973282117449858771879541227055722653226017302820644634043516743073029647363022519955238739806181450864543688871204942194363700562451407899267251611192421108222556698064214150532144744949340577558155439859511077873472063840483151325565580459660978713529768995489414031699691520852843584616982358927948513285352746321811917702454230466471089014847190220107721927019297953546219903508978424333385992839150071265104803874612293061083534386414654551205468915585157537477442604499778447616060760174554727201523079830772019910715377045151098046083761287567318679549108074312898834689366176839399799695270274422312949122527160302646369072874074669938839702621626933003337512697629088522263400420583391135820505717209995034152212524469598168677149298787225767091368750873136388117841525807534893700040706327346847436910056580622256636806496619404933042096456525945334616148256190928542747200336568000678202912804870304299297470419074416738349897077691757139226776435249380904445166640801222589781131942668846516767025603573314755538320438436832233602562160031288452871337559155424552089969478251376119924992989116600047759863538044405571698392001146702947746448080091924183268829120039323389262938159648474363322198132388166692196802918323556063146532500220970036312790822781998030117162126709971489784018502375154507885757819383894000813303962554178879210274585049667647276406189666348495602842042254574495467325)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856974723800339790458168908750336,31879288760580645821954,8296868235746689785393046623352458784933748231,2218658173474928557586835447304,2456363207295680167516313984522,16415341244740042831715561625322480512411409933,155537525938883423437034709993035275790,37192960000856573124120,1911609143719132115099280383514,93181167163176013444659304766566597933678299061800,156867484299484477055626486165603491387,268409573870074366037433917,31436620943808122166848,302264663042668083249225281,8028948916632328681618710944196503638963854914,2525631030572381333703854169668,2179031998088632935745348804258,146230333691189799949548618715122769571,233350577905635084436381348,85080734143412216745436372754591620775,304684727534383512554184520,1176138163659433873485695851937959815814994,1001910933015353733056075005247076146224983,301057360662522765765615450,1388499616274597362868591702457482189872994,28558900509164714169720502517014372,2297839180797813474023931682661,29856974723800044570495393638948710,3065356287976622728783988425358282967799826607901048577921,90989450219105611668418170605099632236240385482627,11463971543628285724135513408101946592014770052,169491174520913105317070374504142348168,1355804594369740819814016977929560787656585,33102675257949978163341691920719754,90989450153756107446476001067462677499069895155595,2466253429425947439997687832460,229721881895335532666101646,29856945013239101721368796059967375,220051065508081867981201298,17850233959724215872836854306414486,1822452069758609631605758140311,2337464144601003520923533877144,2337507670653596706383847399321,2003702218634042034229058901832335900319642,2337464144601003534117673410459,3763492480381408787072150282141,696981374102783361978372254567058719940511,299840169602647393511808930,1034578039103859750015131912709067482210215,13827463931362977752884127466519889262379868072,48213928716446812726010964455848467324499401107123327295168434,706469440677611722303876077311757362302200605245579187,11463889873198280023941480023053062357154144180,170824945964627008567244722769116143541,36159244926871381726884047364421209564845623920879515487576015,7724537855389342101371560996151506709364398454226852519904,70273707461313100239511903942953197292756501858464814185373341293757303399311833374749383640530952182,15421713112049364714672577095898844501346484902860634212842153665020149059836110774264,284086704430221936146227514708721383854125947634531265637357871160503415545855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11652295925003785025935826155224872144712245286078754835301718283148461483209822713552163900897872525612514714759140296419900827179772746215552212207927261641930975765241950521370167069304548136972728074726174276162290860322670752581827667520304259622371385642536074591461489741494696331782354922927027111606950449204693503435418616542463908521768167606221809052468855261127492459897951298928084944723473774272899649052760588792950430306541862136359493481383073764973237785079334645960248366089041843850237684403370096505809250514851557111341452077349292593205703340071788738532975310954577969128888509044235278994142619542522297616100206416009289723743570976843673183832857164912235079301200272515115272482812689655361930217552548585174478930880260480203714784098383381331313358696345251153286969136377323395117464018866442376113967581923912829647540357314630053532582082977142270690269644763534240530910753384462656154420011515606567262178263801045959381160260147572646235644291587578439606344583396906596211700155964925338823666124856699233248284441690612184987665156649154027989308173523668913418485112574109798555738489925429306423233331636733092381699906458234566226676105791762762886998039300539394661229749070109657058951386484902784866494600179430030689741410466414170305087406961591857575485953248422101546176808671497692284304787084080211280296594444794518453512291244732973716738887382066366943805775305710090182935643717032594616251133122485477437222354206857488801752338548376371273828134378611309192101432406956187048295964791311763043630910389356366223603004124087818203056858727830669939689530314925105537051973345440696909283612772732937523074127607393882575254992634098719945965806005908258252323214421991143214090827974048844087277959341426326567513592426674091696902848406098706759458925588824748146925697322703131499323905297452809537456257577274976286419448494180019798392134405866762191907223418101014989741078775283608475118098922257736216190038330577827039530157138037705369754022858925036271253248889538554638006070117223926363828519547472974107689545393163117950769918620095266027390672142808774301524024195360754545652770076009702174540202164338667820095570425741990117537167547960765405077143483272943661645939992702693607934605712852482394338647531406753057546624800177649594653562641451004384488172200600898525238497089199491533780354546816044608016027314744970648615384403357637911774444265124856869933709948367131166967869143699362981609627968581258235790320104224152108515537806279326614895035911891863620669622049789516243020614155626315223714242825770465810529476600310740578737466952808291336308492810992627974026897927391109410673605896308583511901059648732612122783096503647763808300201831752452304154865191758303014806112226121096978263932017215609448487606287629797623208424933990313964986396987708604633533096373336249607067714362625022365411960962902659183619670255640566914162895198975461958566836778335770306082187991827957828526437592126061513243735866439684051996044532036575221552252585377384718291460523799872342)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [233350577905635057861271612,127827493559366397656074476843168394067046496400220207113051664676389143833941641651822762,128285755748112780249438364815137185985,17930907987840838667322257797783751,21315019398795543562197859554327691792042134640840481109361587043578814676,34678552755626736073615861113700397406735850916520372106038359883139784918,1285053777460868153649636115566882832654624,769331549593355364134044830426032778483664906197016917,1274166735155674272594985556085610005537110,417994316804513206088732151913686259608891910396612006504711790966,11107099728096193977638982820650152827620565368,2248670961509874850176664857702510758207873,85080896402679373814301015759250825642,285334978318753916881772982,1355813235244179063244824834031634853536190,769328626411440619160605526825784826545939295553987024,508980056012558291800138194,18421450109367996951436727599666511014476194260,8609045998098420575199168276534307601166082525,769333742247224774062379020508502990689235871406367221,233349839945800144047219191,170824945964627008567244722769116144121,1383027183804139429302832080290079260844541,1274145467507741716358870734386495674262015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2268483258206152320043615424210468353120884392974735039372601376065202594906571523379710310745593556072757129447574278581033556048338480318499460109742951100895247568618038823381236981595499082652172399525078275857685282593975662157380953675837252649076951640024622752850881026586847549402454100351281641039009838255112355242507234723121960208659239708163911147289909717333102468993990919541768552125957467353845273141245394723641512369923541642360309130831575026155541148496179658808726408128963836742102014133407624898817779220529860324977909397424881433856965390122552326448880079783957840944413415490625360779058854741281830721782488048989476083423147988363639852802973397136271597533784748835724301272275497245515969895797708760929064104768951006932714397204624560255976718330949388133839643639802463598523222848050799320197764399514907420542138371201131399606932165857396279220673609427966088482345505979540105629315475372374991881839101387783258304999679939629135534313845426149929268883368597859253239385202850068240242427869214026279707138597408396646710123588486788328875270367391872910581571474957451686730982764154215698380213176378224675370298103005220075349137146598926875268810327608522319300454790446967729145696350427620170390955204421742167875155033177301926751770917083334058925576987215679200738495976751953001497217386809914465633543344465974695695231073719371307086815763489650854823482714154169847796222747701981092653190929676649779966828703614900055031898543295732812292971674208442511181322145879218833005346616695625700610865661102782943833249178799733969573982794849992499571366893388177170033239430856455557418049522148227904420660302026086450385237678055266706384735229089787701058427166736795838237497416322997886297529659581452519981553454342896277485915222169691281578762671571449142467446350931687694680992221350647647307527534748686809540257997298733803907169342463600643942778826083273630205248817746395989491932028998308470147249691900649655728805085670249638148887784961440456674757095263108227281396442786583605375064123309229246493101165464660292359857173362213728150226410640896988563660825395149952805634266955892893710733155571477643405416742254843544078681433208010070882693204703694998443214266601611455430819825334089246501192534809036946050584435008553329119127531391864399595266523823213368989542223156037086762916147390036405034500372660592052995199646216738904948933759468017011181730255606545175975489716457323927115126274361738516000271157577952060527438668453764895009866338268335382492205692716306999379962863382184305094854709448420706653695647030043770508691826248586576497843339910530032872186376907550260603582145795872284548120186599600712407887160630035935613874724954297200554656414290514841880050357405719627354917789222759660308823351753954875158096384865783427968952574657497117588314408560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2003742102289320208516020390514240920003136,17525982824085045970497349838447170,233350430457776687796888171,83492381299,83085918386070918423489461105858224759,3644649027684030510063299109512,65772123456620083472649261347157403913348205191820,126335219870831986577402896726210945781095883627582365423897226376125885016589885217088185,2466209908982101217058854052538,9220421119245622115292469123201756593450967826067097199360,28051878795694363452878394223570843701726150778799800529713323302767436545,1399400619286899416985043948126594523603715,85080734143402544896157597950016791300,1197918893598365509814800984952620371813125,1274142143788507153482184021761756233343756,1355804594613169355184461231125805026386704,253897152253200856861582389739869840145,164838876476189160498285034775504200467,10385851600766894692003453246677781,30506011848044368562140501685609238,259945322245334287285592855,30992789678531565876379096182629144,252571494337902819915676777259990655770,1782833153240794741476779762459,33650104057087244509980,116986263029307291246060154489382937377,257527470606111626542818082,2337507670653596726175056700197,3783299521305122723869572932391,8028927127924830967967317881310944128793715496,168829156730813002631898220388966605610,1285031179530145563503529406220635695883051,18256278296236598025810060658615087,168830130385575677731489053484997288754,2337507665930563710560560653108,84045845298562190862374791657851090087916928115511,25151356648452781277227803432657723,691536856150730477181341939651066033644362,2387033736033464457321937740629,769327162991922867630441527933514724880884630734644176,3774757877198231183867820337578310951468785880582156320219911171122133,575683852361638465401040094854253510020491636081611300448322453948606318543998488205946043426424302642175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1846809897778268193667152771527325988627021527063113156545496466839887325512224303446075218226631357866583403746269340443545521914386337458771176053854099452015328654510364978870298508208106121503705998630351583776113061592521096288309370679246219220444522745642563438480791795877291994378369983473999946572284886342202299105446119760384740884977637234753909333490023783622894563911943840809784875542305009278445850180438181204368849296871061126376560278684366426624176671854640026013914311141428417791341760905261664961621357285028579786019241933458417161976095144388400294051351564607798804202111444903694523128079607290496445243321882823221944909619943385707893866608666232771233533490644032269626731613866981148923758548088529086325505448330961141861755289650271865653770883490211416864717305319629236740935846319023842021842503006468490539774008787403422480914399627500790340524307801396379187593700131152667854924566424967969635251600745042791305636520927388852132277997240272225706457422195797929966636569807494558144343351667089952985714617412119656995895086159725472175491090808012206500881669649748735702703112260878204154173420340516273676858931051100789481856425826085278404560193069558851596881668403325551309273318843485062871549086798991970219688154416537046593481274092956271360047690297084610976011411869377300123331386333151425223109378344577530544329900977828887851055641396418330817018293613279934422513409829111783301900035175903428306003501460663030353795534322344462413900985540110669905895094757243802479837342824082528363731260915965705825240490038985158927118740577040203432244372429092834864512728910069871253963533235513696713029466014599183025372717684448007865481871404337808696495313131848556107777245002513669009263416000648831222524947560624956447777758680019432040766992251415791467475137234235348153482833384659161186809845590673348249416113707244340527646584617787178589920303619667414763166174343778687802838355802363619229632075363989826759039502053942157448213019797000310741736399319283750170134168075617044309482993270076993363945533457072553672672311952152385321497806062491046950362320104361663347266350194914386997744799182358565043885684871480762378463147172606713055041634498375540343018261579682322044784185925062100488363695472468906342764743265192805091267894953558254151803379232820695463502222697774120230681058465496817931836704247590078351295991900524276134784432462078420002833065931282510033152556623880584389442384590748601472989619370078252377823497967564020909877345112261815890113317654055996758542178797599317791063665884449772280411634276416495063088504628800700053926458245142974872385214166155094451507823109059556668793140105237551224086546971291322363922854072574127052199495472227210213179942437617446760829101410756544521084081247580014679111769436956622816947622741268763830487757697620883144141305218840123579191650209827074824216813810521681115689535120788223065604)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1260185640645902907242815131148271986925610843676156953,2079890907517178566846244923576044542469195,3724005336778040008703285568625,2248733440337309546491374829143192973845707,233349987609708149311546573,1399397957342224454182868805025983765292240,37635303532075701675219,170826325287335599131519859655590946004,170826325643862330445709378826538722517,170826325525020086674312872436222797014,170826325584441208560011125631380759767,227303882646116099047171288,308310325320560923475387610,305890112173789270858409179,308310767249662008489845980,301054999191141112865400029,153551437575069246501987550,461828407164722774384026847,374784861591768865961190624,19148862829526913703079404778431713,1257898213499882300444222694626,1257883702847082958498436785379,1257898212318317783456016442598,2931588309728621241824291497192,155537525889365819799548114152566957289,3070237586602492414321707230442,124297422654318818694173000981460690155,3644649025912980940604503008492,3723877190198438989235613902061,165503490523650002418703244376164410606,155534929661683002134037639124970251503,2228549596708515042955090207984,15416433952269241792575318232868081,10385792179652536075982462998848754,10304702164991035048625535794324724,30994017786378045936772819428779253,1355827191813645970227963049278296416724214,8276074915343749669611879468180727,10142413177600879592720896649569528,1355841817297328231272190839863339099235577,980081014338009246594919431254381796041978,85080896313541645765621162123046724859,84415795567515961472821514555293181180,244597424595864283266115636184684471549,84416120135587216452782504348130518270,2248712171553710565360928662068665895331071,1050908269402537828443061185261500811158784,137754380133644461339352569591962416345732710376705,150905709058991146362525255839478331828855159170306,2525696318617298680638604977413,153549960592523462425421063,1257898212762012445133373875465,10142324030199653918879105344382219,980081013688744358310837467717489658209549,1165251121922266321714640356100152312243470,65773238728022194910968008763648487260831592162576,2248670961509706489121953486469736703075602,1128485341415368852363993338862499864867303967491826964,139267020214362136433375153853796509653182202770616981715667591376021543538889902839244061,308307963849053923833586974,11107034378591972035460980489132627436391507231,1350399953906370825768202070433210062644513,408133343948075421289036705056668962804825112808727664453951038768,6302364048786218079017109299918515256378952235353760212340,37487819466751491220854,51629113476082521881790015399372863465209010260860874972243374,6302382016121972015804859966468927462183325130474460423603,310731571340764565978359220,1911606724244071301171686974902,3195140412400115721869586546070513957143935687184949675752545797842389,6302199409530066656415415640936287984491867668622003185119,8511539017685514076147558583852127648628373188628066922427393306690656616660202391700866243274239]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 901398430580898780389279217576787125049252437144809018241043075506307354098508390240027151654543108214821379888442273870430038417895722718970510109310405091053485411785701276649070660228933077084364294479404928724089069425208248947107467733217459572419650561507744933754577124393283854216584766309501305059091543922958991697340881952951185468621183194737037479787554382189994510992917835565086770278981191195053977352878071760030552490169695004527480793032718365317405342319471075988405281762767866710352070530812328123522980197074005106890411799342146781381739730697532549289961335619823578647156312660076531643679368327974807964362763217695844359980186710961137658533598262362071595129136701700829756819699522000338842714059809666530209133526413095561537020486035304412992538179230638510098250981548614193840186943226618047996549757922546939508755047979278593896710399117206958993842364971655162890932153108271312808415296412121361457178894639301516192482396930852273884417883089491659413929977204891406804428127827609530779531419956021803256843278168001274472993166399897816559968176801323100456920329769285315578658216050899963286466391811396826371134362929264710594525588687946462755976716544684173681174424797915309647635486162197186428032610073976378014557453571264285230439091299110762621215039938929831036835369485022679167544000120476465221523190641055391699727918474499236883151835864745121494968431447062785325631241763702677859672657547490817801560537164947791666999112686574935952752684077774756787995383688690315586452594895300523970757092475656599095395361550834818656685970735671361079261250712085589869557826904897873305435237338943076416982705044059883298054428342384713503481957120800331224952711028852390532701471583209929643841826680041679622323554719481816878276706633573435981897975716100501462791714152453942772850045307200194441874965292224838350738584138652504004948298631481952911678032615962693471705570133775535083328015945860837151587109304784560068757877128061684968797179826345513833813334141622738510774395896529761098793909581518490111989812880626635070017374044078285166224878428204405976634909831608640961452333835484545927384768501102064353231988165785762438338971184658243736483893014665994435956328810186828781514968671152088908092415139880432379452641157760353758600956539636742154466075446329139960255517276354177181359799608992924300185355320115493425060348042278739221009256127699720799079328215120647468599003727165872914013281714592677115021658672577892174508982351361071396316849252027112681504470541003658591761246299850286183602766196818680054778811848174670441623114706693160946946654623631575189343061376168253177662681878556621562920411846817398147479543851767347944981666756997584160906042029002349579266553881598637046794470370490828144972208700716294871554814324238263065062119686724079448657812102140680438780133922481772505205609757452205704601900132885972429855316547302559169205658834924234441584555049999136930535402933632545679400152616451446357619735379128318588905781785347750768748826879199356)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37488107697127642932765,16993864823983908972181235327724694644591044145,1911609144309572040646061499955,3464771153300158274301744299174554847119183633145062719248517054473793,220051064661196229483734595,220051065508013698260280900,307093723817714270242219589,2047307549851170875816844137228422386165319,422945697252696226266495093753214846915470810378699335203812943439,11329998279751711147729210120748866904872593011,1383072382911067301363555416281803103282811,3464771154707381532600531887542164898104788015571632756093748552279749,10884026937243897532069148304969246812118624071,1306805263329078457326110034751658066061139,1399400614905770187159019147882571576780629,2268149173217337386396398954367,93912542419041907088187776668494627130870630852480,32026826666780580816770,93912230208609127659463795168438810053809547126659,10705577402894659124512088974725938448550209417,37488107906035926083466,10705648194919258637560438864714861440235349912,162846651523735206438309422034574206279595650189829386182446098263121709967275,286549217611344895998044078,51629113311443631105776752413537706943413257050357230395336668,1425282884293298614883005881286861532070991865127483512892193890584099854915856126627021955265892958459918150899231754482367278032895]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 55056904345419123489676521075809692128129530475122448909356859059304489496717277130761686648675986479719854747966899945516292715440031639263547340912494865891350903640737601287270037517353833363553335218652992798365892671011465659412343169121366853344277269072043386856629312881323920358188358708692330035135122313671015861257572258234162488445153988940204977843123347144634449927275243755305939502333959205378641985823494710991603467454818172112794382588457956137009256242229772714305817578394992655914756144160402758542488223831075932360667354027123252848398520290435363214510164433901235139891497046738424381772556959332587172405276369886308121923431291108601306851051825419525752953610926910902145372574931664083960359830485926384993586464855714704395742637159376222936484832204389879948354962387512695330894310000096162477030696084288236751189416706340962355136347154276741970025931535956594392999012822922549973567666926167169286096072156900865251049773852048597450175739808083446395308651291508290484042759522702434742774552932567243266536007394754259384926199162105254715248757223203497148197621602014186890408180454640057497571238803075811964447572527955646842020958462464966374022436165964431571072904461349057064632109861527193386819545576091363360698629705365540935701089665028399750379323400436133956797918583677668240944731327602785813577354478788449761863925868094763669203817098570621909759489870783888937332824868803031268991068414975520087569325095274195344523066872480337961961933031662850257495580794923155155986380828661932155611100149151314771911864159735341477632573166299979564689895524483508673946053066131936510637249053582185940449597443786029207378244314848841017905876755840319930958421517439461781900929325551104517597475863146250558564811470688308661465122910198615121105179495969088766312908696935804240388270194467338038070293882624368211362263225204327605051852915666099099319197986651621748336352412495802448158990069025410071365768827527724052425542899960201189824103887756125879376595004277653624883314182696752279219495529629755526501629598608944262156279008280727712735376025146506128684979278079653725643385584046315067357204457101718553917166661504725002075254080046602472196771853328477322063112437892844724569086733565846928573854402317680020103706707630083650319137151099753482338347364635851321296508282977874246834176420612340286464729726888680186643784853989803793012842976758052111387568273380996732456217209096060087315914305307475182081820268368501443107265312776314620217612819859732212937330348363001159674503306673470937584198548398013119624737799879999710686392885045624818185784676206220578500500586571057721295741300949539776537380327968820419534263301639175995456713055827471775662128285019322940819716291475351510419006723966963513320981999182321232640775662551079142254455493888860204237685311182717)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37192960029470453770275,29856974723800339790458168640317476,29856974740725743986920746115442725,11330085366116885634357470549836258352477907030,65772614225492192036158816312672763367331555649624,2003702218634042034229354121795109291272281,3773396000990839734438347647090,85080896402679373814427116549086619783,2047307551474239027597076276749690472114312,20203062803226303089422235743168654,10705648194920556711776279578727990461875234995,286550102550648480237824187,2347397886880185222362035792060,29856974723800044444341829394278589,37488252056408374028480,307103760557867023808080073,37488252021224001939658,1399369378047869240425752499698267122706934,126291426936989628764777006968146012663,1399369378372407609589354601303664701876728,232516856118015883446493655650281211030394024076340170552985157741803390773759]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 66149930992312120998070831529339544586205524537117284340006029024814628016156177958103823102728866355348286376540449935225004348770402386615049841474238622435992351607794641067984467460927918968536884587477538319431821139481801031958170257771794197292726500132872761417116139124366288244767106047635035847413185031758803745931161413314317041927594178720006283359350814699944694970365896218955314281313007301000936208444899154927571160798279828175164397665624361932369957060423016178575173901612126207043478356306826783049832829805131880423309305716456926648627544781941184344638138161118823278603944099240207667147257780846075569175699072934929593544074301961535797216189783421972963185526623330678986715462284251484595952579437952086896033975525446323251524472237544997957674719970413318214929165728445377431201488062177501669272251645823191800095931070165324232825216051435582634088580393978845863459948359315183274304273752451362461484801867965198338821786523657952144190946430054436567477145230237588174794380606471958556584326820337285293793249976482134892427242993446817597901425420515170239799639432300169662638645146212952619226432310121765244638962640777470833738127180837228123503612107363022938033669468136892389865705246888411396620130282550028748184312341120355177316837222642097665261152366305602159600989517953911032549636663633452234207744556832187248144406200716000703493968075239510073111558469267411495818390093992097673736032149336476543795545713689461273091240841797797231587294632424885811778021711750751435689342415455983420212143983547277930027322189519580799989241205407085805910716738536873434778626574686956608093626964485194824036711736802970218098324497415776494559207324641945757063976069928373682647917328770840040157845971225366858336935358004075818736602399296862011977003352953571978212880225605875091953397344991276885141240364905107458447243297235745149991942714327155487724469904280204834130751462292415194870888974037220147043295758117049092330794347858290366881360414708733932117901253206999209121109672263542736903391287664292941946992977908737878048175381832075350734794630995007351409857245149431490822794377588653491024162784563739568135229903646237309818391148182609883674127783318310677443376354044918587169831668900037077549676851515694582513645544670806520561952977027584198090614836924076983269740126630194126562054258206159582579909500926658056837465271012843564359219586780429573940618721892598859966361186421130302764081515895625885983401087434138131026053200627749814768688279489979293029096731448824799868655638805230907618105034448844570799941500750359813657988842527917878069390968454484561595236729861054846291662660806693367083165863431063785800255754420739596419014595630611548421747277557885953696741367405328786643819475152268859799604965681434621351295422720257568168379779383773)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [149555918778703749344625641970375338517,2179007819572727036320462285358,18986355933257771953674485075946050,36602375751213432482442,8028883572447777348163918006918061929118509760,29856974740725743986942751649835713,696981374102704114470388257062384223169220,155536227834967902260249052611381701318,696982703330828668123036808334367241251528,295011108070930515604155129,85080409535711157093089782210996251388,10304672444757948457363901308775166,291384920349360462299769602,150911373867554620100909562257194798019431420799749,6081660746756212928100579213008013976699326732364640725770,37486918601672763353890,763338295549547299701820399448863815741672676449200963,299840464966760539350510414,297430878405763596591246201,79294939088497822131622029762707663376006730361731,20852228672025639421131499104775047,299846663072683562106497929,1285060426521840917223159052494453521689487,86239034614556544972368269259655990789195521731475,3723878398533872721526152506261,303474179122051077823409046,295011107998866309462502295,1911609144309572031849968479128,286547594045664829887884185,3424308195433043641746762568799785077928471778878642767758084240190373,19311151792740029461037665420946344,92815345738944634501277776021847078476503612566441,1306841820668726063553323938116390778186666,422945295886124789724569882908487764481488078436291565739658849211,1246916895979008880926706408432354413128640,308310325320560923475487681,90989450186435845987719397835000312893221753203652,85858069160845317020869357569637843715312414641104725089644446067507487354826846439351539677819120606,745380825645460569129475695053995735221885157926120420,1904773562079872356139956913423200807592789262158001869274955352136842792108731391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1501586982865558813810726455752876687705510521892420203077634887849854797895440647423873875436820372852067316000330859203587893489232140966837106350718662093588218395437986905403573573058700819691590022713050539820373985822701729253455755408292785887965199167177803497780506156649428211926997347047360200841553636818531704508800403604915679793351995004309598991547308338353128109796090556497887129203184044848348916594960435768393581547232702961624134981180102241161372992435215506882248994928322204230023044174648565194262488650575896020081599013856171010283626631005746446382458329055382014239729029606252575007434945054444649712834628164438914725843602666580964736791908634633113973375666417330344745006345274569539538983619566244359426110846541538111410810564924765970822618895436119660840467303574657832162376841798229836988661082588624392133739695169417019794368457784156781554213992046555522429324563149705476273460852815561485709265491752116859404461520130962018470772606018112854381567549694982888025999345368532409911002384712025369787711959005189670175228862086489395822136232613616895907537332034977737582840204902090066655563799187136653775657362199754020537643418258903772553721013933422848844819491624784543744732212759594551759098182038206772150755229529067640079077118874646458798744779642483575437964491734935996432268892667833965094602098124909693142589694256820140878194052476999418068499484837036832671435080096086025728824787134941477728923806465428185699090786694325155100478911963991213656373468354475177417878715983719815746920986419239132508612539921830064883571397530988370929400783881465523616051759868452881664356686077027006470321130291230543909821665780257005726125296955625242381239172098929655658796220242424119577457781532201286260899218931288897203000809311938437466312458911278361798864658292747348066933864231602449578936126178762658634866383003562947628343312458080512341874474775182260159605415825382284962346474484785951247254495051472387098740765598138269177860291076135282568551099744519851960898128225388952204572520071968515133167793139328198659565107364097952136339897835810832119135611612533722164192423617723077406732915253162562690211411207649058625839957890989114927352646376736091762885294133143697894584441150614343437312629470822084722542759921687842848621388448421014987893025195133530035381127028876668313262014065043010590528892976790378201703594052257538662920041976576028731942297039679673549667114052017929518123591925103026050762881963916835681241155564838340764626219703737240540342425275674690146112948620496407304432869815519365487931934897734790770659827106882038938774329318524067280675744303161041028268547066553504216348174373857053476809339614958322317666615000157000048674321218293595796560730473667597067505625502174377280702210471766563566800081812180858751642119982141735921705011735697886696927096518321452739622037048448682876869638670211271148546775010165584554869484732478807156943041237888138270223272013396977074698978299376633968206023244)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302376026890224928020563145773408934369740376620840660000,10385851615281973592885236000533539,154206675261193696308501428277889608753,90989450137422553834270954821220696315959426296890,168831428380554890646234972795497262191,5709671415985387253901048638176097357804874864,336095397918854265183120574,11107110618461406951252111665066303021599304895,11107099725436439614744069284488460418240097477,139218647145058385238069830888149735989216531950797,2545496100378284687272273652943,11463873511065373463664551407567462039195102450,6228762358285271203919090327221726855598339749497081048308,2297839181240535336194228268278,760343313542287065989384250525203404472385644885847287,1328614574428545062567481795832653203254523,11463938871868195332192809490286562283919912191,93912587238344256161323495344427518236490909494569,11463873511065373463675432035668504768958574023,34978215690567396077000,11329791356830734733852453841483261337099021769,4209285085732682627055917477322,3464767863899134277432445624431123258327820922354492983866907246079451,84416120086088964778787533428788538844,6106150744221464018261670961673376789079726765950142918110,575683305482240272824804005654194004561528518300420215927636730819438487835240725065111728326252084997631]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 23506299808749434792856386597329414013510246474383938859858153252736012264634544380837231102728154996922365020216441711561360604171821611143304247011286080493964615593852169752766486121168296092911004538737449300810069044012535279368613321716101067132082047004134110160594942434277938648137912911209445464174990814902625933992564590590296595840105462561379736373510035144847147076027339162382213457667625623377973646963985345049102923882129588262396165490958223999751984858145395690240792467175258870049662093970932769114230478337956203654617028286465821858483068860698905472792020418507137538630800311724004376286909797223619458945866045878948196030206470305229869746095806094986977568827870626738613967977435361649045506109740173687791095979946486425758986615321558981572269040124625297420072494493259098760881033814626327363215813588888703338915842218909666802752807741421689993378849089682096211555433337735691069036542930493535333355671106813873234947606362642823240024431282692659927207809447984549373138205086263922441234321773162455227801588533206698962451847254440478540780148535646214801646535404470080051731581579272884375251081133445615559499696650713136930718352635552320364790299853724675385353923741406707657201294032720066526666225980607390575589329325363909733620181074997939363346259650407957699144567001471129407092036991737715688692596110766627184866601525517871240303221974737810813795139118616501251795054396548317671168336388183649994843352709492839247635354513621298705281309603060155634688435208803510876186104599470660807483292663843751558381367039891115150653053471895215797055253009597187371336580040448360499162358701797346470473779686045425932768069518703181825823350237234846466388971016873049686372132328611395181643645377891434292810280772452700116665328097843938256140381127249790119780570525307848764658781532430203758858450351980219198161434105064449097321667804074132600842177050738902934371208424021553895279238828243276577020679808606279105286910353111084770201314095578853897452839689024261605083749990460779239572419856327444669642109549575062125408813819292886402035969598430930103281998210916044383738285956189136293005101341523065155056796246026563149418763708840866158114994166804897662019041388894283454360062811648523751841759328661509106437098228653869555712002125857060372954210701447670247891097425044613033727645030800553291775880264984077630314813276677833203745656436359077418491299164724451360365900319667175446203738613291452428478673962935966967637867451647411606589400295099560649732583775047729697699452582006472036610188938101997518885294397774399065617301471721511113585328511701413957540084265984126878433934645107282094244037775025599865546363837190399109404213406800540348075284834542483284962123475326504126159355276258576824530477070212354542416647153626936929735785908905015969185600049751053872241105241705260350095768353249933136569758865694183940846)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [85080734143396498348309954738367802952,1383067064701029768621327067719077337902680,2297893584083135722607916265128,696982703574227486887171208517129172659909,1383072382911087122918525247768974581182157,33797804220431612358363,1399408595628895292806360406923264173485789,8578361954807862486007453503286332404375884807925208781154975613679654055062154862167962880192257,299840464966725354978422530,162184396292547004707944552948542615307,10214906550054943382480309348584960171752173325,1399398621956222346638739185494074418933525,92815345869614392626933739157505221008811013844761,379621155166037741365800737,3070244840157410102094338928419,264781025523790604961165093,92815345738939316128961144894844752780942907158311,1140461618768244000989230022403691457320455747999084329,3464772789163013782141235714308736858218940653151629514582581233463089,11330085368774854392482895059872447069932990258,15416493386689754300513593473183543,168831428420178650098380066081845194552,92815345869614392627092194273312908295769492696890,3783299521305176819833069088571,249913362983767583667993578095941136193,2109692848188682590625582427971,308304569143664237196783428,2129514395926921918788456296262,6302367044866180271911421158120837572421780096382712557447,6302352064472524356670796850879284388158265529570547904424,75531581083020725463053420238749805973543958238673085480447917,3343402016309773899612662159769754525486436195279049698023198684753844,92815345913170536160899597166720484800995945754556,51628966344526650438146599411825596076379128432542929974112243,11107034359317841538419215531305777386929926137,760352448195145664721387667451809738791175819550666750,2139382853850607218195117027327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 90000468743504153349047671086296994583689929291644051990955262822134436399611200537052596142280543039360725303808536754190538528161201004598206303058781510689549188900615855733090395450758689903688656958327498035392876108865718305251958621963990098563299926815569727292031490669468919192068563998735243598013010155575016758507676541811541194141816443448125747440755470094645153111172069922943625442400606358113009724845444554522562603808638337303974848873690158283440322804681923793799423021804203632228571304161811141136662784431030958009247412256177172243453290994707049033175013612105097153165893208704767015054002242849515408560136859991669159039536442227248610497448097614340539874582089521329719046403466647672917905014187350410115681403877256394821193059706042056541831247539320069519582089984813634727389465998487650120374930049221247932976998890590825766808913266361659226040408560590376632970485350955116959900459127997654143220467531534818276911946407096203954847747359825698090473189967608510869893191461678361255407902740696208313160877324206958011482537207916524047250383298366914126882778454110232145753650059776436630422668427857153889121095408701260072856610570667541570263735936154155620748512181329052431331161015871141040755882868558331511892837673992657243071680215141982833082609667411227396424384785841038294417827798198104652475761452216589643062907272182996955587528724159238097134916042559482565454899559427620342502578580203446468850227687949682379443255265886065500780603203877327272425696665240149988336244574701132730663121648627506142737290515394149105355427403215854229802461243597336519495515098799312667886337750674861087066241925282568873585447773391208921639736711162401795084212276300795874640231841024587616755524752123855869285218532015934875948607734484085667327995076354898753315558663621066430786997219516215309591586949709387666959080217037451055784412194666342854971815945296831867648076321223879930364510678329919909632989739811272950741769569030809605561792220757835075972181926996219093613829828977887562803497716048016231879544878624634914169164024024372445783188727685588530404926884158769854778131517955557437608281150854649540042588257649771676991117097856780993557160100716140420601245921507054382316391757177539976683312948484710528002858523761838335856974466762227355477992054500316627401333486581278887023692946009947100338103471626343002102273585004210813416204733985729005112146122177624310324471432503100597013064390110687200453893835544812598918800143716811631711017356962335556315551645112960464057903581920404129922153441723006842972939558174387893795722378266895833302366609864248277540015613142335342247961851343233742899805584926607573861180201562119016889978920113870511402456583870366071023121189977081881752412820730953212099801804862098609633054228376283977384812231568754474827391412299715724498443254828875733917155139797756)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2139382855178826843498389614592,29856964820279730287453195519700994,28052054035348704366403416971247830685471061492830479655095873701410385957,15254075620891415865506705872924734,68698784565354902939272745015579827634050846306368,32321794410379967868993,422945697620587947909834861592627252674045582024850469647004872780,8609122224672898037175461527044530970868461674,340167645553395657045733378053573981188802322817104741639786228695863486197886,19554530847983388899611593412325562,93912364013080318843063986634981725724959835599196,90986684578211968922787924293128641190255910334814,224886768011721136313643361,139216506197295410277005617969200617221144828424546,25476489306214609420063260603232652,93910089277179042020996572945617582223355683451367,93910089277179042426644765018650990702300709171705,3464762926581993264737656252760686522412135549461381174089342269174271]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 825737611000201979055628530923941356139168106077850337617395160179748946204893372117786788573763194365185882174578051762732900788956176550303570210284247049267401255417909279105963106132828341461832260072215721310496659607215446777018779482713788108012733198575357388231101261188679667350505046634921313095940851849927091966819458463871267385280917447922066372793493903574697192635915655809945410359583266798023186502590353073087245964134793960848836202008242140156415865754275118418730828794712907014640637938731137114378827808637071377581756874827575452570865793213164903481605616171013932494759762247041827671421329016156376553168961655900536008583986995198485578440439780639622787539635640851419596930556565425849937570797205645106894551489714286405630357979513242012789668519942159865165316043898880539409370701729285013439456054231303693891754144901571204443669940790598809413804611474334865294131547792661656026005689452593424907146079063251495962693322213509328781511583459629137644328806539035574171790257871729069018125822224885184268081665655056980230865961525417730195635542209847818236639538491353988247613364621517639888401377167055444478581596461909599563153226779973593370389799025422291222868534544273452065680275554042840230671075911430654728702263327725619278197329882779188230169886393170065620179783283092761295836391859901681522984040590931398671469548452754887050022474266746668209214651390827589765470574850699861180573294971915895864638763345407340227513722200358117701888742440702445696659214361463212960489262546905598704749989832911797538153687221051360558308036347655095729640798485971524532786492884867415693482206234227149805036662430951339051376881446237613376685979827630080177946608760949164020181461262275762414863643247453816186910048487731343562821628874710381959357454468437876329153843847825987870125401656120191771173913182858011275354322880530584858341565612186040123740479699712567099772307382353147359378321916427479710483857484250602716630365368313218771437293859853690270644375803905285295937451189416571131626400659390040144833191170820598102911677055587295632877173577259329467192529736253642661317513809181700835712439617771952555912134822754338598540774380319438723282484613785292235376140504028594568044990986018720707895499910523149087881337624617668422382617797113428155032285957982665666188455166300720452540090995923342150105749386838804162013523301389510683173758063999701956288350550447884641689726855731580311162258631365003634400772294048193710032785060000918119665183222478828338828646085770442778997845117505088542884480310372458932773270120005684393894576763277353046677090917736050093950999078478681175428729855294527636662563391804613690548395172742251554956057912535799399120629203471333643925533647840508453907724571874513132164645127380012864)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10304702155318891306556471733891604,1911605516941655248017153765931,229723357652880235920863806,1911601888835922722440712467027,168831428420176232246686773836221166177,1911609144309572045044108014178,307102579173612771977343593,1257898212318335824243342094954,1881894954818214500703236731500,11329998275099413162486840121254017125676888694,2416739461273719729719708136055,92448364659618743637133226191863507227056356864634,3666848958847235217732023874413960951862928639337375431318643669152383,85080896402679372190807408674972676740,29856974723800339592255804840260229,696982703330749425451641064552421783810714,3783299521305122776650426036892,504140809752272922462728861,473909547334149812540027550,28383405307591196530842433561447915210129510918219902776392859081879728892,769333374373848855530498992358561911141198135150916355,22342597016063682804348224597669864175260771690242266428523284672087396393017459323661,2505877189469289026188574601998,84415795587342339896392486255364322146,1257893376615039324939317621616,20852228672025639168925495081972597,28041933645486076703607,270830672514492581113639804,17850372625933577273983861078012797,6302322136938388974942859257154135790257079607416600540031,229723504938567261046944641,85080409535713575534448358878604604291,1050918240316515873678645205935852460061655,6302385010740923236764627618432395044609901162428919886837,232516856225783261084327257912991661220280265507935659665707631773827362075647]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 980365420667560600904799379056413265190245235393397356430097334929191559819116421762037132141670778179083774226364735673585638015956842183869596783288733271523611243099603822013416084327759144985344731568274976910970940798757050694603036192074774101956470431141475209072527041973081099723964935130030751783742293685738052816140252474002005588156696876821896749860507399306721520182688871719230369339374184584296681450166840590769210853841265078034736382613638958571026204550628039655976517738961828164281726738645278878222763266069312304318174259250704924265563489847459658576699413247465586409728476771973438341893462852132736452569972647033818336211240909092558568158442666015309375491321463283507297365067942177044018634276334440919859526710317769877774334036459662241003415995806478942486492661018577268246442946845633510692246513978695452810049457034951041664424819573604796512493848886546349823206991005663900853289925365737745431353475510149298292583685622511235795267212815036442524983537797929643210483886777642334271127608816144562636134521370478386755109896845012785328422115507310862264346793134125522331478358603137550861460459821265381479302192223348150233645064727756301216281400242879477945485985926213644229873727282803205064084514979726438830715251250136348562070485243633845419392409535279807227605797599098085939187998931292865066101531678235296452625606557846493379228853498978429445206791078327614865503835460755149870586234127499742784128675365284611693544049690332040430252519589963684295700899023100016501209255690683074984723879057230178085985691300046491944157267473221511501035940801226095541095998258478589069270577937370907164377844012082372904529710437318449021312404842453409324958552119033189966621988783386666156976186907387982548484615013470373927540439105310465015374105830646890864467884688010300830526743664575268615302748312669979262835765335453285006468169678905079580673023119446194072443235656234345101675232778628299670824643021084853102715039997544048506156253533549161904331850669403085402039997059085235611866972550078530736122695715285028201816706011179555493511545031349939253115474590773238921097568165094894572761033765490752219327834202566826289766536506652805704552978593192973869299943778078831190410866412433643474554434285248377083807109648664259183427580179887427321719684443605157550086797848566954184607752494542836610825303100817946214651459590183288485551696815386556084278256910141222806176288725599840906216130482089272559368509859095180810506997679998480347374543286417598101102047209059014754052924248049980289960831909513838593199213372155424146048173147299665231957850285681196662118372309914069749519493229603069463668007942917270012532051465550113579492403819887904354440709933104512178560828986035008641223663406338838694511986872798500950211113457350141946184000522733447296697319272419977912659967834376287283492304861028662610753056568772036636160112137234699242273573420270205)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [31288920815652421907548,282920078843211562522129582,82964478734282826134025963322584074777313539862895995702097078,4558181610442863811,1399369378047869235590049221301321195762959,85080409535702692103018822832827577618,25475964284228668315058909844976915,76738991254134389039796247067680256345210323833075318873896221,980096967102476984972884141669454303409438,301058836564314606005335327,1383075701681185936146730290513334706517282,618745872797694355459564095519715109581135390416731932228891915556,2179031998826989091852338902309,304685909206980292867929454,168832077992073646072199106100001912213,11463955210071184835696294670713929508765218262,3723878398533872699523302995415,291386101481424110512387546,11463971551600165015452036150117928595321435611,3763492480676610742041685407196,155536958031422984704017810003299284453,418005567921200937044291969567804315064227464027451508873796138475,1782844032835247466995173176812,127827493529717285241247222585361981903536531918768523364852360871527379857221094181615103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2808098927779248195939600220007172503912396870113746365589888286504532015785191685580601915436501185822634264550730418348449085041653876261924165584426842544852783836967736181467829665067971730810227050595287978844733808726299226338736042872160277637160979278604399310387583022656074864590508766842711973025997537917992052275841318456335237617905891017463135847592423106239824539087273944968926303205765236660866794423967858029104339438774655458323014372207729443586300930971941789969954509982210819696803671843450649261745521717479748654231135777501316148443290387116874922898796311451863140970796353373735051863485419073779149859659821919469460012501073279826724018208238233308769133546217444406944832044908463973213235360867139076612847679786928758227284370090406085292337515259375168470904586098707162885200972673996472633310465436842125945179644859597513702127182873739514424316702703246714456753436826652955981364093557952307456991204773816566079093441687092899164967447570996463440075395358755105848916521786590120895927986865133848517853440722972568368535778023878313592989193284011987200386645129559209966519143688262996884049077651528343881902946248230226688336484313789294931951564544812640056481860561748430598840134099771368028212254899011652050175367219481331806422931344058126795931128852188322330652230044939194948370959915591102692423191052973141233081465696235229401460206824708294633527278999164598644793675099244753557857380668572753999780643998161409307226217012343841922127425421641297440523295518073075730302558952761918226347115430183204669290769560623001596863798220723197152199292013070635513463817463135076065569506270596042162111015823883944158662067619868750543267470592430073638497019862425550621642663824193137461971272399565364848725539505663046612530932728896813834937936355859988190514392046460815406700667633913600526868009882934838015802846859414336719927768457658184324456732747910428853030555177433571710664220471178030238269208593835106274260702995816927715231794191617621181265861629706370383030129088039910132407269229297091063204595747136100541850842130068425333877701176874092605434255640956632610697590851641220157739966932478301438328509171595272324570788629480987911698275426387765951040888652844291987891008541753578128359761421512247041789749608739382194562864433752380944707763474575300514244224462890448251606520605697727902771852492891439181210365458119368462662838155690047130284818766831835400466735634085301156582306991628569563474400745256170926915526334133718399060329546812756302898730039032570924538758728951054554559897721834842385294999255044930775782807100719298155161323359306484103290890036584668900390990018520035072855204262411523822855446301495848926543484572967552360667971274783392751546884083193756938520676755185099256432655321640428473808798596263138871397431219709156752269834446177970440208606435232401370720)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1399408591166190733507785964108597830268658,3723877189607710771740029990760,696978714916476474259669130095219375126377,302259497341767516307961718,170821457281234036071837866817645623160,10304702164991035066639934303811449,2377115707429276911180678051706,10304702164989264179208858186856315,276877220794718876200482685,3723878398533818643129607960447,5709671415984738177134914958935709228513507205,29856974723799454148540266781783945,2179001770811017834515887470474,1110807937543766909630126443042442575493003,85080896313541645766305691673683801997,2466271569954772120498770589582,1822467786679834455706182006675,4995971333752116876911113419877538653989451668,286549955481107835790178197,295009337021345648611604374,211586961295182409473636247,265991427100954325498574744,227305653569562776970377113,3109856503562993133414639056795,85080896402675740247755807804422829981,30830530399284500837738257286870943,30992789678531565876401078630070176,143573987109859426045422723119135864739,23204007592447390921342438517290917,10142403264401188930617701942736806,1238086335986473258133654648744,2060165573882382726713707870121,31584104822205691115434,18824057038719933631408865756592043,11330085404003940154619142927270072505958283180,18256298122621367925345027650795438,287759176754980183470487471,2179031998089119331102979897268,696982703330798934589404045295049274865590,84415957876310391371615899266912565177,10385792145795528748373012304934842,295012731618624758158047163,162184315222357522151094942667947784125,980096968238460293504823761090625345632191,2060145019929785963570591348672,18199477118432773241790793002663655277114046402,2060165572996939028769177810883,3070159005391055660314035697604,167502525477800362327216089487285270470,2337507670653596796545680422857,3723869934872201469844639758282,85080734143383199721572292067951687627,2416735833167969238120587769805,85080409565408413800796561580231374800,85080896432389934757276243146665605073,85080734083981415483359071761817647058,1916589932702281787580811472658743474042835,170826325525020086674312837223664728020,10304702164991034832428563350665178,170826325168486101805205630277668714459,170821457281234037547613430334633949149,170821457281234037547613430334633949151,1911606726310358865399400904672,20852228672025639168925520851777506,3793161928547610526921207003107,20852228672025639168925493739534308,228514579479236175826663397,8386098439133898490889738121914856980778465256,1238086335986851560501816899562,170826325594344728874294132618015684587,286549217377157682893830124,19148456745298885701237088378566637,19148456745298885701184311820433390,19067346923597937636195989017999343,15254154868398661885188400215373808,19148456745298885593097920763541489,217631442927400348351379442,34535439787401395222515,275661653156333624854231028,34535655960183509006325,30107680711777067644918,217631590501355115576178679,276870578975884460879656952,276870579048012423661762553,291386101679582481231525882,291379607542956411434973179,217632771273133012221835260,291377689027525152066648061,233349249685956980983085054,284125167181539904188725247]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 460415233632399581485243417175345767986990396466035446730573432919232000145718495133746133519292140127663448610064530884112800668219960311741085011155082319085802217805061701717358749630897335266519511402796004894238542142248354778463278069514983968936979738588825120679767879660787285089471995813588574282523427143704110122616071379343138774964057429623387059313485899431447209373295753061571690891650692879260971796071706126969689120894997712750021963717923977376670474014962019743142234172826842898626473560092235062070341945593677588796421131392881027856602656775168058996987597788488671224366244233752547878543409405704969123281129155589503240358503683394340691943125659137084750459664323102853310901721261621294323016565050716674835919335675668659365531175689481914745065224062184735998390391245441526245769903130060503935380812415823299506131160330018316975731035877168951836923073137455350969758989716050949702640743478276805240306186569148827619553078629300494854955949988181541726063873978429802180292947494986450050954037264510710492076061964212408851011742690005532231975416304498305052954925819231545977315177522579035403832182454235942410754664267210210991193903807313052774907275966161458902238753101474071807980399606818514211397174607692338453648559340177223089338351460697508405088481875878021382102759805866264130859314885701354026693868004579401053793374822200156395854558902218362121462776424404612998642302296229852593901915042743201008021131153463028638485482294038980262525854634845767149723582488658051480436400356805758658299554876671260194396603851697098359561012307300416013672393738610307232507612229313440449318358735373774954787069727024002928834933101654246337552958185149660511648196516268688291953489690780381734985612684555002912650981586230495589822656506345313555909827963167723267209701205383886508505758509017282065471148150524818091875048253380413905211890437789560166937136482468626389465113779363430734924202013741326697679355300665902212445949471865593946383693712411312788983915993721190853035019297589360506966765586102271543745968114766544073213887790552837895699531205290148724672875174622813570478621705464008022188784934482990222296047034292298785436089073495401677543193785966564549836875579560506878603228490100891462744232811124356176196838679880001011359364652857625816723107582708145569270159225135983024407156662347648910507982915240790616413869552726328737031449374833472316310205321047252117105839980967157365868374370677987299023315165789420836791478283090827312731147346903432653358660878204192003608246736456682305359586253691386261579574495506537519266448443590508189495654406759760503025853600409265454445038882566923351929541414288165018931676004790460133449513986236437338506732407483226382490599278172677026653709027661428180805009622030813658985980457111334363680451680307048272766875523662499844529584068922334146533915663021334384609525174940205398192713223608554582810700459076915265449064079964971356571610092055227995109590484068911401146701618119976945317491309268083306515809579127784209681112454753689498982368936458157797120912526589743416109443382617015581420233476823132)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [233349249686022951680751616,291386101247236917003958273,291386101787668872288417794,286550103253218785179875331,233350577905599871878313989,233350578031751238979565574,233349249686009757541218311,247856359161035764796897288,217629819181512504533989385,226095694732297583520528394,226095694660222397296556043,217631885649211916417382412,217632476053157044691548173,284124134073799783906424846,217629819253587690757961743,217628048294081428417034256,217631590501289144878512145,276870578975950431577323538,284124134001724597682452499,124962604629010867034767789058711500820,155537525879462299632839024518085621782,475134411356838901529589787,470298708078380384830765084,494477224470672968324888605,479970114635297418228414494,160191121938924140223075022174888015903,14605008799386251646016744599205920,19148506271363528239632839819540514,19310765548192741602976039318206499,18256199098300180730878968584353829,124297422703830375193714211453213751334,152214293690152768055455017039826401319,19067327115347350196747260145317929,152213238955327312640502758709040396330,217630999034364760025217067,160191121948836124641733104437915170860,146230333691189799949548614308486068269,15254154867189588473606782854772783,160191121948827660684932043352036489266,156864157657488471516834352740890458163,1361289658724949386544402056406696822454326,119639119877353050294051464213141010487,124297422624596168050333799509426321464,2347411190672137348433476728889,19148862829526913342747432380151866,233350577905599871878314043,156867970829726957134076807424268187708,10705577402893604399579272361034535513915537469,233350577905382168576014398,19148506262898685994788046161459263,217631590501317732180834368,156867484368849014840744787823725787201,2347397886879320513623946049602,156867484051896469641344344328079030340,86239034614556544972368269259655918724974080604229,19554510991376801657243385944488007,18986355933257771773517277655611464,15253956775020424180203468629653577,15416493386689754300491601089574987,167502525477800362327216087286110664780,19148506262899571438503584219936846,119639607180137822701957342467982637138,119638795556880679665791541238651041877,1128485341147689125267212308504581066238884052691040342,119639120253723091192041192567600134231,9318111703201818168067324189628110344495778981382804322392,493268299551892628330657881,479970115536131707408889946,470298708979214674011240539,493268299623959019535349854,478761189788583469438875743,470298709051281065215932513,475134412329739581914757218,119640662023906837129871710303372851299,14604384796597057030252070629947492,8028927125931232303784064973176319791729883238,14604384811106233513545798992410727,119640661905051292370212030625057519720,16815741977324617689311405104915710213842843754,3882397587704823139659402229867,119640661944673836107468955099709126764,980097632527682109337302000930388875720814,119638795695526335664981796457906747505,119638795388517205922207488284266117234,119640337346864204264618314692827428980,119639607239563780586081959359192447093,54640307409275102879584191357810505509883498188499552324597881,119639688319679757180272311075300063354,9342631631490296975021154549960171138949990588566303717520,34156746505225290970786595963877523,6302199409530066580190833869910585109103856771758311127194,2416744296976998177245586831516,119638795794606275704866649553433802909,119639120313164770425167710380952008862,10142403264401188930626498035759267,424359527833858765372405924,119638795695550515804903773300941994152,3922011667781435754128893982890,3109834742898240070094595471532,10385851581423638838244436716861617,249915471938316951766028972818628393140,10385851581424081560124197320833205,65773238728032829708301782179940520295789998422220,9817805476541227246130353054202062,187015879598211909539918278918666455428504878791150778931891196943622289501660075403032786,10304583307029900516083011270195412,119638795358799391276956813104376854742,305893359197104800443906263,119639607219756739662440036171584518361,14604166873204763119584861806016732,85080896432399606900838214405924567264,245252951054120384636087392799660194018,2228561688032782552100571363555,20852228672025639168925520851777764,76740609725069987564516071584135922969889386849534794603641066,30992789678531565426005931521194219,160188606930036808615903450410161420524,3783299521305050683868794796269,10616189292540816438623717857078305469763303662,3070215825937757376390993590512,20852228672025639168925520851777777,278084522940494466478913778,278084522940494462720817395,278084522940494470773881076,278084522940494463794559221,33945864616759575329014,36750202129710532737272,15659803053217254806174237684283641,265992165457110434102786298,454573966659204268369426683,20852228672025639168925520851777788,276876482852898336198146301,276876482906941517497284862,301058836402119036642310399,14604573003382746444489550315600128,3644649025913052998198540941569,3763492480381408760679576811778,10304672444756324963756817030625539,1018244486221870968311880355332574026283269,6302199409530066667304451382604397688513471830517767354630,11330085398019168889009188426826800930009790727,9391671488797470069902196754361791718867345130116388272392,156867727846904408840717657774124087562,153552027870888401300797707,17688390648882384767260470441294093,29856974740725743986933940524136719,3783298311641271234289026447632,980097631878783671861605516290751863601425,305890112173789270858578194,1377619888780327749115762161656513815001365,4248752881947676631532667877654,23204037341696174039784774274169112,301058541290275639657806106,691536856231860154286297341609638661765404,2080014540567569833150925644613477519571231,165506330457177641579229992759609932068,15254214270175963456093280316832039,137389182874357719357061706710151667140057963477289,10304662544862787635142154567596331,3070159005391055660314035796268,14929656102436279525083733486221615,15659902100510393702523061929392433,119638795695550515804795651717458966835,2476144861367694263810945628468,1137464807519753190356228735457623057146392811688573241,3801447146244127035,3783299521305122719464814524733,991021893379185631311302390158911076972865,11463960623351305223908773686141559365059459457,1257883702847082989287178287499,305895129976414305964145038,70713611492471258672787813042030688844563392831740135754840484,528288464684333615200161979637656577960887987869154501397183317682509912818128432222224888680132868010077831765670399]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4534374919270796358584326788484812359225092689600807737954246497425341486571864811258172426934390096780604523540776467997374263448847208193138177272090033056324747122648644380028193734431068805914631299456443438601984653778376784837333722523607882895436449316101513368181126225751217668861827756043215596222420990240304660522907811091046687982368832380678314105783402060270167349566972077459201867371854159749425896879306413703333734712683238792487273374063922338789373846366703624247510335550768703266580652487970269681381180232408209062229176171297729908809130113854352850452085672774787953015512274439639462855921151850950293852450916623139717616061007014107715758460665576453786538407194335423001443422831591460792457656580599480288951263794064415367527522100330366260585286348664293631424899588024088120212725470312647337376275765601017732665083051334251211404064309430585867846745186507854610970819107501398461937619429348060853040283205525864141520676866102297300530236998576503238983212973579561186693502234850953019275264849186947866693818265573434217558265576943530214155011039753954264664305075010769104726470717737920953012946859920727450387762258296159315877667813480199109433232791713960669857260794992948703131556418034252404811913538752018211907728272185806991312903295056497092097301056199151830116999639891957164228148005906987299472071334447533251450762518013366503953089875421530564042861645921091788586544273405767478608820920138272941392212123504683968757066230710480587131707307993789812026537632927298179632243546390569674081882458275561910037040334979569878865614890756129324356645554277406293640937682391974472756016088880397275674824789715484549002876767172940826719161084097742949319954182791247136004539980126402459193661810356727431421745562843151555014395804600966419057107136737747058151040240648117707704444039715203747610986967863804373535708636873257955327019228710260618219802993400935254776024322914524337605221229359602144868832912672550264812426614413389896453581084675394436674127597494014857071179988152267468283910386083079045163084991890943728152088447580914263771686193821966084510620503389608677020475663500525099700279280228326333723536421692787970993096463626533454915049691831787743301127817786387067211755787939161227691209626718868142107540566050695413607109405109086248564031824989353935472376102813321281789153016587990876577836852157893784302481782329002364874347988531448772223847840237031880799601745457977657755784559022693824539196663441067646284304073509885197440237809620221456514153636482022050448653898920920266145791817448351848672744086604026095943894229029533836003286429254337928171528645020261350831529644409171547332970359676690996761254860935423913715903637516306709300941840097795784376046222975890936832512997456176580489167529853993609234911971064579916406457353742841493845376056810791736987971581218867006594162155480116960033159213506737901993275627226424215688840282368715235892976006056285190546751237250426512414368424438705838775844517078972596469035782269987952828703672480156721007984604530707703069482124459399672791349048624846628337476345351759364513355813178788658479073642252897174934750571245895810586978492699539015529373015728953417847315521911919707756109258916746210462289560741864109302471235078964630989138139497801554988907229711060096332241619053662400870921770130591044569918242383255880258291031265666337547744622591643727533745303878559315225727156901190343563422800167118493157433526421769921385711041383585871103323350513609315872903867265399472209442094486454978094139927605770468570752694355646)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170826325168480056880545188845329038079,814204028386931388504388329402820298062649266901629700,11463960623351629762297284824696188832130350057,6302379022966618762115682430567759973663646815150870084597,12549970998862645771960715400843239037925753843789806855306579672640257081353110217462047535250431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5728081239021886668743192439906153225766738879290831216412354952025336841341282339399779106458756185685649751137006327713863593003077824663302112912911783751637729039876728773270940122575633984043800500863000637239203918508181817958117737034839170828148391671951591789161398235619374792587058975207803541791856999481370461043147967593483546562555512224834487668925464397655018989373830158510378731262262875676800486021035593760992316891560026522835951689387140156906017728043967397353355188057973039671030534455063944104213324518312960758557571445635284935680369396571178384327201254122610080491597221325889782633672927258303125004684570914612267269667668576031606046476450876523907958241900754171895373491224462002010926481132647510449328842669628906177038587601319745181304314985462936480315798036850619573598493945229160471539316433162057665069816088591797044528757491289850682294437184748989917135364446574166783181781517228591866095008609631947648501943683156193954045295633152295965372057884883599268710268272455079639554238731876605953621548255034233276847839025153890305104854272159992038061765055381133945666758566089910246019142917962821832639912395052409219698585165495273973759136993934251446829129577846382476593039684461204412264139440501223572419247559694083063739809695594487300649046680534468477761978542772329273576368371881880874239565218305853534554519076804355991250455626173670678772820257790553920747915744274160138722890631992576658018965076687859816844619898757984582438792289017864997399732608620184840169960596195098741961705288329100829451247585481376759349948998326532563409188985964248513810559409291636086344542954027461593499637131225743831504082290603349200151506738841074059413051547306409388625115036168104747336067272393284947870277797413625412071561163635865903504984165898018540397067650671517195705231424674785867533230632893599114895204125295821266369800516962829022483781320127457226612552494611719347931873639887916118692254799684397207441553429806074739261519891933001995837346661399540582944150474143865917412934807461947485790175986359325077325835876484100670886820812842916190429763025692680454139674303853977857226827837374701744623026372292548719565339795046134062769345305720709019317870810573586776997685989315841920912091974298167762061245829859424906035345102237818708496465478916309441757849275650596004956498561030845803838203566633151671091614488051489981597317515096896581346949857608848130416501858071731587093014526795527743810031902267291930835158259032574353312160353023218602926740648759725519981775183152357765225852264845247131413194384853726101330001657453651937732228171913390553663902098920419090815278762982486777146718692406866508124955807324683956426465696207661720553799567268)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20852822896542975693425926372736508,2545510607488156212576405569022,19229744848501591962719860396015103]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 38091069196034639496548821192962150478666771170303348109302370457125108511546075453345488464616171755947740779511711656581417007096881486366859882555012645231339992354396675036335375917319647220526640596091603333989071994169748939258957514704394538166262045853061543619165491675747073206549771024096201870807382276792061573369586229759088177627833732383617096143377126310401666940171057793671644473315856052227327510117155886394589969406118968251649639116056054104592185077152728827577173606191793637341539496883305327478312127187475444797405547928107094833631782049671139449789201168093221861976367259314948049290772224996679048417410269536815044599080321107671192793579013802438442251083072159868480320221531266583386313754685642055091747961506356030783587814173254201315139143676595433065686921669142190939395449928138678553464444780977966381310778870536717683617493589826897893464716937482064817543723486744571425957041801126845275067144062109459549556267668270897128476072890840122666126438418249381368679442484240547932704157219788158075591318742956047150326471809421485443532074119004618546871921585939802708604141473990044821321314561317701201764803431649535754823369059993890602888892799221605642453961641383982428915760410465246238221952120446324803706446073930188830974075501924327322585709294776073495812329876105891134266787381107301525152490613548073465859369352233050355060764289785244199328375594275727754114196716692385328702002822419298117536850973512327140861075254535206052549031858122957191739407139176361993897300406526872327072683452737996435451890119548451415478406614087155960012284579602546893596083254270798970828634268693302866093319418565548050702109998576631207864745980729408500195984345932617725188677901068050421304733019814615219968821043591176842138439569936548502746542758808094166044759010977992095016150044029442153309981990182962947446620865726724104991489769536663347840170104740035457842145408365051609822103544276905483927512935950639183770780065487459229316180438409223345553002935889279961259659780754924597051379868511416235579068743555781518864693348880492436537265893740092481859658144978357682189775202946623355462134842755946749239177742406632147875726907783541752623672678160006361263111383550533495375897194978549888576997851394543653330317231465763898015542818482471701834955897989265732849100655446525952495767146880478338029740065068490336550105131884893793165132996244507565325155070359827774338129298461834787866967798007964520918301447587375781728234136546368754051824257081029950629112850594292506898643413464727561643298943175220514713780433200503457926612906686414473831396171264662864837020506159998126198733926420069560268567461978892364368490717794872259581183440)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11151663085597591221784665158589452496246816258,1361286997753582499129568034490274111176195,2545510607488156212576405569029,6302385006354321994832230773417852008750390189340172631585,2109667457499627529466780728866,980083673118499563045053821504796542254636,170821457281234038433237294256907501455,33945864616759575330706,36750364191114240081812,93912810349249392495733117604904405534482548539285,2990990087325772395229620813719,272040779574428810957799322,2327553369551175101845729853339,345601694870476463361111932314183365027740902419912722459463162152418754215845,3464670765670674776399640692510090430441733585152519690467947244732363,252573928583581989430317104130395094990,34536232493508411932623,8028823669454862318083260469774322705457397713,980083674092302857973423548040639816548306,1862087911828140880508190343123,160191040819189246078250347563031347156,1782829525725466134618861617109,291386101481424097627226071,32912270382318639202264,2317690958323325834957080379353,10527225905097234493697298493610341610898767835,2317700629729882789380047388636,333675923362465486624964574,124962036681921838163769823850197827551,3109815400085126236027799715808,301056475002731206907936738,1125492186106738436972806161971925226690401043102711780,146230739418634214013505637039492972517,2387030109404047951379375472614,14604384796597057084334857435365352,276875449727126210991505385,20203577839480695091520815553462250,769311451626292330367281538085480292930135274422681580,93911516584764104069847658457074211956845832716273,15165187380162533725189022399196448403921453042,84416120145490741490026515558602424307,93910089277179041209680345487015323901296997842935,246078068802300436327352443473604876681840381501131165996844619314468426629119]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 53649485661593080988802742961420912754571025271128201929410574658601212147049729376109931392938036884738928987685983874777055074055305377464556084590010881619540911472449440488878046375521044340001674816884913167377638653151226528238920355475993832170924689315560056992085916678957673875788693189470078290287174256854883730607407276228721125347903096088962298868613008093626132269803113974384627560479663072179830839191412591981960159108847296128471686450350030172761756981297133600853366335686813569854174294095469892002944038024706189363900210852021327751984378792285081591713533668367538333993921880054318877826136184220024982993299892895142651383133138766696067345676160554275162074807684519551034382507191358963859181536610461102681915166012987975035304832652022689866088250850763781425885747852456429281257866831018588982067281569769610035737620987764379955280719901013091838309162902717240132894875435146364896019041501654737630337876458637366975244785938747000541076367834599106351991754313004249371256587951249245524488293523640053925508642657237871883334544292164113143212639166200888959688690984702122961741123583027527570444120077368670926441592650840898189760720611035722526999331910382978249604371233327932724355236493056404286523590326602161458215755120941667151837003812945082632776131506717438585467497491287178591856233862523318111611922380944683044653367446423575920574077392814925189331715555891605756956837343229994882570424218721514361566303589574803071142746484819385331424551558750212875776576036961430230305380610370504570505017367922032490646413567387455929476942589141608855707203199991775484850546060034037705802304865121515298899259488252493626090691821127006738840145590639196068399006635593548018093419808163106793641886562840751847273060773809524795354920742542657109646800145452155788391264979317012624115754514143091268578471538261479463126512652767534003064643910033711174099662716216106405088377299251782519236908906823116031746518141896201977415328453324080059232137089074491521299426259599247098963877550125117226019243455481006437496106272424926547871078018179225173822014911573350965208875272511707350137930246681720013737262305414596240090340316542600877505197550882510553446359762813825991163822239347938969026753622170147802157759879130875911188776526109998992317357031461265165781106476159686045931211662560732968122355723889663403691237628473044302311310977907939343088987085431930311626260199091929717722138970431205117218902329988837665514811543753394833887154620445159366710533067795729416960100363962529579008218560083331103292554721373174863573918637951244956357142510328517047864098934701810575334010781040415696703154391925226433130274524521348706838466502408079617009055805265737978997092630252751857417500231515180023781105269933108014182755907253719225510369866688507616286485258149789473586248098365715029277922853769840060138409)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [696982703330749430288230435271213846020125,85080896402675740247773828800002211872,11463633944968144678916057798707925280920059941,119638795794606275704812615153998118964,3783299521304600310704133357631,980096302082791285152174195496306068832321,24502240263407307255064125641113666,255111833098654743228497989,31141382964436661780551,270825949229275392853557337,302259497341767511475601501,282921849910733841001758819,33507709397909322960942432741179493,85080734143383199721572292067683254374,8341458827141477307148706572907353084700016743,1399406599271615392052491995259055976759401,1252388665782233568778472269795966305583222,257527765808051205059526776,152212022010759557496736135776440828032,2832481768008691151386056278147,276876482798848541182443654,217630557339549835571380359,166168915966501174162496365469445275796,165506167910669706818216216670510923925,1159804610209438575586468366589166977466520,4413970325794575214606567472891687606052656122037155971238,8028878129923586278207476042441556180535197863,281713513648315030308536488,310727143257467141674909865,310727143257467141674909866,10385792145795528820441601459142829,2297896008576269410524477964463,19148862829526913631043795335921840,138254316570434264549114679658429431993,25475914766627096899858909533487291,2169128477774836288903786938557,1257898209957602933970867896515,3763492480381408793662777606341,282921259470808294220251334,10304702158945668765415752420278476,10304702158945668765400359257489613,51025776036784477815922928824507528842459995567054063972827349,696982703574187849833224090367023396143320,15603904996128561095443656698265244257342515446137497872607483779071379388060858204388,139587412920971526744002568364074438639161967624424,3070196483124643542324197966057,93911918194203584972598556673593799929250186936560,1399369378372407609586993309923042668200179,85080896432389933723465926091082088693,10884048715315299421755619078514858701421428983,310731570476044831967297786,310730685032329293908820219,10304702158946406833266715662991617,124962604629010867034641672875982340355,1852175929328268445478144327940,1176157437789950729546460656189249169277190,257527765808060001152549127,165507465984884341558303162402076246280,124962036681921838163553624679804977417,2179007819572186580172700565770,310731423965091317998469387,2515783127635229228463757607180,2070082396070390630339648831757,286549216926648186575405327,233349249685884413215654160,217632771273007667896271121,233349249686022967787143442,310727143257467141674909972,233349249686009773647610133,281713808796220209661362454,288967363713921178849132823,217632771273133028328227096,288967954009731537554784537,233349249685956997089476892,20284766925617835075537146899743005,310727143257467141674909983,275661653210269060995629344,2327604145468778777751693443361,156864157726817950305105430446282785058,249914985616113689284297324587409621283,156864157657481216190813014928123117860,1361285670310418942621235703081734604472613,9991844650232149132309218617933884782579958054,310727143257467141674909991,2545438070019490991894544662824,18580549276396491229198836890485034,162184964348549367232444671907784704299,310727143257467141674909996,286547593613169713020027181,136261123722821066708579635087558459694,93912810349218155151004821571728932341230406877487,310727143257467141674910001,286547593613169700134863154,281711300039026185162342709,167502525398566148541980957292096831798,310727143257467141674910007,84777309866300565352399824707216410588729319244088,9858089185019606615856765502290841963460968761,281713514260828768886735165,18824146190955681938067248637067586,276876482798828737088078185,20852842703583604259514738911363434,156199543659594802883459184543856476523,1355841817297387687452925180839968745341301,93910089309847479365927515371936495514342764462457,9367151560509615814513592386411047487417202864459747508602,137389182874357719357032002193838438548146451267963,9220178672199971618672776347305408678843871568856853660031,10884048715314893733949464787974219755716755842,2773092081736095763897082102148,2931567749578026538715784069510,29856974740725743968921741038109063,113274405842062937554876825920213468532493383319944,3109858921414632362676747092361,1137464807519753194344155626400715367971743638185951626,5122906591348865340567944197693343456303120734537531830265884320186765,149555999908333698076279027384389616014,128285106671384127846029341500898689423,15659882301933869511480926400823697,143573905940582751665126478559588270482,32322118764118923657619,11463938881169140449151522671352802406976602518,9991784760535571086753730321135145588146717081,81853949779710265221414949375146090565520388931994,10036544168538689145911552035820048437594440091,769323145066676781921682173923295999993603544197775782,86238097738222333009363086164604347504027474739629,1782837989387083299111763853743,11240817055096566275859583434732400576023642555,4961077800154553975223191479460339831566863228201227355896328728658370,706453362286284032539829895717934498004616312970953155,301056327464807408079782341,24015403025096113056336511299142086,28883300220580992939598547347718599,18662085013551253514825269851603400,1252391324725201037084668785638070961193418,146230333691192218243963762147201794507,155538256422581703638723606473170371027,93910089304402961495192493911893403722288599548372,156864157726817950453328013532486582741,93911293577314777219607812931637293085130566812121,1938474340153106203218856338256224802456026,3763492480381246622294750413276,1263280359898743800436725557869265099866590,310720501114399977167798752,91354424084325759378626546251979068425244159656417,76740512034484567636506414082227651366523414091931071380505069,34156746505225290970793199476392430,33507808469375222360948313726894577,84777398944054789424048396779830133353465907921396,1219704940449300072294073414220421074141687,1197935509597478682806927354913148647391736,25680462072491843961338,17282603823243938782465081954058748,463037331885375530522722813,155302078332218154383383954211109871248241781293567]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 278845320207184092969116826631349825790455935915167304025112170479555936729146046008059400437711117133941749467541734363427593572098929596838952754584222777760964629748591582825041571433638914740065349007969956401270594111515910844179260951327952910127723474059126961753977851428177121584290429446195795213264465614923149403399359631314302627413183146777334293256782144500445199075412024340726046268776598297518433641268900903611707182333157367954295877469401281901407538751475213985874280298373570884734324651979050402993379989714736448218257609337063244820571954478924800403215553588366611588283013310452467737631412252718956142813115312421817460047773235744155150478343508790557337795756757434010845819528221640585639187464885032651695547393902907093359355669772200226478082847069748694009797932191139358622483478619897476286488386294253531201747422000415095807400512550569661815124579365865434055932943875845567033525185053903454798507752393614793594851732538207713057255499907893208665736181224411291268698499153263406297524626505814590427043830999112052042982922781574216397271517996585149402155503250628428942714043601496518736848103350021372117904203624598717554984008854386277322257063715587549002651038380005035623927962221662089716822768632806320279779388947915240970321043579260903068381401628553088574577677558213291156197615785928927581766272349256765342809986425119683509981234429454253384610020079072834308708485759578290697994280642082176149624663014677615507894858847203290572271685929398884143179367115962550369475638480773971218508447418116094628055765126517188135878106411718819468110946263883970148928739488368466322181066029909489062367974782708174376551243480745643490288013741467916708080212937853748442549496421199881906811155007340513457101065406983041119164769793430750218954663961464690570032360308218565065472215616840926554526003847822971468815298942663601424028494542234884693509111595984284004107757498550144320434646086920150748058310475206346233652948758297690498496019705555741336781304478821503696925266968935383934860859790399979345139620820251979680952166868583713537974388833571902536209045357437389524634634004978025766399630908899931756330855260696956283990961737361362299416212783638854842537325191305452757768544951291934206754227265183188099620335355297031895578397337953722765430494645523995362797555366952779453366704335288944041772649902710816789997255533456667979197609962141662611141618059785119251063671219131010525448951164322217873283344610338615128520902705494701426624320782690749020315038812961733110740392464324601080289793126780657707184082057641343972705377000257223441455712856244662873236980568209565002645066499450364879395936455776503252248644217887160449733073782241696766989104043728215768178470991646406050252458761555922073942699773961960170561588459210495290310774899241830677973134717990913800907247800769330581711561314469792037761628951237410465728924783599671649460956595953511123876071094808873783599284722007016634213965031034000541443225224654924781771053128155186230654375972463594393593303970013908827117522161996059707311118359262864894669506091007518011027319296366952715855278409868705650746651917330885321408078006541278169013704221183786624873063695716226289320921698022852515459759940597397638905860192452361520436236423708960264223529650769377104853796496482069442280040539699494575909969700759515187511979574172158619485290021726204556235329248636038644633415550469792373470383859939311753178279151787819052070583709409429844050385189023533107490381713)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [75731369306032903785680116172670735149007973545076899426648601,516724590096603132027647853981673228959192246623537212091282735646,5983569059884580225804655660730549413082973876707489399332,2545438070315629776956070445862,295011698492808666714129206,7699796412047528752958583535688677547021237014228492075848,83086567542033778118141325626223936332,128285106552526165234496214621713220430,13827861413735574575510906229298542223184151376,2047309543449904398217586240783874874721105,696982703330749367416413051001920742540116,1911606726310358863198767039317,10385792145794495298304341807743834,538814737303128566248071285519372227063325915104461677,1125492186106716656908049175326753597658428793077515118,85080896402656396401137861865696084848,15879742239070273469092958095632634160932373362,3464723424026048764068664684455373743301953409411243143954833328718724,3723874771756359779454902059910,3070237586602510439711037309832,20852228672025639439141495809655690,20852228672025639132868133846139787,170823161112581887219959171846617318284,93911293713431047544809927935625166030361037783949,11463633946297535141961405761992911328080708494,11463835420710522528318137664411051581356262287,93910089288069407882898314773306669691012132782993,93910758359426024638296834893777184715865499255698,2545438070315629776936742372243,93911516731772068105674092286979942288811443504020,11463633948291377135643614831833147458203304853,11463742847954280252289235479128232325432361880,119639607180137822701957362259191939993,1709724841744287956205551804514658655388570,1911606726310358863195545322395,91353665837226224138720387720743784956672423379871,146230739418634214751537547190269002656,152879800381495481018748283233588888481,142242325185299529562508275065024037795,170821457370368139851329690651590280100,170825189353553133014940347772723413925,170821457370368139851257633057552352166,20852406948689775805653574762513320,170823891556668501802617934949339775913,33798380764743577289642,170825919520287983847136780285422224300,19797969280828780179739568523330477,251482546324095706861847470,18580569091900338402447543927980975,17850432048263945907857707758928816,20203548089021658149998140960949169,20203389632695596441509846390031282,461828407236815551720833971,11463938881169870615897254131470050109513417653,15173025228774981683809209629950902,459410260233473153438729143,2228552016921553686429570745272,4090296557361977900505666110393,11463808176851086922588825495248316885771109306,3109852876490368361157455430587,2070078766931784644199443645372,16771559795230578447884191822853024817767662525,29938104376723679621023390836212670,1361286997753612208480552010298720691831743,93910981366879339334892261600278462326925919142848,1372180688065053888857236311935321691014081,1203380027387014732749749027605697652999106,1372143466029852895551361166880176002712515,1219700288151195979217969395494838343189444,10142403264408716156993687331849157,1285058431949640880034270921819340798313414,16771140485598328407616037911614833341800694727,236630168445999530354504638092465030088,138850684495349086488042205853474435772262692045769,139584869999046196833110974273062639923422863967179,139584869999046196833110975482726347343984353493964,37044431188388063364045,36454928011563774919630,37045007649140366787535,36454639781187623207888,310730980144205680000779217,310730389848395321295127506,310729209256774603883824083,233350873179656438196880340,233350873053544653514228693,230932431118505036459164630,310727143257467145433007063,310726848073533169061217240,310730685032329297666917337,288967954009731541312881626,310722420656678344150631387,20284846157406093961216479318393820,1399369378778095418162530069064770762982365,2367224277700688875497576874974,310731128745075742011343839,34093708813911246160865,1257898212319074416781253985251,769325336114876205331184097722325072252493964682871781,11463938861233073291698851161620480175894053862,1285058431949611129577152747960318144693225,14929596692195906993150097472537580,170821457281234035774996392674122515437,51627617562870305335562438584589421704436908726455048798192622,170821457281234035776149331770915406831,170821457281234035774996401470215537648,170821457281234035776149331771720877041,170821457281234035775428738238349296626,170821457281234035774852270881728349171,170821457281234035774996401471021007860,170821457281234035774852270881191347189,170821457281234035776149402150128731126,170821457281234035776149331772794618871,170821457281234035776149406549248984056,104508830703104526796222498384464119877093802329081,170821457281234035774798216688935879674,170821457281234035775608875621273879547,170821457281234035775608875621274141692,170821457281234035775572846822644499453,170821457281234035776149402149054989310,170821457281234035775608970193770529791]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 72825622322834420900072661508256883089213344908448754268008720262505648665452902472944204245050463056041127142449759859405319338673646922854783060350889890877234490954385815255717074082546772927255749296345461160352987620215855472957274221002340645744521162540879167427079483264586262144662126113577581667191939365896798226718548288573894544490161103595202565920128325975758575229978855984347320033374662046607631964261278284961116163724264354559107411753084551680416513318519815835749834072156897579156855261174278012009003699780831829079690020908207818383069191020544916062550267618383975959432554967595379409974652941465352623814432123253094304267611156418230658711998603038161359571416082538300841524713686444845012410638002589794281379894056327935416304801789962044555662048290636769120476453971107080823398205967828629080006011848833667557890058365804115454084196417277690315608480644565047964972267003273899278016674801849204634911575289657306815546296654269848235383026154045373802218429290019009919294943663112470577939336302325809740765776933463021173503838117406450192640517703195885612250267733775987520111287042034393466905144005797205548457078130535487545161888510683383390882947720782226356772603324782930506998096162463222703353403121813252349758674383140986373948231135601515658661694211753532018899395496632285328394630192560143555407000370175622224550906663110639238432566460054679066222115802230187880018056215921301078679733136924512706306098434653201713764932689056040938993373522945243320986562826605476452336510029466174148234021358894195230507856903122450881329330113524301798342746021976180814959073275293146762966831500410030670795809168475910565210940877764022932460205854507828306702447050314102065169685339077739974303704567487984625236298012314206777153702072666333280669849130262383506275157637257539692066652547375633704280132449989875008526297221091043420449955688412531293705619961234377422372172122043745964257322498392986042061183293486370931813808091427499086951655214488573419202115319758749774161088937598139067773304474846183260592742196635399802196731114674080148009257755349448042890489388814042993354282216306133984933110556084435902850207976618057043083812450745643150914199737648149743650708462225387419529109453788506576450208006743354496260366527463667599642200109948582185688115880871559142069120215126788778813855852554376194619178919934628111309673762553322330420468271198927601680078137795825345209797178952970965142474535542145857115905274178762006695807338206875104018500603051298300380652499538859428727823925121414774677619464368330884695542536086673098417909416264925906127854990128489886252599425562984871059378562445401962829823909107316898930147869734622621421049329389069795036212749817272614300652052167143446008184842055415936119474133316804738652073634391699027043306637459849298946656166980393488755226828523046872525849188779097238712608646104562983468257947941732568962578616889660684372649571672676507797647317089763314102447769634577482306981081285082337466676030073427505584584281874341684072058726715443088485065183406453425736839140956930989398858505335228120572528468634403772521996754186312214990462249413827774110915563734111177137207352070497770142368301989447183795247548295972939301964823342650712174283440545364377412)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [170821457281234035775428731634031772672,93910089277179041046876308539265038769588969554946,1143479255032186444456845101244929146540980847179875331,856136341119832283514654389844417532130411058716689412,904026826771891310338352665114595126760886773435909125,139584869999046196833110975482726347315397051171846,1053684594434575769162410715015477157566653172481049607,139584869999046196833110975482726347308799981405192,13827861392467034216973222658852084938894525449,422933443075033541308927420647747754436273921041352804330361111562,1143479255032186444456845111154494237586162555106608140,769311451358650704258039485480399128956806100222985229,93910089277179041047123946119278825061718401008655,113277840527089944305444568694250200698536963392528,113277840527089944305444635185170279503143988675601,769311451358650704258039485480396767485356282702611474,17039168701055443949354366976674149602258732052,769311451537067570170581801119853302093467653786911765,99393574972446366582509624444712790359873964885014,769311451358650704257877186579809282082226516200834071,856136341119832283514654706765530070303366207156831256,769311451358650704258120575461203621899962037769651226,769311451358650704258039485480399128074089577336587291,6302199409530066569282524079003804514581140308785941103644,769311451358650704257877186579809282082226517274575901,769311451358650704258039366622437993667678629241734174,1260212313809080322339609727041733259440357759494341663,6302199409530066569282524241352222705998619451431121634336,113277840527089944305444561440547655003982399325217,769311451358650704258039445860270880786726782522672162,93910089277179041047133859313804380779083691869219,139584869999046196833110975482726347293408697664548,769311451358650704258120634896831731989875238523159589,856136341119832283514654736514778115263861397868299302,113277840527089944305444561440547655003982399226919,93910089277179041047123946119278825061724575024168,139584869999046196833110975482726401358592579617833,6302199409530066569282524079063206298819353518101790245930,104508830703104526796222459697361792370902122841131,3464670765670674770402733786861721943121362432103260287317442938324012,904026826771891310338353209820302260838189774202782765,5149866564131922473924039785764386069184592838231778212506559942181934,113277840527089944305444598918281152800803727688751,769311451358650704258120575461203621972026229414216752,93910089277179041047123960626389254930019549758513,769311451358650704258039485474353761917000374738895922,51627617562870305335562438585157378677642247893992253743449139,769311451358650704258120634896832174711733011578930228,114739342164420847223648288586700786345366490006581,2727381372289483243905386646406953326175569681861738435989996543305395503253472310,42188542651715390576219368602449548287311310671182233401017415360609829943,1236267070983050808927760653813976463290042984877933624,41634798634606351440576850095309515426731970890151255032207449565210395705,284080851493203666066166693830206120035824464967639793897695221084161773225018,4233134560185725481304030296158971625250706282735853301927768420172859,113277840701321827085429051678786014312697063851068,51627617562870305335562438584913940195225436944712335092401213,769311451358650704258120575461202588828191332824794174,422933443075033541308927496889609489674608396393054519948575818815,769311451358650704258039485474353761916984981576107072,6302199409530066569282524241322479495499279378063378826305,1260212313809080322339609727041733259440364357370397762,113277840527089944305444640021759019698195666682947,75530502050499799250380620422379320486777826203284848209839173,1023693657120866926268984743435292219163721,51627617562870305335562438583940226085178240359460092192015435,86236938061357724161872835503985309004579464430671,10526975427363575009546632151754598217246196818,1285058429353135879302631171050846243144787,15173025228773210760303157005665377,164178319564444616928036915266602026085,91354825628434349714041193250821965510461877797994,19148922269992645658983960665539691,166173297392877715749157180170605053036,15254224197877745934690625955185774,4179214666851424201714695105992242514992237755179626054233645260096623,2297839181092961383601331029105,18421814903364342584129577081747254386661934196,2179031998088578883751311197301,4799166722684383292074906915194826734344943586159768496639269040702584,286549217611344863517099130,345601252444166367584280105177113923565528372015462440915005657592810375365757,1399406597324197056135452347868930740208987,904026826771891310338353239588893118840402062969718108,60668213498896112377017882691458011992532879002939897383634273,1285058432355328686188561462458286502987106,422933443075033541308927485997914643017416287233739921398791194018,75531703682662167500167383837125957423154229086630999108502947,11463633944968144777951261087941229815770007029,18256080250012813740415724924356086,70272939649467807214570249017875661988284626925051151556377955171711591213747787656926330336955909631]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 527752434700588361193227729196437085532223055836093002230868445438837615560387054193925375057520140275535097289820990838586413622626112939154191142208670079859409223076932359790718820145103326808838042227395467106863599633784294687742639411780320835639405380721708200625872277154268832181854964499915061810833592877757365738427267987494326210445955123212518356435862362758429779128622386045096031858422076495638989539304659076330621474294198933271960741897461776111931596216172383806383462770317243482288584480084339488092553407929534970348842709614621332196295941148450637435677381630793367896574063060000477384841883201679319661369861952461031780901528601996646067804008475841837724994791730375206106070748399492312298890245232510986354050754155328424071688872719848342176671797849928034708181543662534178466098310997022339390493776154555371258934553565557640061714915742857588943269809979742806253269944432296016096391339203104769868307536313038987087152057149987983411736556409589831299165135326416219002600087110576919036196847123050055237828521662552496988640893685990313264838656813678677311526494176908572117417268914085170149575704345070018614627956820527932816544252538165598824906298152644203726220584272579128104315338173651757095627073155329056965126807654808249046305768466107098044435484957952346213809910659675753465013532673856530888093992471115578866530500040178980770214171126721607428563497824229169304022942626586928274872531197649055108172085898694136732578477855266021407609269446446064083657294517705766818781446399317856022073158252261161906472254482078704286169649234533655972297855505217255118461164429395790247636674249907034696395256603828663432864738341075577460117251550231015275426650873860905244571501837159578640732154949015467233863308588634865042710998812432312125369921273708686457912054087918879167808508506341246211646635755500591188581560546114427033488625071636841159602336242989884292995709082875672157415282594936663787692154647164984410322742663286725447332551982083581241902070675077170911181627860552593003708923862232001131332634868558405842832709689781098596435496704024126558302265511928701087524038015813323392117861903658494943092105736708427813136280934324716758598967382222698425296596194599279181066041953838813895466383735704830415842221701661542689602425906186944433393032834115411974678535982788240745414390556173554695878123284953407076940079000469460069838916445137987175458386052568352105579863411875021238940391039391774934386141311819552618481252715038228040459292044583707210201565789773739741171559081103902453730319526214642983619609701492399903380869173345947338788971784599814930980849049032585795165884908211201022512469788471307312304376659075039443138355979284217315285609136211059752662588874325982963775050760945376341086743917593357394282519581142382869610987331953908539876292911756405500160680942390527599988173023343238310364096694219381322466461355722352862685930951686772426687286634825509271694930281292652380790927995061320318868197782220678640737431937735301629655527400127656429498196277936540041325090686408919422525377417940366099373659608125006)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769311451358650704260067756158579974285648691169478189,1399369378047869235589753550774075905165031,75533689835798169172328015465440525284465534189479510991783678,128285918007388400536946321875774621475,93910089288069407882987450083503061797042841601829,1399369378047869235589753550919213587777418,1399369378047869235589753550890626285455329,93910089326181032978191989993619092574656597215231]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 282870401714224377478473074033924605056372478502682833831954067765182223157871031191051383701949904904614743764359657167311691261448809190272340553702390718765122831141095425359669901071872365006019755737265301512198340118147470517366022478978839624824948528617324881557266289131766306227947303901840114254296216222156965645650414081031683644389741831076384262908095676238398038818603781796649837881799320695996259804335844824836847769786624562189802722751082867691324218012032397936230984970415559481059747786889917212289950630212622040400628352741220885221853306199749801374904744966120236343672168116488278236278524503227670410312011393769877456133490359933084718680560836152320199056327138737895240784345393229672991639381532900888179896746961266317756265487645456075722916205978065587358196652244862348912061754135657453409622611531962932523988452336619400736727785356024678594097204946667861745264814024073593509089228710756134347855445731360294023174789959552853337654909823448893673217738989798658676545352885257411648183210988077452092153750822130215723666783734970612648243238415996101994780397485093957351871825435620112981068223228651127941169707660599955187742577239791384303813812923369288230967741426574763221423516661416994684354651856951227672930480059596366988571897352186925310572910776646760245114216006358551957292397505297459850152234236410063068460865001752119502953799597361989246403128340886309543887649010527404923680071479877061903591154209060891546721013156655839931188411190826392012562647502945699621868462751939821056797684856778365860346706146127324104400429253019156297550390589147422801755731132704843938579673280008559694968974433260493718409884708916060589383858710202541603355288948849733355371869865225707710215594103815184434802637640355654673502639380662627859087078655076194746035452550071527047789439611196313503751880672790290753000687466216648750188470508602287067274380285702903991902099993265218863089317279498836499327009012185473623941883012091959724823916221271462205052493359587295824068968426641508557995237790348904479917438949061273320678159571549201422958110522973672571433148874228194996844669473059174533202020133479102852706078550460434839161494329469049208367289607414966649455702467064626841376469927692641065878449113497272133111148423189226466686273280316415901542092060751420066382860433445295440967505837367552279685572758217948007941450720600456526069174877927633881792623947448767651482007758014687367570433255190305982764104501939133010164328591272560191753267230602858081478303401475501706067109330144620497670321895852019530647111882502304388827473151094418769508912582236082598932488969286839562435127554940232455103489781072028852650877761690265647106096717466813807261611026212200381)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [170821457281234037547577337740976080988,62476018669977777028263058864004048395748818565255849623472240,422933443222174074456230380749646937693991056237839393809174776095,93912587167554890748008402029246847538297900255582,15659803062890284117932088705305038,170821457281234035776167339572355090934,670544632700125581748191803943257668198134640781675001,23253223077383583889109745298414219330398079363205769964330262068189533050556621572607]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 347471512781719906050262470127262124486950392649595825332575565780502281681401508696507765670364557739834030724105120808139222556014093585649898729269181653349723770564191887808535260459949008320981582271530328689212439043289840111573770408049888558177631167793728539587271337869608529125893270175923782572244055738967882869086624928195241138971071310652534157242697396087228778768639775501657154842182497551707014332157845012580562847210192942779789164552564986330433048773692745655514088318553050969093263144842251061611132443926539977631199982165592082032071067090493532063155705990258935635405918915015634287247838480036797909624867859784578898710093804686401195754365348442775689049081694494584453421671458353978563340092939693407399718746139850953452957083103215224336548022615000427008721439297815572306747344694663968823405390210008192225892712588431693236162680637714324074676235519130048176262965780924287269147908980751067018998048485746097833255713848398067775982710995139908403162077689073870620368476695210711243147739522464177113709695869147711321178808244513290471892141571496973029130788276766171883071917450739884086539911093674374929934646909829184365425785348633885201790497370487346962053267476089430992305448162268863984351913244808661607757544296178466745485847818856198318064781838207538811064813803933081595105432826301414254113520630379442737072476391886784286852801969610100150052307279927077585703476588292372235529783772797348012966098215649420781555101767038250789312931222598067340844270599242199296072174055118636948382928480748127455446536606077426767755672461603732952020510591026868901320500239543826829383923885315354044659770684535140178796411224708256074788182374660875691712814874700015969238144177126141327573341800210256971026258174090522995485053836227415232422677264320105998533981753428941082449175563084086002560341461014517989861225358417908231003227355533807076072780379053117821267400492969546432603549636958892246225542291931176160608642906598113649056471324910539549576821207430703011295318218461023909336140302746638494714612647582465011820567895024074753649298391734755564593615045321947323762922144893259024762661204498692609793068516002075304804123854736639560678174443509247138719916443036997536751453128525144528543124560423558070413614490736002230592305825675258724650009185545085876200995447832662338377118338612792958144813057963130934716259362646590386337410155693502755158544247967703491531311100790531383091047527528647092838261963319750446473919329911086723567403912238718849030397681858242783492998052615294365309552566801185873550186175724145510173283356402759537227195222548225950507014431842959146671962729431454075742518230849150507831189308379757759926375553288344125997512529560001524156570593212214337340030)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20852228672025639132689988534651800,20852228672025639132832927193910213,1284157556635109835751458988498027111193694160754101191,85080409565416876133815826997323123657,422933443075033541308927496889609489724140510387507838278563810250,84415795537821118631878829999964834769,9048622984723566470451938968930341594630139486682942753751,19797899936848342075311978511485917,628634368514263578408533790175492806922897404921658574209707297761,137389182874355060657720846595733123751596988713956,538809255735204809918236794831824630571967436671831014,5493041764683717398971378904944268086104724314899357518825,20852228672025639132835144202341357,769316932480450665597667229270994406020952848036678640,217631590501317732180839409,20203548089021658149973924592897010,18824136266882447895700277127465973,170825919827310412069489147284821789687,1361281682139901381662346814135171697757178,170821457281234035776149459316411878395,170825919520287983847136745086823058428,1246919555002947545833575823715080592575487]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 40715616002142438694135877444083649808901569100712298551056683618434409493335857090727446508991085429043134984083687743945313095736352313313700532599567019091099213876340938106964907705182588101513058972330196354141154946202766857046049670310591741124322934470914208809699434069690516201586402383412429599392980858804787629803229618170731325645939981197963360168139398973901990530087623623880640137463503023104280805925504149274509636415993451320922505472607242296759368718591487770571366603837358937087552254336680867491040514824493566470403904260828450177023429919570656985011915916952305311224672723926795856081626741074086127665453126565120721760365464589771542320490021667064117716304795834316932444275973450791491292633115874418238506252439883359366304075560816982486248880978904148741767607274364021074577461384235985847636301137703800012917296259357659033892003281447480430327332313103453265641229211615366078259604648980285710797076033039943186558902008015104090322949779966222017955178732370130768727770736150371602460868503031260726004317573128235357415514162850563831897749286732835179816238900536455458279500522585256764741194959997456153321644104704954763668459915531964626603256823002666883346402718063693408519225333454137469669712998797814480780497372410792408776454808382559556903707585854185725615377952711376485262388153769337087551227579697486024049497686506718514372823881162702736349693972177829848196008602162537515745105310335867458763659420294871711012169926263610106814939761597159942005255513647984595185658754075982278804863504670389084232341613005062243424836008655944020866750491173618284483383692821635216940490733197122457454608837521847299831578132390654593955671426165852186979101244122222701794483391328841248097267389305094488527136109959879411940051379274303970088589224483338551496720104143489582484760930657705624609806418574534639324800527606364901062783341560717843631731365963028388202857381872942375718408200483171348793494310450171966756662035208264609372091649264566973503144511653198491939879165203069961445971008668266597398216431175587379052805010429144617323708002172457126118321537100357384235915240621745669643691216111832652981603552099729465224079275204280915336297127545416717341373989468601359923337755391147083677482053181398335450601655361173504832996187672219056229472057328289290985745701460008408190913213872780548200086396141331570035770521992183919665135769582086093099619951125678235531993458963356392607900841307965117148396060791588597382658249861186400537483606724168423137414496413892806918486789830856460100483978792138888110486551501601920095203666907755939355931476814510972843653008733548520650177699427759098842873013683257886110412993727483918572841215830936425487401763822073541204451852676472295762209288090115695867976125378011569255318247774431832173167812252228665760970066573)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [769326433668504348696726030268062228698775841802701861,20852228672025639132828526999555261,152214375017853126171588065886553656512,170821457320850538279662212081367043276,6302367043404455676131853362305451745922105001376031853798,20852228672025639132681192441433478,2060165573882328683518179429767,93910089277179041047104148752418809801321401863563,310722420656665145716133261,264782796933714012697185686,170821457281234035775897202759549898195,20852228676861637973591558490213844,97343004487181759299330814350115911376905799593692043383507230117920864090073665696570069909444546027,605616388670518249334487759344164275879583616102589657062644698623]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1202712126806747472845848451421674449667451882827266213237556051968456114836088655217508649654301246360192022004366933936611899301075686652417889617441541500408960324267314260226705565561346962203564617154427968788987564684518827700567802457552104505300583107523717289468932121529095748932909129252671818040196792526917354886011960901182604794326751852258874366937306552066572936040571114186585382188628023122791298427674551987307137703594132219791866537608510274473775419393554557546842492871564490702579734510033761028846559734553096391117676419466398888681588020370929701309393019062972470452168993795759908570047127572490497865535309121661398680995314467071049504340220735587671452972721759907029801598212255889185570867560889360464042508517572802122293962198745022966026948404798462012856459166137049745499293493125854171607389843955501097032660382494672018241200641702290192652332767037428543733370661049982197808059933884332013830032862905890367899572185455859543682174022887542603549228756177655777294444675431145407097397349870058077828628400498560431863324954769702869286793870606182771732958347635073686898062293504579068675270027343036779284700269595028902499129677281661210293012371860161631383152209650093890879167666028677057647241156233558807201272037315539681044255933543136441776096725838497560445169578908235054155918633612529981194448439472647819811896436583177794256257031560202247433849729727504042668563173801556405267016733182586032008210655767358208509533027635367199888527771038060473697643375236489585117824484498671075288461155603121492757284676054966949343106940548256331638163545437148210232896542754826682678421632883416473100251351720536317002934574269904796568748939860138799364995284229217926183967113549869199254447826061229695203599583958103620918357264439769779416011965871667081494518689186005325688738483354643295495269979828573451250582504721342929393175104361032024374515683082522226624112879488650887757131042614454878746172844131586924272885686982535593455652810109399746315813438789527333645660193765416845737570324977294779141577285876611926588518047696140912067914148214177443669548290863715699209868340392227448200037924321319850622671003598969528542238030171225416859320817632913885798147248197167996802581783772193878593768237445314699271647859675028604426622068324208421411186231920732154749960905066074829475083876800273755738698030367379287740053610510879192053860446176921041776640766462285505576935025288847020133024149539369919720489852399382206482280439484500565584202591884107893753453162119816839267098977862444982276533123716945359107457804996522305164671707415813952152463630827146747190756809733945577858676800743775719819100032205475179673721877970253253251568040373238016089071756882001396897726948581411487088718878910151524172273314842577778461401207675758393)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6302199409530066569281859465005912062843551091329523666488,9813487694622545369554348891448548903668305513,11463633944968144659102972541043785339047136939,1023693657120866911760399024418657282707127,2545438070315629776936742735571,3129745765166836520821288488661,8029123141203299577979137072041655794957176534,422933443075033541308927464216518791884931937512605015541679967959,4799166729112356157450045731390769394235537105194894178070276278472408,10438001144236488596977429280261183500485021403,20852228676861637973591558490345193,769322778486967317449006223516536792179087977052000007,1399389981974249744687041050247689739358169,1904751845872366513823952950283540474531408651306313761204644951305901065022918655]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1133071835053805741338827443159973003405362267198120951737478324517014453841993689534045941243227128178214496346130390165091765967773956469936075072214855789938603727323544042156432036977739688435671668068693520513292040477509679334771382106952223047639972071200227599153914127069857831311995606841223750746124184599295843700031043349121490726712482543990128567764307488235447130575094859833226062041002679836682877285205186756535703166019231849126969980890720094769582151364031991368656613083031150384183179388378919526702725222738780173389781930500604108048278920436230910916347461933826912614240596832826526667447801070802626968688510575760512350084945574600812540877372379261361191171218682336014811613859859925193271824135139827374504953858889937716650917209949239640597125530587237854994584624122500472012602355635664642634330641486703461234539064645309361619253104410287077852833658800622960405271706032377614887630356598148349531867981840751646483143807702912422016512536867867061048326345047922579602634323499926828689112923428851273935884182752864342321967613118111227762730476553663009552446021213618866638215707038380506228558908603910940413753543744402310996217370919735137299607927369316053447343102692233465301235747015780532371784151423107887399417070709574834765112756556565455598685208949333871962213280000235495903792185069468364593054660597167077270689616096387529915768891148580894855008411992858724065537581386303459772299912248171223814142488132914995603001629208377512111324155001140220186893198391091419556247144071291591273092703350456523743334582473268389885847814844790709390642148634474694438944724500681646501105875728555009551423378207059090084540462768846036873364039699108460069358197587918449698367181101349489653121236231691786385369270710461635733463322275252297505869050664831957458841716301789022517205638379730339862733257486309814484548461558048270620769815742512613635715800964988524676468776886829165275978295555399866477678841103119031665096891754141878426230537449135730751372499500610014942911368632590609254771743073708823379086199513001768286687485233214209112303375722822596126490854042369966181527964561148595196699420677345425032012566918756825062112317435275339830948532103790753885737319520690044242556831599540176172265517379673074150491058826598914986011426533226829814609857185589182316288746888846162492846735790872092275707945414723432622093435047688813491353151646856411614064544085512001027291486140470200050896261409603243353565419329990755181916814457071129466162080678320199879600705810821182984915787609610057766372021841036740799006196614562424440256376460969311375317639201522551638450220015739073703121759766804857529547978938286809136406420003800617590126730931168040210194152318113388888089953309173976417725096291145543493507497113748545925679720)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [232516413759133622892595938259172781813142848594818546287044060102417336193044,769311451358650704258039445856642332386406424329900158,2545438070315629776936742867152,19067733160889161567081846053163251,769322779334455526019462642798933328045204604825129359,170823972408970869285616864183809888717,93911516584766762525839228289262813501725844591057,93911695148622692416667643910264546256382869524964,284341412755808191334040057316300815076914018056292991722012361279217752630643373012851864076409859682404161411682957390674448895]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 839859814471871972945421943667339963291584384544971866894356628570950535354597654412026411093691751434036496048787612148660047628028222249998439646018656740313341627476725796398745553501123740503050538337514784465772756090799871607963263235397907457459861759211623320794951426727154540621081472180607827219997542456010956728808038057330812199315768389461394964352642566213141342497175696326849055496397588287130917125122131894798237981090114020214530393651712981558542774839809328493486639493672778589355357558303854968431631171287549647228100140229038052616069550600908083699053963253828029227137419106875611801975022041623291911002536424170088204161019635007384295213890874553307209762118879349119314418534073492195521791354794005331543294025907687440612368084278936691828544371362192799696470399714171471040889878703382488792563396174451010230156103921068533589494180810166835979169317437511649412752380422448559595900713508789490079756767194927006926072160196694525894366201000541094558857208272534155203275987222099603595175589310106431206747733683821443573959060886369945600466614771333188900085281113666512839446418714330986144308478317949055131166691789244342886383741657504665221074439834547950239854338041314147563508076868090810736692564331783249368916587314713612738402943931359805228614210793595778568439503055839862959657056349785069009274822283199058899034203767188954420089920499773438830933514330434743358633273954268095034769718170869111018624512575522691396900806578475246767856251358433719302935269289802925086716841141684970282044748636646828178790598241633040565264731464120892822287879350043611920123543103555303365398652949187529831692750058423426791598753099445450152997615943041495006507694327540921295484343977251210718286194355915485171341948019623638298454363732984230765567714645433571133580349890292204615835420817418155277637842606841762774131433541051819707141363791851355655344998216826888116317696913030680904143389948233568515387464972226629227368731928690693317355903344740991928294827073484831669488952454891277689650444438840890868960910721772803639396539034674140637597877329204637362419368534971225397847778127807832088155164792961637483381431190465379376396646238819124645935406418734879400558613666547437935955297665757014877012348534358113173563788294918927040235813467710368464183270139072901860191130820836795614274933375404607681988191266841875407137201636163646171253534142579361220999913570488734396327341224256997257113766187415644394327820168446041149460427354588348524885076038443258122797851114608817372457369835154860018531213728749501974009929697523519916611668561858913456951244117621137523820160393457671499523325393066827293216629871066086560109712211103691507974934012981940438992236508528745652341072250936600698184)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [310722420692825900504994638]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 335 s33 20992 (Replay.Compact.unpack 335 20992 827797255419286516109855246971896435106232390379418768785395560367125663457353384894864038467042421372045458093008944315807671617757958672368185602977799971113901802554067741036752019066940007230767166947793332785782616615193277290070680996992578033091903627069099668876881842796893039679846595473242077083064175309747151433636026484966064760035314965744349769876596813795417672566285351924990852460568021252677352220058253155990246223927434097688078700186153283784895535791051477690241196465971796454667540568399311708811520025034860416971519535661733714958816234794687485371888205850246580758909951613607867852900912822582140649171365480229997489155405248578932671674286843321445031786629927905563130446334619800166204040264074375663701430394785889812167443967823549596712804722296819567123816115605401692181761538511850115258574793877520968572524020509315386251515861980133284608976857544864083468996144551043058273247599613082425229914278545863004377339604559153360664608039580776857034234314478571672080463700574068341801165477565037372527159381436269663229959933045950560157204572557837948590351566915147240308900614327423802851171465472658054028112689215674319741462977487652170044669902419356402457780106477609969693044871237478573957369297703991468316491412102600842703452742393799057533123213589553122958512973172352291683624971007080359651217623545426568278348470697873071884805692095917623256509753684581255659658511589422231810020794400904319297505088153873148804903249329960152763536775611564516032114448869673084913835528032209933184306254328871111389522693827533288001087072957266995636563879796003918261353814493482039717863892223328841446953345619744413035862516940822074375776385369311003044109505941734541419895233657658316545386862110963079992616750090057657218626489469)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390859703835966036194383169702777607673061127512481421865254912 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21326
  rw [show get s34 21326 = 231584178474632390859703835966036194383169702777607673061127512481421865254912 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390859703835966036194383169702777607673061127512481421865254912 : Nat).testBit i → i=52 ∨ i=157 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390859703835966036194383169702777607673061127512481421865254912 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390859703835966036194383169702777607673061127512481421865254912 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390859703835966036194383169702777607673061127512481421865254912 : Nat).testBit i.val → i.val=52 ∨ i.val=157 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
