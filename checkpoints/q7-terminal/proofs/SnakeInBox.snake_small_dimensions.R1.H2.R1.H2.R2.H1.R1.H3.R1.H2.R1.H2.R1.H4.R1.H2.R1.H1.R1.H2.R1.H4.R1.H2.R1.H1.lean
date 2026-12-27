import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348900355) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))))) (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261243017))) (.fork (.fork (leaf 7379454313395251101828) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 7600770206283894702214)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 44531361882121) (leaf 44532435656713)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 45631141994499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496403)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (.fork (leaf 47832446984211) (leaf 47832447049751)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771)))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537050976269)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 52229017165847) (leaf 52228882915351)) (.fork (leaf 52228882882575) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 1318945))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 87046201075363972919820304) (leaf 106113677861009))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 23641983311875))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 88253503491431971867082756) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239321546787)))) (.fork (.fork (.fork (leaf 56627600613411) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196643) (leaf 8486322021408760414342))))) (.fork (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 90068884532266470469812234) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131661)) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 1482805))) (.fork (.fork (leaf 101716973740181) (leaf 101716973625493)) (.fork (leaf 134702591025301) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119897)) (.fork (leaf 66524279021593) (.fork (leaf 94298575369917379513745432) (leaf 106115288703145)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 106115288604825) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723839311917) (leaf 68723570745373))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 1564735)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 34638576082975) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200551866543)) (.fork (leaf 1581121) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744817) (leaf 141300197744801)) (.fork (leaf 141300197728441) (leaf 141300197728433))))) (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695665)) (.fork (leaf 141300197695649) (leaf 141300197630113))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 70)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 128107668906183) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132727140427)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082829))) (.fork (.fork (leaf 112713566560397) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 8855446076609906933904) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026183699) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 119311441649815)) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 9150593986187843240136) (leaf 52232909840411)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 122610245001371) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034719) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929469984315408416) (leaf 141302345474265)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 63229100089443) (leaf 133606435234019)) (.fork (leaf 1876069) (leaf 59930162520133)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 56631493189671)) (.fork (leaf 61029808136231) (leaf 65427854647335)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (leaf 66528037642341))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 9150666052579048063176) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407411765419)) (.fork (leaf 1941613) (leaf 62129722712109))))) (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 62129856913457))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260727) (leaf 65428660215863)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 70926621024313))) (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 114852675792889672658419804)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (leaf 70927023808609))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141303956119745))) (.fork (.fork (leaf 141303419248833) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3227913)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3211535)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3490067)) (.fork (leaf 3178773) (leaf 3195157)))) (.fork (.fork (.fork (leaf 3227925) (leaf 3277077)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))))) (.fork (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3244321))) (.fork (.fork (leaf 3195173) (leaf 3227941)) (.fork (leaf 3326245) (.fork (leaf 3211559) (leaf 3227943)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3440943))) (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3359031) (leaf 3408183))))) (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3211577) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3178833)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3539291))))) (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3539301) (leaf 3309929)) (.fork (leaf 3457387) (leaf 3162479))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (leaf 3424627)))) (.fork (.fork (.fork (leaf 3539315) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222))))) (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851))))) (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 83572547584016)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (leaf 9664323600)))) (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 85772107743256))))) (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 86871887822876) (.fork (leaf 92369446043676) (leaf 94568469331996)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 92369580261406))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 100067101294636))) (.fork (.fork (leaf 102266124582956) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996)))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 102266795671606) (leaf 12214460470)))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 12482895930) (leaf 13893058618)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (leaf 16644694136))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 9, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [44, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 15 2 (by decide))⟩⟩,⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 17 2 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,9395605508,9395867653,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,28589718409232,46181904453649,81366276542482,151735020720147,46182978195476,81369497767957,151738241945622,151742536912919,310099059052568,327691245096985,362875617185818,327692318838811,362876690927644,362878838411293,433247582588958,433251877556255,50583172648994,59379265671203,182524567982116,332092513292325,340888606314534,393666775060520,464035519238185,94567933251626,376077273894955,499224186818605,19596021806,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,57718050872,62013018169,178140481753147,230917039886396,230921334984765,230917037920318,512430675628095,398961164933269543421546561,55572860994,58794086467,55033827396,63089119301,63089512518,63086891079,34536232497912903700553,178141555494986,204530908565579,178141553659980,239718501879885,204529832726606,459650894303311,450852653797456,486039173369937,521223545458770,21745864788,25503961174,29798928472,21206896730,59867893852,64162861150,55570829408,208931102888033,195736424386658,477245765029987,208931637792868,490441517404261,490440978436198,244119770468455,230925091967080,226525971714153,244119231500394,261711417544811,525629111111788,512434432610413,525628572143726,244120305373295,525629646016624,31947657329,33021399154,31410196595,31409672308,31408623733,33021464694,31946543224,31945494649,33020809338,33020285051,33019236476,26577834109,26576785534,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274910391472271,266113224183952,266113223659665,274909317206162,274909316681875,257312835670164,547622563254421,538822176313494,538822175264919,538817880297624,266113761120409,266113760596122,266113759547547,279307899080860,261711418069149,560817778692254,279309511921825,274910928015522,274910927491235,274910926442660,279308972953765,270508584964262,270504289996967,560818313597096,552017925607593,552013630640298,4107749085576597676,30507002302834934255472677865918637,379611858025047785011482799,3723878398533908715133967536305,35421856273850892062902,290175846307156131593326776,33945864616760112255163,33946116849130403926206,374793864665728548109258946,2525699939344351588941450088650,218841106616742743149580493,27451673835331179581648,295005647204103767823323347,30506011840789485172599468301488345,311907879299243541086212315,23909610725211147210972,2416152798,4026765536,6174249185,10469216482,36780085476,38390698214,40538181864,44833149162,3490025708,4026896622,7248122096,11543089394,37853958388,38390829302,41612054776,45907022074,129757137703163,120959970414844,120959969890557,129756063437054,129756062912767,411265941475584,398071264547073,398071264022786,411265404080387,391706724319651455163306244,33650680682787769553158,394124871286943072905269511,33945864629959086248200,191337842970889,200133935993098,186939257491723,200133397025036,472847183614221,481643276636430,468448598135055,226526510551312,235322603573521,222127925072146,235323140444435,516831944216852,110874169622,26714110299565811962136,37635807919851809476890,257527913381994995692802332,2268163679884252701806416826653,276870726549865660946780447,111947911456,102821105953,114094936354,473913975381508598435877155,494455678061052546466844965,23041778044314926414897535674814759,134466625875969976603971666561530415191293122089258,22068380863841420033864592079065387,158197117715687752731464747466059223342,116241895727,1911609144309572047241520648496,1911609144309427916660282003761,1911609144309409902263651832115,295010370147117758516138293,278084965896596592349352247,19797493857452180194914308276293945,19797493857452180284986300823703868,33650536567599694778685,31288614639056880046399,3268312835528038054057002471745,84567363908,102284104006,116242747719,102286266696,113023684937,102284235082,233350577923612072974618955,110874038604,101210362189,113021522255,478750269027835068952154448,484784271504135513069195602,3723878398533872666537954611539,102285480277,3070237586602510439716137668950,101211738456,3773396000105323967912179667289,113022505307,27747218134252147839325,470287788290532664729211231,3367337156862788469287586763105,470277161668759962972721506,67797605706495997883648211980384342374,24015571433298488652639064568369514,105505788267,70456386216624327301416111297609929068,102823268717,3763492480381354750471275680110,111948763503,102286004593,3773395998924588214412358717810,37192671763905632932212,19797543375053751772243895710323064,83493163386,106577957243,111950074236,4129922732009881355041239863677,33507748967255159102491583862608256,3525797111177821447951515521409,1911609144309572040648746340738,4169529558678970041954773569924,114095001989,290166991942058345046610311,284125610047548079492993417,101211345290,34536232493505190302092,1822452069906183584195434549645,114094805390,555392668548685884668290331002590109766032,75729922594317519256485578309858745209281148339661022053994916,24339961175909654795021939850645926,24501695552863879513411458949484968,23203690671332491853376231406244266,25475914766626949163754738743677356,101212262829,25151356598886822673028004585443758,3070237586602492414317411733936,23041728504950476403144989771960754,30830530399284500837764638853992883,30550906792361638334900,28558900509164714133691707377095093,2357267558304590876233798455734,70456386216624323759461067773664432570,30506011840789780536712606355067323,250275686881884169804550592,23041728506159402222755218484400577,111946928578,115170382275,3367340786149004507199608328644,4549820300882864086125389451255992195477541317,116242420166,479948568225676996370371017,400169500385016218778800588,70457359891139638563532955323616924111,115168022992,4248716608564269051576838656465,30550834725971507253714,250276129802157643059630549,3733781919438559667073520112096,25475914766627096899847914417197537,22716853402797709424417319644860899,22717170333583424789525594194350564,250275686990227881483047400,2416735828444972180940004954601,114097164778,4209150892753042071183292895723,115168154092,3119720129029576518541408604654,16795697236111732773941356025647605,37635771961429442105847,4594210436187886073,5076152087348024168826362690757741991071732351868977058303]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2151023677698270367176769370603944352668229136849850965273097805861697861523065015687178480359120193136910267010949499870916350386631367084198697524540778289808940836944885232015054539554799389684925808446547033959669520482554245997122083702484454305030609719954586755435416981492468557604264571611445364276399072599555436330225693724582740388254409143509876585162565378015658132265554456985529153732169776518002633248847763251409744703150279081153521540559130419041100075751451519124484345152641635948036361534507123999459654661231868200727077722312964658008625331855562654702315190224533549237993136486614342612362524248988618896939466447098625223353912193257815161706807106465553771531424931315774903139869317287259590503354424867567519022399156817580251985803556442685392500038184774318604192240535762654372025207020194577397633893183987482135184375101297370902980290642391278848788014183246839997480296704947992493242282543727574232149764654857255333027531272716249086593110188731268304555689591199171603353087255786475052581834257061417562861314677130138579688901679973733012611510426085334108953624265522298408160317134242145588374508487043529493745178949266170046637447415046325679510351126741393309296062113945445219800250158162988788689814891227614647769747498678509884522543989852294067879410037252269007817667532714691728370991197052802849956516706961652438695526483276459838435950901847101984444550634350240620653391406527647400736535374629367582790113248677783197279818894734964893377115279063499303905867607126246595634977965170140972552912663256862382573307573318143969998090157948186698795839246025526823008668405047283282547146901618467980056393301335071985832952656357160640416462342205381239598651434141928240169620742149102329181349421434509543271187061825580712547117787792624974461093192461755826689647587446201585525326815971917617240671765397180538395144666496958668305168283089259042773211020700816960764478207003547026535055653831914499892110627117345613616170569758932880304756877413097677229296448745913296286166761251218041175283889864216907166981324427311208768100143402714041475828198341178399385412935950415177943831011778367896667209509777890261843099313258757525974917013691160480792111329134855989216750461395359638523421550907486250400956159789647964700707117829703714423226072002891987304087971608552394434385740467250584053797510286394782173542269848983264885595747479535221930316006320130996914774688823644712885755456679674018804093845856115793851317629854838211249325350474090369887566545339870615850093224390332099077925468109565438240674060850726387212176758746651050295306474186083041666711930777492358413975644511668692570455620587213831690932445310418040938269005469956149857405951126656072585197616736229422014455191281962964481386780774638124320146893899174108493878561189610275906731713578330030079159971037259200695944802294396849996484917822919310322615164333579307260050166402467610879256221005234017408488954130676499985771582075806132354398502277850235504972245737512783145854835801679142773096347318750654251717659255953414815663980529635366087430887091710153294495676599206212669748642787597212525224057796257509071239564544014516941256865862206611696392070886391089034623388426045590648097845676103111416600438229836592773377260994523819120011136447591949353083494172048968813851760812251146653220527750789261696943963581597738204588538007410604585994635456202366453989079647100260034114935916450700409867193647833928612512814866779799310219408952488223036983335142992471783334349247921195336172582337244119582340893620565180471886384100683308756478423977328047265395995008067861743988521993233068280320887218132766303624464487233240169918610324741121060379234111178430711189657520184904608417346745185416886366437929375394977934429848998321673266001288820058512953426351534161947583720513496085895856404456626895472163678698025638714467623407837045511111278608529796857679490677388677684056218855174257123381461642545856795852904526347845273268924924953035436191197397715140079468526643575017184558523115913350248944568737356845520793928317306459229615564249550606220246114687987216705126402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2047375332365407694500056957029573159162389,253228318989209752806616308309103350299,2416716485631858346873209000525,195868859424670205243167310,227305210955793596409877074,27585315141253940271372237661835860,101209379413,276871759909884336914338391,1851261038411155169046298949344958621061722,3723878398533908723922275439196,30830530399284500837703066202313311,3723878398533908688737902826081,25151356598886822673028008880935522,25151356598887265412911171535934051,1709716202168250777424907123517152506122854,116242879079,25475914766626949163759140548285032,257528946796050270118875753,24340010752750214684828251816759938,250275687062285475521106566,30830530399284500837764638585557639,233350430349688099058619019,30550943060854339506828,28558900489821458297999871284515469,2416692306967892101700038824590,2466271564641623431916009689743,3080101211478870072072065389200,84566512274,3525852721765523720893554037395,28558900509164714133691705498047127,3783299521305122741453168022168,102283252377,3773352469772257303688145932954,115169989280,3773388737842498116878146015905,28558900509164714133691707108659874,3733773447659456241663342318284,25475914764209097614608468057952974,24015403004544226548948421135438547,51629138007977585767078739867066011377563452607962479185138541,23041728506161468258095874416710510,30506011840789780536692826153063290,249905248999747463862172501622948336508,37635645825446913348482,30550618707134444901251,30506011840789780536677421714019205,20690415101971586436286925244273550,15603949495572776472942316405922402364823283432888734741594584544038842786924819616767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 949445856468763769028882299911661287375460187385500384986369925364462578124250595677031783590301870441533709713158566482232417593845603800370328298128225334561848297762223096365509731985332186920546344270620087253899018591924470773852984227151200800457127033500004085902989166598782455195783215618282034153226381494965799173891729070432795690299450884868959059370371076207607420600785681074371910765197255141338822744741724578358673318239971674771952392077439343290470258939488288132730756898781430787857719025947112672972735843564920185202611813384165172762851651104032456707501335499507972334607811851172419066409558549505454948580039988729850343577167220504036267046911637299231716613238211299615227863210438399765459212381241812466665120406192171122741428504434234571121838405790944285671666627851348027970226964680628496879609577199546240763564821860467978308280835772395519046855754753806402057781207737469270287756958301866502134996255612739491023046537895534880378420949280923959186032290507681477243887552021851244137994933141550848845572495828173332761921270914873938651597988855664957864304281118904355104596411664102163469466514239561919337473730876213512680914885958780399099290479029225894705512254555604968623157302026841987412450699730549107515258062641174299431786890284146474089329026025194256837585947759944599086836437538886987332348677989521347986425614361980306250338294284768608042169926893133091298852918395663483411622669931760047400266821149946502841004587228650882982324896716236334065260899422392876086187124268859388068744532576635228255182255363897642843057753006003020285247693012551395245047562245652190009610215163207396283221521904667644102256499504617183875806409699515145212909088285208031344897133442593407562514728871060602418095450425560205123032154456574312084072057746942900565650363482400198783458919639112364612442069411269878789067605503850752547718067859073191478860102549557881874932173887153178331264456776497020955861771769561055356700707174862675084588986381683677755295457860196285938275244685024658285977934610774358982990652860205870350512319915117792151928812926136938801078127802210892418727385596634670544999720106075791163503766604230647395609342869770936340139986016544613457205720733217464323367605001855545897818493875895115404829198649939050029619959056437459428154267373868772757941973249952613755206209900233518482380159275329084220212337418109916780582598123020033520510836717809446970286214024566324152706754884480220973562544203546232513083232297050140068497333196114607397820944987920142593959392555436327363702719493480962280321260036135889660186884767019896968395418509864787338619087095917035575564367953031563274080126403467698719649702748894424183734420807457258407950854125961086363093913394480336846126911418766353341781556709906879258754912112194210802027991065813901837333227384240681666178195826745131911764893654623325770729933226619518352181283431748702552913408753832313334599333764416108)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080734083956028483959120700346537007,375985080566203897487365170,3367345621852282965716307153972,36749283285420354081916,3763492480381408725488492254333,3109780340941191465814249510014,22717170333585490824875045145941119,3763492480381300654490599134336,111947453569,113021064322,3763492480381408776077034001539,374776154674522877107836037,3070166259093691429063660082310,27747218134247849235592,27747218134218052375689,2476177510334501825987165656202,3723878398533818651929728488589,114094019726,113020540047,110873253008,302259497341767517918794897,2416716485041508486718147040402,24015403004543193405155310282773651,4129879201086446822859093709973,25151356598887265412911167240443030,29856974723800044570495402229896343,295005647150053973879329944,2416686261896018120991195829401,116241765530,295005647150034184015811740,5397335743342004957008384139956039195459458205,105504740513,356648170878889568489378980,34831632655246777521318,696981373615926283982748220930853237167273,111949288618,374784861591768861665694892,3070233959382329738058779628717,454574557099129818909021360,658865096222756314780510634852445407810744,3723878399124258614864468776123,3783299521305122770042350179516,454574999821002989960434878,379620269776376397172643008,36602447773617727247554,37192743583977506772164,37192743713720954688711,696981374102783361978372380764608531010761,116241962186,29938104371886057809117016161916113,696978714916565614411619260651752140182740,277154422952952319776017004200585204955,250569863037254002317940862994978313436,3733767409819642805337719968991,3733775873481043792651267216608,36749391385007697302757,696981374021574484519590694426090201552104,23909826915584906826986,295011108088938300936131819,29856974733472189105270564448539884,30507002266568192810809319411684590,33649779844097590301936,35420667275173707650290,36601258895891119215860,26861378024972473799926,23909718829193849738488,33059484033738884519162,20122527447360128641001240997893374,2476113429001218344082526770436,23041728536384761322409794609124616,3793203041324257920268679124233,16772098722737419833344466591986353492928369930,4540129834176255244,23909772878986988360973,32321614270791040505103,696981373615698460698393135481845781009681,523482737404368250154554643,3763492480381300700669818606868,256314707179050564649096471,304684727102000548824913177,1687928825440233789399876851799025475622172,3109852876342722328979213030686,37191554706249824998688,3773395996563116707419159270689,27451565702741574980899,436437274973455094019986724,470287197922664710911759654,459410703171527897864082728,26861197825991664506156,680637185043761743939122031412482794525997,30506011840789780536690616122512686,33060384698677232178480,3773396000105323967916474635569,85080734133505069652937873131429991732,30587141484040680792677271838561590,270826835159379685299524922,10385831803405642649062245852812608,1911609144309572045044376442177,1911606726310358863196350616898,2416724951802412891149093475651,374785156793719442012575045,28558900523671824005096054224491846,468280382616925646485327670351186534470984,769334107756460376655594215330987533598639027254728010,769334107756460386626832721783831175910887865185080651,93912854950733145120851641866281986941138680091981,93912854950729158167209321604846048992320050566478,769334107756405926824913329145345733239563919860897103,391706724409732243803739472,3763492480381408751883483223378,188758245818256041771140290495912908116,30108185147923100734805,32173968282603196323158,32174472685761461818711,34535655966782998517080,33945288098829181195609,34535439789602838222170,29517817253581004346715,30107896891158669956444,31584104822205691008349,31436639013189729228126,360275538129065881879254367,442485446296811935570007392,319167042423459685991585121,324003335781555780356019554,355439244338615427194230115,355439244482743809409619300,423142632894712303955416421,308303831273901293110203750,233350725623694065024931175,406213243949297436000261480,3723878398533872686328894494057,3723878398533908730530352502122,3109856503562975099229216085355,8600633083084024328786146398639468,30911660032861337989466484223645037,35049271596843900279592537636476270,67796956609947007405797159546214552943,10385831787687244639828752843969910,493256788495342665231177079,4278468278593876283036271449464,4278468282136083506145896502649,4090253029095270880087980479867,4090301392622498481251604567421,4090301396164705704361229620607,4209143638755366494641562391937,115168220546,4248709354123799555275068380548,113023030661,104433423750,105504216455,475112864947218479671547273,475123491568991181428037003,106577565068,106578482573,106578548110,106579531151,109798790544,109799708049,93912854950735803901401379437711653507212034020754,93912854950735803901401379437711653507212033758611,93912854950735803901401379437711653507212033299860,93912854950735803901401379437711653518207687202197,93912854950735803901401379437711653507212029302166,93912854950735803901401379437711653507212033562007,93912854950735803901401379437711653535799873246616,93912854950735803901401379437711653507212029171097,93912854950735803901401379437711653507212029859230,30255578934535570724255,34682797512225863112096,4863988756925355427,1399410589794942018487945225776959605675430,1399410589794942018487944937542182186227113,36602663928806581245355,32470161148247404025261,3723869934872273547237672064431,295011403236843491831715248,769334107756204456399609870718612343834020786399024564,24795342688717003560377,3723878398533530386369204688317,3070237586602510439716138194366,769334107756307909549989011791599317348610058834548163,2416735833167861145145346495942,34240472021809630516680,28383418785920231242901612104117451494383826353493439792404235618420463049,34240327906621554660811,220051213280179667255104972,422945898561433201817977802672326656976585168326823107794460743117,256319725251937743998358991,2069045076716193488387920479577202895132116,504140958497269177328211413,455783925712684010339964374,85080734133505068915752721102109677016,249913038346299138246847887147439756764,460619628919076135833966045,696973397598874853089400212283006481110495,664272391165903886098524722651838063973857,256319134397610654163572194,3723878398533872701730917553635,279812878904908069674180437794372589030,2047287610133179675142859125244639843718635,696978715322273227600782983254887592302061,27156778182317086840303,2545499727155761662119159404017,9220421119245622115292469123142331844787810728984415114744,769334107756204456399609850911571715267936388012971513,2476109802223759500195002422778,3723878398533314149815147075067,2337456890013122228009368131069,2069142770024421090915986617416159221913087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 54391398048903585323076575526083185518434454699309440109202931024068019743756788368000863706138985840414338903038563083124689639588207817710516193791284280249430436747719276642374935829452032083749094329350838799851157875362707291292466292545750875274033328503760106294290616420863643461370922569613449156933661986609318482763353841614734734348452745082489683565027868315723384895296655689406852173765824806737323682942916058822255289151473555985587274851110381941310870506233795698040509580883995425476640455075337170201766617850919915159361611146983216699297654921836692166632972554709231860461786921141479491103052095221813299114820437748166567750645003895619274774844828349516716139903043839165625948937060203715552687939705140354699532728354511485855452601357767516487397444607648650223937972447933243310795923726528252118272315171975171387111608115143473049202116407268016541324983680038752087075342558293624826549453388038846523683163087309867759852883180562450740951796752339102020963484660960615799118438988300103864576743024470255981664412834581213760842476470118604113667556361209561632418566164640456674951529298954500776541449278588219561437928052308852990227315977316450357894171571756107993776580452893262861626491221991337975278371361618829718880501429900259323166942481622754303289104703202806703536231359571991493761398921522913049015427255689380822221968891311292341247925494086878909181942091166924890940089441915628229699744048055903639136608695708488800241388155455953479678205839810134341710148737956030895173309040070298714257627992647885152364578001171417425441511337642743931386719743705484027149746599212023452593115552970029881525437331013663538788830275408207691645821309798204070977570990569635728786215050783575146546915463478776172219984280412241688786330850645227161330045938449311922168838135332565644476301366105886077232833785214833961067436100770567811700156312715423821649361130922720801673000942005779984072271379327694409331536913967765782848857943561051496526588576939972800195702843633112691931286824178847172926366051020571436068750026347127614818832420180239948082066548393333391530669046028907048660720238371361297231267867300519536448741221035110490172148976507322834334332337569725698440298049297507194272382025454149686315929898937005303642296558678363831473079734380604368646350950457685753371861447423731338514392843045350180154675986498515318090708496697582085984631907372239903985437147553205737047220847482429938633074036390762766148073760056923348376008651266185819084977283598517812101064638511726228975794618402659540380210554461629356290616047538492705527920984479995162266897032320731956604532082090286097910322425834250480215997885731590891680673061024524481287056284935991323203302062260956908192347194565014878090329010771289917400804415643710195973763599247541316412044371535431666320217515424004452147828127543820574439911014086692498385913483970367626825291132270105459252291728564920026281191449201121597642836873977323869267289381789595096075446833849646789298383376906730308534669543496090685922701692321302350710033542191897250678027656958717356460015718490975373640873480863922899569064581042664696314278287648679411109108777949000985043377372092862502684053480279362147723620818048873795080297793657891896708517597607391281945430226418500336470989058963171581673879903239557803107884349119892473052711467160787782781407909685504006374356353495822497351686160859672487887209171694161483527903327830811506295946228309159848404615094719726079415367985383504627772004979684643644686755738635003531056054261146678069798442512157366234588715885039604417950761861701562535357402847390890246276521870054682038085857458114320164005102317)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [277154422952952319775800802829289526785,2238410805652363463629657445891,424343588729932424191022597,94767060486,411048357058066173695497736,34481304688683962324103683634533900,27585226001110549700297291700278806,2047364697973484414159784232609026472023576,28883389355890008650011861386040859,10170294133399294109311005329425288599973434909,83086161804701564202666733377900811811,25151356591633120091309052928169508,295009337021220287104063014,3723878398533656513547049145895,34977837326617991583272,24339961177118137820708011818653226,2416730997464582686614689027627,304682365432396758633715244,3763492480381300674281539540527,3109856503120181183861853427248,29856974723800044570495395517994545,299846662153940440689710642,299849025048558531348534835,93912854950729158167239032165788898118917629548084,27585225980556892053241344731944502,2228553227175809090344280790583,1125473186273193690495435806302118689965776031868655163,3733781917667456045622029194813,295011108088942715088803390,295012731672674566862411328,29856974723800044570495395249559105,220047522958479643224249922,2297893588806168727225953850947,275662538654002191240336965,34831632655242214118985,276876482834883922386097740,696981374102832883206426034821534257518157,696981374102832883207163850541287111136847,28042438110221288937041,696978715159984189434856885181354175927892,14929656121781454110424799922886231,295009779833293012843763288,3763492480381156550297638573657,6302385010740789655549909075894095436719931025368376251994,30587141469531504705757496295855707,2357271185524969736273956116060,2416720116099134423836301366877,2268172147088005049414071228001,290175256083412164899935843,123626479682905264308842688850356737637,696981373615817302942164531988236096935527,304684728399169200084915818,35421784130496021436013,34481304692310739782954165007095407,28883300220580402643788181124978288,454574999820996384031807090,3892234614885201898028365321844,273244834714925284021343861,37634727000958949561975,769334107756204456399609751871532573830980326656972408,85080734083981415483268999769270228602,304682366206947704148235900,304682365954746121257391742,3763488853161210035830299432576,10142363585037494817379169937856134,555407955725550533873889756378362844354184,10323273131373531958878941419881065943535282471914682128015,94767126160,222466703393909317098968722,20365421138231644363140675460994710,5620305079047159135321445132250311042361595546,23203690676168342795868127764092571,23203690676168195185877944975693468,23909772878988867475101,276870726549892051369924255,3070240004454149668973682398882,274454203490631046900324004,308304569143664240955299495,10142413177601617588666006243120811,80808416940,2822633862414487352197232596653,30506011840789780536712614946051758,769334107756460386626832751494392118760014462764062383,9817280530721006149050889617053360,36602664199304428951219,658843159579349969531205120253056537892535,577178715886279451109385750502753301632697,3773352469772257303688146196154,83086161844304760256977487909752542910,19797493857452180447155474391045826,276872497851704879334332099,6302385010738826906825603979886365588910326102389360727958,11463971512387371232318446016617885513248741287,454574557099165003281635245,742373053446987349042692140877071772553067375863142358,631635859755516942799583184777927449515993,2320253655825031966588380003050279985522611021134771031976630535932743383921700071500731143407983773704418190491342018547,137389763020441841263705916492988984742767746619380,27388731448309555259972595046669684275394905528281081279430985981466318847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6938782545189093194393649625923525335045771780253760456197947534878373776332125596504909683678819016970348914642630836765689558866827764905159541681575708012858790223404697679166708054874451518843272150017818681008517736450336877294050261173588113325665930179170464143785723051019911573238724723232601723647415669397101717154084811741802424413398802095707111106013274876046826104941555706467150744795551758716726857992848498456678701811364559546412265584003572111668655125362316071189415372403216500162681158159884601132847447956109792282628581905453961474761584345431545714787896208752632683553687711066807192216848479245621046430745177981313919411945886917672772210952877589984208095250677902799282038892309084739292040245952566596358673551484627232459325339616511111137622281483383738493152370012137956400436142795282690453836128139672407564400664722723674713459188801675360527249939272194425016841689916410528918691848044273468811481218969077474750673657348227803665943781367904432293178237371057709486010720627388416973875214299545478892712875187195997263594480376243469032407051297794116392900811342107274219354153664044127218415853487531274546802222114163829785659286088159910006083689108616171038213518357997009936146654082145809648157008169205962430924656624492176854852997396246455006587911516509412382532238480436332106232865820511362568814571163847522038199490534922196106221538701492153696956505056452241959868670432772971621264173799571380401999062327386354942375985283714616257825426193974383299364219747094883664042812872792619613451615794780722616468048466047589463723659058036610661847083597919176805434564874355058105532540558261458236144530275406008360292334756473975625939423669335389790261318903834824070203466095037967775263530458003110557621904591081959078484812807614332586588326972703334235691933156077624866904352805676097757036802967606641327289780019839036033912604622386442999357397273863199681701924708098019645996747880341197268355826548782972482820341443370399357312707602214062237247405370743956431636730151988201647242346939078079689927099910889448971476162790611093857660903413153425221006417894578678567892053065074347262005420455742106610738409765193876448932800689884800605096374074948054522411396500677820149244062944058276000165839197060458254360856377835585136648576624405118174698265097330710993864476177918929616240252854331688106378456953558101233817218966118577373395787268079959796335857803026883859591584902643877496367055888712438516073635746684627840649370851898130849395505820753152591114101602946538822768177988803248337909566297972691016689348419345854378092468076503823493261195274343731924808108321722858485537175889914284613233164865511337022785267874155536073662426109124468887632263627944776914343473368837095986656951045847595522401085858984500511393128066789313564988422361105625314772526540102144695974982267240028362532796835824768171789038797992443063271037203693414038897284734489302658656721293244964149996958499531285299827429313450436705432022657006482968235470883214855507632036646246166591128596450385577978360810923221262520500904041208764932157093497156400596681874353739738693228588454705567098964806679593388815364408816)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24339485793635942417332290862618693,4462595629039074310625894534256716,696981374102783336583550101968689448753229,3119763660248158914107237439568,11463971551600165015453246846842995323844139089,93912854950708551806592987289005441141476550383698,14280519959915987949061865262422102,23041778062448813709110373809428567,479958309151519384916858970,5709671412662073875523514545575574218505492573,91545704542,302267762492004611255801951,5040545601560716992998840440027482803316922464,285334093019179959473772641,17363565088512509717354553282828387,3070166259093691409269766527080,30830500685096632955841576960923753,295005647204103770776639594,6302385010739942003975892352074480036339085402115280083057,257528356446190115056556146,3723878398533872664338930374772,34805427028982903952681496392341621,67797524626382444011397843746247809143,3367337155682124784364033808505,10142403270453787094221273487939706,680645161303885141155063788009755138365566,4129908220029492986305797822591,1911583752734730963988171495552,4549776740750834767195380836799654388824152193,2416692306082340262380816701570,256315298033368850871621764,256319135028193776497268870,33059375901157869918344,33060384775652712028299,30831481242416236046875731857119372,252571494337873805696006006368588175501,226094366260204621716723855,1260165177169609706096111527340017896493736958324054161,3644650234838800546445638768787,30505982130228099259251362005555348,2525689059306924797475139557525,2297850062753611581562071128215,769334107756460386626832355340281215668453606188521625,2047364698541441415172483304642159219185819,3109856503120181183866148919499,2228525421439308221874971384012,475123491568997776618756350,109625647023088057056655272312153294371911926683903,26505307904401227366037758542820420158992807916028442921877021115150014738,34156845574283226997105035301394710,10385831803404314033131170755811615,85080734004727865674042408792043952511,6302385010741280304600083507699229631207797975529593543102,411053226980487224038824400,6302385010741280304587454868114276430536602187696633059797,4159789244383298571029137234394,1350381344877154636056564362237632893721059,124233214974728020690721626303670756335737672767991,763345967541129813213624608535341648936426357427411455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 287414336876934154388453961582998431734742996344824229558944229889986575555439159848055796716948231899005332647453173909072008549908271984129032378144599758100374970440078061532626607055111266328881308540637397144224339416767636191797933469804196964120633352687039519387757547394561467870246623360404171797167849227918534160004922245323677277829622605068095226314766797936863865272383506639964015444831599521207928151207292255506252368824669015723682108531997891911976604533843259720977820829755118577500096835146215329845921074494958049994411174887901170397376949557075039577063185247257311842560538843327292272540491291166341025006266084593610831861406756470016990836512334270637773144971056305728166226771188092033827087265664792809416023085689931214151739179793583665378935113387199376073612271270285186830733499973253590866156301024586841208045715089839425341952827399590232644719719754950560510036508861442296997110090217265570420903454837315709175512941166797583226187699808981610617399957667457754593066726098667636295570255457778234280914431546322814545791168316513923276761851423912584501724264111357809518989687150976787261567190964072318442612409233418601418070273187658231881713346801605602825311327472514011512424993823732994213079190466818562352378536636921695927469731239517570647895976473020472444953639343000929138908196367033990927965008697707449932212000856506475927778601489248653127739198790824031048955081485572783050583914533638408992293523496652429622155132299285759689062596944831951760917459118072371013945449230834055259074727822277969957531612613483115752409815480408044544789190221051736230256983894145403157678942754461017879130746899416014099571765477613531320214798459694177080753310407574192738638547467720324249261842856678656372467481580736299280937415952406262601010613346320959704252667454465317131264651397538099934162211337982238857773677453075969993234216832659713117162003478336517382316958376834718111512808541074015453964113358871376296213997204998795585228463877164326062602728456564861523987604784116678336941767632898964645296186865452125090018407851159305032676519476683800069904641512283239812175947952739175184730039354683442678384457883176189434169647437975700334454050903908169180910456222267183410247941076371847859817956316106826651341548786920913799576629982527582008954569299325403980991474393642265764819598528396754458323409388481701240561879831471117588963555347328568683517988136156372613734726972732906288137215048586098333306317437357122951858265369041151822923266960620091636697388704252235036726452926600933247644512409750669124318440310705862250208898471047017899663338694204182345700624012326137466029806333452563373020399332145094443538440247640179584957756983424008040851863641714322493513301313682305177943958220663085765076443828089345473451934279377681681889250937883459843714778418054250078718275467990681503604523111519628347640243033004861009066901952707696528843479971818670308779547867317043385898914102882320801984689218081293849346088)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22717170333585490806856248589949537,34156845574283226654767691946826339,196735561181581219042491285537764317820,276871759855834540557343359,33797912333214169733886,769334107756503943432627381310941117090795651309771763,8386082106241005575766353622873513864410602494,455782891505949016371010559]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12368610348166913496075835768160339652757924623944093203965060095778434533438840707522673531804757130373131281836334868792276573614890418345319516313086756579353934736904169267756182377307333307211695687278009812791650306993065962516108449899561991553147206068977361100962612649642859006910152174874876376337238665700836019160995521255397772962547830915489497248136198289501286573588602433865565566741524502744847390322254219475280867111285294345681552672345999377753716110047456998878454912445425174352077453728587944990559484738172116266793349857815286120522197388934370604855648955274660877102378904322369643208841031346526319719623010337133172026372007667525194819286635692287950379633355866153685155211044516508522850427992111060080364240235937333037193737003269033352113402779372884340096405874408678683501015291885000108343137492797612724140608078235722839500223839333999222343931697918549550703728468576967013834700869952117577235910667453255912978138605817286449844741456472508445037816364672567844525654156205977942702666797194092579362412563409560880015646573481756891989805394870250501237020393488773319443213107667167715006133384117171340012775047444771653087954324630844786437685910887064997338760290382537551931187975272237325535319571051248348939933414851097545548002257973656731961613229328856301584569118451473704816480807855118023820141012257702151532599937043689617491376305315697427834244699650103537931842095844949488392583271087658836413882096600870539630587707813120514148037088325385759249142589496630064250560177639804899081317034672445134939698009009100299235488341053585869954178944421201726233905023384449383303841595754337710988347780350775887367509949237637804311734052764988499679276842181451844663788092811862064139379065429656382145185576267631471221452086253658913462464698888530008063636149099873980285664827653432737501433136404555039357880536696156011425409264369072578661441406458412392057872019496840932283417349449061125257384773571890772440762753787479790792928041367038003856992575517022870382219098974361130563882117285005240205392714362707689072019319488139519137771772551097508913020199380971733740722140267378950059828288444085164678849045625688456187697347798830554943273651650267614999139127214041154335216852135738519025714330451052256040112142856825886772198090763019775274567505054074570658740828151430614351751291241705844328608064748121603774923869542242870668384056889337358683738338844428220346013915759303036736042393065806551603472355333881450405605661425330602148092992531145234186641525286982007656226067796914903006386440050965713801769291842312604365041922435660420084444580504192656274431962944677322666553005026687467512561265114861612600788685797125162182650029695283071439498870214845661619379351333156864536103018229501147600924019410054762107473378353019355773)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [33797822254624552360961,276871759909884328860097538,273244834714931881091111939,227305210955804590183980043,37191897052389272591373,3882326258719940343936451812367,19148456740462739556785849406528530,93912854950739793289002188870281797238066913352723,93912854950708551806592987289005441156874278411290,31436639006588096060445,47815762257045511871519,459410703171512495842434080,276876482798848542256012321,454574999820961199659195426,379621155166037737070304291,287752830210208947914611748,233347625940143951204359205,308311652801468337530280999,411053227052551430178741290,1238086335987392001253194374187,3109852876490368361153159928876,3525804362961725590651708677165,3367328694677325181649181908014,3525793483957514632296224037935,1911606726310196707220949703732,2971128636475674098945734384693,6302385010741101642730203872052208099954608960241245461558,3367348035571725408464978877495,3763488853161210071018967538744,206045999199247288744255341686135168057,23041778053986333224013949181926458,10142403270453049909069244167625787,10142234890053606314054211425573948,15091123008167146522075523541244989,10142403264400598490692155161222207,85080409535713575534448336886492699712,83086567492511346599498405828904492097,85080409565416877166995646704291880002,83086648750910034172654521025814076483,85080734083947566003203784101304638532,85080409565427757499354152972433267781,85080734083962073113039159651401112646,80425190378337409663526048580602993735,70456386216586847059251190246918003785,77102688553871819059429653044181703758,252580904514281318110729845164036496463,1023691663359497750948041213714282748484688,5709606065818255174862397303896967981438639188,23041728506159402204740819974921302,422945898561481106918646278568976829721885802094166849750196690007,37191914939240404425816,19797493857452180447151076344536156,2268132247813176961412035648605,85080734133499024582000645545273891935,10142403264408420504685349713517668,2416730997464690779602815687781,162184314905402554967696391214505008232,220049293773888312896593001,249914336579042638434544783683321863274,212796772756690750714387563,430393531643407235837729901,2337464144601003531920529038446,422945898561463142872207782312629036918719833883786602380223749233,14929656121781454110374215408589940,51629138007981239521172067124361698868732249322124335424740471,769334107756313354067859746819104579870336409392258169,23041778062448813961316353404705914,3763488851832612035582506212476,3763492480381246611295070231677,3763488851832612105955277446270,276871169560024181851692159,295005647258153567937764480,15254194488524990819308924599704707,769334107756204456399609841008051400984913984595565700,32322569069099636366469,249913038346299138246847882733287087238,290175847388020042164214920,257529684737870812538510474,276871759909884336914472086,2416716485631804297076852038808,233350430349677100989062304,36159095574647381859559,227305210955813391914638569,3763488853161210035821708483903,459410260377623521054334344,276871169560024183193869705,769334107756444046425782097154821902297137961103105441,28558900518836120726630940724338083,2693850619857224027070871641509,222465965398034580274716072,3723878398533872686337485446572,3070237586159788581946303749549,3109815400085126236027799543214,3109815400085126236027799641519,45749042318667342388657,24015403058946036005546125238115763,3525789855851890215112350801334,24015403058946036131662312263228855,3464772801014255406364262789335542606822853417649055171272632114027962,183030554948297055543514136722925287085994013686109957034062877091026447952313109138578877,473917517606792294112370110,2786653352373471091400939147295055595141657980730555195686273295614660746242301375,3723878398533530359980925164992,3525783811222792113366019251649,3464772801015408004657096921616799295919771656582419762217095178624450,422945898561310474409700047526311028813754145783316570263972355523,422945898561310474409700047526311028734518727205377379462746873284,22888972665525529214222726679229330398674829641824636355673425512295808006845242744261,1176403966683650554908897182181811421149092143811403206,1164431345270635798202972596032199630652070744419343815,1200349209509680068320746354481035002143134942595521992,1185383432743411622438340621794020265319053235042262473,1176403966683650554908897182181811422446287185498217930,1224294452335709581732595526780258583137177741379640779,1188376588096665311614821768331423211646113543203462604,380875801925896207790627878920907808808480899810875009350927078915366124199374,9637101295072465345813685716433399175484177986167229029839,3464772801014255406364262789335539949259287870376950222957429375344080,422945898561310474409700047526311353371921886057471332575470558673,3464772801014255406364262789335555899508508948670897003821548886433235,422945898561310474409700047526309730660304093498596365219074809300,1176403966683650554908897182181811422446287186303294933,422945898561310474409700047526311353490778638415235501508129922518,3464772801014255406364262789335555236030444878581303889006627876183511,422945898561310474409700047526309730660283539693591520684290645465,295009779797226828402892251,430406665797251917004545500,295006385145924310243319261,183777976978065778931408350,51629138007987450903119833759866955197020652800250193648295391,19797543379889602768805351981325795,24015492194255641885658020816920036,299840463885652532904369637,218841106670827722264288743,3525799527258447132141183704552,30507002271410832065039536137477609,24015492194255642137883793501068778,227304768017763045266857451,30505942512520507732433790361705964,30506011840789780536712618436206061,1709784646780773366659653855012436197449199,85080896402660023916952910240332815856,664292329748109851069134687919590429302257,2466271563903627561578576092658,51629138007992933809229846838431053307209085503911430420569594,642511599809138600658772494793726065516027,3080108465919231488580385447420,411052931922660649335397885,28558900518836120564490359022722559]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 387655014489445244071548840535601840691792909639742465175207280027875678980574780727805502320631554425612977197131751584730785866012018198900793410935362494982726857176691571342393415010074689223691373817384143534358327490312441028112335604146512252200756163474720841003543315828339177225283143604264119894765204271421403730186771851246930696356861274790670424426476784124236492518158154730164580246553946149739153304608654442424946595648082346490566383118300658812526921899668863521378430844372198212571494717325477347976517993153530408086330491385040137242922305869248215827046754235489399915133304479538226603054739625846301376814855143634078254150697040063988880412778893792772750403542631293872020552371608465033714465345592322987106056567177392761054253066008160397066604786179344779400641882689010677441958976579055138014236151940847959377539726430489572125796896752754232435328893852396183608051040523924937553843900512960280211623226958478263258481667673385369045120443232329914256285520363560144358479521192420411707794833078678159445144618820960864658309366001106064760007222014669057474057737257277463707287057961871612735060331712449777729948400879059196811342590461734110827195999622341188485615983860058087266618912357924366678865194391705686718312013753905604485400953874578299941207175379261032879360729425498150897437187647838571026700725734748716157355588631375777339020945496311710549057861185392440336711156424207017559122223973982093316984545887191627122224124724353433730674043516227875347036825803138828260176624044064394529686551920848919724146094558956373423551310392922288934416520318483992698762105790364223552805191382665017108941531818304133712079249905945045989973006480553596973961338926745767113813569401898141300250331012618090315774191502661577313974865280785207004575383138292549701888364078780925925959522886964185881758479504996177985922316534369324159997477470587697219506509561563228727805046446219184201353699777249606904138058047789852195681285752993270009935289385199436937509602973236179160382861211780234930594894932172571282257693357288170901420333307300627222859738844161225198720082034415584004906509300546333281213314085186289093228136086420134939407510583302349602638602853453804930655200254373969708170092358442387972117404156103333320772870418484914283728309199672650750049868005750821655661844830357741397128159569999873938477011798473928484270714069312869888179773550282684510118465165714368115512732389544836146998030160614040286550133896471305627818958442307838586417482083455707569457836232914495240507655559882975146607953584948102730043523327882466586016952445619830239987778268788308062239092140190726981450879821895434067529753095270944223248575922617689743998990472528617374609203461434800606278868289876096381583261990758612991644772438671490109572115289902975756121228964167528938572940372572403903882017095788219701495614057861570340718067169236933685346924739310300482720806588235181001649576720319790393744981459017071734546648666950904613445016030007625347539694990220965568685007781449051721701606323994345703344036078547550131070324509707855855775008783966561773613640399380745461183317141860140935376764873999543935642392895485867401621238522544059788870984750262550368754568547450249476947524972708368064537745025066289030663537900790361025780514403796026962749802218012568172938495059315210430712161567086889363958615176171838701276072525379394246118033246306123860602568429588920739131196786487757172389357548239717311211754774954)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [212796772684580371794599424,37192960000856573124103,37193104151254522699273,257528946742000473761553932,10385831803401509659648809564413458,3763492480381300654490329718291,233350725497602075847040536,5709649632596343253978325380000187998443970077,31436566948994058133024,29856974723800044570495393638948385,1499386306136449479012467808034203951808501872232331283088155153280852748765820768357819031077,304676020545159097721560614,304682955638128525574446634,2773151323824055724554484129323,3763492480381408787072150281775,6302385010741324884299781014397302267752939805527015038512,3525793483219698919139366247986,28558900523671824005078462306885171,4107749086650342965,5122812812657183036100033298074705139975103973255883532998081937022520,25151356648452781277227803432656448,459410260377588336681721409,3119751560953744949054744600131,28485105911587224165957,27747164064665387048518,26714002272551601184327,374784861591768865961188936,295004613916182279050862153,2931588309728621241824291495499,51629138007991106307642551551834599233242167222141919235841612,1822467788303400159957789875789,10385792179652536075982462998847054,10142413177600879592782470374497871,10385831759876785952599403114962512,9817528122355640828064945041874514,33507134947786305012361049418702419,10142413177600879592720896649567828,10142413177598518121249085675249237,35049241881443711800614141754646102,22798626846204369433636498041347671,140908553385004486398664453036908519001,83085918455395565346629861907813146203,12489898257260267394153936120323303738756767324,33797804233626825137758,769334107756204456399609890534115748321363561252298336,256315297546889922573344353,252571494337873805696006012978543304293,37192960029470453767783,3525783811222792113367361429096,4468072241212071530,29856974723800044444341829394275947,2525699947904433569438149090924,36601619232245187124850,51629138007988548635197496852246836434367476155633338642472567,36602375751213432479352,33060384707474399075962,299846662856510779992317565,3723878398533872721526152502911,51629138007972470020715337832801639259490587105965299789340289,3464772801014255412350939897195465052024265560894785679676011232632450,180784176036588914836150370941794524804,276871759909884330202275461,295005647204103772118818442,295005056854223827994549900,252573441568038000027763231499122253456,2426577691623741265414324330129,251482546468226288100482710,295006385127916516320353943,299841055298599695343722138,299841055298564510971633309,379621155166037741365796512,232516966694242077689142575640318440373748315852223636823864183740487736368801,299849024292039552365534882,1633476334599445428892840872563091457875621,273244834823031467629715112,1822459324789465032247671529130,24340010752750362258767647353642669,16771162286933897808627440287483635780763786926,83085918475215905487503445102160289457,270826244305052601908141746,167502200493724422088366026000025689779,257528946796050267701943989,3464772801014255406364262789335531972025242322689798009984048087310007,1938410545323262848902126572510722506497720,98524634809,256321348637542010306764476,24339961177118580614634365438303934,696978714916545803743623462352656141950656,23041778061239888141703923252993730,299840464534379790750064323,304685907909820435555655365,3109852876342722333381017640647,328834907061401578908131017,769334107756204456399609751871532573831002316889136842,19797741476890780271250157168893643,85080409535713575534448358878604598990,30587091961602520601238041477127887,290168910637725959495098065,422945898561310474409700047526312976172697958551930049763823001298,3723878398533872699523302989528,3486185447329408450459689590489,4090301392622498481245430324955,270830672082138219718516445,304682957223472556732751583,588075060921531483399199931770689956388578,37191446432922193010404,37191987073785223618278,295006385019786137281601256,24340010744287881575528233358892778,3763492480381246631096749006571,3723878398533818643129607954157,81852477772636806940030619609591205617989281783534,379619974628471217819819759,2476164204180808097878546816752,22828264262643475180756493494641095435400640611330214665199415639701061269859900530424,355440572648317116497338105,3525789855851890149130914537211,29856974723799896996555999982034685,29856974723799454148540266781777663,85080734143412216007620714575462932224,299844891680778949317238529,22717170333585490824870647099399939,2971186667128732985183248457477,2258274672583627942038856703750,1911605516498933390248392826632,1822467786679834455706182000397,11463971551601706587523058232720026009451896591,1792736672964331551774093549331,253228318989209752806616308317693288215,37634745028551598251801,301050276248127125394169626,308303831273901293109583644,30830530399284500837738257286864670,322075131610071577302095738096183480585408682516337170332688584027364661600044,4103816290599479792122311665905450514641461040,1238086328017407707915699920690,9817617254039059761327089031880502,23204007592447390921342438517284664,10142403264401188930617701942730553,1238086335986473258133654642491,166170781997705939498175191244393881406,31584104822205691109183,25232436770474742363320628578230080,769334107756400466354278294810640966259113435688476489,4192877697313369798442044583406053809145454414,257527913670269359289573201,27585225986601521151314490605477714,500954137036049502311660617508715479310165,642517583201160738647703952827387229183832,295006385127916516319829849,769334107756313354068346534563994342557773685482463067,2783033087606305017447221698442,7672305778163103107055169209068881611227537293,11463971551600165015453246994416947911906959311,1328605934365323982373191078195104175005652,769334107756313354067859746819103989538420271747571689,769334107756204449749169496018279100196552558324391919,6302385010739718996523907045942099882299315397277088915455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 127073699784925157646183238216633875560165036972687803530025396229615035147837564359409789632966537942083819552676959127674777064468909803378869488685216693061882154150807721032285180344370992497647639356750727761189686285787830239792687641620612216326458585074805642845112491326831650676879281357792250580200699370059174213383253786485710517918265283738749045871817862472082833959552812797559100906972003915640485175660602286821843409725604653070313309171842405172628428548370945266447212974425055624057664033568320455409755842980006338047614569177185106423364456566709342754275420184121299640753751868567127924915991339071642621330472782197327346232695259749290282584992535562952389438289037952755542771145817840263653000645098244049740000701271939460697040175804343969194941250186051453379839343025023182108521723866482719575664956204906912270521037181743472815312557926215350983429879754282342049184826969733349776539133515657801324606635064654118002500819519161995400106961748151371868391101278730937476411128010123242453643647110009301566903277097643378665000671470099785476527343520070875558183243406239415898396089593115623368371295715858543006823183642795731311497712106766543292786815134316505077452804283958762879564020315883806317691472735043783193496398160559802026166807424597845713847700267289144038836245593009916309718367441358730519254884059828550754607788676617851565023048957804404619521510060438866628862390847977871181800408521212951777643573799829622133233556392263103761692307478132103502501773605544125170463875860952194668417066761927933899550506846717114741914097127220245217842488504296937367104125672965739006199042713009793704969151876131337951236410477658129844913848812531175209082732188306815740794335245006192722293942866950574451347223898192802555973715810676053680262039947751427557281677462629628270759407267526487926615092579010319454231058542717059151170903808404781005457193044589836193710822397081264101617221922439031292542861621978048268198703581704638893869391913873270016520771633226266269558185774658471615211582526316399520286157102692847191508131151781698167172844834363778625316420784623910575921149369036613697444963573406076330529768941198974101481081501380538056909121415230779701042966873217227480988726506901859799631859788816227958211907427624933268279336231310554405918576180107903557393907633758633665370267402797242108668450764132897383871638061425021964847405192233884549393133692485691048873928186520203694301749723157169464715579478521265895960036366750451588868649371502907872025460711942779927751678466448838212827614422008316004512010064223199427442301176015064620626338284467927193039933794481096867730221167215866665312336779740965150967045185783944286319007228334666581867011634210934233761839801248710474985228480057307096538927733528770592666393684639236500530027716227840347709817162667754778903670800847403839710984459602304422188722138560156141862129171619008148215247683094899080571423373554859195385447575777962846881020752695899985567936590627298822291762017640397297618680164984180284337292315816347371093621909206456346645125371602579594985250086478915861080586560700590249368541351012039479028583515061981071136615321341461288048505243200374896749699306487962049765439293565771576098871361289055181922772439837485604696441344709895176099796860395831947241871160130880727363669490709183832408477392398781708450048842477736396775060502079492700264379190502094006724571302644943475733451406243204562620714473484600799780307722409898414)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10385792145795528748373012304928828,15603949495571230333469404895217929029073106730442808718955377818836379222363062083646,1267801728500530170732697526336,1399410589794942018487945189748162583470174,249904681042742823795219638687345451105,22717259503954093588206726867984482,422945898561310474409700047526312976311367796019207835337696419940,3070159005391055660314035691621,51629138007972470020715337832801857156282380806323177470959719,51629138007987452508980404328015800581258601051980985306816618,64472426158248702742460201314458149025,528174730681709599561269216942865997504679,1238086333625290016693999673513,93912854950739789556979400676488704929988752187633,30586834430170941712698260366958834,85080409565408413800796561580231368948,226096285136198762739933429,85080734083981415483359071761817641206,1911606726310358863194471571706,83086567542028948170751430060726690169,170826488012077883116204216008562680269,11463971551600165064972058820123596018721104334,459410260233473144847770063,1399410585007946697374814692986186245054936,3486193911581033170746695655898,10142403245061327295815636929520093,1399410585007946697374814692986185170854376,3464772801014255430312064313802309451378833309588570062382659287097845,27831211658552812817664698791686617788131946029561987078452418540625175039]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 569183256206352209947000980782790294545538790397472296537032738037313276881955152805217273622839075890899660468087337516429892932746481833679818614972148890044828781941650369477023730919341975073198095459670226900197451536244775766123775342680503728994002943341576882380379165243489484505951093076594831375003612501259219190904656904751713863385762442317773835602160480148287820370744076162646029308046071359464157461562322155466767188752721618633240491362562124544517773486247789550374464737537385350425109661043787820018883714474921890554554928515378514742563611016754241125912816755382747120081891344041630263102228096428096540964323314014033340727284305769246251651574448185734674022976428428967938798411134649077993767351223674217645227054334188516907036836363158653861097624684156210208410374204851842044808303206664288637450394012920219974399009998612153695401812978534110440591404941137465364797099466402056581995575749063907316192533654194829281543495065732975294867680270394373868688303316938444130866351698240214288461863098078980993822107034697275357377509804142315429205395397720076902432042718796034915042382496210349236035786641241260208818539311466244041350667442372616482388727995035380952230514924061634590948130988317306484731871410241521607956556239009027297739226597237100083960209036412375514680342046036886144069246735388001398479378697429576570528794627494438709661467581994298355613845260101780139342165397877496671983918435084784161653141553251402006845985028723573810978369331589712843747824444966596412784261048186261092207689720229354037602970328335933403989930969576910792715038466601949205302402437516583186599024820303730664174038520637693072963185836890343779714522926389430874518438052500756520302232740077852235079075603205722890606997366934918784578576398317682089586212489585173249056804879741604492632945550956391489959592436288544100416940481225969235985577636647990184878465561528456271111913261083342552595667763138690117978281087157798995111672842703439831743240347832215712415473621953817175073925045744835640549742902586382391674654002696872528891317903221530875770830767674631223337983445079071473272752018864477009496950378166347530857029692397464445909891803991958839182465365406121033597738498045085561915520541069315013582411528860499483179472714144909170807085034068298405281370147143023144202735211860411800451081923074810088946578709325658348331239061535026776658959893215647333059620097071285281783116832360041034969979505100546810184201643437582659033529592984708590014148217399037256396628007977227209927378238826492992105918177237637253270820836490667287215567153010604507975867165997317553629909024079893851281422197422212847144014709488671982232160078508552001077397659142798309405081064371469563728009552506385672945966229320736467121329892097017370545953697732969743118220499387206151378937140168104399165880565782814621)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1238086335986851560501816894027,11463971551603085791376106546182753632969433685,1399410589794942026950573663132743068164694,11463971551600165015453246551821195332369654359,11463971551600165015453245961399279779877102168,6302385010740744830807027219812757133124784358027091649113,6302385010740700229317959873399517842265414664134170387034,6302385010738826939493376467380989966046090182323804185180,6302385010740744830807027219812757132239232551695634801245,11463971551600165015453245961489356176645038686,93912854950708551806593005424811358900561271726687,93912854950740457741097344528650845106893934174816,11463971551600165015453247732286710859215282785,11463971551600165015453247732592960034875777634,93912854950737795714936204490706302810282387710563,769334107756204460387780715154982659293984009064161892,11463971551600165084785144225469792543713927781,93912854950708552212251105854452732776971951809127,93912854950708552212251105853862292851425170301544,93912854950708551806592998170370871392056525595241,93912854950708551806593003006959683642505903350378,143603999839312811878527488059303151995738787029615,142142498201981908960323803226586868976082854486640,146527003113974617714934857724735718035050652115569,145065501476643714796731172892019435015394719572595,93912854950708552212251105854895436620342471565944,769334107756503943432627381310941116838589673053266553,93912854950732478803002583639187535828373409768059,162184314905402554967624289635704152700,6302385010740744830807027219812748669758495249291411858045,769334107756400466354278314618891849170678139378344574,6302385010738826939494705776555922434730873840636077154943,93912854950743112626968862966171072534030507713152,93912854950708551806592990915782899936961940955779,51629138007988548635197496852246836434367476155600352753099398,19797741476888418943878138688873095,11463971551601706587523058232467820031195390601,6958529483315170237498353892360519950415831691,769334107756204459722923328347279574325170629965652621,36602159508052907958927,3763492480381300654498920669840,15659694097567212688447393966236310,24339485793635942417332294083846808,3109777922941762106782305297049,272039746142370141999669915,6302385010738826906825602762793168854918284514848894231196,51629138007972470020715337832801678878408137884447374280565405,341072271250568765613775352824171340445799077180395072035714416706032237519519,143238624429980086148976566851124081390376641110689,144700126067310989067180251683840364418829740548770,143603999839312811878527488059303152154087791141539,5675491719333770987251816375865158569939149913353845616443847451681444,1176403966683650554908897182181811422788595945575457445,422945898561310474409700047526311028962315412535955985446843687590,6302385010738826906825602762793173691211930841318336635559,51629138007972470020715337832801480786238088111315094249546408,51629138007972470020715337832801678878403562659573726691369641,51629138007972470020715337832801867068267537334282752586326698,51629138007972470020715337832801678878409466374293049215460013,22342597039587042913026628017935215708740083459501434610607551832211767536134642770606,51629138007972470020715337832801520405155638889819156556948143,340167645553402232837028704503790966203818330337557415145331388985250553832113,4799293452651375193925138385537020572802553810422676359604117682332338,51629138007972470020715337832801480765684283106470559465382581,10142403264401188930626498035753670,1185383432743411622438340621794020265445195809270702792,3109834742898240070094595465930,696962762638974773157689732799422651572940,9024429349095976924925443957699133846283950257258510033615,51629138007972470020715337832801460955015843865706966122898129,93912854950721180364988893041999731211642590733101,232516966694164728126964045989780560590851132107306309822935221159754390807403,769334107756460368678927988128984641332572605413860216,41524370795093046000613855530247920679176717709471067226013617825555555198,696981374021623993657352540140665047917440,304685907693658659294684034,23042055367062242984571076682064771,25475914764209097524525481467913092,143572851384055723412567124454508995463,275668145689555072340894600,769334107756482134122339339850123058806245786106864521,3070215825937757376390993585035,24339961177118580614623372737946508,93912854950733145120851641866281986941138680521613,93912854950733145120851641866281986941138680062862,93912854950733145120851641866281986952134333965199,93912854950733145120851641866281986941138680390544,93912854950733145120851641866281986941138680652689,34093528557769791251346,32322316867520503620499,31879811257309774586772,454573966659204268369421205,499300237109910068563387286,284125610047548080298369943,6302385010738826906825602762793196665673074608228961559448,379611415068972046080713625,1198439605763145944131210879898,3763492480381408760679576806299,30505942491965964551548546917376925,64474454428919628852693996208845955998,28383418785908780288936040770236884835090871511861782748040823946645316511,51629138007972470020715337832801896798172916736732521470403524,6302385010738826906825603330760126589228163020094214382533,5122812812657183036100033298112817431225749719999829656294886203007942,28383418785908780288936042231827877614559267481993286167049711731178709960,1904778991159338869450991162706693028470641161365697433715641009481989548435022810,15603949495575095877602240104327159058068318319412221756299983446916673611656607605759]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 660557275450428565900679724283820690047413521408552941913229664666758158784850998884136337127396351174579690859745166014962767658304221383821401679722116322871556814237038276497096454574867952065833563437624357357479423762099726695257056289587983742975682897654460604383134318881182021077663276956513096163655485414505710415044252716157836281583828366923677562423652852721594624286029761912652283191136838798685244991272723275146630331461704909496716583178333886622849594737599291419498955399916822926929085062094880816365783218217706945840295764021237512095135914708653426133293385969340244422320713848438063300578008600590773275164882955796731924047774939255389439966791391604842912922887897019914515422720680614414954485681748143149949775785345647831118485803077217851914709796545729189280838346325517867887393695334859366432164797093509456453351624664945933607428674006152936701702309129277883699733436558601620971729653097150219610210748438474618184899208634053647057635928271067793909294187112640215125264794656266930508352174211638699194417258478827839109326176642232494398546691929538161897052539345033058422431500975914448537948160452812267718915967372550247623628012952323768652202376724196632319207811144925853964937337724451122625398381573861845538209780889387018613490002448599183149253519312488129116775744452087787000271828842270904843248068929251174780037921904674193918830521490884087709631548510493474909536473264972955863843958055907588934466504411410764287481381565446285851918315010272800141360073467696373857570146809830464465349863157059613766793417317229326770582632763028130540802987193668492361473716365004741117801674125697560910702392121426721100972939022568961528107563824849207449331228085549851275270681526489068578565684291400487656340852642243623800723884224739278624403803278198560445422061876629268270731190441162392858106912921243044709302064205827354653002755299041747276034760611770733941461663206654448523693215994868434648442055031576528081767303595900940087881294132337631408868413898423576812460155489881150700845489756183070902940974322309964805458674885019813175841766962240293667608379417856128575520531511082112894388404491489303286424772110540884430820809715426888597046584106042286133232714769775826680126577802236978761543868597861567088953718201804030570015330139674149711170731419055097657741520116750322717991314834192728017688986661705040741742436854846628977602109577964750885498244698743509938408983895256654120870086812203768216892149881138095091420565040163816612576764750559082195004066271761415840329683226310094892149340542030003443680508745484769895907229326175477523057018602441652578165514840380416733821319300016751203691954306615303831109921937690587838772868762217362441255399479109290308850000951845042732385621643335715127241477110823804556031749567628319526654267036776401923089914935023236896827027030932722531986210833514243859603828739708193114083466534485218566334658151510269669444607494906114660892274125551391363054334336322521245168054992541874956165968329731821381335784054502156976207524273600495036756140478343261747412725225206104976205207422240264759460955255322546793398399293654834854713754403899769188166703493527478300716696356373908068456173609598029700499466412799908963942601744041501050315070677803182713951179524079127559057115245273318294493)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [680645824214160630532299243144686900749335,3464772801014255406364262789335531971862814681179538556445158963029025,3070159005391055660314035790973,13381775706440951060023480743153557737997411454,11463971551600165015453245518677422014340408589,14929656102436279525083733486216464,28383418785908780288936040770236503675635709792093669609978619804980389158,3112723875665753497713715041079520742273651239293381637111652186406251323635934506,9817805478960702360943495173940526,18882218075309963005451336496405822644955275664222017433186084047844796571333021050162,16771870052986848982499217930693102550410667315,8609089558895063931674404811368788865408476471,64474454428924465145944010310200108345,44215688136759866504015519852659247856565772494139,6302385010740566620866694028366808976259988775361823253830,422945898561403266245003552687799067188721140003183463691372111177,85080734004733910303086432145050838349,36602375933722696131919,696981374021623993657352269915888091440464,33059375960545186325848,11463971551603167129010210188755125359025726811,270826244863569326593746268,11463971551600165015453246551821195332372997469,24339961197672090489566136931362144,11463971551603491687182785575892535828517102946,304682366927719370751419748,2416730997464690779610332046693,11463971551600165015453245961399279783366763879,769334107756482134122339320041871733443039291033331051,51629138007972470020715337832801678882036981865029471706981740,11463971551601787717168726542055515939559843181,2223440630323165116860689876212797609469823360042281412981643799870251258329245038,22068380863840977312006823049831792,20284846164660239679069400882586993,769334107756427712872170090197117604320655898483500402,2971186667128732985179490133365,769334107756400479647288528345464866603160259816662391,3109815400085126236027799709048,101220452356716627250620627910530944425716743284089,3644650234838872560057064105339,51629138007991106263035603342513180546882660100455273238504829,34805427035030336991898036299474302,5068892919322881684663643929115359159833464448390877223455394540299743,51629138007972470020715337832802134477824756449478161604552168,132497794996929341006431472408712522733360580116363838323477583171313350544108625104353036312163924171629204773464638766469726264921537914367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 68019396001286459366731236645975445831000138451712291929123323886188630382137138192773690198445601675569069309590663977819629749063121717178558225597983603716133521885199272185576653209617225693586510090491540021954915862715531030095876796165970726628716903238397421283498310806997663784320302959043588239852397172998135668026517816764083685644645762378881666656198719565746025845488584598406729691609760763897641737057784258242213178660721014115819681667861846255072792625604557176010149259877982740866106570460633758818063120404116781665630208222780854035360151847705856644814087941817253678136789831532145075563816791649756625437557986174502782041357434958417464935670045195516569549657272494456364535665163382751497226214752765848622411463649737110637568763887307757281280752255577373753156126960755187525274910018515109823180235717808900529547609612914463252093683757755303630593182355481186226755344918199924117963319959737937898666194011709632717959445958707575339110884940765148492446039841130405254524463850964667069382781277396479210925125910072327167323399311495001117995961905569897963836647535318654093895259513421346064907821665559762105374774213827852291156909841584657379132602670192290537177007118632803356223609788559295222167984741446246082870087880947110425001692891648094124365413714297897647404690893132165480161187682238515410834428957324572015565300838119426998984330982249307028644155976021103036270160941706742657927706952913378531597014677151643691879056367475055327848063197033384372976237557053261968878303561721876223008558074030023933779368551892897184484453628895676485036380083609858937614256223918037008191353264826789568299814621986211058204914470162628715354549949876138387621478568560534491004132218917691296546882505399054805877164514744021726286500275238673088668395141661570977677855478074572608748600003733976686898825232771100415891283724739022643177164500658302291086348302150940931370934922914968340390571070218508268440776499202379747488890179293324239011164078971653153707935324177148772678487244249552589046491310583160955042625923173890561043338082873512761195768085756169861423474994729492179657164114616726064213482396995858369166937049997631570764117811241006613485326257679282560463172923478769950515995532269266460653330586238945062271166476344937064409360727258468073114074376770761362054185847126631613631100651352258579148257395320492345567481228690754340411352128428064270903729404974277975972295021741588118828199328443833640296384278909841506300870498528451087394671355817036404703942892615087013145197627866656454216283553055963626964825842951878192777257187683167997347165743419818916963975736979726861588620972582666185956111423692424292668615023136217658458967843667151219547387684218032795593249418038068380085639154868115571353248799892292411959359673084197322172239644340260575411251436429459910395058628180222355338592177894497392538945137478786336285789266296662905863042614302577375946402335328152923693219941638248421340173305172)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302385010738826906825602762793229306375092340023114868339,51629138007972470109923778432540074766043510309396127796471414,6302385010738826906825602762793173691654814828676904560247,96835947444723918496009573412382095525097949767288,1699015831817229115466775485498323011297252749784077265228927258990969915539166814036843636360,1938474340558784110688535874320283033806475,15879459185294083261562702769874759899877090957,6302385010740432767392846543317435424603032531283342861970,3070233958939589835101693486740,93912854950742448012980874028548795586308507215522,11463971551603085791382151323143009744674662067,83084620153357647284619331858663777974,1399410589795496628924614679782339541608125,1524576671777359332076091885393414470641345,143573987278232572819075323381236410053,15416493386689754228425211498800866,31437053287174132049698,1399410589795407497241048244574621839927138,2832481768008691151386056271716,769334107756313354067859746826359167805692313252472677,71786506460147886157128891323620042598,11463971551601787717161472839347678602925057898,6302385010738826939493376467380982711605692715003536582510,15603949495571230333469404895217929029073463520587247813854051305775005818183901554554,5122812812657182871461142566581256141129628076444132151517311730100096,459410703171459715525683076,11463971551601787717167517616235901310385137541,93912854950735140179720557518659780906877114132358,280462349540411069571749915358686263700641111410796249953432126887124471064456,10385792145795528820441601459136397,10385792183277394244725372342642574,93912854950732478803012489577501446387986544240530,12667977631526557412080480829491201096215570326,128623206474414951731248661837985366530272606988186,83086567591561058623177678062009886620,4543804501660824354739020026652583,208703562497363234848371642771247474601,11240925941465242085574642484293871073802102703,658863766021016652439493640068185622980529,224883521871146326923388851,6302385010740968050622461579607280596255519460321051682740,284126052769405849327609781,37193104124863022016439,11240795292975413419109907340427482145013508029,206044457567726115355248338363164174270,33059411727627567540160,1350345451339782599719290733871581908215746,299840464570199673311897540,1238086333625290016694536677318,11463971551601787717161472839221577813362124743,769334107756482134122339320041873061806775380573824969,25476509113259813967637035065780171,28558900489821015503961362915043277,422945898561463129351979423490535946959526051426015758856772265936,18499786111760451003080585176000467,15603949495577525508071585366169585877810652980139330814521776675721506942641964230617,1154358761000931089820376807230789496121307,85080734083962077393206224299293124574,696981374021673524558879597248357961181153,220047818034239253649500130,6302385010738826906825602762793196665377746464497118160873,33832327020623619624570008632207339,513512712654253496038934412487535024394935895796623166800962930221905753141241873623231947755612095541850776263403519]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1787143433223376419632390281404749063064424164742133508894072835739032776656281282536382579537216429661894325657030625584661866660737787201831000396992165205901177057267552099474446264906561505713066320766603942359451947605119309365724326710831960763713535831379710146617466525976399952429907346255648210131956301915739106040144233338547893106026461949602892586092909720578888749294186658235821214755996605189903559857749605676759111245846093028815971213367836010440965181729796657963016634676458390917879253194833472598995896680624473215870228602886846505832540342826462137090080822913285903175131622022820759985242818537276282772618183991223280699063457849613839513028987155475822823551656813683485267869830872738206721853865554989525812620187366433367369521921603325422095642869072025841707982364546088326059832755732133506022487097533502387332491809975984797468898434507568090492270910540555021196244570436038625226700126421377935107476783831252686741466116757626295134126062344333308765837325716262758346761179085900343984353223159651064408490138679070621878463910733420259843901874256000185734039305468080978267773526481755543985266978855971500572240495270532775720739443168675888457021418714129670969259400711627824282821851203053020595566485022357963176391346617506398538183239685596051211094991908080808346138472313743898895136177300215462776060071448239352096895260234703149006689780413380726290139979748091226202818277673370329688487981255853642103146933594328199062992108760337941568878620790238629065090342734986412058680828868194976010686677385230973178221422436788953508197120518613773673558632770382306696661885541446336529303088211199157252624823310114077692182079714608524933948218429483778683793080639519163391341015292944628550569096980801142253413433906181867586584927676349242694480011418031278014412747095392367662684636636492199436613641138960100865927037346897695253484128844429866589989389850993364915369809217794768015264753767872777656125115871635868263138902729790339149548751674040668470009614013878460290305570232868987391278265907972938589476688940225468787655765529700124836220382322998180454229434167936754208689863420014843931245616804430740279490304030708197656685458998196940103687452175405271981446658800518544159336670093948018142269259740901597235791019945173418769809273279365659747382284343066806553553469005027705387483345918220408008845354556979770954183711638503838629412358746473190096043181202314320901668650664817807866951006907481688173344209820159965631783114562893725437744860994717697404260635845327413975170050619249771775919298824236956176134483541526316444228462968774232987018119694342028998110429126975294521908891675647268167146501987810520989045768372874550996479451110160747496153681442633041040812428875913119637669599285602725834976331517380020766848804058370827683256931310058866020996863515150424853346610462701372774485749555152477760403770647800781063826920528490920638791331994869700733271303711006767272446908327584704670836838594965234566054172450374284)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11463971551603085791383360248962624373849368604,170826488012077883116204216008566122610,11463971551600165015453244928345514660705806589,93912854950739789556979400676488506767198777190691,93912854950708551806592987289005441156874280446292,93912854950739789556929881862597034935026086521294,1904778991159338946791111427592106184140777125536000920014674171577112685137832447]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 180240322632935611978234388461974352625785898099645992683692255771643382035031482647003257098011295871503416023254025314286687322734944086334021663540034721938137757451373894508593061965747943137269340428691137398396522285978984136952184913098078875110240863384986297226579822143381741392958963781170483033424988281045064999089526821173685796616917214351547524710384478612248018470324786492890029852676803075000132646447975236876016343382796236012383243966357211216266331209654506071594015735216942464616125020261599403823358439060109389806361392819527490686376246276147518312986968602739451059254683521680695736461082341438933746140397683420814333081583716438173170599512269197801627759397516426298570065769994459316215263238077997170954152528544681139673398926093785185411469916177338754578779049544746314442461563913540457413386072910941029420383083180806535692303108175740151498669751120612225445443464241623162603804642875014109327126662761442999272421684773405197346500548172250636143747297224742716200940400688066523606281586439159308616567575790001631235792027448798705813719410355624526764741450319558602965966772962297130734569795050155858214147426005755857848134742349402704298785281435803154305980936184589619086063352757234925655987208287691124806655557162183852589210472694333497173670967000002362458431605637133667311501680492865801046647629253195296066056356905235031844549861697877202744184933796491954814398287930659146607839695970319106104923536844798222398668472914156315908275660786495175780072871372173638922276883902022553095620379513053432143542190559990887071564554400666677428396847302761939107333734443163873499478356448079273727640201101156008337894929735277674992379931435237983786839771881512121522862253768188349007138156922777884499944777468555235061511102811771813025482445038567544426001395912991283702074862478691532420241849669562953136127841186431388701917530759078431699286856884925058633679829836494562531252018466651238571459267433280024897272517304986065905369914850631903343540411054893001390668355493601702888655540363898924653633772068839023744279343128624216858881904755625623639130915395571733874464642048046796636498112394191467281367228229284766276274630707756356442117997866132595242247027310167024387337585479763988295198072513234233801910934828759601125801199405945947975167863604298840975159690215133285804868898359779563079762074514077328697225229031327238203529261870664048066817465193138249199499795143750747045848130001421521402080108658612693844740401060758646858052857267786866230114334652816529034045851271954399579199495431486060726997626002277743311989937994949828902131764089389270808286747151375913633198960885647338873382653093189895367134795082067409847393406123646240620388183132396162391503073)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1399410589794942018487944937542177082255895,51629138007972470243739139324484949543704875457268526588766750,10385831779224763902526348621031967,236630168525242201011784164345737685536,1911609144309518004045992208929,769334107756454938785567112308917692742457294956571170,11463971551600165015453247732592960034878007843,11463971551603897087760252613179855508117924388,1399410589795258944436333998941633945020965,11463971551600165015453247732484873643821115942,11463971551600165015453247732286710859217512999,769334107756503924821893868252305592063044851594603048,36602447894566155889193,170826488012077883116204216008566123050,170826488012077883116204216008566123051,37192671561571064392236,1399410589795258944436333998941633945020973,170826488012077883116204216008566123054,37193104116044648720943,1399410589795258944436333998941633945020976,769334107756307909549989011806106427183913028277774897,769334107756454938785810501224161512787544661972003378,170826488012077883116204216008566123059,170826488012077883116204216008566123060,170826488012077883116204216008566123061,170826488012077883116204216008566123062,170826488012077883116204216008566123063,93912854950729155732963602535613804467559197387322,401540879469054275331409203323181788549521389615280930400706013759,43843937209759632335065243699146766144878110755456737865054527496519035459,295011108070923909943044682,478750268451299541000464971,3723878398829110705295391992396,4169529558383587914401835100750,2931567749578026538715784063568,696981373372537377202736574239068621417048,34236126652882210641082753339683381799394666850896256550478676776595434073,544815664319555925637807491688020274568475205417478751,275659882106515650929109601,75109819798906501370605069948630641250,277154422952952320513886767148967275107,1372167391727613790872615283763422792952422,170826488012077883116204216008563436135,11463971551600165015453245518677422016220015208,206045106664269075961648806786610539113,80427705813112384330992875984885951082,4248712981639218249496684767853,422945898561421238332154430262515608393861040925428372402959166066,430395450176852902573910645,310731570476018445835315830,93912854950708551806592995751486178395479982123723,51629138007972470288340629721546235440857569134729652892904145,6302385010738826906825604223255473792101769098555764943570,17282603823243938782465081954052820,33059411998108501715671,5709649626611084873778293721773074691979422431,2193797855478412170832255704050573505951590303732979602989419134841209413826063072,4540129834176260834,769334107756400482971656592022388255895911324165090019,310731571538922934552505060,310731570476049232161352421,769334107756395034464479167913767524861392789613488878,769334107756313354068022016010334735041207028255173359,11463971551600165084779099448383431218361477978,575684125767783480967619019207839907048124535715314312842487205347695552728612713761732344274709341875073,383168100904543635589587128014352317624381540657965963,11463971551600165084779099448383431241447091185,149556000165865126112852182906084043764,10013486394203827577152483048386911162629380402126321133452721671521859485257108574627863303072762,769334106552078571158249225977710665356705127606103039]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 932334818462331227064196702262723528382265842977474285079219681106012436942892255591707582599281639601961612984401016503494859911214563066562706818099252264441626005214373530216964735925628340490590676470025910833178039672392474900098084680810946056190776777723913398819479632129022555580184532389917144761817742996072145645156413343133084262593002155319352745968635482811054440067078353628768913147713024518771158434236018372333685990284441672066964997891313885508944475342480491422888619651526939444155491115860220469268289067108518792335917704460694299962630471783757211444188703752194157162901516374748532918618830242224601884780402328415761690615534592386183408774563515172121997066775083999804638109641054631425968265015115826703371748385620715958712754076028122300869033366951278104285887350401078945045933978466177930776242712255736465272763374213624583440930821842117986565481659256405517966279430713399806087210667337449047024989228836300765154364177434371878560583280244842214077886861094965912988275695350152102721577857781931434861702689280225900746424437771473970848749904884281887071056402037457431105107794666558050806032003236647523578854480551606150676759383375191843585646996738649064500552127345225962581339746395528219266961390056131065199358354925612857327778098861290912131799890587389348341911135189944073175849446873890607591785696770750809049160515709897258201640015338372394762161427723613262269201888456193013898182606430798286234454089419957974173697489120365328921863318893793431075384448126711168059426603475565288130304308747476494830073580001315520628914077551101684705064311433444370721563038563152020584632138853929770092537741210880025535483157746880581294781417353828316681637640372050873447906735514235481565241805044685489239017159821728333426732066102506421723697380461177935139831040158643986167928428064244142196824908038440699254078497990876073702317565750367875277842117995740219713493388751169026604092428641268390054855265473022747033109022854421188614368670780092688871038770952144967440727831835547714721657775639905893710137337832812220822292278277678802706349714145919974347440463049926487716972737306844494594428123000197617971832595679088888633190299367416451829361911189868485142422044367791914678192425808409943736482390133452323592645478947259204713330745262521616718831435894097839992672388135118585249359065954401189773089521689467676635704571879900644069289334408441881358707961681952219268413163792747797389384556981546122816406926131665113842784771087183476343980805595965591629580335612541253356375752570624051616494363055406588294109727667437778351263966768837267016459110658663343159472707024832927050903337958531021851380773406923560328753968112265491872810683357277185677221792510598935569188256805724212374596264056398414690413660271598691334889615925444739099624036618330526193106166600448430183811191391688585752571660580515581353175347297052479107848768189550345820844256526860302276408896256927558349017485904866321264786259809646570376929544110307672660)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11463971551600165084779099448383431234736204832,149556000155937425658845304659569683507,11463971551600165084779099448383431218360659454,9024004280846661012820874882605711729369358726902388927999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 173996983880788666353489320226138213214597036789042577442804813245220890052704585801822755468775704644585739278004102284400637966941473275172528680369225966365163778302062333865085622419273828835697183135757568804078675904979115562604714634405371756213923541355701782492419472259752182579396524564883990360967016434830868868178386786306105577480110015126594840626233235101797925584781409815069375903462456880726317133084820558448754833237578951598096901385990418239938881321014657156426429582676006640825242522808125210672711317373605137749902118542884708312305064338955121856975121353278276935943713689042017721734701931173816685476918965123102411046360277719056174269042680301979010454182867863854905391611339774464686096466783073752637710826121937854444742975940558934031968030193128506846011396269034939924894945913355060544530165418345728778128155897758661249673342688030016377079183631265334587260411758272869261436734830757952505110253857568974545826798421106832370154559003729313734054536808020955385345755307824021792256498571209199420324486339938685579173996789025519254414114391997358493448389994960995357638315560344234789091994200362330183556490846820219888141650510269351641952924332445255356843978420784214472621201764276772920378734229125020811253268551162116404800002450382705592987520390277253896287503388231577603696775018302558043983758847627148979021085333010538962426752604077422718290395521935763876890438352404666067342556906186684085834002484898850612424583744536869023698141746678117659185016944251597372637979727142266181304538653264707432649186857050650847402148589630955001894550187140744234517045605546857806923030937540917335549348107498527871880016260051861756561839540267947629688950542373849394451131462438948125176189915061368530932917766235974853932488863010385039280614716786467928969148584281536219475719955976767467372207597471857387047535738898336304484641098187629028920188490460515765976589565024643940432683518599945366130603844864257212418573681439304225312530763295781550568599952830081751899758634114487183621451324283898348196149598789902902046645643292885932817406876340406808541449965297976577020140087758375547939753694358536927463892896780201067647486418282410235543871259820863941984701872988200267742021045641132346247224785635538356286694852618001206104152726737268537125278889533280851500714580802557639953197092450565905578597826693752729599458896655807371743174132999594485617307344578451151023407136357920731146931499721338026040084194144113889431490304502018480224407983733925703566257762693253239655305566260212764039316745176649425003802509734525039074405007604306136778385838827154471531248942823193169728638741169298534680488633447463005512971637020432827017159115395708370883858880573417)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [18256347675285330280620764728962616,170826488012077884149239949112883687032,422945898561310474409700047526307458812530484677756867740997037690,1399410589794942023323796204288855544508306,769334107756487578639723267295471980138454587842277275,10225387996339039169500858355930112566442703159711758987172,310731570476018439392866213,51629138007972470288356963275158381052683445623331167870431151,38771990606157938083902164962357148293474906205736398382411697,4169528349015010446201356791730,3464772801015604035367492578771636804588827245440547355930799240982520,1047163324561565924913291313316124033471465827978154833051290530737642090105424825459982249983]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 503832193099933967566322391058852462059493741953538614564636236118063539567473017889235450323774373591530094628343019642787297450833596927791316851138680976931181924457303454631335615842705976932458268176882253400058610410694343443850592420299916457834865734338802945503122909034648143432973518281991122155424692753765823651060266012926894110247324192971942936248052479560041614205031812802014983962354837522100001731679754546838105756481712108943423490946317539822638314079519380807747522240965059676981445431002254995021685130130262085438619900123289958152078275284693330316068984151995151104263261090304935216467278680086744710048978200184769296826824900205324855147623216693570754733567415654581197478786390292223765692595213301433615439880161180357935756837571156141415473356152746267639222252404568609699348259722630924269316308471230910487951383497483333407299384383834407256962803151988696806455352015238559098338893011993107821591664399009350413826584355338492724113391176847406111047195956998633941518758738901480357618404200808820113623038267438371357662751006931348677925439762537277433179776005803834753120841375978783598631994496714708416382358032461207474621647610803493452320812638646185371927125363004300747480637555215955430802025475151476891022545688769636196132983622269471284986117291831557904064973421127591685670756080216871787281031793850902258263677757382472285173426810524451055655130118459390138728225404076449262342155543995809216500959728268452093915505695449649469183105883918780975600829081831805293234628308612926581421058178950396914038588310319657038486251137307133116089994592106619582360590835128945903912656711744061397476234360933136361890627258300125025663043372063265888431464989504721214155612585610455429573779645318359301155220492824797532602978361181912786716962798178069563943683126435148756226022970671733666369719518946988027466337692420072789621846807835876810973856297682935284599669906620576654540472943542956206945873385798214221759530211094704179124982636953082391050971838739985619883934063813592550814092240553135155142028692363485705669850634793700513826435156095153416109058203288465571095327958144219652296182389241046132937174075041148004243448755450572185128849096199525246239644111261191898815521399639197389191197160427795732695474109098055817304891633085871151932888787480368879852161276277865672312137654069152370439647772873183651816033187652291403058863717702786132724178994800225885779403303582961564549764344923863030275994620118645064189408951649598020793048430689141932728312514739986522867232618801579262522514556441139990590852798773528341178056774083659732469266791390058785389200126100376997398811953319727294461238970199874552060251094526839665768399222190100049952936484875065825325987858885643972712694117040264)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1399410589794942018487944937542159097409832,11463971551600165064972058819817346845207998852,8578361954805008783453986334917543933512660581170696641974957815693998090118593916636345364525468,1372139477291061378615836164015242200560034,93912854950721180364988893040376381609794151559590,51629138007979778019551069775055521951058326075468588201554356,148888302360188372168686994816129348025,1219692975449721559411797567185176847233469,189001651345391351928017239399103736825863787979470698539211969830541103846026742894113216,51629138007972470020715348466788399685543485592247183055237575,28383418785912797903786866122841752619037680208270192597800972428940456441,15603949495576862306779616017925523767426268547327923034360642603121572103755427262975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 15568366587880468889401569536125959455657752309256492822046509434771408725284148455716826826335568617705638644956673777485193552882308398672466521840634726506449756029613820850809917061092733148876478807363090803744340061182438715308796328689205623166236373912992465025890233620100884546362035211721426885751353264495898301211740536526642890465865651422494637092600842196476719430426389954809101803646953714922533914524357554540101741113086310889712703938429118560127698912282322666815448003649373087463715967600950515908635523603938852963734476256046859688936978157558450674229865984384724384398501583499634482210372207475761256212335660330318222498167366808380569627996857798329801076255950203081498316149627888260727547357750030392911168320512455148946295271299730474935951807036632861000822897874113250092292444790827372863377936622693466305896922922909719421578090545478588910041879932437962101890856829963714380382658367515888261454087151393947935214066331486680532383666113540394491301173413030702548627458111993352089138963874725543167852917731465865365647097894824764155265868293163885130657760919818330683839784611948138952288080208015054959969113870533250097869487967686874120051261244103251135740786969151154772375847397405995104731287216563240044935731491943110800293836889990009070095317852296796079497090138042897771507841204409722743122509292022708019292577847291798696360704386029946616013330565614396910799361555260975028689440744694359754376158218062724275898883337518418266956138914803940222979041521603953998373712343411538932216157385530438375859619048530558421546780874174240577272136719602186297208795690669414569927436900189546765226029100171970583650346207380200598978579965173210418276055405279116295278628206169780930641528291418168056439865187001132470981620721756899183769322025268656487289759891662944227748416411309463369218104890617260521309021281233554012240134443974126924019012019367010758195126083060679506204785710284000389952670662895483556455413091434559167260902439283735422223922189140854644256181233593667896723047754158202257476468680915802510567549617237753223466707059504723702610178914201080305525502591221574644059010796746964036467335788450085726195926105040302178184570336532718977663572851945179682048138572208221475752980084766550822626462608024575272870170558623560296373501588834548427457976311168434079193804228998182696161174953769199470992230426071412625774639741238635449438207611694867813239907600978432249414219611716233268127889738586085547772826306746473645240432077900458675126921522331334759999403044856677586123132780315910640724397902295350744916775696451699592606348424113426697644722294779063446788798668777513578101692517256662263386374769144864776982391269340109837543772054803790579970087875773885)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11463971551600165015453244928345486088167371547,170826488012077883116204216008564355868,5591214268576675996013702929298795477760188812343173428002,1904778991158597452816089464748279793661820686577406890572378887999179819236373372,1399410589794942018487944937542184598909896,127827554267736707994829285369989507551943336045582423315886075644625474757938655460668415]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6372938388483430718480184217694592357343397606001138971770399537138410045698321523793627563181352837368726214052246281748500635775423158132139852625034104169457521416861377975481575178805111745014436956161643152904877264601968706622477777850527946147295949033778707759196699304221239588279416275916103174263780796246570233156169075119034415897396565922838531395903306391564636832683207418261531359002436553789809779225491364923586048314782968177454870432289836918466044973350133128448236671732323896152080275018907075852079602500769477933529861341111820826392340875074699099357136522706064528309825806922548585570069075766557034910295908480477159030436982469665116915379719878693121705508348713764807070699661487701746230873025520007177692506500088250997056508846849801833997704320260963248130767781652130275356131849653249541162687888296097203497632347257477254326919528369786559840853970448663814694213932324766279227347994759176066362280256190030502066769263001069199054891420382221378400272384153197737618890575695146672440537306273153818498514241011284671829582606602106206067292978018038671504955842514408642491148292022043969733620311090232008186409876160378539847266220376098491852856003044849419986971567311674415072959082433969003739693274716436446995087270722694293506265200395904755593451537058574319719590314618195940461994929325042848163537617455092780218857628075242444075499236096135837177313456649656875134212895519726079933208693299743841921499666018097293184246635696213686309565245024385472617504747548423544455832212154321241999952277475040849075570555014874162422465871897882167151060958622903015442262724225997924766278037282797930024133597940738963922478093652707729958874299800377286226988234475664000128680678208857350784559900197404093129337985934670426209967433570040485347578978857431804952031722143054016639310166720906567411945332066998987570604662022797544311038424726655016468346568332227167749188093377100687211731385629892517541257926434734262168905166550727846378144944429522741432375305507570588190190821981478988574922346994808867522638175381289167240074479482560806299575211181276112076560762689802801194103365624173575062643145940747759603315353438134680645143787564945116130849437078736777048603261544989828237239131212942072069715770906792556155638400017368556949308617857802046247015999125733058493608860117651204306317489695789205755127570798876540056961875476610499084024436954128558717307588669258428699914776356061011266561168106005323692464815828368290865076863743659402332542085602081113110904655750067271945542567597403253189712176257004575904142430275778151238064148751554595158328969634422782634732299064443572970400883573495015883596130588798377828227254168574917735777096670894470178669184776150237661655857475717171549)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20852842774911850966333522461996336]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 305 s18 13312 (Replay.Compact.unpack 305 13312 5247171598462762587787104186119705933441358372893866791449386604779569487049923701038001254765814538936399585052224789591762389116741802046840622233249672031600932522313111445803890666981901959298881815815737230822345268697833401053972527140174201744507403606926658033949979993906941512762526856688995036457257040198284946438448274558638470652868987448638312007780661451965513107028771276523666325125371250215111044474321851815482039209603359460961866834227803739240095537359901091551357037952822228352186527216217940206196027707950890708498354836280926091437238914469825798128503098811426941234354162200082984159933228612066656371205519297663147517223106655253954496794116323746655667167867387202379107441310990137331713730909319654185183643618453226565388752980570128911549458233178461965134966594783366778101345130609526163579239073943306284083722268551641424986121180148522827288629236944888967120050283884716231460918627976840600639951572051223173971739411486084628498501148991397588093045821927131841778896605585828955097701962713940807364896555562542489541339681699385905232424615240339124796112288234285715589200749765489583777276063165717232266518258918569471846262922746237545872287503671249179601208034141293687601813676830336446418461194836826354820776530634952922954616192880544346511586676850415046108672887327793148051021138571346345051301598365991460178681073808301013294936272808170951864087985797298649547052933559397937894380058542629903383424444628068832538524393835766796028787065983597249568020892487623837773095523943034235136112376632276756054092958964501162268017642668195390417205978738803133783700756109070347303336)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 296717228670622750785464047529238039996491971796220831548640320787581044260864 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13616
  rw [show get s19 13616 = 296717228670622750785464047529238039996491971796220831548640320787581044260864 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 127 = true := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 79 = false := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (296717228670622750785464047529238039996491971796220831548640320787581044260864 : Nat).testBit i → i=156 ∨ i=158 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=255 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (296717228670622750785464047529238039996491971796220831548640320787581044260864 : Nat) < 2^k := lt_of_lt_of_le (show (296717228670622750785464047529238039996491971796220831548640320787581044260864 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (296717228670622750785464047529238039996491971796220831548640320787581044260864 : Nat).testBit i.val → i.val=156 ∨ i.val=158 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=255 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
