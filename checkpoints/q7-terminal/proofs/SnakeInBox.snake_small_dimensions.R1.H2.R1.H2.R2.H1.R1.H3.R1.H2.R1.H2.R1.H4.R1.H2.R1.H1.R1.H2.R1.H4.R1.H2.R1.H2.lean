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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348900355))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 92919001391241) (leaf 6198790635083801870468))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361882121)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (leaf 98416291111043))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875)))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47830836371475))) (.fork (.fork (leaf 47832447049751) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590957988797898440714) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 8043618172539877081226) (leaf 1286173))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 88521223397525)) (.fork (leaf 86322065875085) (leaf 88521223348365))) (.fork (.fork (leaf 121506840682637) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550765582) (leaf 1318945))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 18143888220177) (leaf 53328528744465)) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103)))) (.fork (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (leaf 8486322021408760414342))))) (.fork (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 22542605918217) (leaf 26940786663433))) (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 1400875))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 95119232770189) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)) (.fork (leaf 96218744414351) (leaf 131403384971407)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766697))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 1466419) (leaf 63225878470707)))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437907) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 93091568007182266614972436)) (.fork (leaf 101716973740181) (leaf 101716973625493))) (.fork (.fork (leaf 134702591025317) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (leaf 1531963))))) (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399583387) (leaf 105015911211163)))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224218816401005428890) (leaf 1548349)) (.fork (leaf 68723570860077) (leaf 68723570745373))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95507501207548606221221916) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 103916399599773) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 103915996946589) (leaf 1564735))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 34638576082975) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (leaf 69823216672799) (leaf 106115691405487)) (.fork (leaf 140200686117051) (leaf 140200686117039))) (.fork (.fork (leaf 140200551866543) (leaf 1581121)) (.fork (leaf 141300197744829) (leaf 141300197744825)))) (.fork (.fork (.fork (leaf 141300197744817) (leaf 141300197744801)) (.fork (leaf 141300197728441) (leaf 141300197695665))) (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 1613893))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 8707854109071898083468) (leaf 1695823))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 8855446076609906966728) (leaf 8855446076609906933904))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133604958691475)) (.fork (leaf 8043744303020015894674) (leaf 51132995625029)))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 103367511432038939215151126)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 9150593986187843240136))) (.fork (.fork (leaf 9150593986187843141784) (leaf 52232909840411)) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 68725718491165) (leaf 123709890977949))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733455517) (.fork (leaf 123709890928797) (leaf 123709890863261))) (.fork (.fork (leaf 121510330736797) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 53332690034719)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (leaf 53332690018385))) (.fork (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 141302345474257)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 59930162520133) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789388457)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768))) (.fork (.fork (leaf 1925227) (leaf 59930565173323)) (.fork (leaf 59930564976683) (leaf 61030076604459))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 130307900350637))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 62129856929839)) (.fork (leaf 62129856897071) (leaf 110621361574202983892762670))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315699) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 136905641320629)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 66528440377399) (leaf 65428660215863)))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 141304358969537) (leaf 141304358904001))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141303956250817) (leaf 141303419248833))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3227913))) (.fork (.fork (leaf 3178765) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3326223)))) (.fork (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3277077) (leaf 3375385))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3473689) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3277083)) (.fork (leaf 3359007) (leaf 3473695)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3326247) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857))))) (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3440943) (leaf 3457327)))) (.fork (.fork (.fork (leaf 3506479) (leaf 3391797)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3522875) (leaf 3178813)))) (.fork (.fork (.fork (leaf 3244349) (leaf 3326269)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3408201)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3195219) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3318163))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3457381) (leaf 3309929)) (.fork (leaf 3457387) (leaf 3162479))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3408241))))) (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3391859) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3383707)))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1105931))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14228185172))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (.fork (leaf 16912539772) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 102264245534736))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 92369580261406) (leaf 94568603549726)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 102265856147496) (leaf 11274936360)))) (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 95669054717996))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 102266124582956) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 100067235512366))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12482895930) (leaf 13893058618))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 131956697071716) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 2 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 29 2 (by decide)),(m.bitC 29 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 1 (by decide))⟩,⟨(m.bitC 35 3 (by decide)),(m.bitC 35 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 40 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 0 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395605504,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,151735020720142,46182978195471,151736094461968,81369497767953,151738241945618,327691245096979,362875617185812,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,59379265671197,340888606314526,340889143185440,393666775060513,464035519238178,367281180872739,376077273894948,376077810765861,393669996810278,499224186818599,55572729897,57720213546,62015180843,53959954476,57720410157,62015377454,57718050863,62013018160,178140481753138,230917039886387,230921334984756,477242008440885,477244156055608,512428528144441,459649820430394,477242006474812,512426378563645,398961164933269543421546559,55572860992,58794086465,63089053762,55033827395,58794152004,63089119301,63089512518,63086891079,34536232497912903700553,178141555494986,204530908565579,178141553659980,204529834561613,239718501879886,486040249208911,521224621297744,521223547293777,521227842523218,486039173369939,21745864789,25503961175,29798928473,21206896731,59867893853,64162861151,55570829409,408630210234900743977504866,32174977212080062009443,208931102888036,195736424386661,477245765029990,490439906529383,208931637792872,486042931925097,490440978436202,244119770468459,244119231500396,525629111111789,525628574109806,508035312357487,239722260697201,239722258862194,244120305373299,521231599505524,525629646016629,31947657334,33021399159,31410196600,31409672313,31408623738,33021464699,31947067516,31946543229,31945494654,33020809343,33020285056,33019236481,26577834114,26576785539,3664450022650534889795930886277,66311590022,67385331847,65774129288,65773605001,65772556426,66311000203,66310475916,66309427341,67384742030,67383169167,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,274909317206166,274909316681879,257312835670168,547622563254425,538822176313498,538822175264923,538817880297628,266113759547549,261711418069150,261707123101855,560817778692256,560817241297057,560817240772770,279309511921827,274910928015524,274910927491237,274910926442662,270508584964263,270504289996968,560818315169961,560818314645674,560818313597099,552017925607596,552013630640301,218839483159155665702949040,4107749085576597682,30507002302834934255472677865918643,379611858025047785011482805,18986355933254525038469538756104375,3723878398533908715133967536313,33649887875507965694139,35421856273850892062910,290175846307156131593326784,33945864616760112255171,33946116849130403926214,295012731564574974149791944,2416686261896018120986900336841,2525699939344351588941450088657,218841106616742743149580500,27451673835331179581655,295005647204103767823323354,3367337155829698736959615799520,30506011840789485172599468301488353,311907879299243541086212323,23909610725211147210980,2416152806,4026765544,6174249193,10469216490,36780085484,38390698222,40538181872,44833149170,3490025716,4026896630,7248122104,11543089402,37853958396,38390829310,41612054784,45907022082,129757137703171,120959970414852,120959969890565,129756062912774,411265941475591,398071264547080,398071264022793,411265404080394,411265403556107,391704363136410020340699404,391706724319651455163306253,33650536567599693697295,394124871286943072905269520,33945864629959086248209,191337842970898,200133935993107,186939257491732,472847183614229,468448598135062,226526510551319,235322603573528,222127925072153,516831944216858,503637265715483,516831405248797,2525699946428766109927489311008,110874169633,26714110299565811962147,37635807919851809476903,93181881081063554290827707446968378520659747344682,257527913381994995692802348,2268163679884252701806416826669,276870726549865660946780463,111947714864,111947911473,114094936370,29856974723800339790458176694391091,473913975381508598435877172,494455678061052546466844982,158197117715687752731464747466059223353,1911609144309572047241520648506,1911609144309427916660282003771,1911609144309409902263651832125,19797493857452180194914308276293951,19797493857452180284986300823703874,33650536567599694778691,126291426936989628764777006963582243142,84567363913,102284104011,116242747724,102286266701,113023684942,102284235087,110874038608,101210362193,222465965398038981542449491,113021522260,83086161844304760700203810415336296791,478750269027835068952154456,304681923214942141158134106,484784271504135513069195612,3723878398533872666537954611549,102285480287,3819501137640591713,3070237586602510439716137668962,28485177916388060402019,113022505317,27747218134252147839335,470287788290532664729211244,3367337156862788469287586763118,8600633083084023788327799076557168,470277161668759962972721521,67797605706495997883648211980384342389,3119739471842978618173023195512,233349544833789593105207674,28484961770008722477436,24015571433298488652639064568369536,302266581756288517379789185,70456386216624327301416111297609929090,111948763523,37192869928888724754821,28883300220580992939598538756723078,102286004616,19797543375053751772243895710323084,83493163406,111950074255,33507748967255159102491583862608274,3525797111177821447951515521427,114095002004,2941500292524776632087035253143,99062419865,284125610047548079492993435,34536232493505190302109,114094805406,101209903519,555392668548685884668290331002590109766049,16815420743458435572145318164672261282710884777,75729922594317519256485578309858745209281148339661022053994933,24501695552863879513411458949484983,23203690671332491853376231406244281,101212262842,25151356598886822673028004585443771,3070237586602492414317411733949,24501695551654658545891650421952958,30830530399284500837764638853992895,30550906792361638334912,28558900509164714133691707377095105,2357267558304590876233798455746,70456386216624323759461067773664432582,30506011840789780536712606355067335,250275686881884169804550604,115170382285,3367340786149004507199608328654,4549820300882864086125389451255992195477541327,101210493392,479948568225676996370371026,479958604479581744309408212,70457359891139638563532955323616924119,110873776600,115168023001,30550834725971507253722,116242682331,24015403004544226530929624579445214,250276129802157643059630560,1709716200788819072073887194270859068346854,3733781919438559667073520112107,1911609144309572047242594652652,25475914766627096899847914417197549,3733752895034952956850416652782,22716853402797709424417319644860912,250275686990227881483047412,114097164789,4209150892753042071183292895734,16795697236111732773941356025647613,37635771961429442105855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 389720841862670320494086788153037904361611216594685268533121044670091289550277085994495219188307990728531500804631313514328489646902625138206420549607161474465823753307420355324704065369125346812558732234606029881112300536738148923291002157844615234489843424952235401649067606458421992728326484161885764534476012939406208033684624575715376893152771418724576094667322738429300529221100653854451547836462552769721415650262112454501614461367255608466153318588434293992776722051742696706010316174749057126112726403800418807372936088851992424766014675903031736628286584081560954183119466221473763736540699059920803506095838356689791924702745418847734886901716227686412012816917645093107203167193248086576243538225344321994286262186301034035838246751954706850690083073775206009338571763450993835017354832959154564368829841453685373864611910478997744535850401275956713918148687599792405318761085829179536401872528907253962808908388992506469318370710137907872450363777045745138951010318442723229493592830957835889660538962247518474026156108881115052766172185213962580509027478623513800349917123687394580236674505005594246825157597611323300071365752623232927417433078770353013127226117242900204921350138193071696116163617417733370867701757272870092046777522114625158744051443880609928003986412768939538357621128601858368105244467253468360740468781491917668713123558921457057229824518288543798634496818115189495724807020439114510510816059295969042322957502801673138594664295687240652370307234259607038697452063234823268563071275187330837379897658474374064757351522167125127011651672007491482693387626126642933625137070775264398411472950679450421478009561288471108099375417328117002155441934378995895173479285897673773798110054385747906324783267950610146079329895342913765025253156329764994443892171745270479417014540724361468207518695828841791996510989388831152581182207052048595009130384945870483159746882627589138353031656175010337485175118669702530671916077950262826042536525256090451592426175140073259378136391881359053630009193667837671694843531717931639633823503121040260143378583276002199648138803596394352641080802807016712698709676343173972406360830357690228048928169019960176813296804352180796820193562923150740821442411454323486305049435556795298499518094545038097435115669738311940098820829223222075098217499872074178026032994800277745815472920696179200919221921296970236698107512697469397223105099995240797610155247698600188625647952447380073702720290489636759791014447535591739597812029252205872316495611837505735604388145401919056866136726755343643871054555722892003617336932402202906054876287970426774173149143760461183520045383351457075522068168838833440545715595670737963683328107927597863874289556499707704793695875797476079774161177657127128961894867471881076409844460741717434388682773046601123177856833568996534757094374029956261998393549786559736072479173378416356479729823288467910098184388741946508910705040600968338547409152310172956030971242195983381444532350843541797458471648220069135054058611531808564249777636123309730129796226748443762985746267174676320043824146067124639933898101461785680162335571545877229173561638416348789926604063493924739943394619454075643410480636241516535169329459432347372930673711119217303436583744697592697835455078597930648558896652262243312937097194040207594601369521733737097948472780109878946947397648836825988828760300683063509658528689094443189451320426028855807659875639525010482671541634675460600983305008469849061197905532185130977161233860420853968235503581991101891806605781254103352185672613735730320723312570558361543703086538367718528256107882026378894268775217129584909898930258411113406948118065566584367069948142455122194909005383781862590768657240076285629812950359720994033546116950562458769375685830070957410006385618309808776135095378156189847203684920783295763203719773878615907307549289565724246478226212556898695490667021963896369775946009619033566631564669919794559371157732120260319662633811396112202437045276989345097738678939789604091460908685889233065012639769458633289108504598764229429849457886276864886825666710047629869813176478223726705726593312907530845382624978382504291540669724243263490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2047375332365407694500056957029573159162397,253228318989209752806616308309103350307,2416686262338794028548527788580,2416716485631858346873209000535,1911609144309409902262846526040,195868859424670205243167321,83492639325,101209379422,276871759909884336914338400,1851261038411155227078280137773503155343972,1911609144309427916661356008037,3723878398533908723922275439207,3723878398533908688737902826091,25151356598886822673028008880935532,25151356598887265412911171535934061,116242879089,30830530399284500837764638585557646,233350430349688099058619026,30550943060854339506835,2466271564641623431916009689748,28558900509164714133691705498047126,102283121304,3773347633478683026015574561433,3773388737842498116878146015898,680641837828544599656069614922436250604187,28558900509164714133691707108659868,3733773447659456241663342318273,24015403004544226548948421135438534,30506011840789780536692826153063277,249905248999747463862172501622948336495,30506011840789780536677421714019200,20690415101971586436286925244273545,422945898561352382603998250861501109167014871275910541825923716095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 816482460010534178935474401427831160370070972396395777887660121811444642826501198176852825886255168538343878711767979169128109010434261957925804847384644066306765939610600192079681155644712813822209552216560369420258601291753625195482704117916845780820951673911334689243770496890848180298753931138057688397639073135239316068280584135328827936427982581997544700980186398063782983976045017733135070713315350023612448632804051011343469946312578854191895930470501787788218718863187024234460780687321243124304403831254775057620008350296569664148513849792097114882511122843554773653261821168873746383429658225927530339637698687242377384284735533788438834561519179988694668790124873569880203672137170585515412546486646583530659386097025811862806376805644435199437931287717983902800783692291161426566945959104620354253004143470833423800795717396782492873374877859920711552177495645886047869000179610111379833859865398728706536128798376420450837573476226432480482501671164536360014913905541001589395432439679835882637401993581072767243750402830842565015040462447192107375155555444322022708093563325245548821687512145041862443736769345501503756493273052237566510117818700989593799418811447225155829422400218500825647936296305122418361823251899359479816408477374431856953199100617041427969276841435983785268960740787973969144781009866477924815368821149950645879956109397171595196424346937047574108527807904236694571067154268509674889876264570359430570846792546356531267506733635366693404232169130862731814523483234134749136739368606959223319169193948049390029695704860761872195595532167280647877173472630951450431822723803582902064777271455266427196976161780848688765893679449602168986689124603752024755580047352693337053213917098740098611153381349965052444024575804735818271992905058636396309345505354305165444799470715000482182497234390729294560195994938270492065951341324186498203741651364746213132031040646990356527472000081869116694252165070101810499264691218385991151764747902994398106060846266571623652018498382515700887992009002477690970991004219132979787335640364217250526272896927175573948947197111729063073882233182043206052498054021597815739028269655564106956530520622976778228914894845508724424000062355135800975833196047950245160231460131479763232210638239870775566638075643563933215376411484415798590252342322951140600377065719617115570672457458364164397298854488303339328927331405628564425036573978179787510973391106295923927573493029242057117646662240964478315947906262437094419137768035876653499060891525606697087731441498138438787954990640687264966199645371659310133063724490492414848397160281328892249175527120162238432044819631925571925718698637047863130765455357809338825956370636454806426194711227855993777742646304137538313193530158799753351865437082789013135999284673663411760142780116341402126038359979801871847318305068152199493668406803908232232978883977745166151110634101769575793990902419520729896003085807403380)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080734083956028483959120700346536967,30506011840789485334709255623971849,2773092081588683954088936248333,3367345621852282965716307153937,302259497341767517109326933,36749283285420354081882,22717170333585490824875045145941083,111947453532,295012731618624760842425437,3763492480381408776077034001502,374776154674522877107836000,3070166259093691429063660082273,257527913670278155382723684,27747218134218052375654,295010370093037178250171495,2476177510334501825987165656168,3723878398533818651929728488555,114094019692,113020540013,302259497341767517918794862,30506011840789780320504639868671087,4169536812676645655884194387057,29856974723799011120428926998320243,24015571418791378817272311907095669,24015403004543193405155310282773622,25151356598887265412911167240442999,2416686261896018120991195829368,116241765497,356648170878889568489378941,34831632655246777521279,3773395996563080669823899800705,111949288578,374784861591768861665694852,3070233959382329738058779628677,454574557099129818909021320,374784271350003903954097290,489630011036498777707058316,3723878399124258614864468776079,32470161148251430589585,454574999821002989960434835,36602447773617727247510,37192743583977506772120,37192743713720954688667,275668146031837441188992157,696981374102783361978372380764608531010719,11240925980017234666701147313278076448075453607,2179007819572186580172700783784,116241962153,29938104371886057809117016161916080,696978714916565614411619260651752140182707,277154422952952319776017004200585204922,36749391385007697302723,696981374021574484519590694426090201552071,23909826915584906826953,30507002266568192810809319411684555,33649779844097590301901,35420667275173707650255,36601258895891119215825,26861378024972473799891,23909718829193849738453,2476109802223759500190170059990,33059484033738884519131,20122527447360128641001240997893343,1361288325845743537990507529104133618472165,128623608040334848711945022477280000814731347596526,16772098722737419833344466591986353492928369903,23909772878986988360944,32321614270791040505074,523482737404368250154554617,3763492480381300700669818606842,256314707179050564649096443,37191554706249824998653,3763492480381246595901639005438,459410703171527897864082688,26861197825991664506116,696978715322154376894088127588318923494662,33060384698677232178440,85080734133505069652937873131429991692,276872497779647279658538255,1911606726310358863196350616851,374785156793719442012574997,468280382616925646485327670351186534470935,769334107756460376655594215330987533598639027523163417,769334107756460386626832721783831175910887865185113370,28383418785920231242901612104117451505683156753594934543362473850801689883,11463971551604546194205509998312517116434257180,93912854950733145120851641866281986941138948527389,769334107756460376655594254953532894799653691271845150,93912854950729158167209321604846048992320050599199,391706724409732243803739424,3763492480381408751883483223330,32174472690159508329763,34535655966782998517028,34535439789602838222117,27451890065298370401574,29517817271173190391079,24795162540335207421224,29517529023204852634921,29517817253581004346666,30108185121534821668139,31584104822205691008300,33945288085635041662253,31436639013189729228078,360275537912893099765470511,442485446296811935570007344,319167042423459685991585073,324003335781555780356019506,355439244338615427194230067,308303831273901293110203700,233350725623694065024931125,2317670402008609013485047584054,406213243949297436000261431,301051014243997462827767096,3723878398533872686328894494009,3723878398533908730530352502074,3109856503562975099229216085307,8600633083084024328786146398639420,30911660032861337989466484223644989,67796956609947007405797159546214552894,493256788495342665231177023,4119990192014934616617689290048,493257378863210619048629569,4090296556919147956344774661445,4209121874843481996410426234183,4209143638755366494641562391881,115167761738,115168220491,4248735956100614165207198209357,4129915477421837873158001595727,113023030608,104433423697,105504937298,475112864947218479671547220,475123491568991181428036950,475121130313705348586345816,106577565017,106579531098,109798987099,109800494428,93912854950735803901401379437711653507212302456157,93912854950735803901401379437711653507212302194014,93912854950735803901401379437711653507212301735263,93912854950735803901401379437711653518207687234912,93912854950735803901401379437711653507212297737569,93912854950735803901401379437711653507212301997410,93912854950735803901401379437711653535799873279331,769334107756503939445430280738702927334856493073438055,769334107756427705560280100353733865783286960370357608,30255578934535570724201,34682797512225863112042,4863988760683451757,4863988756925355376,1399410589794942018487945225776959874110835,1399410589794942018487944937544381209482614,36602663928806581245304,32470161148247404025210,3723869934872273547237672064380,769334107756204456399609870718612343852035184908506496,24795342688717003560325,3723878398533530386369204688265,3070237586602510439716138194314,769334107756307909549989011791599317366624457344030092,30506962616218127946426125511300494,3464772801015653227893263196303397846781032000542870306448130015696272,34240327906621554660754,220051213280179667255104915,422945898561433201817977802672326656976586377252642722423635449236,256319725251937743998358934,85080734133505068915752721102109676953,249913038346299138246847887147439756700,167502525477800362327216208234809529759,460619628919076135833965984,696981374102832883205835612903788915725731,2416739461273719753907621893542,696978715322273227600782983254887592301992,27156778182317086840234,2545499727155761662119159403948,51629138007988183482795623422820882654752824011227523441399214,2476164203885642158507327034799,9220421119245622115292469123142331844787810728984415114678,769334107756204456399609850911571715285950786522453431,2476109802223759500195002422712,93912854950708551806593007842810445979414265468346,3723878398533314149815147075003,277154422952952319775800802829289526719,3733781919438559667073521161664,2456291877425353621063954339265,411048357058066173695497667,67134046473138351511050577483606922699,27585226001110549700297291700278733,75729799970727545523862041316817633639645209935001110085572067,85080409565402373451361176314947868141,3723869935315049452601081599470,2228539928991595186434796557809,28883300214535773545715035251447282,28883389355890008650011861386040819,10170294133399294109311005329425288599973434869,102285612534,25232347580763326756366459656607223,25151356591633120091309052928169464,3723878398533656513547049145849,28484961778804815500795,24015571418791378763220315990955517,304682365432396758633715198,30830530399284500837753643469280767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 25631365965963997120675614518235183994637258884707244695438461208108690488874456610049933708712850944319151495209478762740705347169915906335533447834676430891859544664946858006913885563296687500919905059737411642488545291657028628096828967587288596035049889494015177297874667081757891960866117537854224010356239408602882746987455921258588296409846614096337806624423479386763022688975926503209603352817887297076932683897126580037675988409611298558950445599539725380335266067907656227061679614601377951091648670729131213199604806047416495462581941122233933468830052256484457087457495752730180548203307588449160705685982423374884303342082687918700032857494647351155568344735570195179810748038871120121236186256927100723830668513810354540446810849540675176141103019843817600423945725192067094532721797419294658747838110187385320886574432552152856915605269792463488755365901619120031370937675101979107699110520449547592405356336953210846612726113695019651666794693504914874674588439693662075639066973778778553036398278955648768830156567187842024262419982017167204635614965760249561112421838480560546932091498928326594907263589485520169951576355872570010913658685717478513272046727936831281662517078184441309529370298880345007165418591860206314569941537492946310866662189134703750692898670525184851866534644063737788648829829891312189520949909089159350415574631205186600101279116846811909403516984481867317845202929283914962668010430184478128444840505012877524681231073506612979279691813793727324469405929380832098845456633202923026004891347954715418048349973302613509839637612538152549118797751913697865917628869477267704587900523964273870508666903342957241260661033805785320311472811568081218995011596690561000890792721561879974022935194225026869958990370083812316788623109425559625470651755718524309278293556653048024207482555507778617029071088425319519048477077646623964781435069206891672963786381117625790246320016610892416895115878795377517982083596641007056802738006175448943207735778563106292340262443231894485309868164929543100723865252258925809124498382838337443889430480460566645786723499872167409465874550592615924404973639417235256468259071892492305308746612697694547521572697054481605081066687214218459117554076891726502978803990915283388828142543145389785155857065483972840030404459424351972946587291437624245185127932487645831110078493047543495375812439114250166650982704399970266939906517945999560456655239189896761647479682150837020841139802224014687027917339053187067411122216825590413446042234841904236824813218721218689337039059591637146060808165885973644955630550565423622833524403604269534272658133122364630904226516998458047619942087884020894318553985176297325371795904410654506212684535876899669816654343946178567343758056037613740808223366243569857797144482447284098350742476457212426337566741668397789595744663025999630531120748984180460128596866626513582923832450890147429994856846229941490068168085056015426492083063280705258232799390866954490726139000221736649929948952525206690454887529959603988267724350691309490440603568705243874697524756917082968397239107304118912854299370678022649439271589152990291746451064248611666457367318330571036802516584598942452681946589885446692932617117843966630664613016196169466534022231871855333520748355056075911582867075562061027481106030527093046560225943437442280547673323903261450857395766942991876059613277405392181041477937807857983176928106377984023182524922019596066183954989892757072659164789726068492636118914948379003535228982874970870209974588791208892303743983113824332513466496178685051557890055157126100266255367497108779867631443941570786101977646054793365588896762571051271541328842536)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3763492480381300674281539540481,29856974723800044570495395517994498,680636517184281176642360187802761217316356,299846662153940440689710597,299849025048558531348534790,392916535835196397548017159,36601709328421623698953,93912854950737799041637631290570728067813086172684,2337458098201018016701543388685,51629138007988182902976240949864996543382117581368985327146515,4040787420632753455921579234837,3733781917667456045622029194774,2337497992753065312660327667224,22068380863841420033864592078935577,295012731672674566862411291,29856974723800044570495395249559068,3763604910925408868345193043485,275662538654002191240336927,2387033729982698209565729756705,696981374102832883206426034821534257518116,696981374102832883207163850541287111136806,3109856503562993133419739551271,696978715159984189434856885181354175927854,3733781917667420008022474757680,2357271185524969736273956116018,272038565550731833475995187,304684728399169200084915766,233349544545658172999472696,20690514167402745472228194331530809,35421784130496021435963,34481304692310739782954165007095357,62276107467147748232643990811998510291053158996045869745509956,28883300220580402643788181124978245,454574999820996384031807047,167500902667128020416826783050263828042,273244834714925284021343819,37634727000958949561933,85080734083981415483268999769270228559,3464772801015653203945462608533305431321709203247344154796364029695568,3763488853161210035830299432530,3119751561396466806824578520660,555407955725550533873889756378362844354134,10323273131373531958878941419881065943535282471914682127965,94767126110,222466703393909317098968672,276870726549892051369924194,257528946742000473762338404,274454203490631046900323942,93912854950747101203441667441125760974212441740904,308304569143664240955299440,3525804365175551058874964514419,10142413177601617588666006243120759,28484673513235432609400,769334107756460386626832751494392118760014462764095097,36602664199304428951164,19797493857452180447155474391045760,276872497851704879334332033,454574557099165003281635176,4462595629039074310625894534256600,11463971551600165015453246846842997522867394523,769334107756204456399609751871532721567088891738068957,411063852395152285389952990,5709671412662073875523514545575574218505492449,91545704418,302267762492004611255801827,17363565088512509717354553282828261,3070166259093691409269766526950,30830500685096632955841576960923623,295005647204103770776639464,166172485720110228386743467371007907819,6302385010739942003975892352074480036486659354704956495853,284125314881608709078587374,24014927624686742370886763183380464,422945898561391293623679768135143098967703253269703107335057676274,2337449635720280714297320445939,357850307612056555664676853,227304768017763046341253111,67797524626382444011397843746247809017,264782501767774641478080507,2268154009510857614275298367485,3070196483124643542324197758975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 117686009287718231410357148179989598782477712935956595747631971508384011588314276627866576164400300255391179464053739145691973554692771956340913249916921407155481995798299672777406809741166731678700557405144809965394614873812750618072782877155045689306398537930395908832679793197593606578884770870540410522703799982700288676419665044882921889735163800096820359163689307628811676704016458668281993389582070976165508460275170676742082447063617188091591363253606794408073827179915433097987352222661584927862263763636909125954891014190987251765161361645504150643852416956014934543494840047810718617256447752831434760746121099900017498456601100434318412262358841593363697481032704292640128384508754649547117720219340975443399797158174018064057635484199700311702343152797340335219270358128791755389585174244702339334832531712108351993256197444826099089033107869107185138807753240929913471139828137416120529247540826474049849273360028267874330691739179252947036325623262984816269521101990796302309880717598841441779297637399648933438967893703974161715642155876467636890500236060541921137922582823674420675383336502432186961881074939537376900578210917662366269378579449965469799581377817960139509882267570983162255917505186838585174943601500102846639909774929097412647200013282152592829251491443720266548306406313058107896304053587788537764203391314582813025072274683661121542131500256607044352251506048242035465588679427404679624277673993261924338514605179383867386201556787952648673241839924170445318179330296856682516971528563534053606272129062010307358713786970485492316722038369511037973901851983189142311196623990086917807511244666089063368096250885601487355704376772316951177508107485093365857429223018375913092446945299835685692291000409946060471624577281729195013960776334665662662413539622955830186576455511994775678568037407807949759968346724253898414365207973071699895378673441847934907670273669710267323360981853982141479345369615675798029041907033437821381493518197769467271544135812643296227575888469217598005213859031432602779804898722867377177353181529848928152389897914336723860182019130392035476906887839862366234414300143942534135323368690717245646306683026813637190567419250759165786653339719790286346975530774346363324771963878251537221600931648089925655155189082961040497576667041498087561964132190708744304781838332288338887133254644645710280297283319171139999179224649320342946199816714559374785241124215611294526550712788366463036210861276906685176914557985840993195519420886267296137462596652815096734423855798503840640008048917759717587835742500109990139040884695780725586093172625231490951617691115722098862590887610409827629677720295313834834899370419740773147446056916570239046531261065292087047215437275742490923514504798360861260050210383357002195297971042561113064680138580851780805713504065880645005332794125461913137121958075613192700241517771059360502699997828552881129655939166436320587901622040223892378793164313149635917895218174010692925200000837764841831765347417714135735813936344317978510690362467878376016530616045788906389286058858044934290662588392200934669195425713597388308329315258208752984861176762148)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10142403270453787094221273487939584,696981374021653723560518189300762537138178,2416692306525116194132773705735,478752777568851908727478282,1260165177169609706096111527340017896493736958324054028,3644650234838800546445638768654,58491062406781639478676247560183126033,93912854950735804469477208185301237123709190182933,243021246520722781740603415,3109856503120181183866148919322,196735561181581219042491285537764317212,33797912333214169733151,455782891505949016371009715,33797822254624552360124,276871759909884328860096701,295005647150023189973276873,6302385010741280304600083507699229631207797977728616372457,162184396411408589521477366148541585643,273244834714931881091111148,22717170368644487329768272528840947,299840317068524611945896180,227305210955804590183979253,227305210955804592599898358,9817557829289806056218067437394168,247857539806734889492551930,555392667169343382335576779598782557100284,37192960029470452226304,26861720371111921391873,31436639006588096059652,769334107756204456399609751871532721404948310036453637,47815762257045511870726,27156868263103848159495,459410703171512495842433288,454574999820961199659194633,287752830210208947914610954,308311652801468337530280204,2931588307957733810748174932237,3525804362961725590651708676366,3367328694677325181649181907215,4209143639198070324804252408080,3525793483957514632296224037137,2525696320241621097392370751762,6302385010741101642730203872052208099954608960241513896211,3723874771756359772857562863892,3763488853161210071018967537941,93912854950732478802972873078244938907755425962262,10385792168770284481460194453002520,10142403270453049909069244167624985,51629138007982335647421846696184460317160153718102450804201754,10142403264400598490692155161221404,85080409535713575534448336886492698909,83086567492511346599498405828904491294,85080409565416877166995646704291879199,83086648750910034172654521025814075680,85080409565427757499354152972433266977,77102688553871819059429653044181702951,83085512351595613066579389929799948584,225987908146235002309253588375153842473,252580904514281318110729845164036495658,2052663664323876836022251746954880496638251,1372183347170072591150042396548027456461100,555392668548685893131951695983097139042605,1023691663359497750948041213714282748483886,5709606065818255174862397303896967981438638386,9244375313765968602896380110397918853172734368122965006643,422945898561481106918646278568976829721885802094166849750196721972,37191914939240404425013,2268132247813176961412035647798,2337514925536680037839022496057,85080734133499024582000645545273891131,10142403264408420504685349713516864,3773395998924552176819246733633,146890079366030557442249367263327885634,220049293773888312896592195,430393531643407235837729093,19797890041790804217986280237177160,6302385010740655763942503422472778716391419930530772818250,5709649635919088655512741982900857830319364428,1065605694123323202886403400936096342299163153603369296,2416716486369800167415628994897,769334107756313354067859746819104579870338608415512915,4233221789404553955709726378346823449719283432361510212006578997926267,769334107756503912193335472362272470422822771507337674,24421288964529243791253746905586130,769334107756204459722761059143958832774563810714458579,253238055149941500104697770094506088920,28383418779326762255831606324405640361222431874677681595215065727016409584,11062182419765279239298523678947141442668927476,70273941133790983385425838955980840806879390552009671152927712608482641369454002226839198162139486719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 873879354948010294826775677370545810482923402918541571846397839305241217880732928439295782512249073927620593414145733832467488522302774042687850587542539192472432491046569730571198895712722648628702738537912633572340069663324173170615311131409828547769770915749056014025355836610031503050689564030325670596426232354673084955886634985760551337824427360658863500120366209083735647283946148891561358098133817181775336908650868503642979670271961247334702177868901333532036942215312150430398452309075040867300787658910846032627563326438657853087988653688034947746026108067956064799432615573788713180358109120003921282414152828028755311629966928205292549620618136400643692884229130150076264208428165775348305215959358947769247106260557394282321949825195598902908576970766787488405598474524356153194505542051208443223684095242137574132828588949945059668350092280184611898561297118349441460838970957137256997669846106036180631147582635181288673791946207485226050983353673583643565648964141542209318511740801671474811953959474783383458227158854920650013867079894023071965633449963007861442778016016362898560985399810927757602845857354448682889699573355131001174862401257984176030843882889957209340488393459065962342371187377815081600262636299150610445911187999335107815203762737370779051293766201909568842233600883307326929505285043251447052458861876569020319005974860193711900666329175755665998399127175144734915887316432664687921774565784564795956234855337074962415868498406327824838979726634613186502025912599529033040527738410798181676905900586527859020917920994246191729708323946569736679294000715323777747495489037296678122203538816020580500348487625640069518388584119385106927854683498112584575867826708306704178024400509874772017827569005106856176374195725607928065758060061750011753388087141044670770073851104379616470159942340147689410079947982158339343021862949655307251344363000956886934397519091252990732893377708303339575724574683395815511194885558337311041032270493933326290906623126805893637023239817499691067085173043451287039796418617102472540964516825019091460239648046510242278424536951711085081980811947363054962618972587922780823157432167185281311423237256912464689281791728560718199628008550133477153161931382712808170370344626734757603699611012181270112784454040086771854060072775934788629314815208920274791809133918117464782098743447640524737328891258697680380696143057657343622170172062464863703569184122888268038120216960204821223038416045658625456727869120052065321870878860507799986521871774810129049282576789556109695338871052439122069285682472366419966483253709014035037245966837336904880567878614212667113591965287395121309752254572621920708435339998090849029565406389776104175671545840193607124504460337166943056744194127277849030119590155696475067138756929342065784624520168431675958772929784704171768922295180865891145938127593776693729372382515062825888869533347875237493537349784297669602110900665111005684354680871705795721537547656617732953621860353167660135628124789482843298599395649521222369211806884055922335755586651427798828714363380401400533013360083115656357220009460284195526597446241739708074989903296102495393829938)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422945898561451168058096187746630542307807643544811894189643405886,93912854950745106468913021528597443456481095326439,3763488851832612105955277445865,227304768017760847317998314,295005647258153567937764075,2387033729982698209564119112428,2387033728949644492846276319981,6302385010740655687719253232232081714192011881800365153007,769334107756204456399609841008051401002928383105047280,275666375576769522827926259,3464772801015653218913797002694291684344361051938010197499893800409848,249913038346299138246847882733287086841,769334107756204459722761059154839755464924634185603834,290175847388020042164214524,30587141469531504705757496564292349,257529684737870812538510078,2416692307115520097479606180621,227305210955813391914638133,227304768089831635495459708,1399410589794942018487945207762561360305021,3763492480380958365525756189566,6302385010738826950386399974017517052527942737853390625668,93912854950708552212251105853419480919437725768664,769334107756460356050775250341793847454897992056019964,257528946850100063522167806,93912854950708551806592987289005459162472129076223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 940392118381169076337395461460152082549616115690431008553815881681685110314103672054867354514423326545188732957522526382342113752276130334237534472846503259440649016187671218941031564513816792892038924785234907770354131989034886052098672509876005641449871937063933952215466248459263707980764454598717630327533742507565742695191243751241944661231562712847806820001302729702513196403191430981005292988845419236566464662366695928428306102338675773488797816610706392355067357846775330097866590819125179821453377967707388951448599257913116688320151177728443571225171745307065646692743351845474189844519457364268892271671075607383954174145293470279072949013820174525330188389693543212964775293131913144696960439753150899633093904529645498111582068487544197687836627821069987066036849637639140926440404346367419869748756518219996870659148401870986741203175427965764901033834873118546984848372608490472796426437706376179358127010244356075391267230396203921712507377953330138485993684848411675338779549161037404550281619201043205659602753635409359867474316589310672640311606139166639772328112813921102329257600027074203025649743292316365947319402837842814917150643584552894161233707957818852149483584408952352188150992764923748028183896890609728138933048235777016332614026387995998884723398548241539346759434227593887676148905498301831882110442331786217995127753148977934433742404600337421038187977266214443660541225525933133549724561336596895975338204348526405518719095165211604633548012623866455602440051139724029458859508493265281795245839427421317830700719248641739332685745757511044678377272637478813558246183977575455546695351149832794001107568124588768074271853291113708699970229332828200628644597287446210673502515629848847518049518764462488584637897082967981372144769715471720321785484280013306441471710856100239961472994333927780797397349077698269955983571748898919272269890295490878584537536703045586418302713679112378994684222829059077802779616272098761404273083575977371762550371233327646776606807643108717401631538310480659942469949340733922475585051693264712577618701200442687323735978107342233454651165387958661657544157787786113005379883413388906547219519757202737458821548110868135548972919645692192752304279668335858083408516153548905036006438438156168403562700492692429609670363451129235646333129590601446090730763309783016646477458423537960350757547242639605600954467075355570560588202081406873639302398879490841312598027393901267592116590681667556058153959724716196047087629313576751725723843730125146390495376731015016000837387065028982441700928392543410543213426885550599913689377125953922831596035730986681050990540989035850289014438986294333748644514438340293206615678415560195913316592662978739120836392509405628545569251392207609796826296744660281729104147148347246383201197645745751816542582887850256986285182392762926877042921776466867222888362929832400968813487772063894224811358947520)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [459410260377623521054333966,170826488012077883116204216008831245499,473913089847716669783809230,3464772801015653218913797404151278016617112648757392758607622249028815,2693850619857224027070871641297,17850679645947489401656219202362583,285341177433676756256201945,45749042318667342388443,24015403058946036005546125238115549,3525789855851890215112350801120,422945898561310474409700047526975642811646603719768473794112527589,422945898561310474409700047526975642732411185141829282992887045350,22888972665525529214222726679229333391830182895513812836819962915243432262195090758887,1176403966683650554908897182181811568723044733487815912,1200349209509680068320746354481035149717087532271934697,1185383432743411622438340621794020412893005824718675178,1164431345270635798202972596032199779523218375782571243,1176403966683650554908897182181811570020239775174630636,1188376588096665311614821768331423359220066132879875309,154188174879065938220671954764242042732299702032986412338845830737562854091948381553859822,380875801925896207790627878920907853409971296872121292422363624212089136159984,3464772801014255406364262789340984467130022885792364216676337666727153,422945898561310474409700047526975967369814343993923236105610730738,422945898561310474409700047526975967488671096351687405038270094579,1185383432743411622438340621794020413199224210563374324,2638439478149706361258768286483935437929593061611598881097593691545523487942778103,3464772801014255406364262789340984465263744051911561199955539378085112,2337449635572706761707644034297,249913038346299138246847887142071049466,295006385145924310243319038,1747912155219242019556222998096147292693071259292428853075267875395970844099207047422316584192,24015492194255641885658020816919812,3486291835015143842081210899718,3525799527258447132141183704327,30507002271410832065039536137477384,24015492194255642137883793501068555,30505942512520507732433790361705740,2466271563903627561578576092431,411052931922660649335397648,3070215825937757376390993779986,299847252377682208361979158,37193104151254522699036,1911609144309518004050287664413,295010370093037186571705638,26714002281350650699053,5709671416650001301324408101162603046240820528,28558900509164714169720502517013810,696973397598874853084086703286658026478901,29856974723800044570495393638948150,769334107756482134122014801488213897120157283893517628,22068380863841420196011771655822655,304682955638128525574446402,2773151323824055724554484129091,3763492480381408787072150281543,1911609144309572045047866596680,285334978318753916881771849,83492379978,83085918386070918423489461105858223438,3525793483219698919139366247760,4107749086650342738,769334107756204456399609781586929515304655394590367059,252573441568105699873661650736127024469,22716853391916786698027702912458070,2456330566888990515668637719896,2337507665930563710560560651610,25151356648452781277227803432656219,28485105911587224165726,169495718384799617595987593078796197215,31436620998791220075872,28485033816619727232353,295006385127909912807775586,374784861591768865961188707,6302385010740031206960009625874331904688171011500629663076,2931588309728621241824291495270,6302385010738826934048858596616263989098951528661744459111,10385792179652536075982462998846824,10142413177600879592782470374497641,10142403264405468647333385704086891,422945898561310474409700047526973695561647558890891604708573715820,10142413177600879592720896649567597,10142413177598518121249085675249006,422945898561310474409700047526975642811646599144975958910527905135,140908553385004486398664453036908518769,83085918455395565346629861907813145971,696978715322154376892464543856469834505588,37548964899341681259051436153576359445801162900829429044075822398820261237,12489898257260267394153936120323303738756767094,33797804233626825137528,871576285513700948363704835450,6302385010738826906825603979826946885171451041021864123776,1911606724244071301171686972802,3525783811222792113367361428867,4468072241212071302,26861486124554717535625,36601619232245187124620,25231872200905842596323598260542861,270824178756111695747980687,769334107756427696254791644415640196277756058091298193,3367348040737029935094938869138,5709671415985387303434368606771769558005456278,36602375751213432479127,85080409535711157093089782210996247965,291384920349360462299766174,422945898561451172808868538880006251395444778603637642531663388063,276871759909884330202275232,299840464822645351274388901,295005647204103772118818214,251482546468226288100482472,299841055298599695343721900,299841055298564510971633071,295005499630151179220655538,85080734143396498348309954738367798708,379621155166037741365796277,299847253404608473027354040,299849024292039552365534649,16771162286933897828448988025885095729246248378,3464772801015015613951578443303878044443565808310058658489628010618302,273244834823031467629714879,24795018356953785474500,15254075620891415865506705872920006,270826244305052601908141511,295006385073866717279133128,159522451330302317230174187641269296586,257528946796050267701943756,3464772801014255406364262789340976489895977338105212003702956378693070,1938410545323262848902126572510722506497487,98524634576,769334107756400466353791507065751646491698909301579218,29856974723800339592255804840254931,299849024292004367993445847,304685907909820435555655129,769334107756204456399609751871532721404954906565549530,290168910637725959495097820,85080409535702692103018822832827571679,422945898561310474409700047526977590170590416488381953293963173344,287752387272158597237546465,302259497341767516307955170,11374741344233143026665970424520516869722545637,303468865865212315956813289,3723878398533656513543022616042,769334107756204456399609841011678178461752477272448491,3723878398533818643129607953900,265995117098340190312308205,2476164204180808097878546816494,10385831803403870842890248682511858,51629138007993296909712718168832113981960963061972855907556852,3525789855851890149130914536950,197400175209253154515704488907918056956,85080734143412216007620714575462931965,2179001770811017834515887463934,299844891680778949317238271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 111410113331570201774317901114608664042723026747669969827459667910706517279983353412680602706653641401814294572801364836318971261626972293042833272270137368704587041711037644947764827958997004809570939992363128935703400438461767801808965592860847849758027869848321991863685760949704465203696106571023774314751989512152121310411078372732389910807964013203265225093762217147291813583297250909947062191926001253068144644041179728912205712292877573760837149279521075215459298311620274856285470082711114391895753948180521475993715497751581696682929486434330206883389040153790765562434484223672211191950471154950827260466018801566006337512082823856173390784870249271262773273378947745477092790565754705288930606533537389246371756865067875418045861824825439390520124564459992408134908410525272389015576398707244174013990010738330538852382655702051322995421730479878731360980810540538848316736453193152758961407346005706191614546254988870386595594161051581573415116805516891413302910382247423341911909167118874582160029596526139381173841671165830077345812808881556755115207509209177358158050522948491660933213207933993166823340718068146709343711069446645971293915976231304403198038052718862143672445349373593857756926010519105623218661599002717953663777496752926336270244364108892941384733810732142301941916095742377572878455210078708938672164095682508120069528652462475580568633817682121054845834687232643662221874253351836533037011466426496077103357318421181506862375562366550854595731133642172051581498666676692165667298649500094794631253692547890894981356448598475709130354217436560684867029459705423626160104100399789078426156751079549701244131685559011300412729677933063129519217964472138733666673770837592815615483464104908687131718731625831637635356727674382289966969072278831023623862705740780103061648185182590171506196249073726448777420913691509936463876333977277267884025035391973332250093856682112104649685256392683962736252267944000042578198068176945488131231561489546772112553463463332320115193468231182997372975433722655270360539150886994831586357195550938046280791088125092854876108648318023548009178831322824815112558351537737312790563213457623549382720226400308021781835128366217208593340431068049909488695219903238558689048362179824188097958663039153188282829650072326293067845622407178127554963526980261665752346163480769622171062601604207412325656293732972642340813093377225961835543576794194129488616925188654711158087867373539746605640039267779722339064114406474744414885917245757933916250525535136832992133633313856305528487879771814811311838104100207538698500068579463630846190596822148154188235012964049265853041037974480853628344902135036109901960509332744393378850979600093988186927927630473707856813557433104983736948959436400049867721459547983669921531590064506004765267958308270600265457449897406266090047789208631350128814084008026416355866782381427629912312390388927369708861634899660767689135793042001694453046790055126118767336882932294938844988743968119515877594352768013642148586793556861250761415207467008795441503966368747365408214493039844154176237067682432069346355808984101459605061156847219302335791596817530267726057915759003306835587459039948042782305624719036621662839343032053882232294848728406305866003808132095069626470416399766299522908446675497247679878074470411784371838718816001530109050943871824117468239941179600373002771954077399981536073380144635253383071560479484866983036165910571051153800057560708529306899464391235007423438577577911937443886965521629477785846850920330173072041048401791420880)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1911605516498933390248392826369,6179770391463125556606627560189934515412712905877479857668,1822467786679834455706182000137,1792736672964331551774093549069,2228539928253491229706305445400,28383418785920229992241563952866134207007768289168600986991784412252937754,37634745028551598251548,3109856503562993133414639050273,30830530399284500837738257286864421,322075131610071577302095738096183525186899079577583453404125129324087673560627,28485033801225486900788,23204007592447390921342438517284406,10142403264401188930617701942730295,1238086335986473258133654642233,25232436770474742363320628578229818,295006385127916516319829572,16772011610451488073078474793501454906436492872,10385792145795528748373012304928464,1399410589794942018487945189748162851905287,15603949495571230333469404895242448957726960952176542271389782765774279048317999718153,249904681042742823795219638687345450764,22717259503954093588206726867984141,422945898561310474409700047526977590309260253955659738867836591887,3070159005391055660314035691280,167502525477800362327216089487285264146,769323143862409321934095910496986429167367640810921784,11463971543624797090262563582592667266252807993,30586834430170941712698260366958394,85080409565408413800796561580231368508,226096285136198762739932989,257528799168047884085927742,4199238910695999567118928191295,257529684611763422144405312,83086567542028948170751430060726689654,696981374102832873534429055931778861932407,696981374102783361977044017006524458639328,170826488012077883116204216008831115234,11463971551600165064972058820123596018989539299,2179001773910124901888246456292,2179007818539222975034119987173,6302384989181142489294072944607434278759763973378357829623,2601932721847522850457000305030517396749638797922757033159499759427583]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 205497780758490894105967108312504209050826113302957246397395203239976433020331672409407471347012339920236842285054621662730114264502303449433930131255818643385904096785419396746862130779852357486330179469221666807874873083058526826347601881792893481537108511149865211231063654888957071716894932477768656430151899447491378814158113681235876795271325111742810578125614203260311682216053621201514228184447625441581684220542953247838962888731516702745126864148941516265482839530142847818231755086826062198516565774326561446114532908358783467236910517383667082881097931405174344928278473072799579211272449180529816253208516991591402752496057896003495563019968833591419299144544472188409887608696037116073667015006813697078187818336157800621379062279649594716294127737207922104714699741594760884344079423912030938196129723058454865575146494814224707830922911399723092270627309913783148136701929072438373408683368345000909607819227490452755732652471192534821121538710975646497685986508287335840309891592694080927155135820886347940136488108434824572765477148057468541214889432648545662033018785179268044021183843808170922552993987477632144643126677545832923987645331360298728943196201271790351560361409849302373192562655350261947093554116878360637536727795128750710371429289339969688747105051872713650415460087452527808931021324998775326281981487103069145598253156374847269994446061753875407106407730947810084138433805487400912458528666255383118039862448570880649703081184622907403951524348703881987605230832594287460245668922480135765040259433867990204880278155740614389511409138545068547027436201153396138996197468615833564358786600931691159496036435650211894994096640404870799545425090444129202489913230827733941402594896024912951617598263017227678080288453695390395290179343172972746219130325146461516024053523271015402130895754356643993611572984616519415780114434487361435966703347401223249248470737475732667269733340258111369666146102727840702294074807610998926678379056530327818736024338548625813476961260274440774819338111383674371141407598114286943116470806467320621895301443723983903717479367352826984809084521734890090819588169243505911370297465459889684289852216743256309195541506855990255711027308170344525399392461412510505311805078409498102056108336950998749413780644169882033145845198765451154749220804667821587684882323142759727023699994373229889860901076741739303052422948015188703321828781105036192286388141973271588501752830249728655263485452745880226885706870569551075063203940380753653229082648813001032290084642654573824717478440966939068797472886087177179838827617420909583429962521317295363121501067045827041287992981845032112777754371868165317244721667794428897709285487867519510554521252542161805724719573762251396412530032116266634804988898135014562996252629154711564185103640762915520815741430198831834567968424389955807100498123068739743863338801615689538227450383652428960586913146302772129065203008568128822285521129345757655231382774)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [143573987109859426045422714321700986989,1238086335986851560501816893554,24096701077766579878466458955325561,11463971551603085791376106546182753633237868669,11463971551600165084785144225469792543982362750,1399410589794942026950573663132743336599679,11463971551600165015453246551821195332638089344,11463971551600165015453245961399281978900357249,6302385010740700229317959873399517842265414664134438822018,37192960029470448066692,6302385010740744830807027219812757132239232553894658056325,275659882268902548737269894,11463971551600165015453245961489356176913473672,93912854950740457741097344528650845106894202609801,11463971551604059347037081826579275883413381258,93912854950740454170927774323337734283926370132107,11463971551600165015453247732286713058238537868,11463971551600165015453247732592960035144212621,1399410589794942026950573663132743336599695,1399410589794942026950573663132743336599696,11463971551600165084785144225469792543982362769,11463971551600165015453247732484873644087320722,11463971551600165015453244928363564268283895955,93912854950708552212251105853862292851425438736532,93912854950708551806592998170370871394255548850325,93912854950708551806593003006959683642506171785366,93912854950736466486940419575423802899972138344599,11463971551600165015453244928363573066524401816,93912854950732478802953064826329207837706457325721,167502525477800362327216208232658149532,143603999839312811878527488059303170010137296511136,146527003113974617714934857724735736049449161597089,145065501476643714796731172892019453029793229054114,93912854950708551806593005422892753300522804846755,6302385010740744983256850670382651054398868005110219677860,304684728399065841694843045,769334107756449467015033780310965528242747786405486759,93912854950729821320626095904607606819115092025513,93912854950708552212251105854895436620342740000938,6302385010740031206960009625874322232248578392149506531499,6302385010740432685711785796686162960302622715595571208365,93912854950732478803002583639187535830572433023151,769334107756433157389634978931918040631003016651481269,11463971551600165015453246551695092342974718134,93912854950721844978986785501264456779288517419192,769334107756438577978886652177286174332622564920533177,93912854950737131100938312031736707135632970227898,51629138007988183527260991567625287703570486455464543733031099,769334107756465829147534672563389054432452555702673596,6302385010741280157585472926265472892086524193513118507197,6302385010740745026812994123050514431179624673397184012479,6302385010740968034264979429281929788214867278620580520128,769334107756427696254791644415640196097601077608063169,15253956775020424180203468629647554,167502525477800362327216087286110658758,769334107756204459722923328347279574325172828988907719,36602159508052907958473,280497946928776278099337418,51629138007972470020715337832882867956082355238115420478382285,6302385010738826906825602762803072375232567557048087224526,51629138007972470020715337832882808516822744566143163285709008,341072271250568765613775352824171385047289474241641355107150962002755249479890,341072271250568765613775352824171384976508083222626447516712585846762177896662,143238624429980086148976566851124099404775150592215,145065501476643714796731172892019453179345066270936,144700126067310989067180251683840382433228250030297,142142498201981908960323803226586887148830368080090,143603999839312811878527488059303170168486300623067,18821798691292228786703119478056889981970178470812902351702747067594427323869324419292,5675491719333770987251816375865159234553147805811782068347377591853277,422945898561310474409700047526975642960207870472407888976983859422,6302385010738826906825602762803077211526213883517529628895,6302385010738826906825602762803077213297353630537560105184,144700126067310989067180251683840382470607886721249,51629138007972470020715337832882471754814489825575561110626530,322075131610071577302095738096183525137889778028759629040233568887387883446499,422945898561310474409700047526975642504592738113804193734502686948,26045920777607590251508697839023877571419943262523842648476359572200337625415355506918,559523178627218026802710237407332054463046236348590687562274316520,51629138007972470020715337832882768897900618634823047426908393,51629138007972470020715337832882650043570245571514945562091754,4799293452651375193925138385537021237416551702880612811507647822504171,249913362429097902845120813522861433071,10142403264401188930626498035753286,3109834742898240070094595465544,2179022326682076018710340084041,9817805476541227246130353054196042,20689969402449390715668124691898703,93912854950721180364988893041999731213841613988252,232516966694164728126964045990145936000183857836857231031114291914668373942728,769334107756460368678927988128984641332574804437115349,4543804501660824444815410620572120,85080409535697853300669314743524958681,279812878904908067903166835543838958044,134104239196661942910203536646647330540722739093981,3464772801015653218910142891652924980233728986347447594174389480202720,769334107756482134122339339850123058806245786375299553,3070215825937757376390993584611,93912854950733145120851641866281986941138948956644,93912854950733145120851641866281986941138948497893,93912854950733145120851641866281986952134333997542,93912854950708551806592996961297477827037771473383,454573966659204268369420776,284125610047548080298369513,6302385010738826906825602762803100185987357650428154552810,3763492480381408760679576805867,24096701071719736882810317157212652,30505942491965964551548546917376493,28383418785908780288936040770281486325487932758144854184586120669657276910,680641837260637130753822843051913214599663,6302385010738826906825603655278680247802463755824878330352,2773053392567967126222205526513,6302385010738826906825603330760126589375736972683890794995,769334107756204456399609890535326002306553693045400052,127827554267769274519846399062036068670200889780132469801210429224101191243201151151088127]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 25099560082966778997772026450363159322835169950094138664205320696656291625140729046958607354119119072306048711417496329545023344196209923801736431771124237752797983539570083745758157844199828881049381298017879761152783357016304681977518924319677274968314258154408288227294926490727079112505096433515752837265165630167353180529408681030382012993917389326857328453116857945619389031313178818497870377630151786005515537764453737443232773143484318587323725527962670908279602653026790543544003648347096517692563568584439970825496072811598410369041483331220224288496807488975880342961597721742679943743853704483043022195658152367827206603518005318596017408244507345390535317581114849585767690918348486657323907582491461062395758057687608366194974573824687649735566646180607844766472164491734566592732985868658452616386476014552719450442153995101719351821229944175815438374771081739786397896536476491960598524398445410107279912841445673813498361634947115512382466012550129296882465538624414364089109494914270722507935992249620978725049900434785322340082918577527539794158611837078018056729725003817002184876920713172904363383337983956008990456240404244950461101209895182207197877412660354055623628918533003422617432250697630550227353343970421368953925597899878128159198335359552354642310200532274200354370672275242907303537962825533390567616667126259726934027696106338704571007254360860012963171520807977385110206596469966904590719060316499057265967179108809432281527924206774663299928975341397185154586301979602684029129738178770046854826950257366481996618436450468843168817509644187195890763322306747869781046101445683420762756193076539071435828192761281128218962704618051589776220183200679988105883252110857030722229565163324391919835122697363823213466837044162545251591239148798019014482280349414215375707390583764695841572806412068170536782860019172213757941544429289139483136001600223197118349355688778773044188561711986092171007770473900781539300779029996056737273200417886955813769344173233946802623046138124176658046754500136009077676593825379588134580550500792128500961524048466955978527287412429228396786469252937598980184228808773140894107080582880439831795194873252669673773913459253331268236643181314355245242840953125491583409501011735943235563444813274871784779264238334436178451912941723627873115619732184367315003145453302298884002118340742831492214698091967403889991165652322364745618426342450529380701183641624210268860842759406013236880979444789729795532720465347849784912859717410697601262398259878347499477733342337381596681393535311513281547411434017072127860298175203419721661940466038435681177915397751273404515299967259767847447260490018163797490521774262549599371055012860569722188881048272767876621008500459927007050865830756266757874541281264671306677519033969256843321989430667999963212996218177033887711932543937539250068329436426569091382568466035859510759958918711886698855222725057956232013687165251603719750756350222403020100312923222157229802907011536653504577832920136976730156093767092983900021869428160711225190052428478211504387601709829999385666913664138985210135456267524228887044835144710063991973324071631567191474995127530893094171368345215414361584565472388074127984695412845910768587287534082182712372457190887566343565601340953314731655378646185974607175217539126338128870831750275243346774503735632353104277119211872616127620727412434799328)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15254214270175963456093280316826206,3070159005391055660314035790464,11463971551600165015453245518677424213363663568,14929656102436279525083733486215891,28383418785908780288936040770281105166032771038376741046523916527992349417,9817805478960702360943495173939949,17850550900183403722107629693608687,1881896165367455693405659702006,36602375933722696131320,1399410589794942018487945009604177760527098,30507002317342044090799836296946427,37192960009647294948096,11463971551603085791376106546182753633241211650,180778902095102863249432230046055277315,3763488851832612072969928614660,11463971551600165015453246551821195332641432325,81091264709727376477944521111415104264,769334107756482134122339320041870995645338335808987915,257529684611763422144406284,11463971551603491687182785575892535828517135117,304682366927719370751419151,11463971551600165015453245961399281982390018833,93912854950708552293380744268173736567842449990418,11463971551601787717168726542055515939559875350,93912854950708552293400552519499117795333643346714,93912854950732478803012489577501446387986812445467,29856974723799011426673701659517724,93912854950735804144928968146071385021414267331357,93912854950742448012980876446548224965128439636767,769334107756427712872170090197117604320655898483532576,769334107756400479647288528345464866603160260085097249,51629138007972470020715337832882273659018843221215923711124259,3644650234838872560057064104741,93912854950732480425654773053207228289719322682150,93912854950708551806593003006959593568312453636903,11463971551600165015453246847005129309013320488,31436620992189586907945,769334107756351465693441679671900174262275012753236782,6302385010738826906825602762803132826689375382222307861501,96835947444723918496009573412382113539496459248638,11463971551604546332863258502343953772113208319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 26427680753432465947995423338570125856460055843641143265646087658544298633782988267151318203111825295499420627596629298662932560164114293532173290234216658900097985058104290422181875029073571801493906670690574817010906149718881713459800556921012673466718225904357550149826081958977561704048400713673657642213123374525699036804505883294252060679155836076881294054761440421851519369076668278742970920730127966559408684315784792994418518677809452691385574380863845693267214914888706157129545711154646935249985352908867999716351731221335819531095832483671085476593297777563976532692691552208778159536139076902527300278365469757913745971496684937910243238979917722493784578921346186508638116924727913084725529110143162673705222784076052538210466761554547033221486210337799648931268750797498659629004651374633841389746189153510531132706947783765202795852641187599938842162219524142572002269121603513926628192542938975339597735795652960072773445650956351361718546302782571324436589894709300117565573967010902335414114918972081773649684713431520706765053906344095155631847787691816046749352626910323222593508963021897677754114276560591930202213132738665450918913264339016505771499478251627817534272795799715111221569654453377517485119117346703075660518209119308974410030744235340517920475286401944412452722541014798041992472663168358494799506110710566994748421740144114943112955714455839749774332874477211242299693983922540961682460345215340496671483390229703463945925474808380139760998277727618126665073412269299720357706617328122727888452441110025009674929825029564804083447736262012191971904041284875271833765354264251142563545470526364184330349463644931255135128630582248609176641338119539112676904763953740813987193689723229093732014004075608601146194685315590140894607020518657079004162659795872207738680867799788511283006082821429464078689326135589336059683751096620509961367669755639206140518831242933311150604841078476387036277946980047323920804637729496318202816117074858737172865750801016912790262681561383634286614964055565986950195101256183285193913569521300136101744076752522547812405507020706711310155743444841458241265835916521164618164994772983031343034708767471635624111409226897508944398009172857874586836030099311581268031948065897447895808498160007449551628021619779292010411012031487627752690024905629129062192723610400077900418535287496343889213069804686236080278594014330133814189482169598352391231794763101088927722188748596192746190119363339467231947574149025746202869685567118660506205682936316807062954243832635970859648751695844712995684059924858168937746797495460239841710294945719993101505249177989554331604076954094853968417752519248720851182046408310263236073464056420561077312040680369284442271008658315105233711289995747140649555691039884133254619529153177691202165655299678612735588803758061481627756359101063620951541342129373657573858052068646518444973928668826149002051843676742178720449862308800173606810637110366154539869)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302385010738826906825602762803077211526213929705876366337,1938474340558784110688535874320283033805828,15879459185294083261562702769874759899877090310,1399410589795476830347352294715883437073415,51629138007972470288351518757287556905585351142690385445659660,51629138007972470288351518757287576715043979084090619978982413,295005499576070600296899599,3070233958939589835101693486098,1399410589795298558517886297080586652525588,51629138007972470020715337832883006612620900450241937120109590,69124399585317286805828675893178704919,9817528113891979337012235748287512,5397422868256576222942592220829287417857188903,658863766021016652439493928324951664534578,11463971551603085791382151323143009744943096893,10170087252353705576895803241426407393648747585,1399410589795496628924614679782339541640264,302259497341767511475594316,6302385010740254214413989260936687127899907658107109418072,1399410589795447111322305376767608406058119,93912854950745774003686844099345719189700873200792,769334107756286131478506071733564734016536482312004765,33507709397909322960942432741172382,6302385010738826939496035004551703723826336809406954874015,1241472378270453909342583437268289255285925,93912854950746435696958325255853205950891914208436,124962523350801512203106679185605829882,6302385010740432620375577505921819413645872667818724828450,1399410589795407497241048244574622108362019,167502525477797944032098395521333765412,93912854950732480425654779097983954358650404414757,10141789177232341224050741014635816,3464772801014623238222069205349666566845651912250307372740468243965230,11463971551601787717161472839347678603193492783,459410703171459715525682482,11463971551601787717167517616235901310385169715,51629138007993296909712718168832133790210960295630442064389429,280462349540411069571749915358686308302131508472042533024868672183847483024695,10385792145795528820441601459135800,10385792183277394244725372342641977,22068380863841272622072378266527037,6302385010739718996527895135676709711978502817405885359423,68697714047903646891481162340115259156244784031042,93912854950732478803012489577501446387986812675398,3070162632316232565382242411847,4543804501660824354739020026651987,11240925941465242085574642484293871073802102104,680643163324260101222610276660983555007834,224883521871146326923388252,6302385010740968050622461579607280596255519460321051714909,284126052769405849327609182,37193104124863022015840,11240795292975413419109907340427482145013507431,769334107756465824495236746738516819850436670458832237,25151356591633120091309050243622255,11463971551603491716904226851118194088668472688,1219692976910480946984244339824238195942770,1399410589795496628923876791954414843078012,299840464570199673311896958,299844892221182308707509632,206050461299632601927762212785572488579,100624014073576860047385151784129418447067817593805565488112127743524463444038420551905854345257657739,3070196483124643542324197959052,4209147265975529168691776628110,769334107756400484300884587810931054048733823786460559,93912854950708552293430263080442056985127404578201,422945898561481092303629905259947647665229224933868777607160341915,85080409565416877167049689899015120286,5675491719333770987251816375865159236094680276048135006741694071842207,220047818034239253649499552,6302385010738826944937894337937726294011283346752264938919,6302385010738826906825602762803100185692029506696311154149,149212574872431568846933496282882764170365395424029052162327822765228668212965545142789610,207406132468939481141522186552241199514726146633989867257432795371409787077703635622110719]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2693029694056154579529913088158197592076267351748247936899975451522449422158802030088986456427078647032031612858077158893930024287185951144609779910694705326662221381722573410465998859081719080621856270296219271802037028493786639874562043384214615251935806489227795639242899404021517235846100806479667058154211464714184047947481246462238160800812782779154098000901001805010754821954302585783872747859888529934403809097129009740016412170967850952355140514534963967353266063629756607794820557025761667072041094171471782703603903067523614928373437815301671593429442569072708229403943625619141611065452739498695697746983033585975785484700595751830782785199625219931937367007722891173820208951675144800680138924622759986836124495411636082004499588395897352834105915602975559083970858651318098288757615598822746808779636362179710842519748838620009473778235245877244967708668231284851186086116060445546381374152593153003251653334610863490500190279508998095519294517110894272956533423167533211449362883315851619434750977993943554933159885596104762631948518011236827304204613721649301806399407999508256052640343377323695529444959853751031056963387186405192409322316592611234619714140368497625584357160076027980448841163139318657831951889646448594526143656818237930405575126411852612812465292319712248169501848790600854674555965324003795712147693431142817324151943891179248503714726433518884423792235094342798612582698698730747697175719513437229270682039570083278024380561344071477736060791837721513618243113382140984618095645601175963231272465042019845560957108481184839798266090452762696456925157414793246620437238204693478539475071160939606949570886584588539874576870896365741705984566862586299471433186164204125544501572297247935806577591880306669255624648400734204603249375679815537759758662917466944808365886575646177304404509879919258918823765346072791072871648568254262756448498145073403055345231080481632802605736566606822901909081362049593072681270529819758599701113607906001519088756161974475763001849918895487662312284044919452607657140416609593866798839137643866919930999488617873570438135958121261972754082252090756719367197540172150183023005469118379014657964041090464148317598035370850439069936351308951193234449177509118957686285678979529280600678200128507541041169823012383424006899619790180295196439324590447789959976044939105697199378595968013868611127961774050038600618590098409907608700933395664860232717510646404805308518818646490803054624251655220482543759577008437205444728546203531507575604022099315557331405531059971633383587526804441710296606185629713606551537925327265251177393905870540630565748181107822608253502473266424965481356819130120755744054405574278817903151235669905823167243855031221977722356846911601914588526598930907521044580518554297653191206155037964285276654638473825363416524453483697731298625842718766633024869130213109665028523933206867640740270642701552592468885384075555082417080619063568717616183597591201000903194912484757596345190922351765742465003175046241410730503308118503332696886769210800770353767862365812381753068082577441662)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93912854950735803495644241387666213876301101934164,302259497323739918826579541,93912854950742448012970970508234422480913396835926,11463971551603085791383360248962624374117803607,6302385010738826939496035004551703723826336785217699063468,170826488012077883116204216008834557618,93912854950732478803002583639187607890367910127283,51629138007988182902949018360024533726252463979341583775835959,5675491719333770987251816375925054250477461818395367530505647472420665,6302385010741369251673915792093763913813431985393036470136,236630168525242201011784164345737684857,2179007819572186580172700559226,1911609144309518004045992208251,37192905966452840245116,11463971551600165015453247732286713049380169598,11463971551600165015453247732592960035146442623,11463971551603897087760252613179855508386359168,11463971551600165015453247732484873644089550721,128623608040334844898535099499545262957149637552002,1399410589795258944436333998941634213455748,2525696319651199052102604728197,93912854950708551806593003006221723805362194753414,36602447894566155888519,170826488012077883116204216008834557832,170826488012077883116204216008834557833,422945898561442188591545750394371827269368805348191537305761654666,37193104116044648720267,1399410589795258944436333998941634213455756,769334107756307909549989011806106427201927426787256205,3464772801015653174009888474508439023530114981444305968399018045613966,167502525398566148541980957292096825232,51629138007985625408779262802851381559309118372491377971079080,170826488012077883116204216008834557865,170826488012077883116204216008834557866,170826488012077883116204216008834557867,170826488012077883116204216008834557868,6302385010740566620868023256362593892132694399848973608877,93912854950729155732963602535613822481957706868655,1219695634879229166465718117011274158876593,422945898561463146161478583216088429162812455347507228429648308153,97342003243289509177345126088171583824476577840126655548936751582454047005978361702030714539799095233,51629138007991106262926709661866221592309278449116918576457670,3723878398829110705295391991751,1904778991158597452816089464751275507713517055758345965479058702746615770973218775,20446610189301227958465851823007709,93912854950732480425654773053206867999522460936161,2773092081736095763897082095587,34236126652882210641082753339683387243912537585911671964472395684886816740,769334107756204460387699605324818049791907009273964521,75109819798906501370605069948630640618,277154422952952320513886767148967274475,170826488012077883116204216008831870956,11463971551600165015453245518677424215243270125,93912854950721846439429216897010634441659069638639,769334107756514835125283350077209997918656322176690165,969913649757118968919279531358689184075221351842691160860199956887456880318237895570927506745534471514111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 51780176643786210539587192436982787714605914513697903391661101854405592015800063770474699066720562367872027808050022969585801131152940236380346591153368313977032541138762452505305788860500148021445938431303329196991074642880574829339521066713558799545461675972074934109859409026114317946831667890021191043884111064750387300703031684410718709488401843057639423334471764628781666789663165741809354010209331332256830798087621418203629357607727526957585916216123258332334957715494617083226880481113271764765343639198824505894871576828313581800865901960312296839057029172928878690306960970146488985260737574124929545846668099904414413437404697572689199200195548091905914258456079841223503729146032858932196764366257964355155663861660932311082810021936964655193475125841910451014222701890316839366263093743555518189079169359745802590914597701932648693217930194455866935743254673911603838693670389354032273109837153686001836276388545697215408332863512592465812715222975510513325381059950619437343156289473951384421963932847159557669395094932545823947729088435205209518237600956444040090196343240185210126616899942823913346984316353743847342822466597926687506936168782035370892749991103806464439306985949372101766396579311642602799724030843212237530146774771619546817998733988633558770000617045164552601805913750749276692313019799338881384195005321447789873483067275503252208710030576995144689051157702042423224124343251424270656975721670659387959714402112774470820695150777946834698185175328620918807235897082126212690704017996137864073798697711989416790414142534852159784740803738376356179950775013644855309730338637994235148746749262676610429838754659133779538410258052596728731440849993471055989686220455459419437866728965334339856408881209249434413462444529363844859478979254312060988262568626720357402903923422184627326161719150404772135372945127628603992983193597140816286613079291686813078368857437048607016182224513369580572801159861941018335284508761849304629737424307208457515053089068814520066363368838281082998307690253329407164630943611039709438214294168447881872983793201546623982556457092798502716474096430995373997309820407089428468381992368928104582005712098857526253350907862652801175338990438482120998457429415671507412762407372343498208899061696328162930280007055943314646994335661909896656931927543164758626724674718656220203737387288335386031073725961426968569744647183037774703214380631419534392492938811268905459710513718378452734413120291700208146002913873364411447176316240870667727888552904347283803418042744658875908183476229746659146127457817652727728808066314374717837699792079362064349927923884460395922090555270602560326664208557841107690094892283814206712768789308573050332769216732590936037118409355350342644512161862158262870410941113071960009519403778648135259740550370942576807146968120572596506033157849053412897118793090112923760403206004845065723908780205080205381103889132180459810771318607971012060065821450128143915944470621209748436204922442544812649091014966385939659258619345647828471501)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [104176394129745747907023872552811648548851540087912248504676170135000097228206221007552158928590383104,3535711513152898823089661290497,51629138007983797149026506503707320346284716305435025433044996,6302385010741369529370247551175264638201881700247993755654,304685908990675565065709575,430395450176852902573910026,310731570476018445835315211,93912854950708551806592995751486196409878491605012,11463971551601787895438136828248324481379346453,156175100182168576867123495322996986222536545292966617741305673696034626878428046028679194,422945898561391303123663423685173781408990946895715850259808004125,4540129834176260127,10385792165137308664375173450344481,310731571538922934552504354,310731570476049232161351715,93912854950708551806593003006812019615720900405286,422945898561310474409700047526972072810422942614208771271137208360,93912854950708552131121467437337041674575877580959,769334107756204456399609771678573349952983119902976188,93912854950708552131121467437337041612994368055608,51629138007982335647421846031570462406567149199997049313438093,93912854950708552131121467438370077365898214975973,22888972665525529214229308898889835113720860622426032724977337784271492448418420959741,20852842703584193564388024733477375]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1655645258700694231971215149914514981772816139723260122184437837775428912428537336472701263599520968181384158296037361231155496301342299754415023560755755774971502320717858691703047314325973394100945779252735752689920910062677229906926272288477026980984069947336630373935053815626373954640154739800048135918304911313647581339051155952440291618872101224132764559149359697373746699535967481869540758420636838247289819458977750172682853257043183969452905441779843131699952771969279724309445481496075925097216014458562138242722485814571293049602911071256658272869985934825017761766195381580730823686773155864500407924414165400004573542270644902516491455662238047251753322041418017161324755887059245129686093896534645217828587812125380072109495603137107105100855653427931472670261291828819936254917416831417952486825781845769309700924701282452534770244795666320252466380477918394092233913913914051980697158488733403765916789183608586103335456291703458697818245447633271147821042257496220491148474862127917510099526355473144396712811528317989499679899332486939008541392204483440975968366084210032676955266393967085753795739952727114924576685404143581638094059553545866816420387527264179570574624364314415337425210386244504887207615405309382144306577673813787335668183867279751012728853223788560290004749506553779542657908942556053669466867573250115610948721235052955945495949909181302337421955755782216133516633485562824646858759694051506775969168046215349473344622362477245751202783002140309017333593917587984676916764246986449391486198251253710616924880625699649898589248500078822222914448818083226662637039212234022915791152494791032959237586152261634796545227866164395821229863134989390439535366964021508377256797930231566789407993828073852735790909863939586330557047191376774544091735376428821953790666374024486267742073630350186560143917560657331737677599086637951966398412152263728738705872270711773451908491325440994097799565071683174916764714036085328416766323712557993370064046951476927561504377172185547638683530433213807824008834366540575875873792790314329733856366413720218226603362070345757672117272387613977363743850611585108242672325536162610060721517611095149933438207088915251676852763559604863010327428385356246359625697115489675351957741034378712736558879892301383535138714738502595384928576048098551576609209741995124761730147271712516587185897480541077588822134422910387639605769095691811815590456503664890321631554443549312703274386062946417872112072304596128897853377951926106161552800110849549177589140361785318984927363458501053507559960455178567279401496199826541774486900958295236531520771413309950689489348503567530574430775745722411043685705555514057976261320164939133992987837941263827634974112443196862942302923361674630795162189564480672594999237406845861590457442483570221)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1399410589794942023323796204288855812942378,1399410589794942018487944937544358120663974,11463971551600165064972058819817349044231252904,8578361954805008783453986334931023906846235901068030149518467631030816662329864202876897169648576,1372139477291061378615836164015242200558534,70273941133789987524918371416636846365129441805929004520002626390343681903856812305237975029561732058,127827554267769278385228772215032587056192174302762322097553625172009591124436152459701218,316485695103997243965272527306924943423903505713733850022104387477865667466293570547038058088074867358022567780559871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 437490993129998026352309314194859800654696415434842640135974231893186928651847363253838002952985165720579402141982328080489478011721221863637828450940975867530733213937760310332880994210042446049285444811150362723556145076213004695427314025297870109801532123628815238367862510859414533480094371501239963746615410234467290066731236012958488095347251750372904510713813015323394032218311329147574824131032290600011020973787447950487833336932267580754152710185716677600352203112018630321369879524047031934789307491269113375235559364474359580369003031544393661576921219908721745982082509728416203562657186939589685134363705257300162803763086182421569987051373898132481188778957504658985535920686574480045275111039961016830213235329212517620639497985003140230012755047620627819093313869209109359019255129911768997093459004900225154580502530569007278007870921264218541922133657328999525465170118933374174709252644276244858688742283277536222405943608785505461658642716435982509199734408671471063218080678721959653004128728299603561893712760147989765610161403886533220597264947831101092952454703750500853919991266598711827610165556474265034499871243911303675424070696807619535750183484730542532145689434867394373222630935360891187921484120779588810031136526984988856683993973605618581128980979357307059750101885098946299894927915386822215915998574056646410932262699126807696700023362732137868308814111352451947171219503692353671344986650495116445356164725601372452509883716010400176407688210111949213071430474502774028557985383085101528261115345936103250992157669513435518323955089345944968984859803092787859279445782630588477636319774803758289017726786681530339552100886564443212633199876016017434046448677519694670795066698007379148401256932596106088833517096754150015168479370369857204778488095677658606446807397422067918354518636220435034121676805201133242982086479429045424867404376477085172675236672916281913311964751655178471823846654551462864965773220173927287052949151549203873082195919363279699433478967777426698039294299139409064977798673600242305151416662608955195737811900184914349981196883484812166193949244902156962569235752371860886837665750802493953100377790961562051433827569954339532520507530216393624374790566358478692313473478822167730757356734730887674668994135611083357510065903670010540797087098601756671976303257126662299830351342770931459849948606445122786582793147489877594419805802463755063800267581990609962719543183049796550096143349076453867504777953720985077687257221352280745694726218313143331049806314432994411533543662566160563117362009380773916970070521544114324453516769897167187626096636456638063222027047028997639662550421992570914696068804866446500124189083606684274479764990884330462408506404634949911740023178860455176726188654717)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93912854950721180364988893041999731213859868519842,422945898561415238866505781315001335835907728544000047549072715172,1050912923485602938009395338411116907867564,170826488012077883116204216008832789933,83315585216073159013860621445285142908317510348208,9817805463237434825662885582908861,6302385010738826906825602762803132827279815283580101995975,6302385010738826906825603655239064956881263882906821733840,6238891919618762295062400454240885222726271634827219699013116158897975326983393477800360957094593399213338067,1904778991158597462689318239895406925519250240213432572894386775611318826684919287,83567080686478233155088854405314564757696830258892333977972218,769334107756400484300884587810931054048687644025957883,26289888225273618185559218184462022506744166404441538276325472804277452614624111799806,2525631030572417362500336266751]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1424902839815175651984632592567886010973914791056471906103926878162728597095529827526569497467880962177606536194181614063164441591227999107460583702960947799147896802969628457437978288674179358202686110198984964249953337062762776109805823043616442999620097583562863648750455422553217050062372398802900723059498847158452329150115967726061262224849232773117240291618590363007298035264103058254632598048555432217456035173478512198826973467886260576942531687891490182082364963132573876656201959856980244552826713088240519030339710734985811521467135091117367232626347560940411899319394341200441627894544861718617836183148949167157345400087837205241179626176893687051380190769320695741306584972730311822159160342591021999919969931121301281438447208449070241104484844026236605977209004874229564150729120321042339463347065870294931886974858843232311154502256262857065343634837729387204650181234094384631249571595407709863132856930681738377159316019353028371485763004636217713360852366849747739822265055655719433148181426205656971708898810749988881029655869325081335117622204875826871812622435373709263591273906340320198572674326549536499647059131957257045756882461219614989869772612328476802913093199182290889930177257770167885736844847402048800552629872649551229636322409251165461442407625789400801408963010623725485791828306190616415729336960757121597497275236349193646239803326686501063021472657470006149628736658368421854012301083991810065239415315165273923525271210670730830685403745911678307471462132210892989626378288542965324910543509321823148875997959689805167286283485644242507172610633454702655168640666192730003414250592133419831205991104889817628438517944998478570475306619813600884704082733496147938494920037401978665017193132825640353862357114277180972717983261466259645459802139223113876558413112425982123343456410200803235022550144635907228341317527519575838749336320602964764664844478749851071117829656497547322765051141754264011326373390325502765281484875933093778310666385029722462510419256409228149512125252140931979997460502199198667776458850770585290026890793140884493704166232636469912951019062533612018388771906554801994741821352521066073408298585014104946082934816175283218810393477805510760969512927919737881479275218940691151407531311455642100888655386899977716477713349947790865953143683984139111729428640298712462351983605754893214557018667463135222893234924924199535211630315429562421072060820964270269692243957916012286343582092532632079322520622711606503467364523085242194277310598374780354753166831782592994314474381070866139033023654346927356905214225920509953224561390154543137412779141562699583140366948321715904454810094785056855835815973498087980040688489230961547812569053654719873612396903629872210132325291524207598193040722548028245057271660254165410005676)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11463971551600165015453244928363467490322034684,11463971551600165015453244928363518067856912383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 392935051350050576703580695128098216444597869238059442115600756764061169346745816516724184191892394258112232841908795293657653694439537917294248872916186389253812698085496141420255444294805228295434672380229366075261281108378664956501075705695006823205525175647919458809846914990983995301559277716813024724205709784607165601308377997010699120533321106373178760493295801534466414459769936774357727300162274676526271724300691414165946093061564089843881842255895364709482384527368908973662542913104870577080298732889091893702265347450651629052362475133247431721243123850725498795275335485967314170517647429931608977017605682215501544385447302658030016131087906242154550924939665553133285492182897168657481729137047066411365880355374109580288687319899745913107785895514696612736167183508450425338918971449745202374898111354507781015515443823163635976556088519791967007914296317439139884016447783080417347987548718215427461394688103423113088350212117402911622805020895708202060997397894724409010491842559262652077250825004222028173428166827533114131073769327025542651095461931514505762484651634895661473153439584043476027354834576434958062221931295538500512001613957054080311200155960346890095046638697545397052051779467495555859618050499766715368118068488640882229869358467075558848784310039468265036487231615426931434551936335725793147529693128794864202665240673819209907020953294490468280058278262664049802245103423450344732406546329652328539128748118353746210378965120517401641358384024294592454043498396127150458498867602314332350568670428307108036939884732478344521482585201088005287346540581419000712382766369229537440818287116932764865943262420860548378462527677221462622741679195307375387061962885422475791828182758380978214207286277201835963357125003081304108987582657801974052241740217363107650673580118098813646300724443014486637066631841192007877248031586556722352489686743702363291215013934218088955628888456207752352041404512771017039404883213409958872270977149857264411032399881054528353766679557135181617107836421754988520561704187438324485905127089583019523160766965971715364332472469082735918319901409090166766374485414568882767670079640323826451905630930805130797994906554638016915658641806868464836229520597698058974697247414154350362309005781571308418758191630573325643026317995731648044636317279854073137878345794897878121932861804672110508747902076585838094228533427616284061228145079278475143953503057619973466801747838290519843958948068995223460500675523697582855707577897084586354254962712894668078337320856854787266715434215569730631611845655892688661205354080073545833254728863406773662604115832534179373749989860110403251835658032250200671823595333694794951106485882967840137646088227323958517042365)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170826488012077883116204216008832692661,1399410589794942018487945135704967325725120,11463971551601706587523058232467822219749011953,4716004358291384578179210771941661705830679315411520213248246766275324858080156165574795024255506852782846463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 503006810478312320329881959273478321760308055435543207185323425261070771176951043288799730587001190058133911397443803957147420092730979772223189689204769152644612665860895897890969329036734184995219196316289907099228301827203641351111437223543224604123195525979949565788296589053638677303008422340184816278143866850179866766718627693100820604401384981975797879796691111970347028501915864912764456110214629760154268521039443613195812470975773056671105929309437580974734147707430557646570693978248571416907059083909644939222324194256605537769193992863645401033157826440027773921367075513968321669073763674018482207844149925971522056302412311270189610062937946115474215142577643339631900517272243368654600469113303150596750680952922468817509605979998326208234067484944584028724876359543261459159272188696507683807589672447011211376136957829139782466344442333431769784895776365678517555681619566800847946237397961777258573868247094079595102846477262486661911830152418291515972686659787286345571602000944473181549152209950250053374957229384082075302183013600939467979998896600779795327230515637207928403121325092043998149294832139390154509326239186584384943116420831426379145840411201837866690914158091176202149750601757350493257854396145854292075824502069369978711136144617163231282188375550839737162856194790698559840331617981077533833947641416472205971077005587593286684474577379979710646107465702055660402660173167422320945707764855313587452231289565829723152517636896163834709548291828047064308909872542007580394295940426797148213801033492637293452936738501181466076104324808620251551178787394411260933402461478068577186165826157841568488630527822351386793778513619909505109092559918035021785638170038902708767727271602965872429095733414668117155083898625872132504800591814460157200095035484416027398424078928058607904842224587217402249547584305908027369627138639022335141971116502866305896244212138899401861714320220681825420095973390792241058374284488482837301259272818971916570479301014343866486742244389083001540477430155126611925947727208272514863815402219768697471773136752494305002203566894949854449166231420249448737517440217476524452875255230405120999201516992375235375811850817278870018286549488394339235126850085044052978768166733675101079440864403328914523004007243057276116923958818086949411832031140173817043698373603461160774910763537007545061870261410907242758495921484826240400277194205597866493746466676525085618130643414205663555647192394860764880034956889256442376233801895998108256399991774418556231567547240449695697195866513695372569446788948445097714526353997997056637206747071636318702587605220565045009433222592946440315716212301512310476308054347642668747493206456132911108752600230600524443072287022887722824213997501833832835350135258541175390473262)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20852842774911850966333522462028344]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 57 s17 12800 (Replay.Compact.unpack 57 12800 1911838676559369584439310220917605233339181279204637715546421079727920784163358363636525835834755896653874848268444923670927973326124074192519752042306127131882285513233038424512849045046154614651033796662664678956327281647710839015496740883738155474802036555624491900220809070398022320798229504983332)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 296717228670622750785464047529329383848825153228608561850685088476309540044800 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12856
  rw [show get s18 12856 = 296717228670622750785464047529329383848825153228608561850685088476309540044800 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (296717228670622750785464047529329383848825153228608561850685088476309540044800 : Nat).testBit i → i=157 ∨ i=158 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=255 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (296717228670622750785464047529329383848825153228608561850685088476309540044800 : Nat) < 2^k := lt_of_lt_of_le (show (296717228670622750785464047529329383848825153228608561850685088476309540044800 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (296717228670622750785464047529329383848825153228608561850685088476309540044800 : Nat).testBit i.val → i.val=157 ∨ i.val=158 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=255 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
