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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980775231620) (leaf 1171471))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 1187857)))) (.fork (.fork (leaf 44531361882121) (leaf 26940249612301)) (.fork (leaf 44532435656717) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46731190509587) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (leaf 118208171548823)) (.fork (leaf 118208171532435) (.fork (leaf 7896026202252887867526) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 31338296188951)))) (.fork (.fork (leaf 48932092846103) (leaf 18143619751945)) (.fork (leaf 31338296188949) (.fork (leaf 48930482233365) (leaf 48932092846089)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651)))) (.fork (.fork (leaf 50031738724379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826)))))) (.fork (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 8043618171440365453450)))) (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51129505521677) (leaf 51129237020685))))) (.fork (.fork (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915351) (leaf 88521357615255)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 105014031999119))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 87045020344130017658339344)))))) (.fork (.fork (.fork (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 28040029822979) (.fork (leaf 54428443107331) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 29140078338083))) (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 95119098552483) (leaf 99517145063587)))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 30239321546787))))) (.fork (.fork (.fork (leaf 56627600613411) (leaf 30239724216359)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540203047)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 127005338427555)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 57727112241189) (leaf 57727649128485)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447385737)))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675)))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (.fork (leaf 96218878664867) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 24741897609229) (leaf 59926403964941))) (.fork (.fork (leaf 26941055082509) (leaf 33538124849165)) (.fork (leaf 59926403915789) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 130304007577771) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 130304007577765) (.fork (leaf 130304812916909) (leaf 130304812884133)))))) (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 131403519221931) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62125695639569) (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191824))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784723)))) (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 101716973625493) (.fork (leaf 134702591025301) (leaf 103915996881045)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))))) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 94298575369917379513745432) (.fork (leaf 94300641436780481642561560) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 1531963)) (.fork (leaf 34638710399003) (.fork (leaf 33539064487963) (leaf 34638576050203)))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 33539064504365) (leaf 68723570860085)))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (.fork (leaf 68723839311917) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 1564735)))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216672815) (.fork (leaf 96114251527134608588390430) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 1581121) (leaf 96718788228420168508112928)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744825)) (.fork (leaf 141300197744817) (leaf 141300197728441))) (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 141300197695665) (.fork (leaf 141300197695649) (leaf 141300197630113))))) (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 6912925767))))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163)))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 114912724066449) (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)))) (.fork (.fork (leaf 8855446076609906933904) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (leaf 1744981) (leaf 51132995625029)) (.fork (leaf 51132995624981) (.fork (leaf 51133264076869) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))))) (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (leaf 65426915254343) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 65426780905495) (leaf 119311441748167))))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583)))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 48934106603545)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 119311441764505) (leaf 119311307448473)))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 51133398278219)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 122610245001371)))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 105785658223678075989245982)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 122610245099679))))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 141302345490649)))))) (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 63228831621155) (.fork (leaf 63229100056611) (leaf 106993846205060452603936802))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 130307766132933)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 61029808365639)) (.fork (leaf 65428391780423) (.fork (leaf 61029808136231) (leaf 128108608643271)))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900350637) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929895)))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773485231)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (.fork (leaf 62129856913457) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419347177)) (.fork (leaf 141303419347121) (.fork (leaf 141303419314385) (leaf 114)))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (.fork (leaf 136905641320629) (leaf 134706483732693)))))) (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 113039213253971785714155574))))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 66528440295481)))) (.fork (.fork (leaf 66528440164409) (leaf 70926621024313)) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 114852675792889672658419804)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 141304358887647))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904033) (leaf 141304358904001)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 3162371)))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3195149)))) (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223))))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833)))) (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3195157) (.fork (leaf 3227925) (leaf 3277077)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326229) (leaf 3162391)) (.fork (leaf 3211543) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3162395) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3473693)))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3178785) (.fork (leaf 3211553) (leaf 3244321)))))) (.fork (.fork (.fork (.fork (leaf 3178789) (leaf 3309861)) (.fork (leaf 3326245) (.fork (leaf 3211559) (leaf 3326247)))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477)))) (.fork (.fork (leaf 3522861) (leaf 3457327)) (.fork (leaf 3522863) (.fork (leaf 3211569) (leaf 3375413)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3522871)) (.fork (leaf 3178809) (.fork (leaf 3211577) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (.fork (leaf 3522881) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3195219) (.fork (leaf 3277139) (leaf 3391829)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3178841) (leaf 3178845))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687))))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3539297) (leaf 3342691)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))))) (.fork (.fork (.fork (.fork (leaf 3539301) (leaf 3391851)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3211631)))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3342703) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3359091) (leaf 3424627)))) (.fork (.fork (leaf 3252619) (leaf 3277175)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931)))))) (.fork (.fork (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10469212167)))) (.fork (.fork (leaf 10470088732) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543830572) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10469212171)))) (.fork (.fork (leaf 10470121500) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12482723851)))) (.fork (.fork (leaf 12483387450) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 83572547584016)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 85772107743256) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 92369446043676))))) (.fork (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 100066027552796) (.fork (leaf 102265050841116) (leaf 10469629980)))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 131951865233436)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 102266124582956) (.fork (leaf 11543371820) (leaf 13892943916)))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 13892960302))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 102266795671606)) (.fork (leaf 12214460470) (.fork (leaf 13893025846) (leaf 116560447045686)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))))) (.fork (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943)))))) (.fork (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 27] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 24, 0] (by decide)),⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.upC 21 0 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [27, 9, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 26 0 [30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [29, 30, 12] (by decide)),⟨(m.upC 28 0 [29, 24, 12] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 63] (by decide)),⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [50, 56, 16] (by decide)),⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 10 0 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 15 0 (by decide)),⟨(m.bitC 15 1 (by decide)),(m.bitC 15 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 23 1 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 27 1 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 40 1 (by decide)),⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 58 3 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 26 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81366276542478,151735020720143,46182978195472,81367350284305,81369497767954,151742536912915,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,59379265671200,332092513292321,340888606314530,340889143185444,464034445496357,393666775060518,464035519238183,85771840229416,94567933251625,112160119296042,217713772433451,367281180872748,376077273894957,376077810765870,393669996810287,499224186818608,27651248177,19596021810,27651706931,23354118196,27649085493,55572729911,57720213560,62015180857,53959954490,57720410171,62015377468,62015639613,57718050878,62013018175,178140481753153,195732667797570,230917039886403,195734815412292,230919187501125,178140479787078,230921334984775,230917037920328,459649822396489,477242008440906,512426380529739,442056560644172,477244156055629,512428528144462,459649820430415,512430675628112,477242006474833,512426378563666,24430153811,28725121108,28725579861,398961164933269543421546583,55572861016,58794086489,63089053786,55033827419,58794152028,63089119325,63089512542,63086891103,34536232497912903700577,178141555495010,178141553660003,169343313154148,204529832726629,239714204815462,459650896138343,486040249208936,521224621297769,459650894303338,486039175204971,521223547293804,450852653797485,521227842523246,486039173369967,521223545458800,21745864818,25503961204,29798928502,21206896760,59867893882,64162861180,55570829438,408630210234900743977504895,32174977212080062009472,208931102888065,261707661021314,195736424386691,261707122053253,477245766996102,490440443531399,543217001664648,477245765030025,490439906529418,472846644777099,490439904563340,543216462696589,204533593116814,204533591281807,208931639627920,208931637792913,200133397287058,490440978436243,481642737930388,552013629591701,427975384820241810414702742,34536448719079703908503,244119770468504,244119233466521,261713567125658,244119231500443,512434434576540,525629111111837,512434432610462,525628574109855,543222907768992,239722258862242,244120305373347,525630184984740,552018464051365,521231599505574,525629647851687,525629646016680,516831405510825,552017925083306,31947657387,33021399212,31410196653,31409672366,31408623791,33021464752,31947067569,31946543282,31945494707,33020809396,33020285109,33019236534,26577834167,26576785592,22281818297,3664450022650534889795930886330,66311590075,67385331900,65774129341,65773605054,65772556479,67385397440,66311000257,66310475970,66309427395,67384742084,67384217797,67383169222,60941766855,60940718280,56645750985,302267762492004626020765898,274910391472331,266113224184012,266113223659725,274909317206222,274909316681935,274909315633360,257312835670225,257312834621650,547622563254483,538822176313556,538822175264981,538817880297686,266113761120471,266113760596184,266113759547609,279307899080922,261711418069211,261707123101916,560817778692317,560817241297118,560817240772831,279309511921888,274910928015585,274910927491298,274910926442723,270508584964324,270504289997029,560818315170022,560818314645735,560818313597160,552017925607657,552013630640362,4107749085576597740,30507002302834934255472677865918701,379611858025047785011482863,3723878398533908715133967536369,35421856273850892062966,290175846307156131593326840,33945864616760112255227,33946116849130403926270,374793864665728548109259010,2416744297419774144179768430851,295012731564574974149792005,2525699939344351588941450088717,218841106616742743149580560,27451673835331179581715,394127675786517427570020630,295005647204103767823323417,251482546378130106297258272,30506011840789485172599468301488417,311907879299243541086212387,23909610725211147211044,2416152870,4026765608,6174249257,10469216554,36780085548,38390698286,40538181936,44833149234,3490025780,4026896694,7248122168,11543089466,37853958460,38390829374,41612054848,45907022146,129756600832323,116561923379524,129757137703237,129756063437126,411265941475655,398071264547144,398071264022857,411265404080458,411265403556171,391704363136410020340699468,391706724319651455163306317,31289353326164871090510,33650536567599693697359,33650680682787769553232,394124871286943072905269585,33945864629959086248274,191337842970963,200133935993172,186939257491797,472847183614294,468448598135127,472846644646232,481642737668441,226526510551386,235322603573595,222127925072220,235323140444509,226525971583326,235322064605535,508035851194720,516831944216929,503637265715554,2525699939344351588937154498915,110874169701,26714110299565811962215,37635807919851809476969,379619974628471217820340587,257527913381994995692802413,2079954478262363281442927645038,276870726549865660946780528,116241502577,3733723879634402301873123234163,250568645815296997573304422451714068853,111947911542,114094936439,28558900489821163078034899138744696,473913975381508598435877241,2476177510334555939557612818810,494455678061052546466845052,3644784427818549221701916823933,22068380863840977312033212134265216,158197117715687752731464747466059223427,2367220645020199975997378335108,295012731600610359648588166,2060145022143449308805405741447,2139382855178826834701491671432,113021456777,116241895818,1911609144309427916660282003852,1911606725867492890238977347982,1911606725867474862646328332687,116243075472,2416744296976998214624686018962,251485055297462513474867605,278084965896596592349352343,19797493857452180194914308276294041,19797493857452180284986300823703964,33650536567599694778781,31288614639056880046495,2387025268239992790898769662369,3268312835528038054057002471843,126291426936989628764777006963582243238,110339330471,13827975640267662355875309638441609043822973357,84567364015,110339461552,102284104113,116242747826,2347382170254000278630614569395,102286266804,113023685045,102284235190,233350577923612072974619063,110874038712,101210362297,43843519322346313227268462051608127846715609926540671195530338879001465343]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 207025224962059238646366989968265669669745227488805444571937258526965388879550378473607483751469044561691698255249060141232473182518106181296164390140438681631120326437249534287940390831348431562740279090479303637299662965126712011390384802618929656762282811614144745807708387261765760037066531125014340955207565554925885504831471323920281629236176319615863332127279448439425874442885060465695460795076447932979616057251589875617378853801838612366120273205023048066806783458280815641740776470328245785603014944152125608468412719956233245426999182531587070000367596828928377209184539919405079709026387953106712171594894670200376901243351483075616636938834726232044572873490262898771119436886410126255620311549773537307746373260855755615261191788639531718127602710578732247482805305150406903443962661611462273187314681168201011177312397617475300540911063496060061373573652501131226256107567404662953561643032962111698779645824730549316953145274477168156997916277589164839240003199339823804960287458589378095343575088664449124993604957868790567476751749287443197951508057586128909914525174158486728898971459349032709930882759690986219497639525310548688276257491036309718828764808629155815554271556507889671873595406275787470996838653500318920985575460516175511297866447593568210328585765405209897940725912146578926682224993719532776705270591412821049723547156445165633521500302051433157217906049200715632598576878299263507396475653171062336435564369381610566877998975887176964578038323025158445898583656681861309302268022988264615989929096903909259062360996332916381868381265487314212177114438412774670422705025537173178787804812688118992397573119059548131616562717413609016218027309355194763021723910772654533083562475037089195206026989919649423583483486339218787896920214480806485695087771461656261724871633051105358513621194552043687498588892001330716058874153858402775439802262442977340530337932605972687490271114784331515364009157519960124216212306850196916034239750860080888201161418051943881976305018641560171334125031375704238444145819300331675002250831485864311814626241524069154721772129981372666763327926961638178042771229496143620112038323224537717204971698903403053532717113738539978011418105377242175163666700300110549533362930592863627542525954500991555924690282162079973766735178459096845151490320120014406465091948665219238419477887406183411202128798021615030625181210049896393195268242394115022504325558867653802915498436936285512874083104528048972049094236813334111693316901328385544306238566862986608557224360894063491868727368893568743523080946482983750405796148474035521812673483114089637141065988124574619010816538465847981861568861486836057100043365851018758922860103598253175914204053146631297581880491307103047580035069332469227061160901087995036128339255569456830311230281725014877718342155791297065975779548575620383244534244748628959453106505393168873281928574408223763528157255262817464461553436591689247224999632717396329092335337510922354553329267675805967954268950680026946287962537413872306689948226186049514113532112303105312668152029529848468554970444480329311193392398290099241649127454352445244030068912886221193458751671565922139936918800918289760307767877817702781272757934147285536130853945728481746817488395943263807935664570369158471006730574070900625543114724132880128766132350006105461656386739914983856747771648131106886410288547111719335584147202133759167370178920616064009020183558965380115956874323196825195569373162866105034704050732721279078598531221480378549135553737105712831977816863520694998625660836658123461194906244092713138946438832555123448291759157540277064216312580924414196247463870207473263035420826844498133322775823284192239689334088913612834941774872650361650348963522696543382531475675280629700868227436367038074785748371764403440966745545295675858935339560537836668499439992874965688848792057679805358088970257845696091556253520363145171872047197796104350194877269733704673501586208456304309011060842452523298680736995069560677674095092866116828141534568587938138446450457658848227497285902765583621604745421150526407210217614499449726099137636778490664489981196104220750242895431503689038879344916461169163062488722191679490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [112486945310,222465965398038981542449695,21013012140548866158605848669196840,1709784646780773366659653855012440492937770,30551231273666226229804,113021522477,83086161844304760700203810415336297017,478750269027835068952154682,484784271504135513069195836,3723878398533872666537954611773,23446762641284667271572897463931462,102285480527,3819501137640591955,3070237586602510439716137669206,101211738712,3773396000105323967912179667545,466650384209916075448603227,522716255105494647189502198917861308764767,522716253564001804333033076292037090873952,22473206980309387091223429402202727,22473345632011786429130050761790075,2198811231504886504404969624188,113022505597,102285087358,27747218134252147839616,769334107756204456399609722158536216006403942378804077,8600633083084024076584563507336050,23446901292987066609479518823519097,470287788290532664729211771,105505985404,8600633083084023788327799076557694,470277161668759962972722047,67797605706495997883648211980384342915,84567036817,680645826161727554313344698854611398824852,348471078423137921349938115633373815903125,24015571433298488652639064568370079,7993870930156830243454166985637900196607899627997876130726,105505788839,102823269288,3763492480381354750471275680681,111948764074,28883300220580992939598538756723627,9342467005752366566482008873604146317360789168813781423025,14767139286915881066706915006256053,36561665989950663935256013607572933695604502058566411100787672,3050424501049752422387882791897,83085593758555565325528826153644725211,102286005213,3773395998924588214412358718430,37192671763905632932832,3065266480526235394761137957006187721041746108068002927599,19797543375053751772243895710323699,242468179703181958430013586124273587603559863023086318363021823391115019162623]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 374202777098139627465374434305351808024752997422155404190724815476225443720808753381843007604122529658925867426706628883269127526587994311605687351725648998206516633003788236062418447517146848650340335099060694284290998325061627164795329702084586233201209903941024139703212916930656411095968861184651092000758008985278787722683002207407441632280662764454032959771151509411188974132435393853138647222154664332085545580841919409209348965486631596521875364596477419566982024920892694043367574617845807887762601395187268912356701508264568857283099202082087987982117302624387962130747828618306567777147860547564523387968468009561529815853355842819386537413490380725073990531453817243972647124954096545973323271096242839528611335021869557491654856294351409928875702671937201665911161587003523263984186024944855221869779914912384418850178247636511109756005641358098639590234482784944702237516768339422957542982986465306378670874402589913662818245742226688938880879904903376875306785033844382638932045144535321627223627407184215090584555673325207547934791840734765052830342128886633368725252277808371424646344196051186633915826132187652809138721702982423615836836012243274695476383363528328237936466949154191827986469450061185655005087765692430842431345267232364632338155089809025976723731084357759544771652373072479170027904777015235055315470953896460134081731726921738033828398694082492730893936686612344868204054044875920861072967332462421392801364667714224833315375253552280886807687715678818975425601075192305972040380959789165419937195401002652631703417750075396109371766133365121516091048021499690186512950434564943591693842917208972970476704905068560105666426665081217406677111559887587950509113419308823123887024157673315554992809853557838331527982875681759340362244163612051773190333695362799966447030387650678291242539587033317789152145544570937091919779359248655089339509820561199496236526994730492858232285523263813358434832827490746173009856047145694736709866511701118964081359595482782465468676500585825015399415548684249230986084656138063838904744889194183344119620642473490014754618254898900602283965058219886500117367279501470621839578048149268039759574283519279852070247503558138929441588018401050294689994167537801951514760965743871190414810097569859341579596213565001572929986357597027290022984785802313916973555954035219534176006693838104951799794771972549404825831784572545174717786848623379828437299442980701733853754653334340917653008962508057833993163301943999437756492354875538592744077512001192455037010082459795141551058861731772228712993401769397750178325555586512646585981921720971560800244538476321398712912381696723240329898558571239977162718198107907764847726776510103877648781114280455507129559343859079797691559681240102497805124374340821683035985257774896910174494014048861713837318452338372689843891054063709504003088546812013313708781058426185550507688506584909322771905187562097940333879522903838144728363521401815797)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [83493164076,111950074947,102284039236,3773381483992414502928971338821,2139382855178826834700954408305,33507748967255159102491583862609268,3525797111177821447951515522421,1911609144309572040648746341752,4169529558678970041954773570938,114095003003,203122561411852428332897660,290166991942058345046611325,99062420863,284125610047548079492994433,295012731672674566863459722,1881880445346907620353327535499,101211346316,2139382855178826834700954801549,1733320387077744279796490442127,34536232493505190303121,93912854950708551806592983661930618359679442916754,1822452069906183584195434550675,1733320387077744297390018794900,114094806421,3050406367162458202950262494616,3733781915305984538622387295641,36602664210315653420443,24339961175909654795021939850646941,101212263838,3070237586602492414317411734945,30830530399284500837764638853993890,28558900509164714133691706571789732,308312391481982579375969701,70456386216624323759461067773664433577,30506011840789780536712606355068330,250275686881884169804551599,23041728506159402222755218484401584,111946929585,115170383282,3367340786149004507199608329651,287752387290192786956326324,30830530399284500837729454481380789,116242421174,479948568225676996370372025,479958604479581744309409211,70457359891139638563532955323616925118,115168023999,24339961175909507221069350174234048,3773381483992360453135567295937,24015403004544226530929624579446211,3733781919438559667073520113099,25475914766627096899847914417198540,3733752895034952956850416653773,22717170333583424789525594194351566,2416735828444972180940004955599,114097165776,4209150892753042071183292896721,2297850061572911867856532837842,115168155091,16795697236111732773941356025648602,37635771961429442106844,4594210436187887070,170826488012094809701172496068324529657,2259728144674020607149614009655250027419135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 28445761463877323715687489320795064812183697855156769763441789912038838139298036865895912275607630279475319791519576646874399457153070041911328521336286006679487995458358937382642518687677316603072293101727415815256921877841697898791098583125589464686770944561219438032147560157388712218360723660956450262066441437481781048323184931840026383231487219781471554631621497958329635564027825752120482857063654472965886387992086251364672364603111131756475144169501685640051900670075594436812364042734684818825767296721785624004904196549742111198844987104518176900834670258084994708925973391281503531671795165329910849782932067378582324121651662853775703184952883874296744980166545331886674031322362773447830031257329463865825882910847357887306682279706119901164862001205356531616474671529918755640268870594928366038303810972049132533811035327737066425712270280027290669388021255448124092256000563259478112095019339690685270198843443842249438141788352338852588376317138944949851377165223194069841657939744035328271715158904928502519310303770326947779032172041094922415085725136937457804772783201746178178599873529132396288082922593691635873886989064268875989501769319077769527373212760726216382251423399845912855872126721744712412173912304459237982868253576528203393316420220992054018363996993422281815811318388480607511701619766148338491455707410570542945084923813878654690469569067071063036559198468993993225266115550700651649402536950054548058747448032380393482351739912525287426676890642809058414453054437748475727261045142694067543108281389526381956683089279279965063186699303782368070821605271892329399455796231010654624626825378005289837462680655269335206879967994137613649284663572591756805779367471860481314492529343672048851877690320429695503336080202334994673094163497240812700761610437451868210906735211335660235994817679072017254292894565088526035502603945849115035790104941752091456578460173646926549929180251285738207041947607345578925425671719395071319522670685113627492574645428864149744825864121181584471144836250471203332927157208339540142625801031959274382768527626078554877048113661083612001346265007113597111141683564317509671182433320946221947937006690955080838671679412322289657886945900521047983194597432644152976851420041301099605995871206304026086111316365562883234159207754595988761364562760579755510308056957934071055383563399518874104910269042978172043160622115507656226530265564600931955036197534644363450715182988774146948961256206402684762811379400995296734477124246409997608425144582059761845488422002283379175881293189507892109366282998142018131414383834319326110817057975386464715187159459713061205770156931889696011051544582140436058258886025092366136726827635676720456309819558342710428339128675952994903708781647829134888525586766420892980671927705919458391260866856600246182488541930018845174127626294023047644608328451256941177535835269380662927188443531098043594248289331027524202463133188003759229589418639503598886953383613732774855287045004514580970233758675261323573989341)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [253228318989209752806616308309103351296,2416716485631858346873209001522,233350430241601706659714611,227305210955793596409878072,27585315141253940271372237661836858,276871759909884336914339389,2773151319101256880726643185214,1851261038411155169046298949344958621062721,268409573888093159636571714,3723878398533908723922275440196,3723878398533908688737902827081,116242880076,25475914766626949163759140548286029,257528946796050270118876750,28558900489821458297993274483054192,2416692306967892101700038825585,28558900523671824005096054492927602,22717170333583424735482398665905779,2466271564641623431916009690740,664302963572066215995176381148194373408383,3525852721765523720893554038400,28558900509164714133691705498048130,102282860163,102283253380,3773352469772257303686535321221,3773352469772257303688145933958,115169990284,3119720129029576518539797730958,680641837828544599656069614922436250605199,696981374102783336583550534367036677166736,24015403004544226548948421135439554,30506011840789780536692826153064194,249905248999747463862172501622948337412,30506011840789780536677421714020112,85080734083956028483959120700346537763,3367345621852282965716307154727,170826488012094809701010364280303654701,2337458098053444064108645586734,36749283285420354082611,1822460534600818436611307214644,3763492480381408725488492255029,2069166696128345225447508863902661367043895,2292419178002394448254877134422637060822843,22717170333585490824875045145941820,3763492480381300654490599135037,111947454270,113021065023,374776154674522877107836737,2812779912781391136855169570626,27747218134218052376388,2476177510334501825987165656901,3723878398533818651929728489288,114094020425,113020540746,302259497341767517918795595,109799774028,30506011840789780320504639868671821,2416716485041508486718147041102,4169536812676645655884194387792,24015571418791378817272311907096402,24015403004543193405155310282774355,60267141049848434776489628125093000281698456448497311332243287,295005647150053973879330648,2416686261896018120991195830105,116241766234,23041728506159402222755220095014748,2387025268239722568324058224478,34831632655246777522016,422945898561463146527077016358947608284073614801044619611872302948,25475944477188039748974511996180325,696981373615926283982748220930853237167975,111949289320,3070233959382329738058779629417,454574557099129818909022060,287123632921345234632269049637967239023,658865096222756314780510634852445407811444,3723878399124258614864468776823,3783299521305122770042350180216,32470161148251430590330,454574999821002989960435580,36602447773617727248255,37192743583977506772865,37192743713720954689412,275668146031837441188992902,696981374102783361978372380764608531011464,2228553227175809090343743526793,2456363213788789816722162227083,275657520292891230661810060,3733775873481043792651267217296,36749391385007697303445,696981374021574484519590694426090201552793,29856974733472189105270564448540572,30507002266568192810809319411685278,33649779844097590302624,35420667275173707650978,36601258895891119216548,26861378024972473800614,20284846164662158320711406885869481,285338963608197544326600619,23909718829193849739181,166172485690399667443894345174160054192,83086161844304760257265753474571835315,33059484033738884519861,20122527447360128641001240997894073,257528946796050265823352766,3654553752791684163433583876033,1361288325845743537990507529104133618472898,285340882123624405648414660,3793203041324257920268679124933,16772098722737419833344466591986353492928370630,4540129834176255944,23909772878986988361673,32321614270791040505803,3763492480381300700669818607564,270826244791502937268197326,304684727102000548824913872,5885453421192025689229235060961345396042905435387402721240,203122561483874834777905113,295009337021325854984935386,460619186197202964782553051,4549820300882863947476104755983373238981040092,37191554706249824999390,34240472037204135483360,3773395996563116707419159271393,27451565702741574981603,470287197922664710911760357,459410703171527897864083431,30506011840789780320504635842140138,26861197825991664506860,4129922732009881286858633025518,304684728561435151883966447,33060384698677232179185,85080734133505069652937873131429992437,2416724952245188739340851320823,270826835159379685299525625,10385831803405642649062245852813311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 871744444419246117022242562703461961172977901379509906629037094407671326048196136099620319431114416989500838408856642659015401751622709239329158132738236669072606499185431239132448414072748922566834501311937827734585305994986019887821968225385677871376475286945766544104292421483953398035329965963563685002662667664408965657167382061556217365493177898551467740438663906957219605008086046634215896001550193161328440671804267555747652064917560708605729725252012612781137009160437717430891251667836061527187591228638779013076866581890701244830027129476657898074366655241960546633339610145936814844940352929003194331831772976153388009747007739066745459710123392752734168983206546132619618717884829213872683281754435225277830435451859396012057656618331190360744292171320615847039747389321606599427660095727689643450008548365234990737237528186496756224106896266404476440808599117097653234678227854912091313307772294586794543836829424207905206330974102694793512867295465045647612070037667754708943800045265974963132754274712169655111102379699882579807134856539646687947315672830126096179982431464206028519199258066767842430165155219350407361489091505043072321417347999803282890319911316291874414772273117136417449454956156393196043260733289436867171286117184008787080437606433794029973135792596367918851368357815426774642388689457110431382961758674573988687080332433892535885873991289647267440564018433119221227030969385905439392582860084443872509980457934301571573991104485448104261219081047968087963464118835825670973077041732699868075485230291634034526651115264329451485778810704145572872430169633809911864914297141215863068768422150972443569347343580388108971204030129933222091454188720030581323956605627746522968093107701107514509657241662635838194368919054679182136769871244506107375889202871009324185241860580786248416109131538692480915531250333328372261728007089065015656560781181457549170524230525888595670294014784486514619935571584383366740159867545889346539707666776264573157383925027484505060261652308853505892121135884955539744262565135347405461664714056525639761985076492090396302695693547638712929093810191262302537202970478027413255625389806101280208824479119552536243669082276285933833641592024330650392287844084765188646252741689477231563987592359253468919228008051347936587671408924087251564653755167442618828484227119666989828453449143095259195710247935171328496362451578780771318104845905450958395292075904175964887398172438831662767255399863450889018181603538996369509191209417470861630179756129807290031549178705852230060994961145448394010950871664441527434695547305361025203608339471556438321049114285164439001525052941103139239815579543199622013252090604333842474320158896319566560852489142093404977820943691354897841211019430393328057031515943405152626413893023566812686021551509116381262154106368000100769717516418949076026617160399968865982423759403913028846038556889832576536596599451748794254936377204577251181443749850545751518734090521762774096949987933417807453703999954300918519707787560135791463590512441615642703959020010016526693806405937659182226509076176837568700267098038685427987602768609767295372484743633960994671932076208847526730247962495669622894957962108981590124363182440872534722157604585219726660410011874410661776952494457620713936312069299446654112386309260113812767329307312482478705247903660735327149858780767661400456395057789863436914390780350061)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1911609144309572045044376442880,2416724951802412891149093476353,290169057418921844753733634,304684728561435138729613315,769334107756460376655594215330987533598641226277984261,769334107756460366685978598752045453411609329149679622,769334107756460386626832721783831175910887865453516807,11463971551604546194205509998312519315189078024,93912854950733145120851641866281986943337703348233,769334107756460376655594254953532894799653691540248586,769334107756405926824913329145345733257578318370379787,769334107756465827155396510232656877280789163793389582,391706724409732243803740175,3763492480381408751883483224081,30108185147923100735506,32174472685761461819411,34535655966782998517780,33945288098829181196309,34535439789602838222870,34535655966783267248151,34535655962384952006680,29517817271173190391833,31584104809011551475738,29517529023204852635675,29517817253581004347420,25385530408289024743453,30107896891158669957150,33945288085635041663007,31436639013189729228832,285340291935891636538873890,340930363327552033328273443,442485446296811935570008100,336094069753274360757032997,336094070185633119124133926,319167042423477278177630247,319167042423459685991585832,324003335781555780356020265,355439244338615427194230826,423142632894712303955417131,285340291935918021595535404,308303831273901293110204461,233350725623694065024931886,406213243949297436000262191,372364058473490014717515824,301051014243997462827767857,3723878398533872686328894494770,3723878398533908730530352502835,3109856503562975099229216086068,30911660032861337989466484223645749,35049271596843900279592537636476982,10385831787687244639828752843970621,493256788495342665231177790,493257378863210619048630335,483583611051007752809289792,493257379079431785848838209,4278468280955347790035913349186,3961560468077506571460467693635,4090253029095270880087980480581,4090301396164705704361229621319,4209143638755366494641562392649,115167762506,4129915476241102157048018442316,113023031373,116242487374,475112864947218479671547984,475123491568991181428037714,475121130313705348586346580,106579531861,484794898125908214825687127,489619974782594029768022105,109799381082,109799250011,109798791260,109798922333,109798987870,109799184479,109799708768,93912854950735803901401379437711653509411057277025,93912854950735803901401379437711653509411057014882,93912854950735803901401379437711653509411056556131,93912854950735803901401379437711653518207955638372,93912854950735803901401379437711653509411052558437,93912854950735803901401379437711653509411056818278,93912854950735803901401379437711653509411056883815,93912854950735803901401379437711653535800141682792,93912854950735803901401379437711653509411052427369,93912854950735803901401379437711653509411056621674,769334107756503939445430280738702927334858691828258926,93912854950735803901401379437711653509411056261231,769334107756427705560280100353733865783289159125178480,93912854950735803901401379437711653509411053115505,30255578934535570724978,34682797512225863112819,4863988760683452534,4863953572553267321,11463971551600165015453247289582867488430332028,36602663928806581246078,32470161148247404025984,3723869934872273547237672065154,295011403236843491831715971,2416677798529620899475105159301,424348016777308802272925830,897986070980790432665326748704344868022670013302511755,769334107756204456399609870718612491407973376075438223,24795342688717003561108,295012731618624756815861912,2416750342639167902335458449561,3723878398533530386369204689050,3070237586602510439716138195099,3464772801015653227890705434562810203188908900517751292105470746237086,769334107756307909549989011791599464922562648510961824,2060145022143449308805405612193,2047259028161239386993897260312392239421605,30506962616218127946426125511301287,3819512132756707498,2416735833167861145145346496683,2525695107773648276458404780204,51629138007992203058411205316158910792966614176058861020190895,3464772801015653227893263196303397846781032000542870306450328770517168,2416739461273719756116578146484,34240472021809630517430,162184964378319165392880931968048699578,93912854950735802765477495656206078616398814091451,28383418785920231242901612104117451494383826353493439792422250016929945788,20447046011897116604632826269276350,220051213280179667255105727,422945898561433201817977802672326656986488688641106149993653737664,577748047204045087960400778972918986979065314776225993,2069045076716193488387920479577202895132878,455783925712684010339965135,85080734133505068915752721102109677777,2525699944067294602927847086290,37192960029468036307156,249913038346299138246847887147439757528,167502525477800362327216208234809530587,6302385010740655785737191553543316067202130817632231626973,295011698492852656843921631,460619628919076135833966816,696981374102832883205835612903788915726563,302259940045597691345869030,20852614927453702359517551235602667,34683139858365310703853,302267467019820483630143727,10259344703586329994624402353435389021676280055,302267467019816075650636025,2357271183311054189456251099387,696973397598874853089400212353379520747774,696973397598874853089400212283006481111295,36361289261711299697918870718349474168373707356820185136535824,422945898561475118417292985178129136231237114553470369707234433388,3397354831386724056369099489302209548615416746692806632192673288100212,16949873176083075035862340377646632477394377080,256319134397610654163573113,3723878398533872701730917554554,253228318989209752216104296588765698430,2047287610133179675142859125244639843719555,422945898561445183573776050747177118518928015083344070139042372012,2416739461273719753907621894575,577748047204045087960400778972918986979063115752970679,232516966694248660510938977276566678168980981004469450987620655202868306057657,1904778991159231103721268685930618656931442355482784990435601425228428514554943940,5709671412662073875523515135925491547635227077,316485695103992763383097486990335906854364273616600401757225597302918954930004716908410616987144058728017323917482495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 32933558070342650384037559346200143170117236675639540809643642611873240143926150535022960249345046627378996477583969540559271514853056635127642364781233546598836548847848769279921988916930683562484486704341413574076504501112110473069486567623984602339695637855388959703992658533770861623574397429654928111078558576405408134739687781822006131735722772542802456658911766352341168464315785615771313840979069904103209501316523427349469636609276791941993686763290703199121811389907340060168106301272464266747817399489647975210071888242581760855262152188835513128477967883866290591430606619616140945808299497373085197220070902262140113743791456164837958844090465118497505792067369319174064841715906103921515456230880301943779684799755217823720610947278664031621458584268292924490262977206294570916832597652655610518073115681664420072078567605920635712626665179412645577015095058177501033588639990287089127701194862980360848162511888333283036660913136208856304740659880127354056375937337219460023815358878581548815137251736860432248954019788254652799724626145375381513218546187725446197271609105903930978215901069202350023180753567109072714799413585364579222783000863987405002535601761646693879295676829615623869697097476084774318183288375009211413093296635440438672567560107874075965676898775246143203668602296388214340269563139366698339177890866842221504420028367582675777667580678272900125407840496040432340584684763619326985412033639995151145536932266031002291858085428088173245808803857971149059787757121307525379401438592570789395390829739004432954416682839480524483888403263538580370384341245278673653817766591904157032638143359032453091523868019227197734291158342020763574808478593048136882720907157828362034715512222365234120815213122271393471149458472969158807330754178064565246642959767803401654776544033453826566335466272648741709124254123725474583119884567984822780286432752075909433214516206330950509382940576266086251443970342133481441770188501159102363423862736978834533293916112807397848783845928992140915588098629616763451828253629950676880001148421240645906996530714144550012672738148987277861512500383901027536565186668200427771727132125236604769802368480546355414764392446440688226592868150401417760053508472266250854722749640160631627086932216239240009406555509284630044836753569169239281045018110546806710612798323441677613914288284412131220926968487140098549834687364388963191330231281807890172815268541401490824459526448938879690040522656273132718641598228784785125905773749180056808540899206257422158247414180667618999156760866558364981008043536534323415597646479919637757078886262055164210775150548469228317242736563020175277754978668477159603971348263713522209422367652893170840323975720597455571965372052608252816182939391696451835323269167419947255707841324348301321003115664662673266604030238258452953362665647300679418940502531931913156308382977729359157586659062668019123801302126012456750470249860903204120424660193227468151701057658375072575852902361247565331188653539433854156181935206577284371650937583710450916136783248213454814063814009634214157888289857924864922103307280427361703070092529184282841215956995716467970900319080987710727868841604727283564475713044487195499692228436619829042323123319266522842146750936612791931135532154058871747904293922619261411568502326058704445962108572488501620936902186775030172141371160364151826771219467661493856711513767067582169667063447751491866)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696978715322273227600782983254887592303115,89161681022840688581278618384733022614785442126351,27156778182317086841361,268409573888093161519684115,28558900523671824005096053687491093,11463955210074349357075638385281354374250109523,8578361954808469636756042682238089248464072614830889305100537107449478408415614509798838589626982,3723878398533656513554834758461,9220178689008534070903992447934129688956752941377383570247,2495977296375096620248313240393,769333011273420458626364914384443848439568778857192270,2545499727155761662119159405392,2545499734240176183113789086546,51629138007992568166173460104752091825102186835133808518634429,2525624985795799388758018595776,9220421119245622115292469123142331844787810728984415116231,769334107756204456399609850911571862841888977689385928,2476109802223759500195002424265,6302385010741235724903711586118350071453821032683884714954,51629138007992203058373083054562412398115558673099087153404877,308312391481982578569747406,308312981921943310526553039,162184964348604984166547556927038168016,3723878398533314149815147076561,137396319700898302540392126361774445203866478320599,3733781919438559598890913274840,1904778991159365916619846101130665462798006347652920052557384664427497666195397609,6302385010740834229793787758755332057217637255480840952820,302809199836375598966360759135684822945315748018767393345415814143]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12201116122502541665469271054019931058965903644726287462282717249990691384515824875690814568893987279337582413917165940898360325209831972511497382934959676017567948633654231868973193786197207145520877548460332757300675294655411503610452932240852544539024808874454428366164888883962663260057363024102250219102911678247924700826576164379188316156851132889166701517000293584296732765057094509863843685804020434996073578487990496095501340219106500768911144063994206257905289746460679412160102166666690761737461583366206886802239773854124946000026992515187423524440236843766856289508014545263872179885703357205238760006627789512283007992135829965586080163930491712692458264978665964728244981503535070128538057052224256190546770759722924431076805979453515100036888681960917755441954376812948850470771178023568253085540444907013841524370609616601524408154948972535938770408807717551115099210966458959033909644232179557743557945528508799634898040593734533265357646715227837120399374170730804027599578909106590072970674891980766048609883324501948331235962878373680096378215169953789017070732367428922337468058320488207351344846698262449911383076389262753944377259763145215674116917593798792793316244885387532276495384072892889293524711101093395958486340980115420372465900698122243781030450711370894496796194383501119042103645371131445766638592497626653709523406213846333544824640838599273354100559603870828583326293865453701716565530660955607511202369829405004946581414938546003146168060145564412531607801144473793961273060320649664698846709264782668781645748510519755953768776326058417533098760200821222741590994470753495567136658468082481098631273577507658793926201719581342049389333391412716291105600052383095816527371400483106484552212466868583451090587782815590585621247237650463739220454346696859556915966353753374165922888447933371499239905386197946681870943549193801887624762912912180474848732781198232760004773426611736642978212514803101342607724169087710376315242786132031381144775233039274550493274404831886015513529089624792688875749839677872426243782402225768734226624458703868778557149010376621832225497845344252672706743402001288047715748244491569935142396318036927044670015925259393386849571317836767957598266321984627253919032392955410330646369767510509178871292056585587813352450453502189208743354871104059661714362636377992524798264473006735054369098802484922745796292045316317246969558255637722617570361156853600880048171680022065753209265671667880661283059036350885045941641217146243852294455127638424830112563565403529007791219205049350965227899274980419723729290729637255493342541796377412478495507857795912734033606467068787751447560351474105505940950798626237845063143856297989754574616474547576644293351382779604377436044334446975634891139906183513472289682969279928506077412721441675857594176273232630254452179518736808454597655254797353)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [422945898561445183573776050747177199678283035999896822399388261394,170825351969399007569511289821665074197,6302385010740834229793787758755336893658875555544131869725,26714110365535969746075,2337456890013122228009368132767,2069142770024421090915986617416159221914785,3733781919438559667073521163429,162184964348604980624268238839980661927,264782796933714012697238697,6302385010741280293722346204193370584118919291398169828657,308303831273901288814615858,268409573888093162857798963,295012731564508993519983924,424343588729932424191024438,36601601242030566808888,51629138007992568166173460104752091842029066915321063513791993,232516966694258534743682624075786561874032515593962319551701093263318773341695]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12920713842497441156592361483649087718941463481391887986505735252629457046633632125143605602498452106892102937165690924231422383785957115472525318100059208218678150479867379742003129393826012201225857816885950398437187306980502259540168884364287384323877848994136040307701397483446129124396230163619416144736989171244301815775972410971721620705179098200152197621129141759640911387244467651483604501954262730042961952241486415096192719380144537207663417954818864267328047421778858905852013996894819884045565930914844325212680954972932839927584650378937157730818848833827292538226937627815210501126884575983267429502374354154127587537487361714103103728310915939620130490233557289826397842292631242038615545468399088445830503933295873166482402090051916009863073417731945155543199580192889037536975413296804942812907057252491116877909089997291804579465890460880152930236291030666344135743472830281051082008173001658693001746637057763672266021608026328746547086364439720099676294120793304629318230026783787224720722457601905128948891847240676617124217705622412320439209628505586046399673287018271487786390929152000116477256234484372485057272486558872736448159655863989141911090871857917398468898536293296029507373126685988433247973533130128481909573334907525544649291251738106231862008547352696255245799438450921283531312462430657794619747150921359921347582855683235235226773403580376486946753601332599140712673834730650596519521467797785091936949345321151454649023636648245362445148889885689186640655701538186027610006832711847371205586518546364374999995682641900867919662136821322943378244442981621142675736137325601572437209338017017908399835759829740376717187951299334642503170371936121674668764028608887861240047703778506437089711195813130563256260052948512340838781008185529735615446651644944498274591668295959184331135599987419332026798242432494715668940889310365526003439811436611846180300525900865087519480287670052167044018620473464808547591234367255125196687891727455152231741842034842240103080557767276808772253404109014835864960832883241401692184945485084724282001103639363122553719906951832660098931518216148982581513806667788304820287723647404274211095853446997902331383963684413059518102302772241433284024007061087163201846585015501686877746737304042911121738688612580333010346357810226675693893244961791192972813778735585491827944326758515512705145947114131287202919883069007742108849582727818620242182276803224320985003304223033761624804179718673764132009683844026930644501768356565225743619953245032808803494913856579121307435290648978882891626270330031521174443021287856568607715937826842864644248350851130870852440336040489777553200019168747351925589069297485971446429302338681683833940379874168230588785337258203001439288605784994819980322545770943674063945276631896381146204587134033718581946748832)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [411048357058066173695499802,3464772801015064659797754976741902465284217331941846700429839788351007,34481304688683962324103683634535968,218840368692951995351572002,93912854950738463249710019808341950354734288477731,101209120292,1137536431269122218452498237037195407227462534208560683,4288335526114975498046181875244,28883389355890008650011861386042926,3723878398533656513547049147953,28484961778804815502899,24339961177118137820708011818655285,304682365432396758633717302,3763492480381300674281539542585,29856974723800044570495395517996602,244588337056218253522065024974053744187,10385831797359241744817104956595773,299846662153940440689712702,299849025048558531348536895,392916535835196397548019264,36601709328421623701058,122302606976214152304122268360259018308,24015571433298488526527276933226054,3723985993964926174641591164487,27599608148458812939849,357857391305911442713321035,769334107756465829814177020356147049887244034412256845,3733781917667456045622029196878,769334107756422268353974638539501819523423776901635664,275661947511497510402858577,6302385010740789655549909075894095436719931027567398493778,37045314008291889782356,29856974723800044570495395249561173,270826244232986211777191510,422945898561463142872163164479373767496896105242507452103809769047,2297893588806168727225953853016,20365995605281247586097345128963677,51629138007981605387246794878601435381090117530190388977081952,769334107756204459722761059143958980330502001881390691,34831632655242214121061,2971226568764546171632350469734,32764840562511371804267,769334107756498496257679858578742270734178046491958892,295009337021220286030323309,696981374102832883206426034821534257520239,3109856503562993133419739553392,28042438110221288939122,3549179592655150708,696978715159984189434856885181354175929975,227305653569584767202827897,2476166622032429292946103639675,422945898561481105824482668598094029894097046801925506266542513791,14929656121781454110424799922888322,31879811277092125318788,3733781917667420008022474759814,3763492480381156550297638575751,67797605706495997293460516603259199113,76513058442,696981374102783355926363648201103472467595,6302385010740789655549909075894095436719931027567399509644,30587141469531504705757496295857805,251482546378121308857998990,2416720116099134423836301368975,79734546064,290175256083412164899937938,2357324384901914691888170344083,123626479682905264308842688850356739733,94766931606,3050424501049752422387882270359,304684728399169200084917914,2287990063768852693607158783644,35421784130496021438110,4209143638755366494642367700639,34481304692310739782954165007097504,24339961175909212001093382643949217,36602375944750834130596,454574999820996384031809190,3892234614885201898028365323944,3050424501049698372587767832233,10142373488557809100456557798530731,308303831273907890179972780,37634727000958949564077,769334107756204456399609751872741499650594955831680686,304682366206947704148238000,3763488853161210035830299434674,422945898561472122338936571182626111781270903645762201367093649079,15416493386690639870343116580036283,261155133526676654541414077,222466703393909317098970815,304676020545159103629893313,5620305079047159135321445132250311042361597637,93912854950738463249710019808342040426726835887814,3070240004454149668973682400969,274454203490631046900326091,696978714916545803743622939935099366973133,308304569143664240955301584,3525804365175551058874964516563,10142413177601617588666006243122903,80808419032,2822633862414487352197232598745,2822654423304230979103673425626,30506011840789780536712614946053851,30506011840789780536712617361972956,36602664199304428953311,577178715886279451109385750502753301634785,270830820106540948193812195,3773352469772257303688146198244,83086161844304760256977487909752545000,19797493857452180447155474391047916,276872497851704879334334189,276871169560019785146932974,6302385010738826906825603979886366797836145717018535436188,11463971512387371232318446016617885513248743341,164843744452633361993792443397502640049,454574557099165003281637299,742373053446987349042692140877071772553067375863144412,2320253655825031966588380003050279985522611021134771031976630535932743383921700071500731143407983773704418190491342020601,137389763020441841263705916492988984742767746621434,224373678205216049598939317724667396817785448809233264217004950994720402841599]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 415417094685031761727168124954470611407347644354593663673036576400854542369377159210672198377532232661851182879193238889427855031532332384936599420017369502088110086663296688351498545911404478845229223923364521684369271202179792719509483846750778534590362169172601574602639164376913033631915801022703709741206855345398878170207549200563665789941186558028140499603516542385910118536828043299570351495620156195243197949085359510908635011659158131435583217532595859992030175239555199114568642495935417342945791918044636819259223138416956494570990437342241838993646865446642505347615891448600320336529222582677612090739607964854121157944473094515679804160420278832858464921651429083964280223102232289439009650895542612057025120569619628585957650611364950024441007507740482933346218629055307949796675422051253640448452487646405306970874987466815484875585214196015958380617154425033935770877334073996393553534547366852681920815025939027941785466637945337879352614596224185507772524687377223202087171698892385040203922583372167688184180154651390956873918710295071552310539373740927472695671358061817700119753774331737937739964391026471313805681149843764379852802699451832113654538045846847002577213200986592693563177415535241242279129408733702626208975457071852787249669545221591346160413235698450107694886750598243129148246405784321161958102461655077673889153169044865601901589860061566313284897992084931986000716895781956230872522125919597697527836080421243679284429920376753341085404684456498897404818662968497806141012012128250810621228980556924054690106678031259967054802832016751287815214759301122693672412454253461084849047846831770615339250993919729953683162951163816660150693288639247162532465500384002276844745975897233752239120798351493324283066171211726440769817991021469552004204829819280002590630689153076430844034009511923858433289916982218266278344449404478448016392667970016384496114421905364712255472423238906249590021234041140134722614055553831061067906909783316968238196653700328580455034586215044733347330122849818626057605142466305732210359804634169464673880731602016167290669062162622111024381132339921163835091465062449336881658867270243405158624725975901171466123428044732039870860569093739695846912301569904259016062548194480492990701722076297909773836199171143335304332347504699297391470413779980032449581800518616895830110048265577928616571871889170862929083852701960695093613353839465703096302148486611377818398525084031717692004959589940175120427201323465222436297011661355915214341680409192728702796362172990661991024916402068858109667842132290452649383372078513119464668286193077511819858544199129379606453470403793810040140130014498688446691396734174115242365612817297138001747813685469321141978994152324477680839818552475895616445328903846934730737003763336499037665364526089352746523509752622622133960824334685960799078972675594640941275205458437586717541710480484667480216192242995622108440278041439093547129083294634967655322546318384682149731715869894947769803876681966451159553886633281891766365250137732091496363240524408119734357340514612812595774503045532591877621808972737710891535933634390684376982833700368828786826074350960089331831450949424214393301866611330236093725039534931609668097)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4288330689821401220373610242113,696981374102783336583550101968689448755275,11463971551600165015453246846861009722353623118,769334107756204456399609751872741499812750931236364368,2060145022143431281212756729937,93912854950708551806592987289153015094066226798674,295005647150023188899536980,116986019511631773278714811225905176662,23041778062448813709110373809430615,23041728506159402168703226862936153,479958309151519384916861018,2003805897119490486601946643012169627082845,2773083621764548016475554324575,299847696883178761663815776,302267762492004611255804001,285334093019179959473774690,26714002272539253153892,28383418785918221712052993912712256687267642275642550346620674238673199206,85080896432393562272676988942349213802,30830500685096632955841576960925803,36159653829664943251565,295005647204103770776641646,166172485720110228386743467371007910006,6302385010739942003975892352074481245264905016744454791288,696981373615926269470767868599715203162235,36749301299813494136957,257528356446190115056558206,3723878398533872664338930376832,67797524626382444011397843746247811202,3367337155682124784364033810564,3070196483124643542324197761158,3723878398533818623342425710727,10142403270453787094221273487941768,696981374021653723560518189300762537140362,5441882765296515899958352839230860486144041099,1911583752734730963988171497612,4549776740750834767195380836799654388824154253,478752777568851908727480463,2416692306082340262380816703632,3723878398533602450560311926929,256315298033368850871623827,33059375901157869920405,33060384775652712030360,252571494337873805696006006368588177562,304677201389016578637832347,30505982130228099259251362005557404,2297850062753611581562071130270,40641149253296855611444515388341057109246990179180520415847362124650258601,2268149173217337386396398395562,2268149173217337386396398690475,243021246520722781740605613,1268657744615401997963577037040381385515182,308312391481989175639515311,2047364698541441415172483304642159219187889,3109856503120181183866148921556,208702913400802145814841123347255533781,2228525421439308221874971386070,34481304688683962324103680413311317,3208861485036234814373688156505,34156845574283226997105035301396829,10385831803404314033131170755813734,25475914801685945668672159140979047,51629138007992568255283884095072089138854428589491037109264807,233348511491954676949623289,51629138007992568255180415653621207046112265747435730040988155,939941402632251571967424061562567723702702565280358911]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2190015815993606632470064489457531888517221547131040309705454956260659143595227427844096836815439377740730615561215956957659979820763651755704353982388068169613869892351316676275151329089562681508039060434599029763622137408953668737819570281642238732128155574078408263201799318238498102302809562603878752967548643461282038043544147130702153244243558485717056159599186124297256712497926464162693956659366176356549883369262399001968791415084717124724275603723380853572282884209653856231806811102731300378396753405120124615025961319539334889833265224489072021818400642528544403936902968586871159429016649367762052842734034194059850607975070280331143946677975142654718713254838275518960130142222641483206246599077893919555918714701456583889445848280595058199861643216027442872874994208472340188827095489514942024125540553918065424036982426538262985297381755628204728363483686281674421576194589536233891948436109809225467409290256426139167639583230062084722800615407736693369616504212104978630675682589856716274441002509757445516889606789106356584019966193971840442934832182982457605483535583331401291715990709140369722078923233484609748072306395646130049605529209336931182746058164246178402840581423535290638611963343372954891789803380284773658899567435535637434481747543201912217734450682574834534046188644567920261077990337084753935868295059043912024085763329479838830763425942124263903029200257346972188527748043529546725303743612623467213344787142710516417597252833687746281707934043129824885174490228347464615962504595616526839306342601760543895644597961497868943127404145330255770866903639114629235916593722436060670506551162021767423076719210962785355514167888045276873270809622955683739306014676489026703316512762749983814409780948523282298676656541897780726421960635382720625502674280886869677236069533638917087060137401346211406010923685503241194424472245579154621720593617418006758118353369921551991423273638816371817404735656594905398604894857076695277148630525811304164853635194748438338441171866018700929010008832203165988253302570815612381603930078487030801262663641770567792711687803187186725770433468240425130430873053644912992303325978550565068320441550114128866119560398805778957595347810300234497982342613650614930773526803307233282533028391851994892042711800495061185918256828074754972900947054844800839162141167205474820910079802081201302364141005819259470426192246486450568841155994363100725554642633436218650856210452567485694314254019866271442293472061629075250273346171494087308412504941708559410708791867600759962829372011863270126656150070622363844381547811400949823004460008133201561903230813581418149175688373871891289692114445984392463765476342954561393217830301137860816325521327485007960325646534747180909436410714815544525369335810705866390760567217225493451876305768349826481291630376997985692015979646734724039131834046153496196420395627956618297657264084615755210360732768124650238765368626083113031670906780793480603292987574012469417999410491397111856)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1911609144309572031850236912159,85080734004727865674042408792043954736,6302385010741280304600083507699229631207815989928103027311,411053226980487224038826635,2060165573882382757501375750796,6302385010741280304600083507699229631207815989928105091864,4209140012420629508509377405727,22717170333585490806856248589951776,34156845574283226654767691946828578,85080734133492976262689068722957361957,196735561181581219042491285537764320059,3723878398533818590357076353980,33797912333214169736126,422945898561475119147285578506830554225495479005110584810153616352,70273941133789988253374724649915084123429650467155689202370583545127150527190729562598765026607768575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9860657324606157297367620554612991940293110839484929532334862255460268656409593210402015009729646898025633925099144883818174233620623256213602903102882250488030333960781568670661781166429101391793921723614261957225670354040322834239571812744982116839149319834373571726371886859108933174891272847770433285736881935379247196221655632447357993627898771285717293818510917118257441580215905785855755301736858943695206206530551209735104413094813944444741904952459889021250075102365302244809730135894322664362653817678199313419989521307982185784175612207573802284435336877351935925487634362545589918570317654956886601686236393973461499761863145024377414369694973535779776273406723723605785383592443783035552393217084827912582305285308330156528375212138531472961104377376146854599493069461399455562592494049030816892254023089042205821685893069819655407843689589138563146935535518303973663708535468285262260895368991941413332454613225369358717866787826288668143937075755092681626724826130067769509017655509293837423335921380336111869350077066116401987455508332027281907114294633755999942439577143230578678895347353513730246251470901747253792617353281861331997945567003894794865894657163343309224915354076672120095491320774955104657592810296229614740586862964777465031423864296029543368528706864830340825947041279562422020985594287484140642680768600307689146406928945603750982621076756390000400865456594894474686957093591791617804906196697957140273033363826386832886950938745989835704544243425782608172414505611186804747568162319911903822047988942960132696241383154516218653016681091876236767641650330863495384835630314670990339258335496768356954841191341840370229709144039822142001587581126092337224745874598829337733100990486364656815348574395554384372632019987770409944308694474368797937130205485389825639596841693923647469445868119352435706137508676897435714685388683179038337366847411828241724935171821055451281299679957423306537065502881926202674980015944259765683495413903611060307137408822933662978680395170226202308569759238836589117270606448434909329964355892895410144585980881956905934525111125690067314988971856283398834988582854263532443331313533847547592485647023306204829670436413238655258342779847029561422738971143974518528789260127503743709807773504611201068485659777662701788672608779141203257993842413128720706682273025605997952345247901941719732437911005388368364238221176822857812028441290324280108601137921025256490709753936985567784983321811555400440127745337934398678235260799359612541034075913145332107627839545680651549592657827325592394267270687341302402215447926321004952232414067892222039771176610528420282950433299414631260280641935102630507870150467366344342434631638414694498722999723936141410296593661439563210337443875869776829085492816512594735306173810553646225565782469323366832732750248210398724836)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [251485055405562098671297626,769334107756503943432627381310941117090797850333029604,33797822254624552363249,276871759909884328860099826,625363248862177752031207093051114491096197287082891502167722697982,299847400960540079474615552,85080734083975374691255843334925362433,362693684952237913229600003,227305210955804590183982340,37191897052389272593670,1911606725867474862646596969736,224886916558638183954064649,227305210955813386277004554,37192960029470452229388,78432889818080562102233055728447399183,51629138007987452018216984049131787218731143042518982674490640,680645826161727554313344410589044968662290,26861720371111921394963,3927605124642088212,93912854950708551806592987289153015109463954826521,31436639006588096062750,769334107756204456399609751872741499650610349534749983,47815762257045511873824,459410703171512495842436385,308308554216915279507203362,308303831273890294772245795,276876482798848542256014628,454574999820961199659197733,11463971551603816314661867652385502981778187558,459410703171527889005487401,513811036672437910421021994,233347625940143951204361515,251485055405562098671166764,2456363213789078203247221777709,1238086335987392001253194376494,1267801730861713414372449494319,3525804362961725590651708679472,6302385010741235643220654482365669447711159909565690225969,1881896165367509749794790810930,3723869935610413561351290266931,6302385010741101642730203872052208099954608962440268719412,3367348035571725408464978879797,2545494897356216012100217349432,3723874771756359772857562867001,3763488853161210071018967541050,19797969280835568923860868998014267,10142403270453049909069244167628092,15091123008167146522075523541247293,51629138007991104657245828790542394952307750167775508584867135,83086567492511346599498405828904494400,166172891338591740477356867314714223937,85080409565416877166995646704291882306,85080409565427757499354152972433270083,85080734143412215417198796830121141572,70456386216586847059251190246918006085,80427462463830570631743914838069912902,249922448552422045979533735536020301127,1023691663359497750948041213714282748486984,138859427645156520807110493202168964544589030630732,4961077789709088819756410569849516814822457746616255908024007530784077,6302385010738826934048858596616262780911019689180974490959,37045548195469024044369,422945898561481106918646278568976829721885802094166849750465127762,211586961295173613380838739,2773168248785530329362929558868,19797493857452180447151076344538456,226095842306254599969645913,3464772801015506084373538903290959765078005713154553435120410728539485,2139417916241367092773257389407,3773337960891534470670432216416,769334107756204459722761059159676786926968657458373986,32174472685761461986659,2060180080992452322434877007205,281713808976379604833346919,51629138007987452018216986707669007473061413514705504485942637,279289906552890390252823926,232516966694164729734024761736905067083864007673390187879390721398347890042233,422945898561397279934475451271034674438964497557844450735420482940,3464772801014255430311698938392980714225715576360664595767081738315135,284121477454383237738669441,24340129601038615233457584094717315,10142403264408420504685349713520008,295005056854228226041062794,2139382856949714265776266061196,220049293773888312896595341,769334107756346021175084156910388138031049630088832399,249914336579042638434544783683321865616,430393531643407235837732243,19797890041790804217986280237180310,308312981921837736203888023,3733781915305984529824146793880,51629138007988183482795623422820882654752824065290510447551898,2337464144601003531920529040795,1065605694123323202886403400936096342299163153603372447,2416716486369800167415628998048,1822466577016127052733388957089,51629138007981239521172067124361698868732249340138733934224804,2525695107773648283055474550181,769334107756313354067859746819104579888350807901742503,680641838234351290371258073467804696749480,308309291618191715114624427,299849025319003227543578028,769334107756460376656567860132109746395214155566949805,24421288964529243791253746905589173,422945898561451168058096187746630542307807643692367832380810339768,1101550599175946048341196394358428996023211274939147707,51629138007983797149037396204468545417296703880987769066530243,2608821128419673267544303150023163402568557424904226068673030872403264449578706386,3464772801015604035366761694148500163325319162299442553617810877720057,433464759986328126819070622998562022564112847568129979680747929155897303497938315835412052528682354678820513434609151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 55429371556615533068831482392098424548776943618660209846005534895331926785739174683678399879085015296415940784059924394408159875690756129441140673949927243243016544009711470197357171912630948299326633984107305069069554853675812568206113530285465006247309387114847378248347048403689326183510102786624337938576407884546033512537549903728496328149490387052856999640951244142933785456598790272124894372354021240753420358626888410223459915714626631874582498471513368388921748277751169164226888903957389842463654763168577274270578885088974414973209508585638097619672104377941315051797745660950466396523859402217002809759622109526537921791154960792326966597153184413459130548612134945330213937213922536268672366883162683934912811394216118350541545028057415375627496559853798895697378785493095656656995531255547148702030441218141850679451495975692155607331885542627589686362357542913709788731338686862358285333223172500989986094943967378042771491636786029710551943161737973011030667603621608894052557498344149883410448408894465949320562691982703575916238321375984249716522668103104680520805734078847486664236202328116978335430073404281221427783535946650766971077983962350445521424924660949233015973300351822561005132508186212179069073128392630796493149454436564150300461046239867225765179095504795151421619661690693958415863145031516537041123078185385983828960399438681283788855106404404526931815070453681566622186097378821444289729713811625309228736454355165510164405847249951128903123018409132730371546816983568612516326392386288907141028696460732030944547996487897354906831403745490928185256188213357201986113256506198147612273602293845468616158184740886056237187272166727801243743320447608809630004868604404285571033686669468079995153024476071187054168259264110311012258749954119802595737049238733797697797771566361822472781276391610276025734361933381239393323694221036197675403715671371674878750440767529843940156370867492749658072731490950729470770602053664930239943808726945820910401659747884757700853042229487923307458288422478090629721597679186757802711966519857470316854682516688079811779577726307630684975354817590646817265934297987010449602307600195131616959496947559607989892164401738925324889958323847690267168923958190072159700364964013822673069243025343482014769449333493254860235010409940827541889052462916679297764659649450266939182231805964707474274233251339079232833894905200436098445574258753465337649694107916799548892872026662001375250108687773545426370336349390044363588530160456083823662732995254580149533160894164700182942429013883337326447011172945486781888867706294694918184992895694559689532448432170573619359347084104937961348590844992406851918157053916102622046141293567056378960538684071615222050582057038087673031457191859059701814234890132131706282478006332062898296133815309344957539456245417103374457547947715358723466384914801931207907530926668246505310890020867877597669444746886328496640459124746510245173598565873587699027862302229318825610850172616112893444710739444524735526260469910675941697207011164371360098319601524387107557629087422775280290312571628158343780495526772281105182237599621590701684713936166567257475488986133575525867031046136619673531769729391686332596754710900507801741653883636779320836)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [103776518815936970660737555431400543907329833084641,769334107756503912193335472362270551979451305200199469,3763488851832612035582506215215,3763492480381246611295070234416,3763488851832612105955277449009,2387025266911683102404143884082,276871169560024181851694899,295005647258153567937767223,270826097595949486737205049,15254194488524990819308924599707452,233350430457776687796791101,769334107756204456399609841008051548558866574271981374,51227280879304422526163866304522252110886797261282081969317699,249913038346335406021436295220249175877,290175846847588086878775110,422945898561409260229218136809314265781764811028057458548564436807,30587141469531504705757496564295496,17663899846303076964073697593491385225784403786,19960089892662723320120210279311181,423142632894712304760727374,1911606725424771032469948114767,257529684737870812538513232,276871759909884336914474840,93912854950708551806592987289153015094066226243417,2416716485631804297076852041562,2030448969196167534465169663836,2030447760270347919835995940704,233350430349677100989065057,6302385006354322027500667712264796687419068153187646416768,11463971551600165064972058820087569420724316105,2525699947904541684425098733514,1911609144309427916661892884428,6302385010738826939493376467351266105738093022203437492214,37931099911610456975351,28383418785912597036531332652931081876263562918005037510536428290734139391]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 64333941055854829056707995802991090814828207153016967627270769464875456864782153147768392050936182896018726350618664386015207145154461045510044711435817476097492616363472901517950933503061146796508325642210596433288741504053446942642967413913723999704682378828744874763887015817044969322717283792750239224513055960615398382588689007270010935429470428215966023851496202116564402970862289085097499664308514844556517689260412804404242825551766654137444101733153263425022851419704087049122139440499541987287653051738738649330455569011377947072260463072401818454390486705080886256810182185336766601987070639297929372140161338619504660918348433452809190780256328035344110085792761342843867244323542308062805962632124053767802956816727805807169034562244538466954133310842600785888339695916980133511988701673820699373135934724310601890991247577518115105687569299447893414386596822070226576257723209447987221466474901483068978912021389946250215695423465055680128571502453815416613996230130950460667552471029295382919642685135050623324575314887790160969902599462601899459281063665200205238627484014386602813725929257454569541859533732183964986890066414521600102119683628726498460608606809577039069416687475421647779734115028362307778127844794507510397419878825169009952985261823544903414914560350024122359083792688447377996078593897799834434255853435387784721926543171054338526978027928062526914390009598834744884772988014359093204656401444832153897139807529251041043736030882580927633976379501429091938724307352732240433567013495302929263615216916189933594499590210927779247283137913713881390601348609880101495455331775737675460534642565269988602391235315875532352315410770347060321497600017335288408510997614468573007250804149125270057084875182193058671582484896328304517424194063539472741371027631785054976070904972971527965815916976000231847280297534315375887604649074938018651293618548512482955363000101554826656225952811328815696585738251872137654132312712474954573880618149532195223207856567095166731617933971469475918234978699670909253983077597950945119077201479278099485868270905995966788942145001813330796783046547124952966662579563567697119992575508013624934374509813724187682640899802036074930046371636729384108895959382990643026796417126464781699486753340186649417526377317465602018915927799907046069121112290716397638549221279718277877248009733831653630095582248698037250145629807965571076279394334314001851013744388871085815668026794120455247442036000460899219841251402042226399078134871434056224110809978913348938975259591101712795562087685159415316071850091627437764196651556663438122646627597004385069481972637986747569545792808532885450606642985403183174378153523992779483625188829852016136574737434022055292071563968635164494469565661624102087873014896463552262768107259529073713604356025696643453541766160846333987279504553970322217909773523169770554145420391107057)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1023691663359497749737934586297354733594653,30830500685095895032000235791362080,3763488853161210035821708486691,1911609144309518004047871518770,459410260377623521054337141,1312281686647163645173389932564476605835385,276871169560024183193872506,6302385010738826950382412208831201666249409593309493995728,769334107756444046425782097154821902297140160126363921,229721881895328937474763026,220051213172135061398169877,30586745259800272859973932164884759,275668145617477685215930648,3723878398533872686337485449498,3070237586159788581946303752475,1916655063575693999298098441904903649044765,3109815400085126236027799644447,45749042318667342391585,3464772801014255406364262833937033003884099700720491716569355125991716,473917517606792294112373029,28042221911050895468839,85080409565427757056632295203404032296,3464772801015408004657096921616799295919771656582419780231493688109353,128624633983424574551147841604515216811064440695088,12489626120434094049226986790827559074382260530,22717170368644487329777069427566899,422945898561310474409700052970828899548769561197310289172263741748,1176403966683650554908897182183020346968706772986112309,1164431345270635798202972596033408556471685373594052918,1200349209509680068320746354482243927962749571770231095,1212321830922694825026670940631855718459770971162290488,1221301296982455892556114380244064562629732062393149753,1200349209509680068320746354482243929259944613457045818,1176403966683650554908897182183020348265901814672927035,1224294452335709581732595526781467508956792370554349884,1188376588096665311614821768332632137465728172378171709,9637101295072465345813685716443302695798461028366422026558,422945898561310474409700052970829224106937301471465051483761944895,3464772801014255406364262833937046296569755231742333549118271898396993,12283033731943913201921823736710785907814994905778019577899145882582756423772368668498640481954114,422945898561310474409700052970829224225794053829229220416421308739,2638439478149706361258768286486928227907437418062350476713788460099023923807660356,189004444547013314025653810454536928724041544746249739731681480025152165517982055272687942,43733697987837653368944850274455948319575211467438545571085791490221189447,295009779797226828402895177,19797493857452180357076884233922895,295006385145924310243322192,290168910709783553533028690,51629138007987450903119833759866965100540967083292392841292115,19797543379889602768805351981328727,299840317266700586930940249,232516966694242075277877186022172001251812254295241563652646785286261629397347,24015492194255641885658020816922980,162181475368055625882215775335736944997,299840463885652532904372582,295005647258153567938292071,218841106670827722264291689,19797543379889455050746396897716586,3367337155829698736953710193004,2337458098053444064108645362029,2208736510122649265711853349231,3464772801014255406364262833937030345103520207851665606972859257923953,85080409535683346190833958988933278066,24015492194255642137883793501071731,227304768017763045266860404,2337458098201018016698321774965,6302385010738826939496699618549617943017873633010421737846,1916702915783829464412121803398435084118392,1911606726310214734813867059582,28383418785920231046613462941757806813759463485892473831304015810266573189,422945898561481088284366587239072677740224211027193290064126683528,51629138007991104657245830119851688737901866980132565201856905,164844068971187020420266974388265167242,2466271563903627561578576095627,1916573981966332368590336626974013667453324,411052931922660649335400846,1822439979614915722181572045199,6302385010740611222341802452523916699296986959132051581328,28558900518836120564490359022725522,3070215825937757376390993783188,274490611761449387114373338842778413464,31879288760580645824922,2456363207295680167516313987484,85080734143412214383964900943617304990,422945898561439197263961649407991264053835851150459734510323050911,9456463421952029542809639662380234329430763937,37635321559668350364066,37192960000856573127076,37193104151254522702246,30506962635560498338391420107008424,13203092067129895357250007404642607260125407663,93912854950708552212251105854895490665737026152884,93912854950708552212251105854157368694605996566966,769334107756460356050775250341796061100292620439529913,769334107756503912193741130465119373050043886770858426,3464772801015309906985375994580105699694711468373716707018730239109567,30506408019080085374194198504024512,30587141479201287606885084151327170,51629138007989645073499807550611545656769184585727901393725918,2525631030572381333703854172639,1911609144309517997453217901024,3464772801015653203932307398799116141925850801644685997559568826313188,257528946742000473761556965,3019831647269823504299821607859451885630293038804677915736796919736815,85080734143412216745436372754591623666,83086648750906405033273772788488645109,706455189297178730149578703082118903613441092998670847]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1212114943158919238545208879901139731219993974121870322211532292422109045013660881808711955991561949898531186219316183591153178462660574779715444313393894223849816085540805772043647393884587913233243317539007847949533868924294281289997346590716997803701086693934758643143772065802678246649463335698676682442522925812490057249410348493176951264270217929526215975510801903365810919806937552004265904212590988706805904210645009913548875010050172362659374254548585187558078292495812231821612952293285418649251569061168651748740355625776631312616004253955305354368023518557025883271672035413465722848372927347841134154770715982766257760571719818523780632743563934580048972280213877843278773307418878715833047015217086687733944922245068472470065982291497826877378698773496796609391242937051977011713028096472860543364923768712671311283824952536887228558564823539116117174144281747667436420742429839043140263218086893578505230392785356741391678743600147395369914401908192983128802325833838872837184706596480117562331896446990851628901743605038525629785042998587719608782671475892454934163647387497050346053681487662604246973559082577615076433077668011613920006080275240451871726212357455660290045470759473248907014079322051816665951914219735710249417302784238638446340347017838512040472523964064023295520516110966501491317054794593895853531250095008602711732728632623011968902530810251237439134906479066466975478519733266940779219515717790415420580236984650532323493286949461599921791623199702440175255130573088078463986540182463182758106416153993760481920931974141058857713241015556503156698449602745323336342920250859831543816697821935932754675896756058473511899173874348661814400844256675392611228594429279457722919524590201800080490011030499948664518101568763372155519152548549189372876021269312018730535245234243311041840206814412008076714952268980190322137674361010147843925615492010630413125808966910731796973678122030027677061470451608646852737119296998656627285917685635456844938603432403044369780824179773815159835334194122300596563282193534037662514828161287996556170298969176724768275355637496264098854273235764346597852524345135880095947260661109752383056811110678280037370887150130407151240776422457496169697016099159768280049113657750415914196061800995446409730768882672849700411337751958674661081841174525098678086050306126529145396428529801399976503725977851329174795318225641985293070946278434762219696788671291904759254634196963768812841271376588376045498518959861770522454196339969643675962313255214267089857005283759640170645204142485268040996318046742353231525450072589481729539602343258920151072508901092391306426410569063259496989799094237125649993305160457522550096599761185739129985121757132324027326054103889967170149037471424364021605621623071863740054176561532882509460231298537688871707477888251100331270262352833767677052520841253221671713975836593718885650087592731407136754495154650137583765170786083487425925131839591905225077221017912481961162115086536941319659780135189595104223820422021380012727833218163321069033817774094744032726282402939656908177322092116526531690931087093462971816404179317042421944824891917781082772024738056221718689249139532144823942543630456780970026642388378096748693700483432146245068846641210378552001185176219229544222559072)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422945898561475119148356014276360024146204803497470801205054384735,2525699947904559663630645176928,295010370093037186571709052,28383418785918222374058138472894919080220405188483401171758099319522994884,422945898561481103995643003907170993294707885926371262725410564808,3763492480381300654490329721545,1372159415710601970433305181416219961764558,11463971551600165064972058820087569420728281807,1916611200999409928014089363216950677482237,1524613894542321079981247211881984634563347,1611744786583254487840369549120457042701077,13203282627913908372431391477318421614237035288,51629138007988181653971169643243277166452114737218311405742883,92084594800475860861097528087054210837456173280043,1219683670529232511342260603846581375904559,1904778991159338946799748989320170287379658405017249147756560632803075717799521147,127827554267758419011588251976527352946438903189600937161659438351059984185890016919989221,51629138007972469663832631934036684763687157108430526609271804,11240795292974277307038680154611152290164157439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4290039454470122438905710734386036848478648753630241229106870706413517024713275522776906149990805944809783847199156360762747786128003264836896218223793587783535763593757798740535892130949984799477815141865999560047987813677516694265627369216679289439284816920689439215693097077503637118101529451081331203218835360476119980118049721273449402974436876071516662664980841532181748127786957389762888813958518180537002181229787776842179072111773804286666350057427549325631459858244629970402945121674167976251237771454835117521418998131319451407438424616998046552772242444716107271773116830120278324725230455245421927666376166248363167414236102198619291024891001970606566046385240087234649665634610516028799492201671900982010636607061638424014475423587845745588551898797494783467802966874979866712035472925378211433610015612107808941906027574965377855610015915590760237317019143354008933030216698821838230011727531416579486985585726732017333566039727470937580868900145370125255922079757674691277301259701374656566073460090621427362425761202035507965250546163539592801491334193780749705364650205678921578142822390226333347614920743954485598926661103490491255451886896652414759606496054052017208945466444327236477914684833881964895508773912011481290039656170297470973594572005027907564868984617620623552908957910262498764446065518624528892582938721724721672648303787924721945232626285929288572524567601193634349581107320940362772400456427294109770887069435132559691646487645871114442389234748218575890303461532148842942401643640631500011321894472576887351318027596996444617157308128383906517602480878159141419446422139073827977681017606248294709542304927462452002071398324449557132860258729363670385302516342355113132251636792669926108782866849853322050953082731967274869388207186870678678544610315044343130717040574240353540955262717507068678489759930753672055752947592182421675401190486987609108646116409585908559846363373134547933301959206064843633776440607153332644080118838424933318801227035246411773959087037486532603279895674554979790840538791707737477120942275747595858218706738571845027352544311371734855645921750479682408300356807407930068995647375081900877624693178419323468072062426474037466934612027468768880478248842719755682367782436911312950667644190875201106236947252822881505586827810223306676895808845986778654043332092785515568018439263992793014630993824153562448149675003925692510913756099053675740567548060539331133920694732897756543042364047139301445871773611647616133170613374157638467340547185421379147042047500744354524258818246190767105574362822219083332652047394090483468388825596620948496238882405682731319263024095424461768038691461420475703181363267468777187079316266506033160315427373202162292041151244671082502392707686848346009597897163938177042552688169167296259066265111091556555191215324649810298696)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416677798529620899475105623169,233350725497602075847044226,169492229275537138879689276438359059643,11062476454308384751525281069917731178531794109,162180582872692704464125499089056640245,51629138007972470109923778432540074766043805511351101089295609,769334107756503943434574492632891677469511184964955455,299840317374745192787881280,2456330566888990515666221804868,31436566948994058136903,769334107756503943434574492632891677469533176003964258,73925231696647519232091927628998455503070600509222898071809393,51629138007992568255414552524131998700056290641177121981836696,3397361412600601487873328999453771215298243876415593972829606862695844,144901268014102835470890397018098183590,232516966694255243332833464606797969988032389224961997934477166613521470696959]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 537030443117460267466714550873378883155248481836320738242295931038728918744796534114925783497337013893935260057367689522031851771126151654483356652525099270979486255984345154793563588776341760400736896899603082792118787593184527402286668392612058910625175149410970609070701147013234904414944163786268881331716179255350380608515719498259993639233043565002496985042653243367203254108931825601989463690466623446392248110535603402215552138694041889600743123693348317639791005724908775625597404023243392557736728231697725616998104183519706877826900825786879997429591634431594812337975081104775731484082151634675472664694270298945550115363686069888244937946993206781504129388745590923067360358162599296979421708598397581277122049800167999209809036619101937553411448045035539749945449646944233253107014112710793798337768788509811299291864009620075154235131842124620368652443300587343632777784050314912282436390504393856955968427850182644745470140431780885662258514637310369907097295629833169554951204110625113995208364222943906512709785994689977918555164842997434153553250575137537357319463405377494178008251246724504110449745122469145782377366133378055708024758846271866642322384758468294292440888890768572773377667368985148949013725916247250840334603246788000676409871366041080598675085368608603793122456869776013877484053826712392000560121416492698035583987888364809528556316749198859410236041865133678838988599197278905809499532526756544719062499919562315758836916324394191576832902145532557035160811390034768121856713251537190241137407933380836962543880284938589854940721868859374723831771279890260708522424357113207135344497089082544913906173420999219958841878852422165927754449645752464233406625851488011249955704292947825754052695196882740174756639049101143865283248976948218566953955970141411572517964283153343993080375922520888469928538907067342668338026494847747827925070034715820209762111291038594868332759295251721154391422119996979726432335613557270162944335802520729005703765346825426411063552096188879113641948293182365066695163989841234632179614004844330959059941727527985212779570834542312303631032155111745398684273699216430094269208762179877486940519002816166116287968662936411246041583849723315080739560046595270256642923435985181529974597411997811271815508133432386457554361525094553332397766657090600386072918511887430640057418778166597466778882474167943436349154172653684399058795313711912375783952232221396679698039727339811016559442101169118983384389276690251031365873965064034838398605155549250334290918442044133752941027569985659365903053388730559949682681474144909337231454944279629360438994750792493148096713724519469742645488512506207363505220020073042366456085336664315896640306270934564106654310617033183579082621953408845029496734820033216370660296582970757226906257854)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51629138007992568255180430944692938157512323011168579538923089,5709606073129982796464839158858118672910167679,29856974723800044570495393638952576,11463971551603978643263339065730198750232456856,20447085566742779805429023159234201,29856945013239101721368796059971227,991022561644453062939073935470655010287261,1822452069758609631605758144158,742366110422038637253191648981510710993853306435841711,455783187248401928799530673,742385842656608187230194337174685103522033159864463034,51629138007972470377532720813771648388939883135975513854717631,16414399375718305208502417239641428097041182403,17282643431280419404746526927564485,1339498958034477301999706242413053505908423,20447135084344351220640016974556872,83085918386070918423489461105858227916,6302385010738826939496699618549608271611316715977024089806,51629138007972470377565391910302846591697789009140143397940943,85080734143402544896157597950016794320,422945898561433208394735214218198910273931493204538781183923859157,28558900523671824005078462306889430,85080734143368687593267697174912052952,232516966694164728126964048982934932486504397640910304006892374414564433997530,4107749086650347230,769334107756204456399609781586929662860593585757302495,252573441568105699873661650736127028961,257528356446190115055906533,20446778552776890976761374972980974,3464772801015162736516657278716237652320941197333590157160641556852465,295009337021345646195945202,20446778557613037031151645507858165,1911609144309518004047603085047,459410260377588336681725688,1399410589795367883159791112438811223535353,51629138007988181653982059343598745090949804906095697417416446,838164621530065755355331290880129776280983986422722304,310731570475983255020252929,256315297474860923352919810,303468127941406178757717763,618772793472571689475932015966715171001461451925697775195465658127,3070273862641348310004315402000,17282435450100264290946792382213905,20122259999118463997752442510651155,27747164064665387052821,26714002272551601188630,34831578539479455084311,308307963849053923833491224,247857392611126455057887001,374784861591768865961193242,295004613916182279050866459,2931588309728621241824291499805,15416433952269241792575318232870687,10142413177599551355144972179091232,10385831787685474004658636735688481,422945898561310474409700052970830846749237699187296564824447790882,10142403264405468647333385704091428,51629138007983066398251397860233724907100158393291558927609637,422945898561439197630050780588391809044764583541713465212247355174,10142413177600879592720896649572135,10142413177598518121249085675253544,35049241881443711800614141754650409,87700090128064538377959054969739919196301685501740,1904778991158597452816089489268209909552919409397554049958227618770191891852111661,769334107756204456399609890534115748339377959761784623,769334107756422258383060838805992763872314312217538353,6302385010740655763949814582177017201264972338108866178867,10142324030199653918879105344384821,422945898561310474409700052970828899469513588814402300225459105593,3464772801014255430309872016712156922106136372045108183638275661115195,295005499630151183516184380,25151990559603158686867651887509313,290169058193567382631034690,16414655262075324143481935960782124221179932509,51629138007972470020715347802661209338967031471020898930962401,2109668666425357072103407103970,939964057201116979285417639403624474936146261255172077,605616385507079265645241596007574638450954889426512021301208756213,3712422593669382408851261912749816903850134332517974384682749071513235007712886854202891861946969204666221206500786614271]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 521131640148992078885276194546927000652595888958470892062451521565450080563415047450163988440124991671461558299224647403665776628378386683275340695608127373064273277749430814153528003216662202134467400964027909471339137536683352404691305522196598161505519898293448184320066190773272815841238949376448301777913465942843002888089567701012531778933276535792169533203848231329207270726013744890217940972108027159829308549921991642119268876735731685636931082144262122041128147871631554399840928228758707505873758911402702714312888211127052111962145867777404472879494956836616954579682521303416913948986917256980459984036027573585386237798940382145153605609447190248593191064036801292528169341748068285931382465483374902836169435172725977734769141774497275267735085418839895642118006181526255651908309715091104895000504848738121037746816137103514571146782014969883519324309423922097489327131797354035809433447184121356766434970101975061316735480589713614316652651486804381207367392965764032239691456522095888924294921501146250715738602219575941462464905511412023394346741031560282853351175656059932258055616845061113577749590371430422197736708882371486822461229936942648819198344375876368703893004827981147987652201254306295316356758730053843120280339219465747269837174957338113233661220325771136001294410870330147585292067644941892587593261968795888094675055377789348598907559027437978420821317708270756049148962524747130137146491678772362400184329242413384864880919892832085026393090338998226297707905199700036160195188087422356180192493410352504381175610716357910507048236844928507549887049700315814374913774305318372207371583157013026242735938304354574842779874946784788777784637446259483972405454167449074278988880593538789654441567043894541631310943205377491799991909169974278817972728626979552693360764776000073191237774377398301123946041897791210835623569545515960919094638273700349283253427142419278119116762047849590936321196300378201004297700262336474330913813706999247697405906616555625206237885104130387510606373029596356859977502619851556285592974327205999213749499384181252082256383280104696156495563367192684320212469569190260362091917843110373429798224168863277654802828931577301554008707765494971174377413423183792632489964269854659675584864884249018361800309999382175187612437950188626525540122624749629231932076772553322441890408177802469927866297471790582556756300869912827338379817486504302943109318893646556841977022354497519084721039728944145791611559445055823549449808746399695602762072675349373251798083627654796119223802954555574614160573448789936217723143092262259617198563157886593672019195867604512073176338362899542754036311886704826043161740419027730595533340040513837660169526099127160279882137054163328827314868714021737973058275420043159559685541085267479269617195832434339325084073034039493124937683414579450540409606902286023640104670035763749054254453943961113487862854135928325169474696508969788876006955224698814044672981970178638034726121020493928132203664523525332102602404690860519797689346183978698624295849681828680014859632552330839525601390243384968178618600732004476901824820015091652030990982548765164376)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5709671412662073875523514545125216457207623782,220049294404409840028758186,233349397223942375017853101,16414655301957681397006340959977501430392762546,6302385010740655687719253394441839729808889269591116034229,2268149173217337386396398956726,51629138007989644538341819793289861121560763864704840309813489,2347382170106660546211473830130,270825064271948609182183669,422945898561310476601997230250271535205671763743637236800827830522,3464772801015408007650251784188747926009313868307683597632026981052668,4468072241212076286,286550102550648480237826303,2476177510334555939558418133248,308312391463996776758849793,2060145019782139935793348882690,2179031999269656954806230364421,36601619232245187129612,1267801731894731082500184092942,299836627053095747364761922,11463971551600165015453247142008914893650899269,51629138007988548635197496852246836434367476155633338910912841,5709671415985387303434368606771769558005461325,36602375751213432484174,769334107756460386626832573231026461665254877558616400,3464772801014255406364262833937037657480327545376754143621373262770513,1548322415397375166033287751211880179420015902659941904671657972833548923550326033502146081109,6302385010740655687719253394501268108496528532682339922263,11463971551600165064972058820123629004878917986,51629138007992933630589766993573687413631048887780142963503485,11463971551600165064972058820087569420728971654,769334107756204459058147061264799227894352793174815175,70712140197962916801747326851563818293243488355806193602310600,34093510653339893313993,575684125634426904630363813352736044655074321960617524025049198354256309163275025955208931774580457877976,224373678623134719870258327383015663130077402661340434406992555525988512870890,5885465398199103178505725089412730895480947285821733384695,81853548121256829254642985343443004287709147345407]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9125541913016524522432908856849958172890204789929150205461386195218345977146832420030359638318585284142873825504142531900356735657042678581987236740412905356227810864366358506022127643257912905217500675275396605516473700088230820012609445293772469750330507349485305254912369624405640024570188390331004251907621127842058887317288634527962596966545087043354293223875387357543202666396213704792029190916520192099417794636501902600620912523378063819945238476764256015637884915563052116957350983952204270967182839534963146385894156870540738778590737447063078065705852100446873346087761462933801501207526022752092782748100888762038824889495352915102301346345909989854847960882781241338278764398411833609136514107657717140781732892041382291553641622442428367686391999437180568584172157721504457604090204920613321490058074396696354717838588577115683068251419912425806266580817968228985449793629602560735435381957027601881772060481329663365602508239101302028263560683088676963890505177152276686382663591381297798857906306630710106461585689146833904264558622090012919280387820922855345410106403609345989547453280211408652763939688017003048527884540649171359745778479384305650059316235858002001506752268517750327511500143296256384686092142471244570107041958342528648980718438614636131771482378672598124221624114979613482296021897126055115356916774697648855910899658826372095409441236988253494144402575688184715857254022615093667064693823613334089308833240724410097014491708630950264086192354358664250086574687313714685584112194801033509937193013008491030964609186462625701209298202831501138880250247796168633903872853827037323790976963483398288677283033340216033573207150509535087567204873017483758689592561319939300934770754489110597997502860587836565605347746374570703321731324865714654102034134991306817378774813308062114135161615307159921517825232864723332960982092862387629985570462761133651164202108982654548388278283123918819490872148942785699417700422898648308066399808967926459506833950413421024229808235480031355250047086378993451430838919035321245648206787254094106343642401819743461100650388914039164002896974311709260446688044339093411664768898280889156049806116989640952069389621235254265252086165342902597455317584171138421720783918424606007377494488400308604401466046653697019695011717909733733361952599391542656731855063451332356277731870738302220034449562696251078044206330035049693976073704087681717188033980513336952394272745387348234376851218739571729994030823447161646749128120956268045191809247320385818470508749835897233779723334464965456010222529679890611913949198406254873496024964222350947794670543401332948431515379241086546364070582207941806591631263178182720724505872851144100576900315348789344497508192025065844477500239188809761985409191049432646499080188332406829797952411449862482519100402784663364582133297324359878733358165118030660899241264439653345909039412)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10142403258362168183216707211080422,1399410589794942018487945207764760118866718,85080409377227024261376313574648886098,15701630286101130972461683666761037716019688303,1399410589794942023323796204321841701860269,11463971551604059347037081826507220488133850090,11463971551603734828483423399780437332113273842,11463971551604059347037081826507220488130671606,11463971551600165015453247142098993491589477373,6302385010738826939496699618549608271611316715977024091135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 439646491093472700703495734419431845050084171689565856001728731716402431642365144060391151619879050997779297182135137555109611365473615449701157592313934039361798873942683944672889684875039185913610749285278635137200369912412626563119806577937046766246467805122945188570465208340555545792621573176802381447231528342055720103557457900079320205298150032295859703906452653636440909766241116212016781846864164742921955170683101003294428485749016949718408928525718168498748357249648824653541867238896833774257416659172124154760460355589192659310622999197644357608517787114782878537563480016112703572222212231955814031367052541907938545535296437764003576136609040082382537044759679635628483149263864291339843273326553204645364873870580170077573380739270636420665894693227446268170889343652493800329679207462857255888254826114871696533019513820920780613225355595445923303644331725405688008107247736116910022421964728895162687013712976970944251347574499875098280150059788110363256756112787672268250606588448914088203029037895387994436923409667754448143540079688557545392464064260149082718279121054743822731924714627668021830222511545239737802307352136965869112699227108901237366315857304259907803901856811587985597371217498365241849898208032465034666288537943607372944194141624756727680581774419241467614255814794247112126164369217051588812093539078735903896549790151725104294982041370406807980949344707311886668581168755210257825823883046048591473250431702454979926688765935183654835541009587648081931251575935871483298363491184678757760955735690623415296760598567679927772124553390019997823598217111986368734278913158759473062159132043035480857864877214489188200471749928507904590552111818169031815037259723742336235688833606517510594966740763998173548315497914571321295262890341809016997908074076122066520437159634958566437771388856612059119388452848654723571740113733010991982151200400870960713938901003899829640526110411868408985408620237878345005222281110276264153602462595893768082381486005298059645737678511670539815490963949887328484099237030438382057299971815113376214318904916536341982177310619540096219632347934196554427359203261810057836938350031006919703216630343633036009029816597203847321599081650510948711038312127428736977982353990903552419530913863430642840102820885988889416119734130481288324617417432893277470294932664265589143459783931397359218554115452225992108771463078235108326628634894158210054261533374848333578422008041474579148736875014287263078085544117376231804898416049269419277084776479225892905112124024084723128887502173978102370821146840623558095324125582181914952425149415013569265430924775292623517018119273641805078563054695686322004637642049418703378442223476817349923999312876473664433868215252970099350625151933350102525810208516711654888839721138918699086512701)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [170826488012077883116204248994721707048,3723878398533872721526152508458,14185336073736854674203202490486936098616733790766705995723490639020587124267616544558634798036019,1911609144309572031849968481332,29856974723800044570495394712695861,1101550599175946048341196533011340173444645951165183030,769334107756503912193335472344136517057211886405628984,270826244863569326593750075,180784176036588914836150370941794530373,22068380863840977474162800867193928,147561995675193791893482961208871531595,6302385010740923476351328773498628309153635180546500375633,83085918346412105287718057150018794580,577178715886418113692707796806582042571861,276871759909884330202281054,6081660745292837951933798796220819844486408230719492371563,1372178030014690700431265479841058195190897,1001911596980225380468667250389038479324275,299849024039714813166466174,2159197151871067814095174743169,36601619232240623727758,299840464822645351274394769,167502200929480525285523491353893483668,16414698855435700379622817232208424775378580643,249914985576535874030866143798283744422,304684285605361614123316391,75534425541414666474730559010630528828150398504162117535085744,11062389306129726846336862249303605794301195449,90623807091898935139337491461474823840722360644802,6302385010740923476330724847128020313738934111232941929816,51629138007989645118101300606209992383504518595999372190463344,742390227696879624828726305103645633273033935241098616,299838988722587392202388876,15603949495577304652163797665675857954437392528658441391349416645090873944623781033369,15603949495577304652163797665675857954437392528658441391349416643319121820219647997363,25385530366486105666997,6302385010740923476330724847128028776219671413637164873172,11062476451648468327404597365036413499108406758,51629138007989645118101299276981996597379719872577682738296298,51629138007989645118101299276981996597379719872577682735478269,51629138007989645118101297947672801831271234442021749674259967]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 63776391513358696882211581311812931546318536710583807391091481218453436738237212813916947768450394245952019864314259052491798787421471881851639355649915544815695841833559863320864249624123437261544869014179075372969050907452089222078714894059742295544748884337379536061747543247132175763738836191137186604915680649407123471620284083403266962150483441473989893104638406307779152110106332679761721857283408744681875184540789415894883799063392580290279880170048401079883921375196950074064966668017356758947818240594872536388105266019041023078517691661312368034555908043596486924647203899394160365565779862500100317429031156210099872809938489393347446210252287616054238585247967137044830728180026380871524269253160754897442202943661883842840314275626866815219320764572834225845704001021145154208816439079197689377163534483228292248604982413766202945550451224022986078244214394368167620692443659857658905468293678784198153086693733298500265909122107894275385033976223089069587552026489014651358784766689275728053754240577182821163276531927041101977529239693349665396272024207791179862384940210697391582666244589750430997835085250403915730150334725740075152644715177393573886468059087982547610527987766745286300528830940473454836356657432767285155181415143850748206241191678378828622693437532047289044982117450917730699095049593795665916871980175971768751205818683088737368813809955259732082546038741970169235376242544150261978712386089964610362194779774852705179147033816213890997012397444215746360050224958728120004445081813401807761037971552348450650710842286102662506930799425281139670348428015322103181082566056745931982754289677362510514191392656104431756853846692342547391776383317984049371872972006285906196884229917729476908306642604609290606566096987267982944700984967190665269413880406514850763153205335841283182757934668641299659975507576639661276578131372875116214122463596713696012940826563452649773436555979469604996089872977496908137246281812478304647068647821421141732362727775650424985313187736692376050128796768860063858701745819048184758588602700498980463274302107966100104323551826978724501438711924990333936713220054164838865908955480281233325176748370045731723707337418374707288445545545571136661386136872772220966325488007582824870677243097195408844634118069964444500643522187392718317286250871541662287637567763513361198263359436557958052319421944828325244036884349403103988898328041520498431342820920811015806504580766183664706543657101809677501663991660511138179167245454640347976039173110456796295525697299643892612832070876319082043396973983819219173618053583415648618021568212576499706240421419463315383992456215348399768743646350862170200833958028615185477710180526218933272772743346875180948325264349508213435692941532258683064890466870459950670907026960198062523563444809257047030870008686834416369800283555615210027360480553019387576803588352357032747745171813773581896120413694669591937800)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [299840464822610166902306305,1604554069186609504696944801282,2456293086351083157103509812740,295005647204103772118824507,295005056854223827994555965,252573441568038000027763231499122259521,299839283870492571555280451,2971186666981141018193452119620,3464772801014255412350939897195469040113901108924363619184168398960204,1633520199447943741531267661533531899835984,251482546468226288100488790,769334107756460385296793063171219276019728657171396185,70455412472758985807693058785398699610,295006385127916516320360028,6302385010740789432294765825067467954816218782390118332023,1911605516498951404646633879160,299841055298564510971639443,154206107413159216345323129476991825558,11463971551603734828483423399528229147586115226,1361291648915733000280632564531544163825307,2525657627235326551552583743133,696981374102595161235098221051679571752609,422945898561451168058096187746630542307825779498177502869813606050,151546921076557315087465407751392016036,379621155166037741365802665,1140475503301402150407547811814302480775567356470933166,290175256371651340632733360,232516966694242077689142575640318440373748315852223636824011757693077412787889,264781025523790604961167027,19797969284462789194645507846354614,122303661740750168514241605513676732097,718426714227088223975566847126814150677581930819925772,2456363213198277886364345087798,769334107756204461717008730748148529305350064961271715,6081612850422680980895655609623334695304336556608340703149,769334107756204461716603052828586344603895966885263300,6302385010740432620375577181353746943836575432089321387988,3464772801014255430311333562983647988333925186573269323222779007481820,8578361954808348219950278353288305509000396552565351476319015019897438164907429889119550204688355,163514354633383330987262670050824370149,6991159465663505974973555191886174547691970643232392051279659406519636174459984937970992631308460234400479231]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 566663130174333430888937381568907978989192137993102554833445868695627890308464147983467803514758033502856491108996331490185943643873778177141088688654168884184640762003897754728656305914454406246693586917816912785742726246498912392919453907682718023380344898399237172536292047017101758857401548776048545304031921688916710123492311797642641403863547212498077196300409058989104618741418487328085259831101993017597965805176383857219299267070439844668602686901466108101195757369586216881953246105699954296639571545629900356250593222123639604937329394676299496279605510743631445925535491648444957230762680552403834488979956884192218479266317302477039802025336281255937364689525505064522704332501816693942628743350972576182189989989251141857662884870921916961746279475475060988637597770599902331850994640963599779546677344116089720503982056166462761594018986459639655945378418727202812443571184872237757607257443952786376757777669550725321806792626108870912021996849868008337495773478888224174360136485623097736744584111881588769111995724975481243238863541744226022670010353304127591375441064876611912960137583775006310992309503151994251293314340125402561326673714192284532139969135834935628821261572538107301168065635945771071122427574713586709763782082206981204991805769423943703152136780059399980525898602763874246116468408070969194902788100110837097710953914304472293636699998350556079710817895832779562927258683187614217228879317283193531183277939825272470443666270674722066041543360143256644132345694136454945048649936485690606513169280300326311406522379020156707152497238031264549682983790796832088899389149245549370018034850211881274835526002062706885911257338211432400857573561228796100504349083115997438046340104115898682438148946659504053460690723872301532559014693768659002355657438763535158070489218296988988020538553131103286785985383375060711582084130102413924972721776743176888092401325233453925243570684491425934936751754691079371835612895353334733579396369777360418284022116672589426771870474794451777101734010153111913484434191437060439806122740756732996562860922653259790017949972918764306422551336518701663049922022610198523852388749037059912679397780442864320732591780734085631962921236078982397390024297142437336136604606550129119398637029254590408483750932414489383716720710178598511266426355913450332582774935761461792488513476239721582092096046559117162747162741830248115764730128700599953747944519718444720399953436811990936769669515267525451251214970895897094221318015734902193784689337127167522468369534237361575252914232505071970919651099647611240285408157088951437788644406387369981104096866385980788746930588817163787583394419932910271723497659580177560067720744132592862846324148395633985162558432859422823899636557470005812040922785676172396735279184234725923995677035407317876193036699843647672952483254437504136327632066213629725674131679847694755660074937603910212580665337443628728919628390400055021802642847154839541584)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3464772801015604164086326551068750040664671954158426554606590940330065,6302385010740745026812993798531960771719898234318286403677,422945898561439197263069586926961288737061899241586141003439192178,3464772801015604164088153428115413669312426558990396088766531681302661,27451854001304628017290,28383418785919829115942968963265928139020223982767333300886083234233760039,575684125767974989207703011127574616799013860370032529751891119885267851344367748891137788637219028875569,11463971551600165015453245075919528845582842251,25558292449293025518769579211798926,296214868243694371239442831,24340010752750362258767647353649554,24795018356953785481620,1633476333625770888197088149050193219828118,15416473547005324375427447540627867,83085918475215905487503445102160296348,1328590646377420485285854965280217814481312,167502200493724422088366026000025696673,680641837828544597238070329682994186860962,257528946796050267701950884,579274655210505811475173079123263804744314279277749439596038371755,24340010752750362510993420037798319,6302385010739942003975892352163616555313813253173956196785,1911609144309572045044108016050,257528356446190116398086579,769334107756503943431085858762359703815636098688498107,20122260003954315156463304495118785,6302385010741280217475169423201195796446388050760851831267,15603949495577304652170385911059786492733555286700363856648196274271685376993620572671]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1241729917730800741563455984817565310570323780301878770932759524080660854888588927003413659521892446746852629302287408944540958510287654898275040054180818496168879611654731761494282190086054362809146904931998644082574710633629941051767293592391853198367054449596320172577783703000425375178675611322294210307408912959231000277575101567478244427148629196071914271199580740286174474990422095570741352423476084297971158379049120864875777061700219228636293098237119538521065219708855709222621257381568839999339992845225231247066615050871009575075546642976317370628626445062561666300683839650806514351375364589803816752816131651910912091377168028972260667961358093517907541199353052733193801861931705552058694281766220235602500787735071356227800781160114381597329904441792307042558201006699572794183709722778844569849867138773895437345202252480099436514003045683073222338884627730703955363973992925487263879939312179825385127185348812135183943571594730375639684690754319609013876297142762977784389746170801659947531966925642630523882225736605008887536166933147329711119451857069667622566373382579258076947854039847046158578632579622519945215004205483228523433214349832549418436545179075255869568176048337435340395169730765527716797337410574643841023048083300386289631150128142374601314371505804610735107720256893736844007342925731307135603496855978954764793594224927889330796472395103501914936917872417973707395867358905727773654448152324221640216045451213324656621363667491293392458157158113260454935400559174904940340732719676779315868245963694940495038074572484707060235520272773293282320490346573643025737662238411149869351991911493059493463052549531885443473037167000582046076925492852296923288682934468885633656127013345201409640420511128521556913176576403252565778534930570575796089419903398837274086745979321235831049542009169487598503397302175337753932580767051652535768608431759727297752619613473718371766550182479723309101137895443710128100868674296056516156593530048895446192756042119112973097860781556512623615064413537393508157444346201974642518066908118402082252684649729276144854092312146339789439894934212177375192917224115638418450498529095761312676255855870835638519939016597457137288110031006283957298630636191299207931864397477314808205875101728324169184162737954229943143725334926529924367294421635147770859534556613412699804235172870810727448015824286657576479914823731315971988733508149283944620044805174333660650696247586782340939894401984774442437145847746411200288916330019179619228826582363959193187241346991086534974572789708824727436648243884510247379976694856636975719914697472375792103456373980435798975163422454868112681500828049987547759492191870765779760123976489856244735021162405003002530298384518227655451641371194200540268360384727096369111014735116003889761250794347269538683118711553135963065080326287353204327544078905401245)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [705978506124238676721105706180179793627984940931535089073881266907,11062476451647332334198594315114651935810435875,1911605516941763334408210266920,7700155583381474121775351945533075682777320317210180401967,93912854950708551806593003006664463675333664095031,696978714916545803743623462352656141957973,3397256089260865972699384082352264832019502256031053245320180433206207,3109852876342722333381017648101,304676020473101509591972839,769334107756204456399609751872741499650616946063850472,170826488012077883116204218207587580905,19797741476890780271250157168901098,28041933645486076705772,2069084293080146187348253549287180439796717,20447154954256502023191889649482735,422945898561397279934475451271034674438964497557844470526629788657,769334107756405925495685333360429860353771258090044403,682516887890128429049591854982264849220092465677548536,2139382856949876410758161677305,85080409535713575534448358878604606459,30587091961602520601238041477135356,12576361755995931078452743642856445,1219712916303547485588830417738209014070271]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 106760202529370539600747856124576304527886870039312943573798149323694981942567413112315703639129374076095034791203024652089831482178350824219991282750838027907108453953701591427189176861047792345382376586639508421218749511277696950324102812854210424064103656597665490850487498817706779638909646385744809669958259409028054727371446944043171214977822777128387233303282437212601626074064559128609922362286543828555800481797202497674818696225289954175975641899880143779137581410017195866053616041398915924225528096719892232754308365064123198309483088203943789419724309750000067015642869567578670929401091076029325745887256277232788565320883744409514173879347305025463988092607380422389668035191371013297387047605810578136342624037056530969091623585605071732429248729815644370983831609333042925352062020498496460077891396432430115250328587037134140973114331279550406138166142458186435490003411779201548345557316145215958304619755705940648725338838891790298428970362164410277359844330362975485082236779171105242488513246639929348668147387415251077727068381170757741000770417472760256394213484695811858402411192421642518261780608578821440653981585832542921660455825756630311979249759348898466576105065509249316544546721715973333002257471858014667694704159708941105747053570502678248405990448181526817122073763801121367184275911358757772615729098265308660675482286875009218667291422948183477441239144123392401260474472120472775309502951865284640992640874848013043279683508425500315608227418072093724968496055182079769928204597049265282125876242900165107417208954592981170957558960902137945675274986130884483644449330586801031063435693053992880227749265555479544128409529649419422320513288434899496991500009717407233038742333143893792531125209938561582069691480302284871037551242997490087022322623453350553288834883376616144591937269302752965334853491106654193132128360900048248561895741794647951913814487902419762578503959785383289478556970639746298276599986574141481694268940312138383871481073069128547505920741893452548967573435157637317737671389582296907163383901082380292131650242039338589215616896007961865805036342723798903743769428993028446805226527709250315054527968044197645953630203325131384566771159468312210350326415979395562035898747399426843555062395969797625653251678595263520452377741512344854121394285077693995986162882164113693194679846556533097720085456450109397982056545278625293687606623557804518505690743000748559788941779578524991429305169257379034738477848040758273844052587768132041345742589821198375746144262877930708958591440162586104396020681816173210884509392096580639386757245175508734980862256853774032917252247349251403249127337553072781123307071495118699425856274668949416023316146758109362172455351536469006961051792069811027863852289365045657484241942958859596244034037866790938628862458911433332078870340002673823431620118924260009495528192643653867910251512)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93912854950723175829684278642096559362326562815172,261154690966963866065616069,11463971551600165015453246551713104542460984518,229723357364614671102098633,199392961962955412395102782254962556106,290168910637725959495105740,85080409535702692103018822832827579599,2139403409131369572242070617297,422945898561310474409700052970830846907713373965923768672114392274,51629138007992202389269059330582692920811324704210336476249299,25476925075622780022012931720264917,14006555826428095419675884380261923514299497686,252573766245130196342268898210607283417,10142403264401188948662890536418529,6302385010740923405559304173985578750042660743137376746723,13828062789775710001088009932119039520344325350,109623685276234806269720143560392077885868180913384,302259497341767516307963113,11463971551600165064972058819835361243717614960,10142324016896008946254645647949181,51629138007989644716687889691114767405691859702367294133288363,83313890119837408580473026931464696623798588718527,769334107756460379312751954408311624581043504687791591,177062676111379615837649549745364304251342543638237588509628916064687861770317477141691880,37191987073785223626220,70273941133786008938841798640623469617851754624822746425768242270759729197827412463824696976668671487]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2520119522531360420546210188792844390905646144427631857633298541177984569254467207619723189045455058360243223822424358246699746928372529351394153963355481097452276496160599401243708804000227800277732717210951694872044439980241357616581010025459556555603679426745149053513785727343882374186285777362829725202865024490521393485640433841602025644127572671124075917896032262709807216360702198553356860626114389471644432399908240701993094526952248571400904352195969453456901017474792537971317898614222759850510804320608537630294508523291670363828333229667952671293962391354499513735135791611727153015882249357043324074124877256198636427391827552506949208475272331875022004898646626145979624889439589082914961029758228793488192378154496924487424680022825361521519391823166358918206674056676953361777605810905428794358252111803166452335458494166596802045578672133258963822268033291110013042835154229608995427679667769502204926674571834533465443059599580486394955327481656290249533114313607185362310670272887503618275723671842576451153915576497287536148628289075655160518816404628833522170046384077448999456595463463896434080826719633892054312334035660200647500296867224809501975733548311066413810608678167406732007890402463125185261406415814769110272641839083783234793191110804621602789744406967026237335286229271651667650316510720040459140585778602532064703438731841015303748229176792900360969326568949831312797745431909712205180313341186641055067392331879725647392865749981575170530510367659371484596806473288871387313921315984681413367319275871630368492171384111268356709485567063490284802312380246978880807581887438540808020297068168443320485813904735293581014201822078292507858108900864416232679371197258029583220298831701399106824523500588795843318041923384369505539234720291326060714999499869213248436360516179241386281290398242604944805660629178239400445023399096106454571434149607000636340866034729691981454145063235571229610026917901508652678023752693396473715575955908437144979332927132708129189800018448431157642454964330164311172852161639778909364948692810766633712071416505360295280320672465442198457542256842533326263622144901431924088710616090405290672718850108667358522925301040572890620765231348082469724960189515633710635837644482284539163262374412053421035722396912187384427420044386885654623841943789104007268808367680304954235765248935388293652248442987226857123043511258456488952512156573597932425210547948432170497693224416601687816895861074819380476167151339012156815247942155175182368003103376553204272518367817954408759491190747126294021415463035444400551407164076371212740266313624344870918955181296112032795501062719898360307039422523452938156964636165164152406586104657266969730815566650253625007144857172944677892283953933420499939435590843191046815046517332271633723321262018803083498419545581719998933559720906749566151578197206960584200828345190040550896395729306196128202278425274941619848686411397596670)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [769334107756460379312752033637684097682663855141338712,299846662424145421335576188,6302385010740923405564621086047947785859803639141419630485,10705370483297969714006945124709477108577255321,90623807119129500997049852208774618805326006501281,27831184698612372453857712899181877263089943110087886363891250084430757830,51629138007989644538281928102869782254062857631381572214374385,15603949495577304652172031416107539198389003667946660159415713914418382287820897435643,123350734343570299764820838604058747420424915001811500531265158606048166848803554687500287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 619555823449820279707510199719236768975125610001465534457919267609464128933660026204322998228730121305304641078738191788672990293549780137430418883808784394564908754922335701248940065904919051873619177305646657785022254160927729044702675180309772412390221757166630592951120375531699110957989561551560513156602235769974239634786179701218318531442118694762213881537950135029030814352567555432653059592410751423231203031406188261201908004309996035871976299518996226791170857077810114135745322731846575613685271171508740003356590731869279751137345247635048407341454081883097031096412257568184840147097936243156059041398434187710595259902235281402567784770957506393137393904948510354322109678447416741575897688693300809171663083139328695698403615098233624725737245620448859765663938980347228917927606548276767312213758075780595044701934271221940133648531525691544840020926389432902220038755224781093063014685657028684838493894634234984795981242778088208099635797046982662161711767816271525418516562348438470693640837069057267617257770342230502572260144726104211982025699385021308652818200261740751214321947096970008801197830281464050215831178771078627465784429713031754395428271901572542876106791723177524660138147547605724096298176185312537768125601065045595511873341453319125049764481991363119779576962698861741640596045422686348852600778550833458929907161551637681891519297868099043111491410471954420933806348098701696208139417345384528238672601197719059991031369517530116651501505563128655381811704278248469476815618857413278359020229808582833323100580566294548090059192771146798121559051955777819464681576765056020697569164051549147110271678280217183894151610297561569221034536650587538396814645730570950419640745875775165128554529158456562015468478036654441492525223686202384608013151401398375914252028692352114760334374747721071132195083448383546719748982612571651275129131619133994038293530616449103275695101433590809459448139374993414603356737711777384140194428086065548240385463321746086664889796713775945029502866629908433485647439011280778584212217760384352376142151549308219331052488292866052447592900628966765041198184983142270538372133734250854287539587329140459957124356319277266082388259062393329906250423770263084747476078440366981478320596921756812778399250940890742143224117398072456572072764122589444927991963511441456214543585429716867444662323916055198591165119915460816089985599608782623978535634519507495652031282889642345199479879095026025948906159583745830637620350032507580794327066122570182201922395789104051155606421714717145238829042066914150922698143102298743068625744188645630925839686833199328977814549412241717669234114696194280814625675922419874368558152813460584236612733944093611168122011009519821289961636948773354787851221740833793167888898277882210815498423829321382102683354672)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [769334107756460376656567939371152593036083411683262517,11463971551603978217398667219573316522117349430,1399410589794942018487944955556583108427831,3723878398533818643129607962681,5709671415984738177134914958935709228513509439,2476164204180808097878546825280,83086567542020479491331627350391308353,85080734143412216007620714575462940738,28558900509164714061609924083761220,22717170333585490824870647099408454,2971186667128732985183248465992,37634745028551598260300,301050276248127125394178125,2495990595001978371718526419023,166170781997705939498175191244393889874,1399410589794942018487945189750361606734171,422945898561310474409700052970830847046383211433201554245987811677,3723869934872201469844639760734,304684728399063645894787424,10705577370987669825876828002664136756001653095,1238086333625290016693999681897,93912854950739789556979400676488704932187775451541,10142403245058523408724233443066286,93912854950708552374510382681304642629742765523393,37931099911604014399949,6302385010738826939493376467212613189395024798335988122111]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3173536488727600306295762994655585347054648864284073443683810341646611122121782978939315645378820569160398978321502504891321009472269014201283455392701578585321180496567580982177994646837694959668429976317181528681349826549997697625050379549623603387496612512691161816517776441637082818472780315224147514429550809017578479008410557036831058792305394519014948874906702972568165590551792060250473132519953488874165072446105429731516088017488610272425334949981784949264365851102024358151827332377232046120899971109331449306958464769595975965615058973757910916463980495430579673027350862827245307627340175256120205600591375080811468802243619405413053354413767673906519572837437984740494581135465312397369924543070934711635525736283033459255980518265374024983889233730978778555411035702954824865223162227186750882024241411106059850372839109951746173931912408069013808036505857221317265815435882082911933373543812162166665420338175849969783517240007729967636114231200151268745985455605065219924020588388613469540164496088950977984620108045361156885211896001027454483464078142880236583580286874799163808614800077377179216256773768788556676649793416056962105794477579591947036450789973355751523783325069146660147365886745066889623284018991710448318430730607383530251825849756956001798090400543068408412580786109970115698035515123888900189328106962273390555919910304398829354205524862312380249009344847812148263244657551510182944758539393305538533526063360662090599241715160953069766655352983231805632944802565563607961134353099298431619747189117809867869048065086038752213594978259910122131535353820975805533632433065125338514266839603556517550739436685048580001752956200235925482794129720910171522834938120770662078056073434919348773894027702349946061780359365376480402053162242810584282338380488507439238681723114719082418435664805673023258985288649890163969142398562572357921855079550312641700629784537898999579393061416061986013472768941677354345443897448463805634012401944258588024278971878819044557902471250834838411274433049726366763375980026854862631631933263642529239282683998296999602140952829231340840947246361537447202931968697186766837367382922821028773978521113948252380605193458012406551622744862309230684826631006388261696607438071404830159902350020304429592609721288793848837975299659671045564114358191938455996121705503054822563713483655594663932776878077732396366551861789590467149432279272719048014668237521619810925847840394859775285912868335607650710557492850294869551354465639091201206499542195236699878968026232904430601301515465944940824874928047520249970095817845681327753217433341680854339295232426177570250639727911478116773355375624890305698235945099542172613057494962494372714838706426599542470408661321709976783527054651433608454339829292620080940313095296426438795458183551040057199776816854142126111110246677496267847082445351473194736485911038893384294793)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1399410589794942018487945135707166081860100,696981374102832873534429055931778861941257,170826488012077883116204218207590728213,170826488012077883116204218207587156502,459410260233473144847778329,1238086335986851560501816902255,30107896884559181431412,37192960029470448075381,34535655960183509009014,23024130987472599827063,167502525477800362327216208232658158202,143603999839312811878527488059450725948328463450750,146527003113974617714934857724883291987640328536703,147988504751305520633138542557599575007296261079680,149450006388636423551342227390315858026952193622657,145065501476643714796731172892167008967984395993730,304684728399065841694851716,769334107756503943432627381310941116856604071562756742,28383418785918221712052993912712256687267642156799097206430480675804463752,2495990595001978371716375036554,6302385010738826906825602843922807269524966210637899383437,149084630979303697821791306182136787421590047703695,145065501476643714796731172892167009117536233210512,142142498201981908960323803226734443078224368124561,149084630979303697821791306182136787430387214598802,143603999839312811878527488059450726106677467562643,1176403966683650554908897182183020348608210574750171796,6302385010738826906825602843922812105818612537107341787797,6302385010738826906825602843922812107589752284127372264086,5338586180155963546013775668268548378854395928663593991903048492827287,51629138007972470020715338497415637114467247996977285488231064,51629138007972470020715338497415676733384798703423754831577753,51629138007972470020715338497415746114854925056945594305135258,7258668215648605837641531130306022841051200308702828774047,301050276248127125393162913,3109834742898240070094595474084,208713946110515726623235480170980623013,245252951054120384636087392799660196523,696981374021623993657352540140665047925422,170826488012077883116204218207590728367,24340129601038763005572956227257008,1743219071688496655302782010033,256316626271059140661559986,170826488012077883116204218207590728371,93912854950733145120851641866281986943337703785140,93912854950733145120851641866281986943337703326389,93912854950733145120851641866281986952134602408630,302267762221753456221340345,233350282775735508039942842,454573966659204268369429179,284125610047548080298377916,6302385010738826906825602843922835080279756304017966711485,33507134947786305012396238086390464,1687995946017542724742188712394883097903809,51629138007972470020715338497415676774494917290072700092564162,51629138007972470020715338497415894690630853188636051610583785,51629138007993298738390157336935760642455680560737633454670597,11463971551600165015453245518695436412849898277,13381775706440951060023480743153557737997419302,30831758495045854556423833685246760,9817805478960702360943495173948204,246086573048082824055377279184597416362566535553289166903376381531687512982321,92085308756485661762479466359753868824416380961593,769334107756313354068346554372245225109054817032880960,167502849996341924706498195307024106311,93912854950745106468913021528597461468680581563217,93912854950745106468952636819666145226611800032249,769334107756503943431085858759941704494389850643776511]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 62794820851722712275111347179533858605661803812449566187325203728484431295247293194168342968108063717460963466892621650732207286884369212739067178181965857286518757883207179393925573194922646820612550683758948655418483335944455550687474976344543414887074198076885060971120717610804186366796893794286566883437937106027895923879483698103046498780560831430893248022798636521865196377637902880531849467356533921487475307887856136585654660464591009058351649305494785803190695469509933857291466721137337637531611379726116054373164990752725962604809517238185846350916117877976686283863314693288436353358198895528004419091111213213446356366093890728478912405197939583446620947520491021212221398066691050544134863096660608514211441034495001505106688274254884323746169908812018012052027689261646124585403251928290536076140811681611318245751540570099140116237795470178290207117539835091211335517887940926100813133346665761118760768556716899684753568859230550666408675405661769210601989464606731761827846410618639291612471933739025501486316378315695068137540972374949968474164226507690376208902958660709344599910906497789978519009419416561942098139899893096933077454464298693079809353986951780265202127933759299990436036253149753591473314950135804622831123631635126584528639618757271432260708554802125213899818182769334630672315907828156326906176303177506388823540160720967724953849176936718308905022353902686345562894011351224427439549506375052294756737512912149836831056236066219301163890520049490517793477616079912190520565846195985003921378586959607674862056378978290640205710909957207459849698074279740597195027293119817799811438988372711806155375575557422883634841730426114773994650318397650434315384668828091772953631125277517700327087247262771579361886518521027291824015114096205325537028142646572615663058881753240789916943018015330529521481316412689160012210428362685796439583380268855306763484885358559876570915858329818309488089223868265261794308588224740007186677842093369697724782372229201084724616755657258850415127818616632260696420942799937364612274364954070291819646381216459616135761127455034924743332773297879930757192226214248619321207030067451906616655500530006945547348187179172073352284624133633400298217578387281017479843574557464636558070612126805646182769510846463805631388421357870718008509563806337126662071428910973545699404671182617277528041502450903101802839647788140882083719991234042520570863519628195029335733549573626076366631264592025186592412133485943435390553090476227465314899476556594584059693865236412123539661333200885131886605357014260212607401418141143032423148568812208589584790972011829278140602750742637030013786665997558673536250869396624419743027632631004509324531622237654015317440126292861074289231333720924337272609932942789281318501765075598276361091351428983388459427857546995096448401696433748867925873657900544480362366755321421543303099837436691315727616542912769586852234392791113987675401761038399654782671941643861306899880917006974736783551901780672495676598585347696838883958865069550564331501842139589193577628995493324787119628224557718120881537946230216962932379786619700217754850777601592034817589334075820456020461)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93912854950721844979046210250518215955694362706945,1399410589794942018487945243815548176712737,85080734004733910303086432145050846252,1399410589794942024532722023940868923081894,19311171596153290128352622249690281,422945898561475101973303229817277012326333117707516902847939331250,2047347426366466429169462990586699199202486,37192960009647294956737,11463971551603085791376106546182755831996040387,11463971551601787717168726542055515939828286662,93912854950718522801532285705081549012488562459847,1399410589795496628924614679782339810051296,1399410589794942018487944955556582839305488,93912854950744444775889135634387574310765710951699,3644650234838872595242509944085,696981374102783342633197795423546388792598,4209129131350365186308995204376,769334107756269797925218395163842259786340225958593869,16514590362909855700268242297489178916369698819151703486637875081332807910743670539598,25557103902333738253865460967064918,697757010924813537980848862242043848667667710848542936160966395261,35340985710513657748945624476821476231981732695975416447020006523483833742,2773112635984218767575747282320,6302385010738826906825602843922804844884294658306603107731,170826488012077883116204218207586502036,406213244093423620266149269,51629138007972470020715338497415637164040291087773268141688216,167502200899823163720375942702526023065,51629138007989644984476503157058494276904766106715710123623839,310731571106577369250547104,516740060136866669706681038661505474459269692662367036671192352205,6752736410417388768371597236090363127233226751277398793208594672478095875283377293616016867056088823194568188,419654286550785058998047354554079049653661574376648375436630738431]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1584497230019153251921709213252099097755046134937535579610064434071102635278416192417577564730830956391876835485336721792302905658480261667014756010544161814227436903806639195748964581653339477670093914853342880673227438597750486210436476336747512049234686702429460500266075096639255605129122890611112659757994086726442154016309197689688626793276252298508196622712081039245644078816926462160314154913574936292318315725829269739732624310546146583577690702311869426693489713702688404803460470550496266382376423643584745743972369565433950346066086386060043155135475334222147435042285255774338292992058353025616029845526716197934169787909562617802958071585879118005485492198797842318789828234125337858547521887534829654199325677400060793739048058155494331330127005367177950255695492938504565502877652687186175550098172625585172990677694946169397871796763621456883122346499532820773366838256296867453606706852937033740350332421733175541346669491707670542900511984169666540226870010498689341065530981726904579510021421188894248956440239873197876474388774259272099257313787366540844919669769828892322966389720336086078242862599433098419856159072939604484152033432851586657832963236748407406482362640185165926571408600177421256472156983419207754716135899776360873398751756338853983751734712118350360154195987134529192989840406821449980312871007444712070694708254199293783523546172676416190640210029901918568399296402084193845619232402511161146195826083990662017078253080202571080806376832688093556191235315358804010243912951004072521604574103818151888005307946985368368266500332821621054487777246213481598616424795312829505515545361348397297071367742213173629635530666147462021760242311584669177651667907080867242946743582073591878767239599582678222898300277005237719184935403169978233625206724538996753649254494005302702102470983646949525191044891679543296848686891357306972883717528903636220361727840744819097744112799304239801427039870556253596775812910006008530134821203138101280734815143772454916427986577965039931250432550482804528309594015065922688183079343137135152445912383973159847663339673821953820627772145669498464326134506148012516664432835164913021584890244549655273743354677854736320338735778906854555653518419930563725675173196324464756482662528016259975933694976984841788386691884878539421886420396281139702651701221355779539715768534965915707808617935610717974762888366655620998952089059537277956089252650444952158765900773709529155628261007475800195419250783370896771365979327237125489289541874087011123807319077701207834850150391229100488091851520536567162180666437910474216025754975413143167968761602458056473136639029733787892388959639642381276776703892302370120357439030854326483604951421014741658516968986525064293012231162227410877435052715220740806157170610889025831095415147951021921129484385327046298844962604520854766308810549659230980184146090998356801352414214598878781030618728471255549017918961543502302466)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769334107756204456399609722158549646893603404891670251,25477162755274619536619973285168914,769334107756204456399609722158549646893603404354799420,25680894418056071530302,769334107756204456399609811293863385024569181510420366,769334107756204456399609722158549646893620998688327629,769334107756204456399609722158549646893603392006440915,518429846021624773500164905388485447660102863951178441761523318464005627103468807998746572461776136007491776968050687]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7817002783043012376508018135744340283253238815239126341739765824804615167795759712950862941552946989705346286990935804807079207916752601744936775167085907716839886670992503136178831308542830029863999418828530944543576037203115119835608554527500972658404004870362395933542533472948993925475707539116271731066559575340537877200081327758876392107414634391240881515349686792372996256441925733066369336772317516703999830437524537445723438468359270935393034650432237705404725188524184677451382920554039593088628824260890768723724761264646709493955692173338496485461474777884105559408305346645161971788804926565913933350828362566200102017951954934519753320483158234058718071347788627437301749576515314489925076172770240387997339918074581518107534546909955311296018396545364189183833780550298842851247235332309612956902517489080745238629401957990957234345257331051748506753465060928548086686823052367993511093475840237493953388003104063130548488796169016461159254249121908422011153170819772588429441927052402062439649745525474471955096626771262099745904706495690564806505304292293336604649444877164945225344027254772760794084258359536709751679613841622103121346538821564322128401667220698728069317610886360348878892520641606431307073213713807702050083017232740177925970934125898413496468853355892395171696882119703337840648258897784235749191511112450939173179464071162495446139839526707805210314742547478150866220220739686670834851477513377842999853240120991841327552914912857708341220443296521196592803309148652514669531737277900586449124483910768716491430107673774393573751094473237692957027543558996363737191118367097706661107120809476328858637286990507247968662626801154271530952573307725685250068467278575492806383693121217035982680913361683126605747727370574448933850161444779599665583879327183333975443405166895205664392358274257650525645715744952090138327699677303322158800306135555378067843696930840799924434241642736993361141411142326097658639905460052903460687001272680272153478617799755837810232128825318101277552893663485558325237832416010479956591594066888823114146488081900615678855558574977783664507420230896350505125105315900513956202761730138094753589192445354551746016231245016617589382106744505081819252693956509000709873234242986414293871362461012268424981245949284641593981879647607907938261666945092538189509883445173726732108755723564266829015520705965594108572828351111555432637958705566894075453866782335098707202879682637972738767237254067648342746299727351298809349144009868766644040391375955503821823927107857977815621342853602861124883123175933519866677417777058121170784410287749627683696580231668484109334082840678039232478482611009318178947817739692160006539399109140590505407894230918014943545151488513647230651608191638139243033)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93912854950708551806592983661932329943066820331681,170826488012077883116204218207589386471,769334107756503924821893868252305739636997441271023849,11463971551602680143184033512666183890252646793,11463971551602680143184033512666183889447340537,93912854950729155732963602535761378420148873808379,626986252560017814350512424713541616455915304267307661731109325311]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 22645499952676119305238808196830060986644316194534703844774130454443312977169286083573380452291739495318348776977735616418297539267474283587746004651052849750999562655687590219216870878325898001839570217457012818296589499241980759824706971816629337749884885881062679336413734247630558611765679890407855398778857661382177469554554545029467120218361582088835770738021125367475393348179316694886537896960230486959170882164813378024349471396177447185529262022971931485443902298947725552717859168803213584859198600011512904280260333531616601148542787172263465716052803886415250641731091604567057295506329022434009296189752487469616707444802603372854060678770115309443945676769999603667747509408260537959164220772122131791019987459258090045538990811361775476480333390296017622490663121951316077843764006177650312293993504224641467418191900049675201913266192969529148456960892117007603659524268220937248226684012791217387024316080277472720558420001187999100708426824655810949220656110389358316212059394574647645897195462976466521447098024230189094154537570160339151082631795122933817768876213656086954661341447588464205054912965765897816226827693281495885742882816471334888690058147574496844053276738539646874569592987189233645220650482962431130478034548594214582824660772739879633330378698438252971741564845850253819684002120413001107798061554262324230055939212318848433374989568641483054724399740550802151479541549029539337119679804471620485423371646544763421346741437886809917362934620082293342197345845861798054963799636593162641831749364222272856822681376581221052607246161107599728461346274861814111154897739155149377912045240467407363043312718711948976098105802613227269803703312863051572503928433823426648210278438042725343396913143833898117112444834072630844505177138646637515593647880092048547497541104487329035383760932195885180286088603463711793752940204571798806666219889010528894822662889489966261791092949742065605909855090574329237796673010143538433473229391792239515804270545446768492357527939894261904663748985479817625436066153261180313959740999774847827361062594369373239716962829156038342346612740968294546245516318602858960730928565365245195016142084677545281192161653544710817146389088666231800233218384867654106004499834535556049593497220534697437404036677310555279496885635174633722657059821297279965314585014205866539236863907251448455386053886463863135783897706985713383747726885255272869282358661463791858963263407687604382193209335788953992145547151113521172722563258764429189571820250739924891803856369253714668644746514361390593525229989362375863789269035616245318321546420051687402803988837301017831080761511962995082624612189177783087532343358873967533615859135248925047210600437953908497968022677252412957502312833933221682496396)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20852842774911850966333522730437150]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 31 s29 18944 (Replay.Compact.unpack 31 18944 419549125268742439063492808291863924059759021720999370192926018573953498485731553235903552096717315151881446014782248062107816214923747918457262691867548425498986597)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 296717228670622750785464047529603415405824697525771752756819391542495027396608 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 18974
  rw [show get s30 18974 = 296717228670622750785464047529603415405824697525771752756819391542495027396608 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have bit6 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (296717228670622750785464047529603415405824697525771752756819391542495027396608 : Nat).testBit i → i=156 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=255 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (296717228670622750785464047529603415405824697525771752756819391542495027396608 : Nat) < 2^k := lt_of_lt_of_le (show (296717228670622750785464047529603415405824697525771752756819391542495027396608 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (296717228670622750785464047529603415405824697525771752756819391542495027396608 : Nat).testBit i.val → i.val=156 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=255 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
