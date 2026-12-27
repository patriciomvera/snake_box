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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 20341837570051) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 92918464454789) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 44531361882121) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (leaf 98416693764227))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46730922074131) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516071190675) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 30238247673875)))) (.fork (.fork (.fork (leaf 47830433718291) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 102815008792731))))) (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 1286173) (leaf 51129237069837)))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 86322065875085)) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53328528744465) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 24741763391493))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 88255274414891845003001860)) (.fork (leaf 99517145063587) (leaf 99517413499043)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 96218610196643)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335497) (leaf 97318121808009)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 58827831877675)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 24741897609229) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577771) (leaf 95119232770189))) (.fork (.fork (leaf 130303739125925) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304812916909)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695688745) (leaf 62125695688721))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 103915996995749) (leaf 101716973625493))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134702591025317) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 1515577) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 66524279021593))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 1531963) (leaf 34638710399027))) (.fork (.fork (leaf 34638710399003) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 103916399583387) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 1548349))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860085)) (.fork (leaf 33539064438813) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 96114251527134608856825886) (leaf 96114251527134608588390430)) (.fork (leaf 106115691405471) (leaf 140200686117051))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223)))) (.fork (.fork (leaf 1581121) (.fork (leaf 141300197744829) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744817) (leaf 141300197728441)) (.fork (leaf 141300197728433) (leaf 141300197695665))))) (.fork (.fork (.fork (leaf 141300197695649) (.fork (leaf 141300197630113) (leaf 7121298999747529801888))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 48933703852103)))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688525) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 114912724066449) (leaf 8855446076609906966728)) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605361344659)) (.fork (leaf 51132995625029) (leaf 51132995510293)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 65426915254343) (leaf 65426780905495))) (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398278219) (leaf 51133398212635))) (.fork (.fork (leaf 52232909905995) (leaf 50033349713947)) (.fork (leaf 122610379350219) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 121510733455517) (leaf 123709890863261))) (.fork (.fork (leaf 121510330736797) (leaf 9298167940976811344076)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345474265) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100089443) (leaf 106993846205060452603936802)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65428391780423) (leaf 61029808136231))) (.fork (.fork (leaf 128108608413863) (leaf 127008828350631)) (.fork (leaf 131407143297191) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 128108608659625)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (leaf 109412288176133265261609002))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 132507057823917) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929839) (leaf 62129856897071))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856913457)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419347177)) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 916112505662633731795905560626))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662515))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 136905641320629) (leaf 134706483732693)))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 113039213253971785714155574))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 67627683504187))))) (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 68726792364093)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (leaf 141304358887647))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141303419248833))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178765) (leaf 3244301)) (.fork (leaf 3326221) (leaf 3211535))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3490067))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277077) (.fork (leaf 3326229) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083)))) (.fork (.fork (leaf 3326235) (.fork (leaf 3326245) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3457327))) (.fork (.fork (leaf 3424565) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (.fork (leaf 3473719) (leaf 3522871)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3522875) (leaf 3211583))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3490121) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3342673) (leaf 3277139))))) (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3342691) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3211631))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244399) (.fork (leaf 3342703) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (leaf 3391859) (.fork (leaf 3424627) (leaf 3252619))) (.fork (.fork (leaf 3277175) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (leaf 67))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 195) (.fork (leaf 1138823) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543830572)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 9663807499) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 102266124582956) (leaf 13892943916))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 100067235512366)))) (.fork (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026))) (.fork (.fork (leaf 138550948364346) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 131956697071716) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 30, 24] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [29, 30, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 31 (by decide)),⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 9 5 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 17 5 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 48 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 1 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 58 3 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81367350284302,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,59379265671195,332092513292316,340888606314525,340889143185439,393666775060512,464035519238177,94567933251618,367281180872739,376077273894948,499222576205861,376077810765862,393669996810279,27651248168,19596021801,27651706922,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,178140481753144,195734815412281,230921334984762,477242008440891,442056560644157,477244156055614,459649820430399,512430675628096,512426378563649,24430153794,28725579843,398961164933269543421546565,55572860998,58794086471,63089053768,55033827401,63089119306,63086891084,34536232497912903700558,178141555494991,178141553659984,204529832726609,486040249208914,521224621297747,459650894303316,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,521223545458778,21745864796,25503961182,29798928480,21206896738,59867893862,64162861160,55570829418,408630210234900743977504875,261707661021292,261707122053229,543216462696558,208932176760943,204533593116784,204533591281777,208931639627890,200133397287027,490441517404276,486042931925109,490440978436214,427975384820241810414702711,230925091967096,244119233466489,261713567125626,244119231500411,512434432610428,508035312357501,525630184984703,521231599505536,516831405510785,31947657346,33021399171,31410196612,31409672325,31408623750,33021464711,31947067528,31945494666,33020809355,33020285068,33019236493,26577834126,26576785551,3664450022650534889795930886288,66311590033,67385331858,65772556435,66309427349,67384742038,67383169175,60941766808,60940718233,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,274909317206175,274909316681888,274909315633313,257312835670178,547622563254436,538822176313509,538822175264934,538817880297639,266113761120424,266113760596137,266113759547562,261711418069163,261707123101868,560817241297069,560817240772782,279309511921839,274910928015536,274910927491249,274910926442674,270508584964275,270504289996980,560818315169973,560818314645686,560818313597111,552017925607608,552013630640313,30507002302834934255472677865918652,379611858025047785011482814,3723878398533908715133967536320,35421856273850892062917,33945864616760112255176,33946116849130403926219,374793864665728548109258959,295012731564574974149791953,2525699939344351588941450088666,218841106616742743149580509,2476109802223759500190707257566,27451673835331179581665,295005647204103767823323364,30506011840789485172599468301488362,311907879299243541086212332,23909610725211147210989,2416152815,4026765553,6174249202,10469216499,36780085493,38390698231,40538181881,44833149179,3490025725,4026896639,7248122113,11543089411,37853958405,38390829319,41612054793,45907022091,129756600832268,116561923379469,129757137703182,411265941475599,398071264547088,398071264022801,411265404080402,411265403556115,391704363136410020340699412,391706724319651455163306261,31289353326164871090454,33650536567599693697303,394124871286943072905269528,33945864629959086248217,200133935993114,186939257491739,481643276636444,468448598135069,481643813507358,481642737668383,226526510551328,235322603573537,222127925072162,235323140444451,516831944216869,503637265715494,516831405248808,2525699939344351588937154498857,2525699939344351588937154597162,110874169644,26714110299565811962158,37635807919851809476914,93181881081063554290827707446968378520659747344693,257527913381994995692802359,276870726549865660946780473,116241502522,111947911483,114094936380,494455678061052546466844990,2525699944067294602927847412032,3644784427818549221701916823873,158197117715687752731464747466059223364,295012731600610359648588102,2060145022143449308805405741383,113021456712,1911609144309427916660282003786,1911606725867492890238977347916,19797493857452180194914308276293966,19797493857452180284986300823703889,33650536567599694778706,3268312835528038054057002471764,126291426936989628764777006963582243159,84567363930,116242747740,102286266717,113023684958,102284235103,110874038624,101210362209,113021522274,478750269027835068952154467,484784271504135513069195621,102285480295,3070237586602510439716137668968,2198811231504886504404969623913,113022505322,27747218134252147839340,1911598259399682483434144829812,8600633083084023788327799076557175,67797605706495997883648211980384342395,680645826161727554313344698854611398824318,2416744297419774144189433155967,24015571433298488652639064568369536,302266581756288517379789185,111948763522,37192869928888724754820,102286004615,19797543375053751772243895710323083,111950074252,102284038541,3773381483992414502928971338126,33507748967255159102491583862608273,3525797111177821447951515521426,1911609144309572040648746340755,4169529558678970041954773569941,114095002006,284125610047548079492993432,1881880445346907620353327534489,1733320387077744279796490441115,34536232493505190302109,114094805406,3050406367162458202950262493600,101212262819,30551285336651353067944,30830530399284500837764638853992873,70456386216624323759461067773664432557,30506011840789780536712606355067310,250275686881884169804550579,115170382260,3367340786149004507199608328629,116242420150,479948568225676996370371001,479958604479581744309408187,400169500385016218778800572,70457359891139638563532955323616924095,24339961175909507221069350174233024,3773381483992360453135567294913,1911609144309572047242594652616,25475914766627096899847914417197513,1911609144309572047243131654602,114097164747,4209150892753042071183292895692,16795697236111732773941356025647571,4594210436187886039,170826488012094809701172496068324528626,253228318989209752806616308309103350265,2416686262338794028548527788538,6253330184733356205124953922933992499389544624847772881407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1092460350242472086404221884103586130612229121372444554790837017702210825078292856308102615741557582046609983644018320792383632059152654892096544137788994007568588415539224877254149136996835588480726252404393108021494328227238263836783409779093565637024731612364178203451766620048387680078254100942758715992898591519563510005382381684044209072043809458473428282225686905089041516010410631556077480783265167663009125220842393881838551975366509694379341024554273496041349649860033307499026309175253435035936341070532353079373220348008345859614034211012482823375149803713170166413718561568219001983768042336914448683582800344775935408001087975524843120402988515463632401049768657043395750716582457064512283582213389526747115353964439154325926379849145314699420454120113223745099819960922382798838454974104903573873194796057883308329741142931992089230300023545078610554709767576189180417974331881300896270863579309528870528347157760523941916018396568681627461285051494221280480908928741946451319483926824973560012837970180702463455794799785064180450545910329946169216254160891627399455876063539866585871103308109444952421940311303398304043072011408053232082846333420277507364794388276928345904390022193619413519172542100131558128049714632959904170393770218934107653917003279685271606731427806222998238638129023568667667692438930428691715625850182159654307577254678203593588253839926615125076822051258563362522362556807834310607530097377530929036865440440262017387090001045084208489787378368924020212572643806228134957399800977909312436879197968246755959865936351966661262850671959267850218468611066125589806357303747998521717863994563313834375490378055288690169205841949622174071280308020784592485779059066113692062316930191212550762069727918657520205246466522347935854586391293940428775659985135639421098076820040766767992135303051614926346281241716611017584660173586848090844495633014153434945566283199592818651719623190407959935410065193190007875783149340981230103584563676396859051008872490381988835274624260314071848019102323282273344419486383528380256276830242937412461375427539229603744634398014755155873717148150415392028142482350906056658073123080394794618070775860866245381864783060114282583650301775002278344917351432858784439661317999319563859272880962189157445938202431580028909874774118513561191407186967946864193683080524097805663965663301520989799306438249523452007318632917500529666848003777863192725205404674721463481975749776775390644493177762958010652323674029122672760852940583886755514496151223252016517989013063859551157887966070073752356097064845062326775672245806362792116413632733189184741191054232517285336467682303161986106881347573178162444839425555678837244526798715440803477608017592820391813185320323588781599963260158989840531985024675995505277216002538396584238443476373456721669063244838843335877710411278068300430948102312141141962956637694720132818982669272868241678528536028232844059584414990533373276572144227936985068092556902405916664730019869211657381021856401179286090071931631945309916223875166879809873574763499606438594271624046229325436187287587687949160827966272213631277004331254742485799880412657659483622125087659815125355067436945609295988720553005833182296474910139742503841328804664143946250308697653156441628850639969614822461510461664037631550121187890638662796012792870870464781018243013460281129296044664219710256114900354269772644206907496040231983473225752645736234874532569400850429971893837565422810821925553154239625176777375941375539907725282106119801316158788915510049747682920901463926342184972330191765813181052726542746352649590199787134956417757189585470664788495971465446213427157785835534630395144551209284219688451663121705099180078881378450024577833915497837196347261038679787157793434844353340829246164602120427288731670072071288285211325021682199446201434563814939304062853821390064029532294333183259568926490418597925728863167260707599086192548044959811044261150798877779880166826714305405822270092346886120036854115406600902193973548341333429134425812763093664548838781320271239199449196198993567994344749785152494835235471911917977022027848716460264886041109487157250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416716485631858346873209000493,227305210955793596409877042,276871759909884336914338356,1911609144309427916661356007989,3723878398533908723922275439159,3723878398533908688737902826043,116242879038,233350430349688099058618975,28558900509164714133691705498047080,24015403004544226548948421135438482,85080734083956028483959120700346536674,3367345621852282965716307153638,2292419178002394448254877134422637060821746,111947453171,113021063924,374776154674522877107835638,257527913670278155382723321,27747218134218052375291,2476177510334501825987165655804,3723878398533818651929728488191,114094019328,113020539649,302259497341767517918794498,30506011840789780320504639868670723,24015571418791378817272311907095301,24015403004543193405155310282773254,116241765127,422945898561463146527077016358947608284073614801044619611872334604,696981373615926283982748220930853237166863,111949288208,1246944813012393125806699218289617168831255,3070233959382329738058779628312,454574557099129818909020955,2198811229143649199982066995997,3723878399124258614864468775712,70456386216624325530816945786311742244,454574999821002989960434470,37192743583977506771754,37192743713720954688301,696981374102783361978372380764608531010351,11240925980017234666701147313278076448075453239,3733767409819642805337719968572,696981374021574484519590694426090201551682,30507002266568192810809319411684164,35420667275173707649862,36601258895891119215432,26861378024972473799498,23909718829193849738060,33059484033738884518737,20122527447360128641001240997892949,3654553752791684163433583874909,680641837828594145062787109152332346168158,16772098722737419833344466591986353492928369503,4540129834176254817,23909772878986988360546,32321614270791040504676,3763492480381300700669818606442,460619186197202964782551915,37191554706249824998253,3773395996563116707419159270254,3763492480381246595901639005039,459410703171527897864082289,295012731564574974148907891,30506011840789780320504635842138996,26861197825991664505718,680637185043761743939122031412482794525559,33060384698677232178041,85080734133505069652937873131429991293,276872497779647279658537856,10385831803405642649062245852812166,244598398151462392337370587051221881737,304684728561435138729612170,28383418785920231242901612104117451505683156753594934543380488249311171468,11463971551604546194205509998312519315457512333,93912854950733145120851641866281986943337971782542,769334107756460376655594254953532894799653691540280207,391706724409732243803739024,3763492480381408751883483222930,34535655966782998516627,33945288098829181195156,34535655962384952005525,29517817271173190390678,31584104809011551474583,30108185121534821667736,33945288085635041661849,31436639013189729227674,340930363327552033328272283,442485446296811935570006940,336094070185633119124132765,324003335781555780356019102,308303831273901293110203295,233350725623694065024930720,308308554216915279507526561,308303831273901288814711714,406213243949297436000261027,372364058473490014717514660,3723878398533872686328894493605,3723878398533908730530352501670,3109856503562975099229216084903,30911660032861337989466484223644584,493256788495342665231176617,493257378863210619048629162,483583611051007752809288619,493257379079431785848837036,4278468280955347790035913348013,3961560468077506571460467692462,4209143638755366494641562391472,4248709354123799555275068380082,4248735956100614165207198208948,4129915476241102157048018441142,4129915477421837873158001595320,113023030201,475112864947218479671546811,475123491568991181428036541,106579530686,109799379903,109799248832,109798921153,109798986690,109799183299,109799707588,93912854950735803901401379437711653509411325711301,93912854950735803901401379437711653509411325449158,93912854950735803901401379437711653509411324990407,93912854950735803901401379437711653518207955669960,93912854950735803901401379437711653509411325252553,93912854950735803901401379437711653509411325318090,93912854950735803901401379437711653535800141714379,93912854950735803901401379437711653509411325055948,93912854950735803901401379437711653509411322401741,769334107756427705560929246413072508102162759742526415,769334107756427709549100011598307766903758674614817744,769334107756460383302464400615379615385107425765364689,769334107756503939445430280738702927334858692096693202,93912854950735803901401379437711653509411324695507,769334107756427705560280100353733865783289159393612756,30255578934535570723797,34682797512225863111638,4863988760683451353,36602663928806581244891,3723869934872273547237672063965,19797969280834683930549271726265311,295012731564574964215747552,1208828534888947464899827055204979557602274,769334107756204456399609870718612491425987774584919014,24795342688717003559915,1733320387077744306186111587309,2416750342639167902335458448370,3723878398533530386369204687859,3070237586602510439716138193908,3464772801015653227890705434562810203188908900517751292107669769491447,769334107756307909549989011791599464940577047020442617,2060145022143449308805405611002,3464772801015653227893263196303397846781032000542870306450329038951420,34240472021809630516222,93912854950735802765477495656206078616399082525695]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 299892515605516340312030240313624881008112755717156073470224481373149252633682191686283250563981042910128347023563607089994188767339860921750443256384131438653130250506080739022062318260513135985128073095457201020201083261624369319733252697140407084519391621127126132144017852784147901472657541355835801728850109482567264704670236608707672610017180215628766356936634800944740103297328042259629178198465539774912649814381673127606481695876369717584294724012365468943209973846244943577947965077081460841856181419172499244804794400305900494776627448318620914677876995589685332064781091261822902447630559241489620565010501898419609962659581580620189807421232547598899076563711139536056933192704048119342889307561698335421952844901495643456323924985120230560687859608019863152067851494958351187127669049649523043285790118071816324507444977881590335597034055403203478081870271236161430957991852867521854694114684973722839827888808052095312724435857215300856960097393915051387673499073725915614240618039646020106761053147385433156762640723159119029534404515909000951828965898356398586289009001323297512889120382716297508812362641952896700236649338512665261590242592611631955579597420443784098499593432462440184862239493546267487182836287753482240851968081925578990579580728004717060319488495465101555719088660405443807054142021623903266633531999677296768910065000444237467046209748745972575926397197376532394268918288512476046336315851959206813145704784798195518381667547595613013499384478065485034586587450190952187350062707791408527767196293556434878666054259935400103649243228484152094211073773320691940281817029471663801038804214527857681204054380208457578977679800792661398769028895544376556852812660208609612321366953486119518743324458630167318648626950039793443495969123710789419483188976131703452309329907170006969458159528080489149843957147936465174495663103100876800900749705837687350611287293743943320394661134116072437318903363901748186520017265531010508331778109046788249379028668059255169504493190318862347779580803565805206698362276805292895698557713317658246566132853219940608393273819706857391961623769569606651161224329185381827123543190416512642807663172693738114111672015649597671524758284739799690353515031007225149758870086516147802658514889365301252530824433810344083132527889116253837220782938817430042442371715735346671775505940690970846229219962187586549227501637343313494317507817087713690019040321017225775488596394967165820111701653754484208794924585082490674287280542510041687582307080566176429827600960913173198610077731425467226798960603529079088683754026003850194077293455201274548691380733526727751579316043634349528924682305084951586744820308599311692367289752364661384274222007952178416932933794661974280601275133598007716224950628558422437939965066599524172371485731081970393278151065239635312025575553605258003763537187085898505114186576977037215711881953529068391928334975426512803812785421321496938345618750325884124067709015722755149340875424195250815178468358934045942065018256242613275410811229289220862323049730016890484949424504993256318966668709924218674965775957540214423605178648579891518450342347489505431733747480113779562330365737280617552579455964431033101067834325891150184444587697925967450699693047434902633364065630660697666806593017336338562858280074953779407173127669051761868611070761014655715564147349246106868292899807283877533602064895548138896968956145981096164104585879309013880861821485640827494879192732195022218294976582892390254642564)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20447046011897116604632826269275137,220051213280179667255104514,85080734133505068915752721102109676549,167502525477800362327216208234809529352,6302385010740655785737191553543316067202130817632231658506,460619628919076135833965581,696981374102832883205835612903788915725328,34683139858365310702615,2179007819572222628763344966680,696973397598874853089400212283006481110042,696978715322273227600782983254887592301620,27156778182317086839862,268409573888093161519682616,2545499727155761662119159403683,2525624985795799388758018593988,9220421119245622115292469123142331844787810728984415114443,769334107756204456399609850911571862859903376198866124,93912854950708551806593007842810463993812774950094,3723878398533314149815147074767,26714110365535969744135,2337456890013122228009368130827,3733781919438559667073521161484,264782796933714012697236753,308303831273901288814613842,2456291877425353621063954339157,2179001772729533281170834888022,411048357058066173695497596,28883389355891336869634975298884996,2179022327420179975438831588742,10170294133399294109311005329425288599973434761,3723878398533656513547049145740,28484961778804815500686,304682365432396758633715087,3763492480381300674281539540370,29856974723800044570495395517994387,10385831797359241744817104956593557,299846662153940440689710486,392916535835196397548017047,36601709328421623698841,93912854950737799041637631290570728070012109428123,2337458098201018016701543388572,51629138007988182769095546508490967478352012033414100480333215,769334107756465829814177020356147049887244034680690083,3733781917667456045622029194660,275661947511497510402856357,29856974723800044570495395249558950,2337507670653596706381431477672,3763604910925408868345193043369,51629138007981605387246794878601435381090265104142978653492650,769334107756204459722761059143958980348516400390870445,11463971551603491548520201368582642855163303342,34831632655242214118832,35126023839124121130419,2179001774795568621825156584884,516713542176878468666013457419403722997683510306693115406431950270,696981374102832883206426034821534257518015,696981374102832883207163850541287111136705,28042438110221288936899,27156489905753658496454,696978715159984189434856885181354175927753,227305653569584767202825675,2476166622032429292946103637453,769334107756444046425782097154821902297140160393385422,1862070986719092325309359887824,14929656121781454110424799922886099,3733781917667420008022474757589,696981374102783355926363648201103472465366,30587141469531504705757496295855575,696978714916545798906591495885681783772633,2357324384901914691888170341850,123626479682905264308842688850356737500,3050424501049752422387882268125,304684728399169200084915680,35421784130496021435874,4209143638755366494642367698403,34481304692310739782954165007095268,28883300220580402643788181124978149,454574999820996384031806951,167500902667128020416826783050263827946,3050424501049698372587767829995,10142373488557809100456557798528493,37634727000958949561839,80427868191265314913304215336900892148,3464772801015653203945462608533305431321709203247344172810762539177461,3763488853161210035830299432439,222466703393909317098968569,304676020545159103629891067,93912854950738463249710019808342040426727104321020,2416716488878863553430177355262,3070240012718399102587789055487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5884823366228345282882807234926235116149637014901049881670642114504340807288705869929312430502678247234364629021271714063672405445586472981376177265265031946019148281740457018767014883564194362759377410925188983200029298180340190061408152713926571343853456618215119633374184238837468473211145139017809672054943689039042630140750712256066978669125539335814408521096105628908217793871127549564804181010286055448177481366768655870086653537789862310723591841843594811422113442394156016656088033964991797629959270055066340519357315740091380757841555643666051395542412409442278871082421790648717286605444203736348698946639246019817978186807719625069901169881501630476403683461567184268954378237501082160566390809578001877852894257587457562802917581844593035991069410060974492973065469452762303539166329444439092614818954829426689871806595826554362439962624658289067796211076292515947818313627760486975049652930705939021897177653364709029549403359596024008232479969998044975108540882938433022974645244788331699684217175598623974135853956829652173931321392921955636808192090547452086351880602367017271310852067434896387516631315315607750508204475410587210786779411731816263030061678488200559001295254830524761163677768963048478946109386465500882609033750468225877787455160052997536996297364399202503339459942351213503389659077493965824817725602418430903238754693258658830978278400014208980374340973541223815686355447428399485828949367188784655888016266763813142719859444297559597064843111100053957655842983617332992272995923548471896215073402770383647954232855809180916002149148543438356086769568573804183042088617049128927938456135604081235516734828170828359661405808625067138902973512010131945756295180535621108246282893457584269280839894267541147847859240006366130647830782059344563282987449456628998079297489529557507023246925879498520220355729097785274409641798465115645844041131695894391426440691467265959292239344796735630756672318247094849184537748777978383672737651693829788487623324673771761467971126408349581844296898912525905854936177696955105976683529760907965453441259347441027909622261601118620236408379804331478155162954176991732128842498878713529178145913541845443504890848534275340603147435404942058075874032985577071010442989095278177676856255128132137664913349777559089016385523247695837315662773297399470260992531322557914661479680001035448792799693263195874340772848735534479292210916020117946374377217786934092247379563719395753067849150208812281434069357919100065042391131558105832281192189369804241076030459044153693339306858070523906917815416957764634992680445943640043464490457901113209639163993896932476848804555914289200771672872762066269319381626972236500501791653291818501445198878991715366988981305128592121835401333979407220719748128819391331225214288113258660378417682668258151802574977793116881971225568730025535867606905484537539443073167486921037479136415356185288384234504776188005910018776750669671123444265819274777834939547446144621314078792022927048157231621959625610261211778336977792808014929169209228540534256632078861980522552051338299314418660873106569213376345168450429700625270775626902194155247875396621942621313672415888840458042566041040214017619335473532390)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3070240004454149668973682398721,257528946742000473762338307,308304569143664240955299334,10142413177601617588666006243120650,36602664199304428951053,276872497851704879334331920,15659902110184014156994529723323931,454574557099165003281634955,11463971551600165015453246846861011921376876177,769334107756204456399609751872741647386703520912774803,302264220284781517201020565,285334093019179959473772183,26714002272539253151385,36159095574643086366366,295005647204103770776639135,36749301299813494134438,2337449635720280714297320445607,357850307612056555664676521,227304768017763046341252779,3723878398533872664338930374317,3070196483124643542324197758639,10142403270453787094221273487939248,696981374021653723560518189300762537137842,2416692306525116194132773705395,478752777568851908727477941,304677201389016578637829814,3109856503120181183866148918971,25475914801685945668672159140976316,233348511491954676949620414,1911609144309572031850236909247,299842088370339622551819968,196735561181581219042491285537764316867,33797912333214169732805,251485055405562098671294151,33797822254624552359645,276871759909884328860096222,295005647150023189973276394,6302385010741280304600083507699229631207815992127125853999,625363248862177752031207093051114491096197287082891502167722694459,37634727000954654070597,85080734083975374691255843334925358918,299840317068524611945895751,304676020346983128644851529,227305210955804590183978826,227305210955804592599897931,37191897052389272590157,1911606725867474862646596966223,247857539806734889492551505,37192960029470452225877,26861720371111921391446,31436639006588096059225,769334107756204456399609751872741647224562939211159386,47815762257045511870299,27156868263103848159068,459410703171512495842432861,308303831273890294772242270,454574999820961199659194207,257532193801309606060922721,11463971551603816314661867652385502981778216802,459410703171527889005483877,243019918301084286475343723,251485055405562098671163244,411053227052551430178740079,1238086335987392001253194372976,1267801730861713414372449490801,4209143639198070324804252407666,3525793483957514632296224036723,3763488853161210071018967537524,93912854950732478802972873078244938909954449217397,10142403270453049909069244167624566,15091123008167146522075523541243767,83086567492511346599498405828904490872,85080409565416877166995646704291878777,83086648750910034172654521025814075258,85080409565427757499354152972433266555,85080734143412215417198796830121138044,80427462463825733600299865420486711165,70456386216586847059251190246918002558,169496854308714830139764693340192053119,225987908146235002309253588375153842048,252580904514281318110729845164036495233,1372183347170072591150042396548027456460674,1023691663359497750948041213714282748483459,63075383566513484944581720876392056029989186905497731722254215,2773168248785530329362929555336,226095842306254599969642377,422945898561385307312705619142647435317019943060609262822440966030,6302385010740655774831539163942809547219425382744254355345,24340129601038615233457584094713747,10142403264408420504685349713516440,3773395998924552176819246733209,162184314905402554967696391214505007004,220049293773888312896591773,769334107756346021175084156910388138031051829112084383,430393531643407235837728674,19797890041790804217986280237176741,93912854950708551806592987289153033128256485857190,299849024147871589878765481,51629138007988183482795623422820882654752824065290510447581099,6302385010740655763942503422472778716391437944929282299821,1065605694123323202886403400936096342299163153603368881,2416716486369800167415628994482,1822466577016127052733388953523,769334107756313354067859746819104579888353006924994485,680641838234351290371258073467804696745910,265992165457110434103039928,769334107756460376656567860132109746395214155566979001,769334107756503912193335472362272470440837170016819180,24421288964529243791253746905585652,769334107756204459722761059143958980348516400390871029,253238055149941500104697770094506088441,6081520052741549245274483858006173593563300691094477871103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 461437203008032584494656445118740916490375090235740364153578349538970751984241001180239501361143365920162267415156351155089884451637545294483105322745835378552060881031968707057312348996568829451047713666510778438524540891618077723477244899703455904532513620064179406753281764614292713116810499089615166440851742167178470972751744462626256337061842319629085237335867331180978077922654907136988881003866550454839629521951499708184749948973883712986066246147209503387415538822346295096457803220435502593368768261689096151978979222589219626268459590346091981700699446230647117722285899492138352795949161724944662945050007596018744410584655071583312833566331615054859341365885302763267937748844307298711057001238281509997540709188388820030222458327285999661101008163146502118241654988391607942580699091837649943591385807433425015307752178970681391159144962881129281631983752097412091916562599615375694607377138823052718582855371484710050616606284285813583890670217865913715742896521863829857370340535701179003446317913178484200170969667020767802653925234705119434064746934972746559671765017672775575714429845000876684665067076156167276977011039241263676021883813945508799546110264937366018003862923256598888741766436264544868435467053376070764343358062392234858204817824498525211743183679711696441340327099369527056515840353369962745569614673703252974268790351951186475563614775154213440590699863428225692321770458994092924845664545360853817144869728914473287223799912148118795413407863721361029742663736929336623387323906073626570152805556703456071929722756301530467678637526007346174922461251385887374644936806927380400809197784673709263621467020153249706725411213937064937571508878903852192357485224152707431234359074811094117505148884836310637386119371190344392611529871590340188380450081829134111026315868926858002225507664264904125965693297236607338296253883889294655958325795526518254710602791437927353279017615374042402283861744207807230154170609589595862331027013425485271395736256385972523228190162301411829447637289184822787781538796357152736886240014830550656587863935091885592506264603458117549046227039353642058608045076664531918854049714726533429122247724428565574387566393184500409190859259727515553592916311632455609184654384139791119071448209804093535773224130472200563157139381757139881087336203189542733469269691720736260157217419792524322633968184791751731902692285144006064003260974070206099143902981277595029765245085949801975358493626699105915976129176506149865305018900365511149043152266089713870594219517990405595862391650079246433574920249453679481639734610800686220724346377366803864008307754524772747356213990289250335985553255651007056204868192642454805668369356623335807901519883771735655619950844967784433844001154574339396865583485522681497231215559426972868739733100363436297420475393246047423645710163304965908435795089362393037274501355265269788476323316501848858584420229767926810818281885366696492796210684583218995165151141172983942921463632563848382080742776821040990912626730888858675946424334857911688150852334143437839617326286941211694561366233879966411092296304956431955419708680772598560875807233471672290421195143667456849665346452994373755303906522273238030057158513837147110467004133451379401426477044249249112958835884782110906973391679537516248056348)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422945898561451168058096187746630542307807643692385846779319818304,308308849382854663074551978,1101550599175946048341196394358428996023211274939144365,93912854950745106468913021528597461470879604807854,3763492480381246611295070230703,227304768017760847317997744,295005647258153567937763506,290175846847588086878771379,24502240263407307255064124298729655,1911606725424771032469948111032,257529684737870812538509497,2416692307115520097479606180026,2030448969196167534465169660092,2030447760270347919835995936960,233350430349677100989061313,1911609144309518004047871514918,459410260377623521054333225,1312281686647163645173389932564476605831500,2179001772729515266772325407087,224886916450593578097121649,17850382531872038398223483368839540,220051213172135061398165880,275668145617477685215926649,3723878398533872686337485445499,3070237586159788581946303748476,45749042318667342387582,473917517606792294112369023,28883349732136901950712539292801410,769334107756427706888615620598487493791245943165294981,422945898561310476601997230240965884500354314922441622314285144454,28042221911050895464840,422945898561310474409700052971493513546662019133762192702403910026,1176403966683650554908897182183020494542659362662521227,1200349209509680068320746354482244075536702161446640012,1221301296982455892556114380244064710203684652069558669,1185383432743411622438340621795229338712620453893380494,1176403966683650554908897182183020495839854404349335951,1224294452335709581732595526781467656530744960230758800,1188376588096665311614821768332632285039680762054580625,156175100182168576867123495323197853487050943077267971791564689527676437398419643004230034,422945898561310474409700052971493838104829759407916955013902113171,422945898561310474409700052971493838223686511765681123946561477012,3464772801014255406364262833942490150962426177068154428022259179526549,2638439478149706361258768286486928593282846750788080027634996639169778837790792086,189004444547013314025653810454536928724041910121659072457411030946360344588736969255819672,43733697987837653368944850274455948320239825465331003507537695020361357721,295009779797226828402891163,302266581756288501004999073,11151668551386517353973143428793454213358229924,295006385145924310243318181,290168910709783553533024679,1285026526745352764367139456659619329644970,2337464143567985852795798985131,299840317266700586930936237,232516966694242075277877186022172001251812254295241563652794359238851305806263,24015492194255641885658020816918968,299840463885652532904368569,295005647258153567938288058,218841106670827722264287676,10385792183279755500077183667575229,3464772801014255406364262833942474862974255223267079600691767549303231,85080409535683346190833958988933274048,24015492194255642137883793501067713,227304768017763045266856386,156867889700095795934810904442861427141,972869402662399690908179217639620056093295572997511622,162181069700058930071718311685028387271,164844068971187020420266974388265163208,31732093114755835894217,411052931922660649335396810,213367272369294040714992453860082250062682978239902829646586909699208481529319542780795342,3070215825937757376390993779152,513810151120622790387407313,85080734143412214383964900943617300947,9456463421952029542809639662380234329430759893,93912854950735804063551704245136169608099538803158,51629138007991835898708111199028989937610392364870809629628892,37192960000856573123038,28559821554690191024149095437081055,70711453532188016957401895026651048603654334845137241395468770,30506962635560498338391420107004388,196734181413226303888985465938520873446,93912854950708552212251105854895490665737294584299,769334107756503912193741130465119373050046085794109932,2525631029539363665576119409138,2525631030572381333703854168563,1911609144309517997453217896948,2179031998088632935745348803061,34805882667089428624267458894141943,2525631029539363665576119409147,51629138007972470288340629721546255252734196181229738683210239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 251294600817601246447146400073219450259273780607851917957916008632665154397267442059859171530325628765420612943618315448477028043750446486679012752286400673578209224271326326204686616900003150312491565760037734112223281063076130281527556949366700854689500484718449885357091536443958379125050582894974318387893142904899959392116291017860113533655829136797329667199547733333242099920836434088458469710425886929543124586948844316726893497064613784657590812652108020686143222295734609102440196741342236782100837976917462632171939217272222242781306132215249619488607258860086764584089974622438928566047972298739008176499141262119836149057531482213126912828394755808913879662126791409289607393545293279617586870042686031804802048750829697721111998087760617964173746584613057947072972683958826320933106774209161775541342612924571174641390054461170119382589969620106564413862396815759744524445113594649592918417452570979503608128532842194412503042634032567226081537496086500667213106256227783546828692562603568106389385608260103775184456256304249375029776840145168488124883862659288899130946533619267738584515234163792632619918614605412384607468459152346586412695692754466374207020338391931469156316165612299923499689310110375537050314707150897302972414527726283683269113669432287116437555154738160867576659794003113162842208072889593038189945526899063961194969112473838679065501051894668777968190002245068722348027061822526470796318593525419495172725934435499603091589661797413216762793838379338265933928088242625660516546372057471364625785720367938483479701292262532386813378246176120747316588669982681566787199870811072493774922957254680572386025651632523716367336910045870567869816777289425056828107343330019749922845564304864747690717778404283836128954790169555388123255996996412262956299643716569879791038563717426116040641363380116567800977518235510875583555929961807941159312240719631173017624819301930069972331684508024211467664707843977869958942820321731757816631907177637889835799657020455972514199897481327076354864212715964556364461802631019324235891352176280256304070919282055340972718829880465191151411604519462791001432880678095506609230464532347916178266598299563979634469372756092917650606921556217524840769251114372326364150914517330915690937879498550832203640618040613432096558266932658826346389221752266828750001178346403637227816006885123048147066458265876003117554488847521095064072458880736197541891103842816853302454002532818812696094959406088400274651131691952917240281559436785961906681826696530145978253393543337061290303389815438727589647586906100352992033928393533828519093909007638369836533998746135001544346742947334933153931877332107583591959575199109604089818523730396092752408390737867798478478969943209400470141874856128458699066912021559702565455110471789740732019486679542891893920575748014739146709990625969975702641877241432504998635515321257912620915071783319953875004108170720561164256780541390785322449355513291933053839046417602615319230121516452500954575039470845803352642124722430295230190118483190788632710267579042024843670893850895922015055492392440433558513589000766020952389746456353164355655339408466811638366511274638222995747712921397110191604527869263377332279009775981699896043011444584)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6302385010740744830807027219812755924641686603366241409650,295010370093037186571704950,1372159415710601970433305181416219961760598,11463971551600165064972058820087569420996713303,233350725497602075847039836,233350430349677102063459166,2337507670653596743769121790868,1197918893760694118541687762760823757020057,20689969397614425270943759893175211,769334107756503943434574492632891677469511185233386434,2456330566888990515666221800390,2525631029539363665576119409608,6302385010741280304616034243668456872565465166159316687841,127827554267719518891781366547330625599170082043340071642816236416383170281884202641333247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1683796550272560085888814693524245318019421779289344967867606990131223499372351268562129311501549531543902994681164246467768622173239463902011616389525624176810385917375396290384474990677041448972253709919800753046490141285330543390021274088073810534950302217964703499205777135060373905110574481922877719801454036043688965667342825077782802258709446414020780247157159473346201516233322919520930630093358691287585671966326296590382275467515758294801902818441475992792773087354192885148686026997237021500020835203187767492424641140061816074717248948043394742963258296423228788053059396101806663427790875866682961797988439285550994468257257137552521929776366002473689785462172508747706384725039846636251567753361496701819457414482208530634914436675706951986503671959819024216696748689907007011232264060103550173984473662239972821467383748602354635842537927943942192845270219482043263421234556152849937210004165258396879692374865324608138280243496999453656987659643275049979002606761497743242517533123108270185289604959725418636136910787744255598540610297690817842962674327811121792406250595060673677520153372781222091178278166679295993157181950347470611838567966563735024955869761412815290303698572593878513131261557819565528965373047365227628832994872110588408551104990761286637804200852896124390943348640793474219467266627859442867344575950692064102661717123905353318717856888127557658754118534817891782390572663378362335865626126580706992705776914942742880537444592289072107119484517235558730543738726655656803953400719348069942535832861877506561039829987493934649299870417762230502793911213580171816861633037242527006938263218411609592053876864801587083197987144740192500354864781787207698371397342433251862004093419661978271348659500811734085526795676505684556585878444327147464301652004840135045600783760791631279907486895238851840822553650037619096331043293346349011248253699236024082477527075848297133048290449080887751892173818180930745949551066944245156321879721080292354613501446038329193737189833987303771368599329688424566847219323109988766632219503898366934027011806385608069958398733345782309587198141633035285362728008203333479931442833411692012485059859702686606386928466002268075623925543089845157822077000193408641611987942834430050166427315315360919654493942261630926785607862397388494147018216373800597003620869647953361765442568723309035349394660309031488034684377305068688830528525683402817130520246813486047847372572240869561662360311546135611132502301564247434311533508270516732198791374358837359894262796564335377143354955381030153917131243479704571665605682237348023699508834550815025645869899302882951948648541852468092754422431214410150889554188892388152427058187723675625907939892361933845674775068208145182732470581359952149988430052413854260469860876460878270671527483992302360413697852903158834694094608152)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51629138007992568255180430944692938157512323011170778562174006,28558900509164714169720502517013567,29856974723800044570495393638947904,11463971551603978643263339065730198750232484929,20447085566742779805429023159229506,19797474050411551790983690829241413,29856945013239101721368796059966534,991022561644453062939073935470655010282568,2525616520510814678365701938250,28383418785908780288936041135656879316684114112894234765287222679884143705,769334107756204456399609781586929662878607984266779740,252573441568105699873661650736127024222,2179001773910124906287098076269,1911609144309518004047603080302,1399410589795367883159791112438811223563375,51629138007988181653982059343598745090949804906097896440667252,303468127941406178757713013,37635303532075701673080,27747164064665387048058,26714002272551601183867,28485033816619727232124,247857392611126455057882237,295006385127909912807775358,374784861591768865961188479,285340291827831633759870080,2931588309728621241824291495042,769334107756427706888615620598487493539039963570019459,2060145019782211993387386805380,15416433952269241792575318232865926,10385831787685474004658636735683719,10142403264405468647333385704086665,10142413177598518121249085675248778,140908553385004486398664453036908518540,422945898561385307312705619142647435317019944388792859326010236045,10142324030199653918879105344380049,422945898561310474409700052971493513467406046750854203755599273107,295005499630151183516179604,290169058193567382631029912,233349397223942375017848281,16414655301957681397006340959977501430392757726,6302385010740655687719253394441839729808889271790139284961,51629138007989644538341819793289861121560763864707039333064164,6302385010740923476351328773498628309153869367727392071145,93912854950708551806593000588074954685318436855274,3464772801015408007650251784188747926009313868307683615646425490529771,4468072241212071405,286550102550648480237821422,1862080658273259230326254083568,26861486124554717535731,36601619232245187124726,1267801731894731082500184088056,1140479889858026263506017657402605165271561109902204415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10410700851112354220657169517025961801618164473239202820968650068880109030582126615193079589083144731626866296902862389232932445374068021065335870626587775730140973262331242340127218815064093614294444350172927207637802790372309307131304984779885467394420150145555952108368274933425253207620919195947959595964122908458150217779833359642464332499441613584858097556072695479646052474035420458647818669182961401812390730898512077461471928548965580175968532098519932604536128134419195535574821382108359912333541461832065761536678448885882276638214101258403001456953226282544569809196435776708263621042513386704859376761847621097464315402798453931062397963046851314588178835636504938782029944362551008726502280406759252081244202367666035230915205916078908469772795376984745579130934635354489430251950440354673439389653304553497811002094749842843879807700327057440063753221949151537842443292192987723891119460499802033093443904969597802188925976275946898827771119609930135973701619846931039749054266250816316953989198814353773926797711986454427504691365173875863160943423388490583033821221359879616699343395567118063837460462492241443193676050003933144007406193418788833193998371671953701903043261084086168302019454530168549559276707085165740417398881942108642937723693701346347144128170778430408444378081273122158779580967377716453892114498612768185649333972808374374064551367734620936899737975654267497301626999536741936089761485871619035686014963230616858035482094118292877679658791974670026748268205960454149601143218798919919122933414048546956340164915920599523215675279562694540924808492520131140309510005984395402013181556369673296004397952936859118719645848774703221346329267770449248689427879108783780565127341043049732604787007058013104890001495996478414668497840960625104448912728270633879753826824686919206350800765466618637836642749091975258542247371022917884599656856576558236252261779924441261848625551761644282417830754843086957736993821169295455296420373443595673644447659318017995694804763625180355956716857359770397530220642324865130657039761062293927364742149161788339482461413628042896424517449118002415850681278349705457177300540023722596617588679572985915425793954459215852793617209722755903747326704884546359273245181320251105461161616455793166020241899701800669709565851840463359672857271549689793760868299723450268215002449305315254536295397871771218858335532957143327128655879037181691795635296168307401333392291000987691534791391856355303176275596927655080416801096144469933029839381131343622701083598776589213635987792862570532718702144550026930890901012714698197009117468393942269096045197148594366524672673743986987039574642225660581401447471655257051583221475747181386962860933783710715635038197911760765439630555813192179159445910503170954317530892923621866371405253709361932827310033432053591188441908900856517555900588413397308507546924298852812497086912112379894978509444622218000560300633888801164024933864082289661504726221170900481695589875146380313307759187271474159969609449792054831433370504287489802)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2179007819572727036320462282278,36602375751213432479271,10142403258362168183216707211075205,85080409535711157093089782210996248284,170826488012077883116204248994721734453,3723878398533872721526152503095,1911609144309572031849968475960,1101550599175946048341196533011340173444645951165177657,6302385010740923476351328773498628309153635180546768805696,276871759909884330202275650,299840464822645351274389325,299840464822610166902300512,1604554069186609504696944795489,295005647204103772118818670,1911601889721474546360600403824,2971186666981141018193452113779,1399410589795377786680105395450223550832500,769334107756460385296793063171219276019728657439825783,70455412472758985807693058785398693752,299841055298564510971633534,379621155166037741365796741,233350282775713517270769625,276872497725577695851225051,6302385010738826950383741518025960520146904736141813784549,11463971551600165015453245075937543244092317675,308304569143664237196779500,24795018356953785475054,257528946796050267701944306,24340010752750362510993420037791732,5575817935492167873781687890940673770061602805,769334107756204460387375057033999065161173082679943160,76536506018581168085614041239926085186127276299935846279585791]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8326484525506428907031884907736182900983005090354025136887319083491519479967149442448918708251791143622081214320026217872809315493166260403722086277006119725934222173631329116554953359958376996567686131126404228117569626114157569495775994496639230315643047629317214984700267223804981893385383592647421438848586837884765060151935800591979685133412052982803900283264646857353978701127646938900235238642146166139375836129846153008016534947330820204121835878612477898875381276768598168618249762623116381959089558682648618536885657933857889631379163420465260852729236546978758338330541197688128214454265301143375255301470037679566454353301841416934326984696885794504798576042943331873768216237898338052682018857949702868848612227744373210242590324528238562072931515020131025781151449301797299443140518039474923510159658152334040696470024430102947296961506722435717977776717764049698013473468385463977027543031458461305277623867508466305481564488091877945882417797604878379587861407867234513562097340469238034179302781328584912996800546459261268712560765591886492806853766326561327681558902736570700079503275728639227617368687519732209111811405173905719501479206109572620771770287813469062122649013138591753671805382936219868846944886189252772587474118813500725744476863694093112657002908273323480916257897541613888846352235917707116788852766510609409485452662284456720776122642319395866893893303356428781062743500452677603458359161886012776292669473372290653776379344618866219477012583318277897810887270869180992309776859312729723574253966186796056287021913545977279088237147498101856468975502164890858634332012746824509389045422945352507166254497018931267470357246329340073807136585752454721353777955509375490216741253808554590538284138975613746472389973771708861207144572690820041041147407179764097441675708976033309206108713608791995972559531483264148481527705963682893553961048924899778687446584476841748594487072536037844333507135969775058613531353135240305002332935161081928383792934310427390476241095404854481605383857569873118208234142470494992780009213189171070913704085351561650056116159686383113209911963984887335292649315567652295127880377133839722128198331134560054336316058473183038298149608756899746160960567754243708910773541767455408327903846520779658365664685014657741812744794552372041894336805831229864048222124943434217148388369752709721844976722702939957884416288996207862279786881443634061298981667996329599400394759885764495443452816455174523719452558665440988727600647433898262814735012420642744809711221329562270763971207327249839137116962693357069963641020940787430912843817586263930978563859178531668790662368815322798637312659377199037975850745003016794074687627709132515870260236309890284533168780198033103539150882519347127766292761197631878723321409433859161297132461169601509425001282998849728283445370917564677587394179358312685751114510091479232767461925117829575474824959698152486900901068433853297648761921257883960568239588837687698287745698147726682429599362541100235755312)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [696978714916545803743623462352656141951082,302266581756288502347178131,170826488012077883116204218207856009364,1399410589794942018487945135707166350287006,422945898561310474409700052971495460905605831902375672202254557346,25476925075622780022012931720257700,14006555826428095419675884380261923514299490469,187009140839575348680757194708300745582263075526736053346887328424787307005646207044493479,10142403264401188948662890536411304,6302385010740923405559304173985578750042660745336399995049,299847254161309967449890987,299846662424145421335568570,11463971551603978217398667219573318721140597041,1399410589794942018487944955558782131675442,3723878398533818643129607954740,169105504328823029563163433775015195302721846789475185476291914285346182427513112605368642,29856974723799454148540266781778244,83086567542020479491331627350391300421,85080734143412216007620714575462932806,2179001770811017834515887464775,211586961295182409473630541,2179031998089119331102979891542,11463971551601787717161472839401723997745193465,232516966694255242528677755760179848212039437041096969922733423171951926845951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 25281893632603022628366930048259080631740369646584747462484831715402678404225372677499926129152269164565149110709429881979243382189227585139510667618209841673272001166349400372642847211911026542018186447198485043103008315001750906357145154482530770367006934423830834612155456286651311042142513560893178820573243478820796572183228052655256173094448876997915243105520847282835265622115851657194294488370072366911336337001401638998901655221520404275772749074726429874336879528634516907017179973370574303516886562386953860644488252738274363276406695398810459903708395911809893361102457154324737397459611684589791843248879422321244390608201559177119882414962682930547817379791782232070152358166885249545046732779318448533086324433494784193677832422366578879675754908127081628994035858622628062068414467431150752994054430255834643690177562885804485247108518489798905220713128516341137311558649777300614093465836805711674779350754005442859753455108164398480525600203954014210733518144619961783267165186309010461241312808137847709845175686782933710816904723092990893374394857816905074767503691764548820266745319448853611790457032404795010661889147747253999893793748955057543926202308782140250831625534159974974353169829741590375882827117351971934439138796152236825601961666933094238002097155117452482671395401919238359126884413578998265590699590027083254354357742922555124941590652614152481764959923286848232811329645533283033153658705188838278060862733171498488842868529094400239081816250943787376977022054423778126859000885613961774707582277714878882861979319546855862342834447315718579747242900126531551350103680090778024753534597822991951150561270380245710260413241492997529370727300931100416515845584580390620863128561281754191656747434044096615831603048276196206987217095980686440166873208641891182295225378593845564511599420012686392515581996244588368633329894612957874808011774912821421647315810778460378908223876902168400209973118307170340316207607373339784215221961121847286652629768780720877718373522480266287957651215763592860191389464919212723116442124233713642309756440491201093815345519027372472485069106938922567001175113261401195124545025093130268162910550541363574879234278197055311572600224437226617206366235348733195864050628621618164448624202659239188952676672595616204427593410179717553326813378160230204073107716782812911444565880578050505862928001545263812577019111466249838988634257474659597281296896074062785485309000876320076663686938566424074208993661116989310036853056521477485436262279999662139983475955581999254184362093019791720515505791958488387777001084048731815263058960133015981770929850544003790124614348810207929050669665611329321442723917522399407527982561173152322603868732607603334740532533273231515700874675722120556818563352381666458271519259425605545589402811878321843388449761904530002119603292440058260732824441499176274468330668134329906748580172368349103474515237757868490060464081971653388129536437)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [257529684611763422144406030,696981374102832873534429055931778861933121,170826488012077883116204218207859155563,170826488012077883116204218207855583852,1238086335986851560501816894104,143603999839312811878527488059450743962726972924581,146527003113974617714934857724883310002038838010534,149450006388636423551342227390315876041350703096487,145065501476643714796731172892167026982382905467560,149084630979303697821791306182136805435988557177517,145065501476643714796731172892167027131934742684334,149084630979303697821791306182136805444785724072623,143603999839312811878527488059450744121075977036464,6302385010738826906825602843932715626132895579306534773425,6302385010738826906825602843932715627904035326326565249714,322075131610071577302095738096548900547222503758310550248412639642301866582707,5338586180155963546013775668268548378935525567078200673598837497963188,51629138007972470020715338497496766752881854678673074493366965,51629138007972470020715338497496806371799405385119543836713654,343795313888181796844985413180695847400348747111561763054140079760560381108933,35421009621313155244743,9817805476541227246130353054196424,245252951054120384636087392799660188380,170826488012077883116204218207859155677,24340129601038763005572956227248862,3070215825937757376390993584865,1399410589795407497241048244576821132960487,233349397223933578924958440,454573966659204268369421033,6302385010738826906825602843932738600594039346217159697130,93912854950708552293380744266845589008932261077739,33507134947786305012396238086382316,80427462463830570632266332394844889837,307601120455407052874149364970462912065562426122551521042113917047276493218542,51629138007972470020715338497496806412909523971768489097700079,19797969280835569374275809464394481,11463971551600165015453245518695438611873145620,9817805478960702360943495173939992,246086573048082824055377279184597460964056932614535449974812926828410524934941,1399410589794942018487945009606376783782692,19311171596153290128352622249681703,422945898561475101973303229817277012326334326633336517477114028843,2047347426366466429169462990586699199193903,11463971551603085791376106546182755832264467252,11463971551600165015453246551821197531664687925,257529684611763422144406330,11463971551603491687182785575892535828785570619,11463971551601787717168726542055515939828310847,1399410589794942018487944955558781862552411,93912854950742448012980876446548224965128708072288,3644650234838872595242509935458,696981374102783342633197795423546388783971,4209129131350365186308995195749,769334107756269797925218395163842259786342424981840792,16514590362909855700268242297489181909525052072840879967784412484280432166093518545817,1399410589795298558517886297080586920960923,2179031998826881005461282038685,25557103902333738253865460967056293,697757010924813537980848862242043848677571231162825978360159380428,1904778991159338936924712972819650998129164473627800776541001444650519215157912554,170826488012077883116204218207854928876,167502200899823163720375942702526014445,310731571106577369250538478,43844961687732984059542081397953203670750746825742921760480844458207880179,33131847237395721440559942518457584071786300814224248207548641811765732351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 895939977660222330374990711408995031006465416305480645386455248970861974218234262137867739577944889964449034662948340924827376650256322752454688630078866932895447280742367294354574942561139671382441684284889003268921612218928479179181889314749504638892995440321612988543107829209710093666278983147671224486185922681447697018826698255722085031399583229350565911986199523097370683805616538573615638795390676320383257923440492822493365550099572106934743033505630673517630261916862635451584075349890827393854813124399125102122508644724391187212510908339674097265559601495927714497485264300572708809398430585808846000379078544400754895465506998223061934326435743874425944115646621223119375491529801025777747835249058353703690458970779254688868353384010055979696484467478168831737301316315103182875284003117584378709126702427245714284770894715629922153672058150721504333536353572655348414700728360404365707336848390419384461252929887982450262576843741725693861612755319366170924317957161269728478671966549560710304707070484078719290774695973271426485228255130124960495659803125842717812718541317535007867554716560922652118429136291786664047439890942786396930164601179054954590227482369151731137135355854551050189540700625932375263817951839496056135366051292789288513521588866794626626025494391761426755093779601649385525891465939882367248019263609871312706147377734880136800951822213557759726173096842410057019657636517964089833481713594917221158458231547864227236758058573577022057802903638000347807627536500570531862038422509900357050926950099810806001310327236832720666175730060925857156221369944265619058231900884047311817439123589611849644960609554862503038922488732694947469231668046743988694894493573794471612325396107426463475333265767328644642727609129242571345488631716714021143831832437872126206360325986729105558857782893615569685303032946076353191488978086076889985876775134193863857903741992162382672735937294828317217341812418555790177316715687151328190855711967354372063823662439298204808863791215695963681878511884460930823670787447655007426200376857969278910869681818099311767195040509843038772111782947806269260882985824012731452407101898331676677083227188174244305770267829742826651381463659764728038231399475862104926985029713282431626733843187629447223833378333935231181435489423130504208672200269197762171502948712051335955324461439369759315832039493928984250090890536503439358113852203283408437547105312207737715686654254898893979466357088965893572574962932610451916140785129639100001283092463463279747505434330035344912516612622487062955205934792364711996706168957480975393303612120886586834236727029358741359182972340323152401212200808527786245658496372870097653236514666401170278456249467356178399496411930301320096749540164806221451261985198063607945045516155000656826656695704309059534407968312419019191488865469031499244727727038225083652054232167522814672178651240850550872756353502304824649769359433519098185748780896344635588459810393516754742356657739384620697063892330427819242969264948001042995428111413695117661779667888140385056738970503626859292232576798766449472665871211739992937598588832026030771236189696796357020859094098897345361810766689200824510128273888904765)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [769334107756204456399609722159758572713218034066367672,25477162755274619536619973285160167,769334107756204456399609722159758572713218033529496833,769334107756204456399609811293863532598521771186824529,769334107756204456399609722159758572713235627863025040,769334107756204456399609722159758572713218021181138326,469168769783524877198403023725996118127599179726531888086860116393288422129450529279830240545836699987570205044909567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18439663004462140690103736961751759559727095470635711870481801414522026623526411250537778526569569529427462066160573420406299479104788595268763028936222065391922015688413544906411117175187687335254914767695951933425592931725264727490262912152326388437077169404198936091124153018451346482652846691333683722997599726029255501975650907447047216343872742889156070190175209333020664605231703033201175655617864926828649800430521274004757008636411987334569108572972884770938988867084676659010765525529432164711410548399104393263464663558522113979257592464929027575631033542545899852158462784179456311998002686829961421804221746049485964042657925478257948882894015099721180458107652574793783952515953686108238363434734620227667310390930117934263879694661561480689804203544983336973908601060672035490811168755283245598113695286085695407957736717254214801193261722203899865843396139623288595301257045654054851893928201791689063987929632517573224674754297311419122373274246174896745182404364070348595820220898641005034998674144288298191908683287778406117295737932311163490341757232353949463652137249267343432571141329095738254101638716861246227618172063466356258494592884974747661160060008245362512847064507021573979328561416779217744893461668735080478421033724261793486902115841029319547513437434257977362065962110841558720592628021468070221845196091596117155123389900845374124642059964465069109683234306482823330148061314323410375851023632824093354570024459819601778697056331960719150533587363499207010447344481626461171517917549438507778401601213013646185852915702607821400782855346067891163512997362667143744037347577752899851714324043085377782248130269513646656952823497598336826766497683900471318286334220272891998652578377716766178021062185964973121725211672368357238414378854546863416462726547538816667875077868329377333870941243377808364561046203884380122144837667393812951990547490802701836108427596348448280770378528957591341151904472599487956492639851542211145645857824152132529500761329405417628692489013866113950956362241463327582334659055115435376217273651689105750613522558552957877840545069283946096756888360437367537998453682473180156283168586027813169668314966560342862927853628533871844154243906134776168553571917500868399412677319106202278762891662645611092323850447853254630929831864673181144921670538517770502688480714085557764354718802129383511094503494870164782083495548977867876415249002749829106048637453447328675659615618431938650395418077784239824800580182849941309975487150183664861646179849715819089275950903419031007065128188505208787205215695291928259186885597626159361630120153085042471339208499173921013294570972445605418329357079576021867306564895942115403126779283339233620671958799411826573726506973562129669424606)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20852842774911850966333522730461138]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 467 s11 9728 (Replay.Compact.unpack 467 9728 2690931430415690061874898092520422300002716505802292703155162311799225719136393184062925615731162575456043405756459312465026315645765303913915871961162207211107501774226753869140353271694073444103372561345928704662786277306654356293135184507959531949017500163490733896952466010351544972029619655566517944032768002714139738697544559639897646340812552209301912878541858308984629092127382106022303563337593491681176665745865660614044273744959661121330153400142950559799812472836619592756609160983235194020298904876907105375956145025735782898899871461625025117930062571304842930211833244492080155362502165636756985399395897938491031558866535548958808729234680746712984657763730967360898214946736440829434663675668874698231682505666367888261441691227115988155646670055101435746021090136198991983820768631614245557777915159776266907262263127231369671013439587468314599643296212854988139671707893243796484555316452606608661070191891960998971197386436492557992435172593889107440618338594089528198837208924229048341604639471951811479135789312963578251531328848736145284511308873401349601771020360273843092833202178669054748692419540920630653210720466413613535342612272918501885217920257250554089789135862449765049634984900824017869252229452494991160459297774934904139716644902639570181944946017947461087243827540612255329092647648938452830735160622526616494534830347250958144788805023311776005821473544020585549382528984980852550046324229884668077031318419456102796071058859127777238066499406458514419861916416910901508795932160270619828247777063741072147538805751456520247695345311684384442806162146239876476739654654641666182030369537659557781823869706652925336385057624090141089158936756551630003972098918132579373021138741594080829361984874033713259927833819159631242752943695603956492098555507467549634011327303286673232237663810909191800273486049495588816286724354151692348147694394198160066625003696934542831591133639227364928961104954285403921753124741820371859587897295106568715275358614905858721288992338743975508675227307394479185463553696993825509051134761229653501446560843385473189818892719467183701176971777456585731926837061004916676711820610924920962863579845399413994209753341496738062478876794899341047240927861437812795088925745890910804415765461540908215372306010339114425092761940328419660266133576530750246791344141926517981292136972654321357739017997809343884381317851506222715086103339477912105689453584486380447527727724683255521019321218408195221661766187389741099472381862019541415002178044813296996848847049859006472916016)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 296717228670622750785464047529694759258157878958159483058864159231223523180544 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10194
  rw [show get s12 10194 = 296717228670622750785464047529694759258157878958159483058864159231223523180544 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (296717228670622750785464047529694759258157878958159483058864159231223523180544 : Nat).testBit i → i=157 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=255 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (296717228670622750785464047529694759258157878958159483058864159231223523180544 : Nat) < 2^k := lt_of_lt_of_le (show (296717228670622750785464047529694759258157878958159483058864159231223523180544 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (296717228670622750785464047529694759258157878958159483058864159231223523180544 : Nat).testBit i.val → i.val=157 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=255 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
