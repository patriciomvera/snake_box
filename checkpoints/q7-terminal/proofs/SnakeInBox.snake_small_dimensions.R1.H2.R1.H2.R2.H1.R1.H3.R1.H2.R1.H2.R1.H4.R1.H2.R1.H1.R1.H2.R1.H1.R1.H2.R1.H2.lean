import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84122774184073)) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))) (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 85232590957989897477251082))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52229017165847)))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357598865)))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773784))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 54428308889603) (leaf 23642117529603))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (.fork (leaf 94019452690563) (leaf 98417499201667)))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 95119098552483)) (.fork (leaf 125905692565667) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156)))))) (.fork (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 56628540137507) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)) (.fork (leaf 127005338443943) (.fork (leaf 127005338427555) (leaf 8486322021408760414342)))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 57727649128487) (leaf 57727112241161)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400))))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926672416811) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130303739125901)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (.fork (leaf 61026184060967) (leaf 61026049810471)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 105015240155307)))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (.fork (leaf 105015105904807) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 131404458746023) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 62126769446959) (leaf 35737416605737)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833297))) (.fork (.fork (leaf 132503030800529) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (.fork (leaf 63225610018867) (leaf 63225878454323)))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 136901614182553))) (.fork (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860085)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 139100906021037) (leaf 7084401006900703232156))) (.fork (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 35738356260897)) (.fork (leaf 35738221944865) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 8412670172896167502018)))))) (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5839118407) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933703852103)))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 114912455614601))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 6107553867))))) (.fork (.fork (.fork (leaf 7181295691) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))))) (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 1744981) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 9076798002144061571222)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 67626206978123))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626341195851)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709)))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161129118)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018337) (leaf 53332689952801)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345474257))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 8302034753247350751392)) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 65428391780423) (leaf 61029808136231)))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 132506789404901)))))) (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 131407546245323)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299961))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283577)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719069)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69827243663455) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353)))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3326221) (leaf 3211535))))) (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3178773))) (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3424537)))))) (.fork (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3293467))) (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847))))) (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3391789)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3424585) (leaf 3457353)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3211601) (.fork (leaf 3342675) (leaf 3178845))))) (.fork (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3440993) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3457383) (leaf 3309929)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3359091)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10469212167) (leaf 10470088732))))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (leaf 12080701492) (leaf 12214255623)) (.fork (leaf 12214919222) (.fork (leaf 12482723847) (leaf 12483354682)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (leaf 10200743947)) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 647179))) (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 85771570872336)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 125353990062096) (leaf 131951059927056)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 102264782405656))))) (.fork (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))))) (.fork (.fork (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 98966515908636) (leaf 100066027552796))) (.fork (.fork (leaf 102265050841116) (leaf 10469629980)) (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156))))) (.fork (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556)))) (.fork (.fork (leaf 98966650126366) (leaf 100066161770526)) (.fork (leaf 102265185058846) (.fork (leaf 123155906297886) (leaf 138549069316126)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 100067638165556) (leaf 102266661453876))) (.fork (.fork (leaf 12080242740) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (.fork (leaf 102266795671606) (leaf 12214460470)))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 15301640271) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (leaf 16643981391) (leaf 16912449615)) (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),⟨(m.upC 19 0 [18, 23, 51] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 19] (by decide)),⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [38, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 0 [36, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 60, 36] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 2 (by decide)),(m.bitC 35 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 40 5 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395474432,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,151735020720142,46182978195471,81369497767952,327691245096977,362875617185810,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,50583172648987,59379265671196,59379802542109,340888606314526,393666775060511,464035519238176,85771840229409,94567933251618,217713235562531,94568470122532,367281180872741,376077273894950,393669459939367,376077810765864,393669996810281,393671070552106,499224186818603,23356477484,27649085485,57720213551,62015180848,62015639601,62013018162,195734815412276,230919187501109,230921334984758,195732665831479,230917037920312,459649822396473,459649820430396,24430153789,24430219326,28725186623,28725579840,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,204530908565578,239715280654411,178141553659980,204529834561613,239718501879886,204529832726607,239714204815440,459650896138321,521224621297746,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,408630210234900743977504865,208931102888034,195736424386659,208930563919972,208932176760933,270504827916390,204533591281767,270505364787304,208931637792873,270504288948330,486042931925099,490440978436204,481642737930349,552013629591662,244119770468463,230925091967088,261713567125617,244119231500402,525629111111795,512434432610420,525628574109813,543222907768950,543220758188152,244120844341369,239722258862202,270509660278907,244120305373308,525630184984701,521231599505534,525629647851647,552019000922240,525629646016641,516831405510786,552017925083267,31947657348,33021399173,31408623750,33021464711,31947067528,31945494665,33020809354,33019236491,26576785548,3664450022650534889795930886285,66311590030,67385331855,65774129296,65773605009,65772556434,67385397395,66311000212,66310475925,66309427350,67383169175,60941766808,60940718233,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,266113222611103,274909317206176,274909316681889,274909315633314,257312834621603,257308539654308,556419732115621,547622564827302,547622564303015,556418657849512,556418657325225,538822176313514,279308438048939,266113761120428,266113760596141,266113759547566,279307900653743,279307900129456,279307899080881,261711418069170,261707123101875,560817778692276,547623101763765,547623101239478,560817241297079,560817240772792,279309511921849,274910928015546,274910927491259,274910926442684,279308974526653,279308974002366,279308972953791,270508584964288,270504289996993,560818852565186,556420268658883,556420268134596,556420267086021,560818315169990,560818314645703,560818313597128,552017925607625,552013630640330,30507002302834934255472677865918669,379611858025047785011482831,25962752060549764190518612958613713,18986355933254229854498149997875412,3723878398533908715133967536342,35421856170492501987544,33945864616760112255195,35421892403824187412702,26861702229152078008544,374793864665728548109258980,295012731564574974149791974,196734912055399041382967610202922291432,2525699939344351588941450088682,25962752021863400147132925538177259,3169281252668854065077653868783,25962752079892577304352679485509873,27451673835331179581684,311907879299243541086212342,23909610725211147210999,2416152825,4026765563,6174249212,10469216509,36780085503,38390698241,40538181891,44833149189,3490025735,4026896649,7248122123,11543089421,37853958415,38390829329,41612054803,45907022101,120960507810070,129756600832279,116561923903768,116561923379481,129757137703194,120959970414875,120959969890588,129756063437085,129756062912798,411265404080415,411265403556128,391706724463775439332184353,33650680691584670011682,31289353326164871090467,33650536567599693697316,394124871286943072905269541,33945864629959086248230,472847183614247,481643276636456,468448598135081,481643813507370,472846644646187,481642737668396,235322603573549,508035851194670,516831944216879,503637265715504,516832481087793,508035312226610,25962752060549764190503219527389492,2525699939344351588937154498869,25962752060549764262585005237047607,25962752079897299832976133247766841,2357267556681259372349974155578,101210296636,229719520423821942130184509,2525699946428766109927489311039,110874169664,37635807919851809476931,379619974628471217820340549,305892768649057683332469063,2079965361398734984301899256137,3109892780192054758674024436042,111947714891,86177911117,3060342529211794655077980967246,110337102159,111947911504,110876397906,696975387951878086046353748768247048573268,139587144321126226558567657786004550357399794487642,3733767402735228284338795843931,1399406601705811616492400286812954677154140,114094936413,29856974723800339790458176694391134,461828554846805744978694496,473913975381508598435877217,494455678061052546466845027,2297839181240535331792960917860,3644784427818549221701916823909,3723878398829110705291095970150,2367220645020199975997378335079,295012731600610359648588137,2060145022143449308805405741418,2476152119350389026210031047020,2139382855178826834701491671405,113021456750,102822875503,3050424500902124420003460845938,116243075443,3733781910583041524623104545141,301056917940763964056211831,20852783344124462227777016631529848,696978715322273208257674721511243397075323,291385511383846930658562429,36750364204313750999423,461828554846805749273661825,85080409585223917500413821525277938050,278084965896596592349352324,2228553225847193157073919119750,3268312835528038054057002471816,291386101679666085457367434,126291426936989628764777006963582243213,3060342529211794655077981491598,85080896343200216257398988732896514450,84567363988,116242747798,30830500685095895032031022117589400,102286266777,113023685018,102284235163,110874038684,101210362269,102284431774,3773395991840173693419877044639,696981374102783336584288512231770890441120,113021522337,110337495458,696979375635865440794415236090395668844964,1862087914042038434918423728550,478750269027835068952154535,484784271504135513069195689,3723878398533872666537954611626,3819501137640591788,3070237586602510439716137669037,101211738543,696981373615926277934134157719443315626416,2198811231504886504404969623986,3080149578105511013968670101940,3783299521305122794240196153781,470287788290532664729211324,105505984957,8600633083084023788327799076557247,36750364151517326021056,470277161668759962972721601,67797605706495997883648211980384342469,604411275099286884482646306721391148405190,3070244840157428127491185906119,24015571433298488652639064568369608,85080896402656397139494066357909393868,302266581756288517379789261,105505788366,3723877189608053071708579172816,461828407236833154376339921,3763492480381354750471275680210,301056475002715806500065748,4120019211105230444883934450133,3050424501049752422387882791384,37192671763905632932314,111950074331,4129922732009881355041239863772,3793203041324257920268678074845,102284038622,3773381483992414502928971338207,3783299521305122734857978089953,3525801946881099906468214346212,25151445801896717317554086385226213,82956292582,9817300338970708342938067867996649,114095002090,290165220424088119545827819,295012731672674566863458796,10385831768338971542009828030419438,1881880445346907620353327534575,696982703330274003277621201394617241899504,2466266734841771506305476989426,297430878405763610013012469,3050428136091370625695795515894,3773381483992360453135567819255,3169281252668854067275066937848,10304078169458791172989369094705657,1733320387077744297390018793978,114094805499,696981374102783336584288512231770889916925,275175670448030575931738158993041920511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5421238929362691350655777451229206082125121157368648576640085750132018460159016339424370788105175907415612562204839049340635621788869187555092000490778918452848731476851591324485345082505517984133910286623738640396949121380352677522829680568854946408608821897253315570153360288000992575357332133460261046739719352610351052794170292573047854763376965052083330887986420539225399234343544002934814922058303793275994621528828803264506113857266146359537233554815119598791309113747043846328254855392274642633216907137038762022184106313019954891959986381117343260248205251493172322984883526877960489691066564624251192831649826203139082075065324937567860372117815458469525234789757948700104136475352633525135992037157640481926236593721804046623862103761450722403651200912779786038917279565090233733059930148624865652213637053123425680680899392071417257781576168158126493990236672623464394147290046483476633444772835636198612201773807004153123816631136376484578087815724516855692869978979182476270875630299068180767296554313504833136504001145813286070684344523760199879675169761949314783796144276690827114050564234748697476394856527656298659277547986801015466077214789623041281302777971507506700362436597761899334260119097649873692447872413982566741628709599648617686647416607023467045495794959385384041518724117896969863038188603819367165045873308419364407255482933470953244479353182804852577920495406856612272168839420514683662344380937185963162543069359152577720885578793298342915292974360707039627635869892254011219237627962415112177048530734563404831677948158733016469753567977997853074921537966245783964732308004158074292575808922286634084087409513173160856807922455998344700836564651355114979897153793836548972649529158434242583387514428457183099240881245900277882050752927095849954692303624898480766886505013373927523776756603802015338565299375672209476152966715635699578565374858687894546141514535748832654869791976497996754106069365281242042341638435743512942223114950498759848046255132612099054754824137666057858173583113874534431467858909478389732032196563232881572047293552555565648174736002009194793291025215293897763356996261303084622802327941461576753553572973596771472190064333468545780445675403714048506596023623612318084687597561658947842769990059561133114556098541572804178799751033275865687001920204268890094353298176226207935693144034273992404901972519150159277221715273556025347009422787583956926749445241607029541792348405016442720907395627345247319569235356747992714887201935977448964535863958212942104053819905280613624622172552399902736857033988020290391933519185007804519167545503913788596081673845805299861314160622512411545492551386537690032452795197900392005578038339990744976849480007423360652867672911497310221336962953217241971714799348229189882699452977607673039135600512272417782778139672944064458565022966957948772846145838518701797265689485846913402692960610480875946127383064977048490097850448315578761479274517206380738427339001738746190961991695897563758265181431167478568426445401117985641979323976987608091298899245560643531439494710340530021323342615456398427000631770253155046105400567499391419409207442302585843691896201056530488577417167692503414891225914680871288839919093888664549990225578185042512568257900062365793127200037179928234243888871507696606267969669323602087137662576624510870172854282164530051208374391273109470039589212640135777366257516329741690599645642031614069271021284998478287444222699730616372397460543479486109283587474441839740412830566480238969831982351671742673524859714374716722815892210039625089302204798190494961990747560695138630776248567603954049922206168704984174678521006186379174736933690925871389933595637820492758955417271648935940948337805685489986976784063997659703916190818576138766841513107994739993560143674462788773784584504161532471219846534784130144122245153401485897124020233325137656155707963854746321305620382261664529499744890107856585485566234293141013505998457800979796247873382418648425969546235842956910728092103004990509952684570932960665750729167362471455987629029257622727737407997252689659158547516895668677584540453831838763515543013233239722269453836489931542610572256516907365686709121353175063335063949337110605694962783880498287706840818711362297996411599421682969835916258512841716010061122819478148114715904416693532658438764173243201777608764294308350024145174530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26043228021892487421968038046601732,37192671561568915329542,3763492480381408740881655828999,302266581756288516842918408,37192960000856571286027,37488324078818037895696,37193104116044647141909,33650104160455031427609,36602664210315653419548,101212262941,3070237586602492414317411734048,29856974740725743986936139547644449,30830530399284500837764638853992996,25151356598886822673028006196384293,57159562523592106204728568221783953961,3179170265135377921183987667498,308312391481982579375968811,86177976876,24989077542822864908519858592584237,70456386216624323759461067773664432689,30506011840789780536712606355067442,4090301387899555467252321817140,372358007887384040822149686,43204940494870398008804077117526118968,115170382393,461828554846790351815905851,342131024789609270453867070,59818018515166774244110451217749119551,24177890131257704209623073411109441,116242420290,479948568225676996370371140,3733781910583041524623105069638,361473837903443337249165896,70452816175774495827795735522111001161,101210690122,24989077512599129068293976579412555,479958604479581744309408333,70457359891139638563532955323616924241,110873776722,696975387951878086046353748768250269405779,268405146651463656569279061,14006076773995675188055228005373995211708666454,571733533401487125740041675792066562626139,3733781910583005487027845075548,3050424501049680358194627777118,116242682465,85080734143412216007620653001469497955,3773381483992360453135567295076,30506011840789780536677421982454373,1938453072505124126963317885607733932200550,696982703574227489305465605738508566008425,3783299521304960605267365433966,25151445798269497118827035401425520,114097164913,696978715322273227601225813210044405650034,3723877189608053071699988222580,287750321236822341767762549,287750321236769538634388086,3723878398533908723922275439224,3723878398533908688737902826106,25151356598886822673028008880935547,268405146651490075718423165,116242879102,3763492480676610742045980365443,22068380834827200363113491885986436,3783299521305122734856098255494,3783299521305122776637540635273,3783299521305122741453168022154,84567298700,696981374102783336583550534367036677165709,85080734083956028483959120700346536596,28883270503974387380156560709915287,25962752060549764298616000473764505,253892933046530587658666959617190630042,102821302939,696979375635865440794415236090395400508061,301058541308290038167605919,30507002302834934255441881071325857,3763492480381300654491941311141,30506011840789780536712618435154598,111947453095,3179160593728676871368181158569,162184964378319173067663356096038965930,113021063851,3763492480381408776077034001069,374776154674522877107835567,3070166259093691429063660081840,127895220370994013727906730510039206600894300590772,4209121870120538982411681272501,3050424501787622185336264856246,2476177510334501825987165655735,3723878398533818651929728488122,114094019259,4080405121582948001594859852476,113020539581,110873252542,696982702843971547809695795325185538790080,109799772865,461828554846790343225610946,3070233959825105641224507953859,696967412583903376551116235834102146798277,29856974723800044570495402229895878,372366714822651027402134215,4080405121582948001594859328200,3733781910583041515824864039625,4209129124560900398920001327818,3080149569840360739476367479499,25962752021863695313052503131984588,388084079850297972158829261,3070273863969513885511768937166,305895129976429694563029712,2505873560773080431897114186451,34831632655246777520853,1328621887211119427156409596718410164474585,3050424501049698372594478256859,111949288156,3070233959382329738058779628253,454574557099129818909020896,3624823851101936661010415194849,297428516934256594264888035,696981374102783355927101626065837685215973,83086648750900355681845256572353123047,374784271350003903954096873,489630011036498777707057903,3466348180898822679940456747761,3723878399124258614864468775668,3783299521305122770042350179061,9317956058027188911068416241286539404453251273538647954173,32470161148251430589183,99063206656,25962752021863695096846731642180353,224883225155995071631201026,454574999821002989960434437,379620269776376397172642567,37192743583977506771721,37192743713720954688268,3783299521304906568672933286669,26043881735241000870702729293337364,304674690433802035743036181,3654553757219443239057912435478,116241961751,85080734054267234404707669726008054565,114096771878,188614860271684261275112231,4576057476125528873,127895220419994674564521869248765150071068923040554,35420667275173707649836,36601258895891119215406,26861378024972473799472,37487062721259958670130,4540129834176254772,23909772878986988360501,32321614270791040504631,37191986873674107360058,3763492480381300700669818606395,270822406301289403860783932,25962752079892577412450068075025213,3763492480676610709047746138942,37486702611429177889600,470287197922664710911759170,459410703171527897864082244,212686865117708156677037263273415971653,25962752089563983969364899496497990,85080896402675740690495679971961869128,680637185043761743939122031412482794525513,30506011840789780536690616122512202,30507259758095331026126583596061515,85080896402675740690495677771059336012,25962752094399687247816819125556046,374785156793719442012574544,2466254643221347166923028042577,2515764992124405309390612992851,2515784337298990773598057010004,2377097571032919136386000229205,301058983453555100071367510,308312538371242875119604567,278084522940441686430323544,2377115705658155273126285284185,2387030109256473946003744887642,2466258271770738283597288837979,2218641246004390461198912328540,2278072040624018564600384328541,20203657091823791278934541986567006,2466254643222373994235138282336,3763492480381408751883483222882,3644650234838908650420291539812,10385831803405642649075439992345455,30108185147923100734320,32173968282603196322673,32174472685761461818226,33945288098829181195123,27451890065298370401140,34535655962384952005493,33945288085635041661814,360275537912893099765470071,340930363831955191593767800,340930363327552033328272249,340930363831959589909009274,442485446296811935570006907,360275538129070279925764988,442483380261475680100225917,336094069753274360757031806,336094070185633119124132735,319167042135229309839872896,324003335781555780356019073,355439244482743809409618818,423142632894712303955415939,423138205676134613663028100,308303831273901293110203269,272040779628476411782599558,253902021312832249476518791,2317670402008572980256427611016,406213243949297436000261001,454574999821002981101966218,374785746963422407639733131,1198400920284492276967687263116,3070244848864345375677988148109,1267801729533547841065361478542,1257819624170995367112986006415,3763492480381408787059264885648,3723878398533872686328894493585,3723878398533908730530352501650,35049271596843900279592537636475795,67796956609947007405797159546214552468,696981374102595161235098419262847787504533,493256788495342665231176598,493257378863210619048629143,493255017607924786206938008,4090301396164705704361229620122,4209121874843481996410426233756,4209138803052015969734732485534,115168220063,4248735956100614165207198208929,113023030178,4169507793586349827613654258596,105503953829,105504412582,105504936871,475112864947218479671546793,475123491568991181428036523,107654648748,484794307758040261008233390,484794898125908214825685936,108725638065,108727866290,489619974782594029768020916,109799379893,109799248822,109798921143,109798986680,282920816586768161509872569,282920816586768159362388922,282920816586768155604292539,282920816586783554941096892,282920816586768157751776189,282920816586768158288647102,282920816586801147127141311,2317687329479273155656084755392,2317687329479129040465861415873,2317699420803900954982858232770,2317687330660261093148757726147,2515777080644479486748745667524,2317687329479345213251196425157,2317687329479237126858528920518,2317694585100622496465085666247,2377127796244516895956285658056,2456355958758781233551977092041,2495970040015913402349822809034,2317687329479093011668305581003,34536232493501968683980,30255578934535570723789,34682797512225863111630,4863988760683451345,4863953572553266132,23319495072034088424407,36602663928806581244888,20284796639806441709928708836299740,454574852247070182097589214,170826001184781784651494487396222637025,1267804147680352996499180032995,1198451700629332496592531133415,37487135036140255417324,2505892906980809658456201892845,278084522940465881591714801,3723878398533530386369204687858,3070237586602510439716138193907,26861197825993812513781,3070237586602564485112032072694,285340734711818994744169463,2099742175634949512620741104633,388084079742198385351595002,302264663006639271734514685,2060145022143449308805405611006,2476148492572930182314990343167]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 456924904968895893337394168219447900843789038406706505176393392079443492291242433488959591381951933147725190638387165177816615994523868048558176868501289391166863292619776691391761471123049879601121738498505731181032931975558264031602658776903221778261381388459864353981879916783102269702622663334567113646059800960056899862250476923352450114750178209612984318247852460858312895580124321319241906711594528114901261969986381567496364391074066320845470181416345641538299774689609360996864774648080801546426502854793740797871948129568897032828196448598337111970833754188885178633936846647397752718191885234797404732462923400866686655210917462498922268077974300460349553815204995872089148575789345829842750367021964960126018403765658941690328699036731205686234405027726640067796389226265550870741818442738018147977289577338432642913098119298851903070568920128326644366079372265924747228803253286325305542669064781214305795758848335172729203334094735294924338371400000918408108307247415975265591864601230836231572572961156681942040715770469514041754050789106310208388712749011089889148895253762686826652801661060789169588636503470742385771603450064233921605055831497625824445273111659840217907081180174265157761155535736549221501070230040433106463203941554970806766913483303182590346273392145719900244318135516869696271374577675288287724278491016845646411412187937056843160287974314482017131984261269014801965401594440704192740183569731998475909372087677489592630712354482313814292024731147633589855357813530764864172577645689192900632575716365738342481327921826538408627137362618165089211140933069269304614004486305265288193192557913097537758167736269143946736587575058154678311385392144003441402616178842228805832570121565973339195599764300705011263020625328796227120801250543718210384940850792546083948999208723329745858236739883066852672084268511538623997521197499661113815613337567353229615840161415218107424511679757404543024343992671160316695368496989031508272024330409641915653281099287579264473833692073564098918970269487772433431110607976044438376084853436538035937057834646203654314623262906494120918701016397896931096196854214599640221442452326356373033319777410126685313553781379060516892851995941170092044301200907071989604982872966514664746069965135160421785352173802465156761023436091696269550712436281578316414342479659460016856716782750742555423744465832222871865319859027525630417099900352834477827147082224725742373595698495637293072062866633495989158235295781510800118021203129395525819345462514331919787200020583435817372438761255110715093645928173088253657777175692055119863064075761095113772710642934455971399710741550018858736314413918492931112229941553004548876641333145009009613203437106612296218912677758548693362198836664326375579840244511336138508600554562883421135366257853737762543197046566743044810456105328601717133373097940825531263605979153895945237718635863445515835482148847443568409514188930765531650076073359645260815769971306904280704986715922787273464888366473489863852473021082052157715930139516800455831827854500022697683237132595148265767040627150403078220867972464766758270126778324462690426247911392562056866452829161629341848255061407002672801451786626726256569283423823058221186083107306259668746300091942582047758105125670133929067363165984461562306965924664718872173140806868641079214980209438254195760999680701146721021022794028831883495639283349718392527407223005574503318432994156569531355549563123037292227456045299391387315282203390639046589870101661925598555788918313171820663334112972010306613202348659654145897718212073378309936984170516801445665819348442986480629811853033312393702441202345810357750843121689675837204190821358955033783161061381378838078510927574195067949631212129858815289220064987108721450688183517482158407198094726428336771796925953187355992299606218906200864453248175964428278261651590262518987302963961395036050243017572318914794394756160037371275458729575082198542478521432537177524746912181115924175888247235789922081652531216851604046769698482023885510428591948)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752096817538851023880478266368,2525695107773648276458404779009,2416739461273719756116578145282,4576066273292424196,2476144861072528324441068770310,37488252071820866032648,2317670402008627025684533744649,34240327906621554660363,459424427603199320989242380,30831778316589461103425851427263503,388083340809480362934342673,2228560484715800079741590737938,85080734133505068915752721102109676565,282920816460667368185402390,167502525477800362327216208234809529369,155537688445777277235920120474265064475,295011698492852656843920413,2347406355559875410397355840542,32174472685761461916703,2416739461273719753907621893154,696978715322273227600782983254887592301604,37044413121220783445029,27156778182317086839847,156867889997223168094090569998993855529,63810651965122397204138449283530167341,2476164203885642158507327034414,2525624985795799388758018593841,155536227646769579642156153874609476661,1703601363063627824642283934774,224883226236867782588109879,308313128739110827594748985,1862074615562820714622403908666,308312391481982578569745467,383169562539996314090547665756871221550233069853807701,308312981921943310526551126,10385831803404903968651367227888738,13827670812407430321789372811158974516642255971,32764300128355721909349,3070273862641348312204681221222,308303831273901288814613608,290175256011325970941252715,696981374102783355927101626065837685740652,696982703574168056086794574960264981517421,308312391481967185406956654,2228558066273847025726294824047,1399406601462274136352246328366729336624241,250569863037254002317148130494045099126,304675872664733013758579832,18600106526753745297329185781365058634396537978,4169528341487928123826559980667,696978715322273223973710376501422668944509,443691420259010822885676158,383169562540050774555539197003826170395459538651518096,102285612177,212794558696989165732795538,25151356591633120091309052928169107,229723652998950395410486420,277153449228916991009379161167478527126,2387020430027524740010880537751,158193547863028988401963633675451896987,3763492480381300674281539540126,24989077562165678022353925388539039,696981374102832879579058226062518505870496,4159633292952730481638818845857,14604939473534092629258219501261988,1852175931837007574505123353767,36601709328421623698601,33649959783549092664492,4090308651047897095818109195437,3060328028448395935792596391087,3109858921414632362678089487537,37191734672094974874803,304672329250560599309292724,26043881727984345999176293940335802,27599608148458812937404,19148892559436573398894741836928189,3763492480381246525530747344065,26043881727981984815934859117728974,4040787420632753455921579234513,117291216067217618419757989511375169434893341103335,10304662541231287863867394925827308,10304662541231287863851998541518064,287759176754980183470413042,31878856388623303709941,2307797108824511213115429229815,4107742508908418296,18662045389796670932001409809126649,295011108088942715088803066,275661947511497510402856187,2238421686427551918456736683260,295012731672674566862411005,5397357526730481009848130093306693315467613440,10385831803405641748329126239180035,297428516934256610371114244,1339504275433248203478512045253563182355717,631633201055779883844005971854961755231495,2159163297520647770226830480676,144902403591351316127886677234905126182,15172846946064592977805315045987625,24096770406033785638477357816878382,36455018197933184128304,1285060426603059688524797302272658282255666,278082456112423505415247155,27451889966313866499381,34831632655242214118711,2228552013231916634714707072312,25962752096817538851017280992875837,277154422952952319775224271699652515153,3179184781248089192591434487122,2159214076980386613859214824787,32764840562511371801945,297428959638095568348845404,696982703574217583366856150860193460917597,25962752021863400093072131648689523,46773628212527706754082531005969578700744889144693,691536856150918650112532729344155108447607,24989077512599129068293971209983352,11240887867063642683024572968393409881541842304,555397985947615214664174516283795818288513,85080409585228759254296400410623382918,1372184672503469469728330842999769879418247,25962752060549764262578405214033289,166173054073294370488042264979343021450,696978715322273238481558189741706977777042,5709671412658179197272943989601627464210355604,222465965398038981539829141,14317775396168736609713656906336584863557293483,3109856503562993133419739551148,1747811206639388179090441706963499981149641,10225193418219527299371861103900852836386578946086748231133,193451598171349688572155358,3783299521305176813237878625759,20122596786517113276116318117041635,28042438110221288936933,1361287663909043520254777381361671472125415,4120019202840044132796371834344,44215464922390280054317526062592732029810838279679]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18965044504574836533678135135351324515600502300181538580850359170234103769113660486519967467485089950981191291843784807548242311905125420311788539890538814552013746140815728721023094831931449556260931809529178351034498570186576511313908716423358135710743107142559563016037271884354798058827658051701185655594537647521616658078800090717686024174137480601367023353063784454799052045163616873407794450211316461805946918829602841598226302051396072842370443809560391797132722323545669722578097918038772327540834777560791313100134509481423100734057859184545893553454700925949435857061817591415647438168855136592192350575281452048725749339698808539204989171694488438072712100250724538103840717012202369302579088639953545869527702596168696400963833480506350036329963474719515100581427312071203360230528695866437966365063062324082380246035140865179322486868348467390550645419441716563145512932494076120972675088059141908718092596848961347425226523316125419092243132555312611192671829847904037247487176581997501007506449754353043931885316775919217978473132785165081565257343623919489442592467900193300794481305777421524250360608664984573306274084044634410756357488697427255961165008323954901136655715803185804871533549220525093510046859469898893239686378666970203325022587438641780319122665246876461277499279659789969725469367587564286240986107496502169701689353314054383092110041816909566009008315889805902747318354280153120600197700045968883697170915777607402443487884292122751519696437433930005678615755965308037021325643076191700927329954788414113688426820063187689355660391963874954887062785759492448238786216020575612192556313944234147133718126549634725756091473281600324775286055468808266147930178719876659552605648179655072291709868896938641860437656225439870495126891184135123765945971103412151601027962776415617181417190439704664261386323681472323836260923209253731328454992650712486671559177823745031252522870903951337580278681162577915950205854656840597103631692505849262076217027517524428468543172870987394903245568192305265357191048834884577294666347239951525326979629305607268161851089032411940865737010026354424888689832273843093105677073436386204666339843859471006184537438199085204730904101477858972246199927367631928213477898199010334502494155364602698296033736824438320835414032378513897156327684502585643146637599917856339209925700416732379035177637132765204795301106466762278099193384103098493356883048178203593700958457519626668916199288815751513849166145236803156889479759433007927200084306955457935517820311898728779178066437736507997396171413659368708156068272512511402013440670930872452560943352232651178187622352828316248317112527166135679134217966041210996934651542231702036756183026733558304934365885230552984465270971143838681449292777657925012025489518223919191131824667761669788990710055138457376255979066741628509100957164226908264385130209727208003195163059122792899359380994132887699819702151290564911455120579010590301801546977704500889933124785383815325119566023580466905548188160409733929233058736277777198300743323639277328338776443014614929682770294919288000295886452185160316276680791040988452456571262628396487000898792655330028072485761598692783574209154351396567308278708165981478905141189428893710856746268395803678834490160597732869146168140766996415522072376208369653517562541400579302067144722227578411420266)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5397395620408969733193057233077596967095440896,1747775316915128980677936634074284507207185,1372175367907459352772892260992396011902482,696978715159984189434856885181354175927829,227305653569584767202825751,272040040677724198036313624,222465965398034580272551449,290167581445112009000785434,168822178809387606603971444087015478812,2357324384901662488107598419485,25962752079892577412441265270199839,31879811277092125316641,696981373615926277933396179854709102351907,1285060426603059688532028570113119282402852,295009779833293012843763239,33208084954392925541929,11151407181958011589018544778942330327171733034,67797605706495997293460516603259196972,85080734143412216745436372754323117613,85080734113695610434880810926968804912,85080734133492979066594167933251491382,85080734113695610434880810926969329209,1328615239529489181624257078492144149075514,276876482852898333780481595,461828554846816746537981502,3060338901991577922423774582336,256315296249730074923406913,304684728399169200084915780,2270449032992933821782380903406934020232781,20690514167402745472228194331530830,1238086335986491268133580740175,29856964820279730287453196325000785,301058541308287839143499347,691536856231969060364920366684918390986325,25962752021863400093087530717976150,305895130084535885419648600,1782829525577892162237975369305,188614860848215382859585114,2099772402174820931897761076828,454574999820996384031807070,461828407020607583086941791,25962752060549764298589608973473376,206039913258080851337445453150632973921,273244834714925284021343842,3763492480676610735434146158179,3050424501049698372593137063525,2080011867345974132072969990744461946951271,4050661917871631396599383660137,3050424501049698372587767830122,388084079850297963568535151,24989077562165678022353925388408432,24989127097901136785827552086333042,3763488853161210035830299432564,4169524714710469279939035862645,165508926764074110221590550971465733755,25962742176372263129399068762052221,2278081712620871291992487630462,10304662541230549831941871387678338,17525824341162468728607610947966597,261155133526676654541411975,222466703393909317098968713,20203587747832137356028714482013834,5620305079047159135321445132250311042361595534,23204334450932379557535878146889360,24340010752750362402902629859858066,74445774203715787254945616538280203923,3783433726238289540885537298069,3723869934872201397276067010199,23909772878988867475096,658861770069454310715328574237959507875482,34241282748907394602652,5709671416650001251754816520731342320740636318,5709671416650001301324402345093825744422082209,374785156793719442013099683,10385792168764824173152388099905190,83086648750881012868731422505289914025,3070240004454149668973682398890,3763492480676610709049088317099,303470489178635823590807213,1383073708244919693518825412260563230987952,3723877189608053051911195858622,152367255374054305724067777887879167391407429326529,2227012519653604516969650643044061765899970,36602664199287515420356,275658110444597381373499077,270822407868612443466766022,25962752096817538851015077942564552,10527215014066920793853429789689715403298576076,374183153098463745821511475211967241250153042697918160,85080896432393560500852723380489983697,3763491271455481086042254513876,85080734143402538254627158878934439640,454574557099165003281635036,3050435381382074904257051629277,3050435381382074908655903446750,3050464403865959064571037161183,229723357652873638582654693,32617194543530491057894,5709649609331364317484795047654022818803422955,3070233959825051595825124316908,1604558906218305766707298178798,217632326569434120623265519,23909790886787887798000,5709649621959030277442704766348045897815594753,5709649609331364317484795047924269582771230466,2416735833167915194939288622851,1208809258162034560131128187330554728584967,305895130138592277502957321,2505873560773170629250093291274,1747775317402065271117677949745274446714642,5709682301693920647491898338134494794155169558,696982700328477381936731238784849287091992,2476167837747515529981718927130,4120019202840080170391631828763,3050406367162404153156858976028,1355848464654430051047490533063173717497646,24015403015424706445376282373134190,3050387024349290319090063021935,1399409255455719592329817778465693959591792,220051063652389912952739697,2476167837747515523384649160562,19554233678300153756698561294374771,3070244839271966386558696986484,25962128096456822802563099775244149,28558890586300848794977315641628534,2297892374567020304221400700793,155537363828188413600327572470822213499,696982702843496172789538371354309520529278,302264220284781517201020799,90989450219105611911955673713072987597797136930690,1361286335654841096516582153908175760136068,2228552017806835285576793921414,20609434034498828371698909956675464,25962742176372263129407868882032522,2099763938661282206735015778188,196734912025631659155565027779706820493,2476144861367676229619079419790,2003805897119490486601946643012169627080593,272040631477986096472168341,37487819466748268156823,2080010538117978362873132813987379904911257,37488107906035924113308,2466258269556318346819215955870,2248773312146818621128288048869790425094056,9612739953589613098244354212054445662562866041273566042030,302267762492004611255801775,2387033729982914386746694342579,5040545601560716992998840440027482803316922292,3351078359224915894,87699421062161743602735848140947942563259446335416,85080490189924980418096507144166086585,13827159004460654736820486876101890863656540091,16950254236503935526301952709224730419492755388,3070232750013770233668269217726,1252388661319736990660199938213512211208128,36158428903343928514498,295010370201167567222085571,204721720121297086818364402644284643269,36601619197035313534922,17687865733289146659803410784458700,74445774203715786664649797383481399246,960849642111876933478133627627552865785847847724455915,5567757219443630329030321256158257469522697973681767422219439267059711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39162429707645577427417015598705871185790492710631244482357139058043236606839713314768332975167093693743637428634502715149658109895088370288943270913680965115867892733490797139251431932787877625212918087262665781113987726678059776082240074138636336613469329837044463828715395631219247452999903301145539172574829348327676041311137151572883267084501373938935460333142480694512370520237904256642673906697525049357141740068956450619903330950325589229082967494051811226609044371508327655240796014647547509630766626028116505328550555778691034980578227034688243000056819995945441864914953521749342453397265820344952051905779308487453546744814772662723238712761093496577214702387783198266838262255891962232385418649869071245468326894809017546255633443880277682536194684750064237464846899396271250423376754565254746781917025760523396229571652027427886916179903577213646453970639039767311046166104218612003992979705444809940066999991400281338928177949186950535664039448179842146886563270781531993720734826543154516910277282842905774906394184340428386552151880435057686080042696929411558959206724144746359524321808519029234671254307693544718920405142228038454487008029260545440930852799401020439532405315848893513339521765212841379263333999376843235079133849927431806432062512426496704788081223210086712953997986033517798664103150865865150390939973455914443799603451357478818547148264814575767739126522473062678401566268370583849940428258155163501519726236131892725948035592618270709094957693012574357431224863508183975180665084740716394240875561856133138055672374623673559834114011764246167042720048219954024296775356361901872510612982269112572700207925564065936368091267504862013921632238278464843356744436869435466246385788162146644961575915271209613549798244525024961126228105985130614516688268967955308871503158438947410477391874232699873928556642923775847670441371521385232831611539456356811767419365065798425815864861409783149321518982891651723491698542508416740020745981207360236172016890998241036617699167901394858762137777402823657842194520595507842508562867911167097988323685930085785909991278142935601736195750681944965224491427391940407099166947040439260100729455930379033375409618405024111294801289908884503445161864256176354824758494019075454135605322446131303741168059715934952224767955240615488307375639230308238449276836671594419029468585949267591181330108272751779510028607293895125924442542162367617448616525837187085872625034015702182472849213394181670338832433087304473405139216422666354642940307672927528960898064171677694222604539061361684062240132553803604080192633814821895205641241292092080087803216020749402183373895483580399433637251909828157225366164262966635579858031747595936373699566464768526030108724096562140712148836796997841297039140440785028773261465355644907865588255296787970219592785487704675743297518724678020766190049749829225633595649955494963725268321141497636743258201282890940599979666814043535894461514215941188042304263043894607499299291906566531935397742045255677278234619876107418730117518411373882114403039906763509460531862648147884880952550098199904118941616275675783529764747273602056636851702737114707310937976131543193613440526219934927150423832370670544791443111325412794317512852378871010451743743199230622170009671984069172215799263410853652800572500105813182781411356327093254837261950707143530643448222155975928290309297999260936414165885305613393206444070339899137472956073061863131720)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [383170293290662524400346080925110632539191517112375299,16414045439516299805913073099222574590314289161,37488323902894565234699,3723878398533872664338930374669,20609315192253432851066100273518607,459410703171492704633395217,2505882025615091047742397356051,25962752021863400147132925269547028,3070196483124643542324197758998,2515783121436420671368144132119,10385792160306032874741118528526364,1238086335248711590374569449501,5709622378101785280891730205111454588527220766,5709606068474520408701089974772320432886519839,478752777568851908727478306,34388009943404070901795,206050948117094091949500404585345521702,33832128924828120125821589575047208,277153205770623905612335743204943075370,270822407382285270320551979,270830672082147016885278764,3644650234838800546445638768687,36601078573765005842495,308312391481989175639513152,3723878398533818590357076351060,1372183347169914200115863681324237953308760,36602663981589582616666,25962752021863400093087526690986075,25962752021863400093087526422354012,1633553424954927371564205739463043518437471,444903593119979562163771489,555392667169343382335576779598782557100131,3882326258719940343936451811429,37192960029470452226151,30698553024673011177577,304682366351142062699190379,37488323869908681136236,37488324131594596030575,307093723817705459116808305,37635645810052944599154,35421856282648058959987,37340443892473248225396,35126834603619243169909,2387032527107626828289685723256,1604558904890050121407663052921,442483380261466868974721146,459410703171512495842433147,308303831273890294772242556,302264220284781502705277053,264782501767774642820323454,151133585935835589569190015,459410555597586292834474112,272040041236183747312162945,459410555597559907776632962,459410703171527889005484165,308311652477198167364376712,291384329711228145885452427,264782796915679820830972044,305891440501511969968035981,2951402603913293970901254084750,3525789856442185959491767670927,1238086335987392014447333906576,3050430545678850488933465331857,1257898209219372883058202286239,2525696320241621097392370751648,165508034338067274143234313648702625953,24015492193048044501874462109604002,10142324032618538864017868066003107,10142403270453049909069244167624868,7789386226204146541703005213366437,1312287004208619690570958978635682527713446,10385792185696870026159227760056487,33832327020622881016240913838643368,20608176124192823071773857920719017,10385831800987052239343518724790442,10142413167922388783507020992387243,9087618921352024811390322480584876,24015492190628864643006710911539373,9817805452357987964935145191151790,249909630584544059456326741821958625455,10385792185695836269885367168309425,170826001006506327374966314484598216882,85080409565416877166995646704291879091,84416120135610186781315010644698667188,77103662238254380351997456043677522101,166172810535768285987940306368754325686,84416120135610193864954839932163856567,80427868191265308566993721445680715960,85080409565427757499354152972433266873,84416120006802767036113277992681085114,277154422972770233947747054236986677435,253907698650631607918955630976775788732,84416120145504035689041153405901117640,85080896343200216404954926920842090697,213351479175056795790732156204454549706,85080896036191086662180618744785311947,11107110617132178985172921621992952200954779852,85080733846238899944036504130804291797,490041835666744533217854950847330830719191,169496854308714830139764693340192053464,696981373615500390292107402586868711463129,680645826161777091258467295845198891096282,696981374102783355927101626057038639700187,696982702843496172789390761326740383602908,2227044420476902056935878351458190743509213,555392668548685893131951695983097139042526,15612209517943605191394862202922440310777485535,15612209523925131172426983630989572082039036128,14317775398827192630992840816747663542198671585,5575817938813371564616359048522071755047770338,46773628239745643809881306854939173011306607483107,1137445807864647083870656279453923267145172274601892068,1248192555934793988723529972610682611881254232887859429,60664682252001687756168255950697324383790985523155014730848495,305890702577699229794441456,305892915610443749014706417,69429669242932071991478342385758787133209939155189,691534197289090749127813928426111381805304,20203577843105996864890802501654781,26861702229166036556030,211586961295173613380835583,276871612173769171545463040,9317956058758073430759218042018397655946250032988809206023,290169056337936986563451144,2416744297419774144188359547145,305886274782577213576648971,220047522994438063445121292,1034579369467819038841053241083052052125965,1677068371670753600593998911891938563758356,91354067310514207902582607398887259654564894087445,2228535090779325331316591237399,2228535088418015971499210840345,11107099725437413170376029311836251281041529116,2387033736476961006795447834909,304677644146900954252744990,372373504827760416759912736,2505892904176598281485359749410,696978714916070380360382073191302124804388,305886274782577214113618213,15172975706336231232647801678469415,2060143812922481788996877981993,10385851610443466499399507460266285,76005891344041691077805420658740860813964299082031,696982703249273116671729099142382898846004,85080896283814154106021377108231067957,499303630770310708948834614,14317737282552639037985865965296409314996197688,206045106446334796104778444346120411449,2060180080992452322434877004091,2228539926335264039821157898556,930940744531118493200379410388696880976313954803816772,84415146312492507355898273542662560072,691534862065506381993547226121776928299338,281713808976379604833343820,36601619005720289909070,15416364608281867225941056737024336,568767850125938101635598471981375097205812240438925651,155537363610271070067945943285973784917,279289906552890390252820830,69429624603336031361067983527409685141138795534687,2228560484568226127152182827360,11330128960807463372378280532269375605202786663,11330085366116885614460960555100557741378541931,92816594558892363171896440829408062967859547249008,27452034198047490152818,51628402278412922724667571330592761465727863160418742005799380,37191987010030463195605,1904778086202250091146364729032565960737461620897773470296152748736434647036369379,10705370495263130997114881218711314634053556710,26566410085638273341928,718425252636226102966858519248508307948682848773642730,6228804268304974343374015075668919899165655942566037985779,11330128960807950249306840181095156838946871801,1743228743095197694121862142459,664560514112204389691838561118613199093551360824449535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 300393575789166305777697309968338374911165845459467539662244866320586710101787804161756416609544971950543017383766195457641465244192309040617077160526967818411651922524379755161991368781826127732937101404302162086321150411376143087032613210656242287821082785818944664217017967697608523646209357979503921000406167787559031896901874827814281740446291866613771475109316043690054977979269757366313936940748180267177921846043644201895943932450678997153864958254404434510387329808463896424956983376611781012416245647345670902067738897237172958054058605209399362731694966380239144745402512798387434287255533696969280269637602214713753317744818139069796927551763699775062094946704072120369747656096594331398422469670736958476343113786003662001209065245151229459676870815854855496634499453249782094778303361592597136345486920108335233972281179593931244466652765138175641209783901850609752194061836969083991267107686278537123108751974632788945783662336839757703611881867709361170500816665219214165771193479161493485431553871699167374001575055634941917045914527568304232909638738857470073336092344358768056255422647577154190191247062929520587328768052803370067149676239812358809106430397770449694285420035203121759540223058609155847285468729180817404800141856531790473492604882161116382631072922388291041696041092477150085243883122567725486646937783669477147467298045581495989534838429673027361369733884713815790016200893342984885452266339002159472833543671719411627533629090579045522622249565037148452987836441215636486199358141775333294179835122444081103424072405906766476424438198644179974947413934349513527030690559592063155606116190498776260574757357594667312961723840020732934190603857861374350819805700808824254180620571043674798777319134393421698504349200870620088061886245773297680348498189057218255579140574429994026819424136897608530130069795742509933590908230709119330692440299942228394838568158604467932423302025946125053841214364500412625562412232396156463707331834869952077778967494019456998074550011781432048321938573874909623757825742323048298058956600878079220758196810871025028092215876253358812998732470728239335487614257618190519104546914708752862735487286864365444943194535558862794432953958426845584461800178673958960196721580710790767189505394525866042726485904077369138004051094202884823263527741874785518355523605608821494538546560269587570941000826277935455358970895746431149570625506064471700951167068239660428697510346785765152668063641248907084523074198306948101611985947743613463580301633295178648416453376647088881789692431046418102574048682390029377806462025489257345620869824052147969769658225941618647101077833303393219321026661839328077898103915993314392671778393656655532464115845678908206367188779218091427013497442468262901618314948350262787386149470003779237022881921557377180264111962939310617645689588460961747701444838524172039997894647427187661853357819193139543753107825683311883613274552717630603413713540745991210338149585999962157032969390912326087018478110433541163478833562097688280934296136217188213987251181933398968595141235991585349407894072057550665483600108482523620449248380677444440832590993890749475740094479618663508768539969991621066211971961636314217774921515689959229732320239412881781474929912479383444838891748501032687356096682624704724152644779484399612253044739816614506144998032493363168264494111116229515533310047077524271182351612553305029989942584854487832464474657635387773122554524061992666399949)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [82218566838479671345881258259142988210561352604165,1842262738935684133750389152263,26505698869707252969581835868274233756408574106126172597580085882176543246,4659343235076331685799346800211446158886702006244729559568,760349158121545140751644209301092808861443031888599571,1383031172137144089162821679480865202838041,307103760846097398615808539,37488107697126567352861,37488323869906533653023,37488324114002409986594,3109858921414614328486222699043,11240817053766932631878961699780702758263003688,11062476426392324655510054488040273088762157612,742370493098071722359460154794412335732866548996184622,37191987108970669972016,11062182419768848973107785368823238501589654068,418008782189641224309614163225153783992347818540663447151004293693,760352083533322063399498831921193706145434109561477694,10304078168249422613473980783991361,26861702106004627692098,308313128414886849001101891,142243623358550576223581199858173614661,15421713110238898855638453662843932770050031169871255176563657261066718239713691310676,3424308195433190740353443769801935948954084838728320882073289626425961,207958263681390265332800106,224885587978555571204659819,149553565999368174913347941166700075634,208703887253635235611988055089640839799,149555107502112133697378280161702845052,217632033060867796156422789,9902565434223486303343655326378840543877536393,85080733578840224385697539298881215118,10385792179645156549684050672261783,82219369763317445609812387722598224954527704193695,27451998151660969826983,3109858921414632362678088964776,76738991798911685016038167299531282260972196413661281750096561,70273440426261491935421939049315081717488222620505014013969071029183608876983837305739874955718171560,4716002115265566052187183621846574406110939251295648776934532725732087555876615779845728394794867705607232507,419653081298185065394092946738557403871142672052565445246033206271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 294471282018356405953731284201061440256988501340545227509565043845275459082039385012150498348486168285759373004519250839034531417643862476377415934734732528062477815988537200397422614129603050358131151941503233927125353386339238840993295013185302520967045380279256132953248070567399828865356423260375709639507582551316528481471659169336757786509192888570003848224469745437942350563731152400108318381280306752600125906968302014614686171270394960133056021941625874930382557173312911596058662926733102398284061606424817098912040614279947612465024173833355183692717666583972389563659556819169701806775218196584254401432330620109795537505046599875566645417028703190566727262501392913555137798193501074591238922228738855580395857167865214599744875782462560783163497149691526178975013944847373232050817931687695870707099416528706799059736986304005059421770161047757935471296565398336916464275639925313184316964449537375014207901023037289080590234256274323634054822608085333490135868486307478164274909445271141693138097765020314779546171658505043769563064531297515513662490751656797766720678479848707655396751289051686998033646604795773970343203315601488879725178662294142827615996842101934258866437936601264088195324119427123388018513379746913934692768866415916785328998387341805731233331478637297052101500766541202610935420564257070627440860447947334301754758904973622396792427359474212093868674430521289415595866695760537325231428191794617232261292160711270803091952767402278867562918763447066974633790630602720736786954992350582774101500322461997064259727994957709135690192680016270936257435106787328293481584245104549767791015595999313051844731775793419168115028797169203686169377439257185894495303444282419501114876027574332954623514848922067239437305238345609296353172487308830125958183366694484295632105695302740926609146539926105008436658835812422008642039125673610611902105613283041509646534407929882579381266448408551444467746517325131198889019016626409777720258609372256433353112481782901555569477051543553240821273778767648669922035494186221808522300180878392447235122361966820668016277699701090492726558422667068056438145809748325670214443735753330410653226619235183654194506803153533979156127291727608055603539250049369281156118871728601432256950464583491809062872353598847895927611556814533759287599521674305005477808801748898860843247888493944877149831742993278028031250749610579985709729054121321211687146655765935142485763643458640928754240060519077344870158108140233244055107060882643748001712312372513601854766600673451271640112402169114496151873770035411523397322030941428761127522139579999414787788467123488487415242616728562925533230698897413033012654430551351372020783520966291649854456789668115364461648700491167953770843470997738806305364763119195466218077821883280061398172948563431912028461226323700637515549057436918364752920093486831640787860890860408465850885919122338425167763698324601181440705272)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28383014301142335377543304624550659404646383563045867684940851778100796551,5885456406308941520760452741533262053332826121193990790292,168166490389061856323753023863194557592,26861702106004627692745,1904765418791693385962624694808291584184876841528357849963108877336091391056289013,419649867103310531400002102542657732717638139066925446987449769219,1225142812747953741812305681068499315596564,168832402510634559234651625636352793884,11330150738879433189378180031632451859658349855,28383216541882564214693836540146577990527132155706600781427093427549248821,284121477454383237738667320,8578357879741749063337144005389779819658683684276608729842627490831410787090121981111529527713097,37488252056408372059466,760353545392065324103194440234659903916725257173146957,461847149182795861154798927,14006555908850129647673886179607260766988344657,114739208659436687029238566208408393454506793540949,373636918669056395043902129742415908908132475537278013257031174338810380950926,32321794436768246930831,10142403264408420504685349713517972,232513653276274479602428966018375746626669636931560085839314374014793511869951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 64157143902739099974600693986350276034461815986250358343309565508508378042686609307437195353309035963798674220124537171734889648772972716214025078739510260367318010569721455141395374681794206933358089233941960554712186625524968749324072743480319636241419709419327355780311330478092477056250855032591632504262971692256825831545486261768670105305025827802790399220775711738118398986741799371293633470506634048720560475555397373692728206656852591717341636040249822657003518076708225035886479838071251775361266665903060157241926230711025769372396904158081593820714458088396995438250302446396950374240365335747815117089049125967419636459289569084718179491993697595699650268636080115294619242828606936125231507409527772669660661118356618775525567847340410336602071269781511290379802876607772988246983074867927894824841149282923533679275517980963809695160384465726387038869959880774430413439612106209033704633459201231304542374290690456017826549841894164382468795791501678703758616748975254687233453302930573364254601875118868921708806211155679801568710058329142338801779730464287530040978846655316871313148769333434984580420727530396197769835358048910994783220011890208057470087706727759279775750131373467916359306526339546937589574547768949913080228546105292763561950727750286454549266350231491021298321638955868917652522528905298097095014604620199183786250221740470798248461827116237131996058645432545135670388779542236467397927568405240592638867465182560356180913346993515163557178429885660844520464605624624190679100308944205947614974426208729098287873383506467288654502802883333319936200989336981845652874367532195438940975198059000884508011555781344173950551953812067662277790104905683257899327812719964092281355986520969092352159579882065837415191055615966011767015739095098675943234358780639645154051490548094788534177177576486786322736407571096949772959056794935147600450189096934514487181385404269270355846865150818461884148320540628109859960407075463356326668748910329306946820941679295142502678971328292691593846036176835827945527441640701530231729977911387157598402798612508889162874987129286051435100469973742634598177165341778687056905642659391047675440819400005507460236537484052144840031087246574451839323676188064288142821383420023333304870215918691132891880314878750374505769457152314272269130623255852933008852919927188415611818979572348928555339993702504485854542967774593570761091136886557793461683139715163924240276236406850364300250627880517465164497458695688877291273710321442239778483790289450508050830121378292183510535107325859970150484777890359872300980755294845686913235468358199785228508612163621072437481201186116606714880935379577466516010483908645518956994655682667092022241022787225165136355614416284283126679528245896021697441643963830104143513028512762819293583175428106782726273074093937301219051256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302295194155570931714910136838661503456658028198579937033,1128483882054815427291976250097356114758292156196822814,10036424359234089610926498144605149612190080809,1236237474771948237645946701200454775748410263541096248,769323144888352494081401612187169088093859237584248638,193451598099274489729490751,137753666422673856860522377429902136530600011210571,1225160094415779826884457197068861739441997,696982698705854903083654755735878830333774,204719610611981313057817560680578195289,3351078393316220779,2545505776507316276906508066692,144903377384701614801874621962836516741,3783299521304618261330163113862,9367373094930434247426968674151990823086594971015962730376,152372786280127986965729491198640908752042654769037,3464762922563471059824899297467057355391177038838218044358930769649609,3070244840157428127491186433994,35420847241015636303819,418008781993320163228113871637374309697506520606089901164155150325,28383337886329152146541507957436305681947767479568765664808765183555805182,50021464252116518411922273611972764081240777193512892392939519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 643475454662972065925396014566384971455142318980858460834544494967015993665531507319510124246690535121004374674291589906565215824923043442335347125582632612200595043684670810763654507993237309861446742639813501513916116384464575601202288830633355537681531362385860097154079664432795103941217328880274639123328943521988827539347631557325917844381240342243658165198096032307900462676246671326950360580359835576768550401278127561549261201041607838563677965185263218051107057373179188693406245016639768427535970274011135604532512031844581413186640450898403678609138054049767618701589207619068132661021672047396503260495167967618883114910741404258124378391184059967938259767314297283891435346912557912278129527255810090978193611710823475128369336065947508558156430770343981981988941419418168457378873893890423561389939014984709726911516839437081661692328734909625748711610178957864534608771051328058147715287954833725617773511303422816510658418843409048907084810878142702965249892083291316827718711415655339890598515228480485356842718747030691664784551327223201787050147688865950101652358464027580420571723771920030746530873786338240944170868369155707256077990233293226778389029781475828669647356988180339686670397057424397242115925286685726097118026513464188068549324403086258666163380591624819650779501136429859821268403602494143745188753271169051265600296539843162810786501187893131327048278930951418443755429830478239322215295220010922492532265956834794159840206714913186174786816874056928595988335631138852477576703413339937660115714085409687448239571743527673946653736357376616912208066857608550836249527656958044767415196384558491943587544083233896914717355923778312239619592179561803643682645499853606847847233302489865320003704058432939036641406842318464378220585950685623941596113804833202882131296629033696044815976075273670233838134910928470388210024811414046951931697217376570434017362855859047259056336032340761202398280949330894658998047155055441948080071188850408505598112074080325822782104236314915471759466318083012706301651544952815084168505931906690256861699000423054536323223802804009776332131768176668475806438591501462530005529592932744113263324641755021643403993485073796997356403184875537634076924155870939660362861146068442789688341536008717685265213149909276322758639685133623446834054744519362650156561002853825759937566832298983029646254828632102420085884971798110689655611371984566772477137330407771228167906216061805974979892967847843002853491556996638870529994311925839646694738568427359270497569987153665439490871948292524563618626477192062777088958409186017316598303763402333758290704681560561698643242702223144895452371559047214618148528321004642978131795890733412429729321594006663103934370150196736778099144905747786458170837878463206367664054637291675415073351065871541386484232846690908894760369994599524372)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6179740446023989349540759160520440927872345903185292632088,83086161893841705527436692252888703085,422944692695736213357531641623164340973078904383244734410571653541,4316031303732320324158857435616023886352878099536690028970,526859290006386758320173026808596665796537119476818348,150907894869622587603185731867889738111368883315119,13871934742031161713619331778801004199894819274,1904778086202047837241094900857333483461526299908485519644963290166790360824291839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 422216181208758098828610499427161102777535755833658458382156288928140759668208854744901614044224924189030996375383373739247634373452435206449198685478457113016694876266001473208848725266379120419661943481572811122107809181437505343252878184848617332370164574071786237785754536927045613831307728946193104970662525429910938170356673175956216966421760963902492881980410171301121129496793398732510651837616619046226535875995000586996368495075426749043380071765381043646554610942530702588416937474013467536961512288709645990045413523091846232073520855609491679901218600766464653921170516070695223073410707142081004194789894020749752559973240230452089500231620763360051133325509846509537306779648981881048141777980646971613353161368041970911225477846768172010905938616869915941826621959250948692871904882554993658454447906887126020227902431158571425754810031468382564521632214912549383451972068242904645296515293510751176624358824854738234992562610578661954418257453771274101141652994253786851212397359151111928982291878676348631237451038486984495967847196156618559199781739408329863463856656809917250046193020784403283196518703096695812000483199098556255562647992856499669683893169299186298648785788713760237797498560155847338333641804906211545848806375448940691899211307809111118093613540724101347516284663877229721322022256066603506649827166815643908229299997048078195149023714931354315968737346728440032272229456665157013982138374895121605387039964393559090067923968564825421375159252735798535489024969722472638029895658080468139026587389290081716254113752484623282049296352582429600613707875182182985319348952994579356596433363242723227868231394703204378237284391165873832358320407803119688216397680181117962487921718436141248729823295232561614286607160753802873085854513514876525987122742843072143864474178700004058016665357723340185285328370304310383483369893709310666733993253048894278244364790635963089995121986925773166281191501450553425603604652197771641962805425333351327819694889992519451247507473741041080676513743634754351378163865587398253580837887958195733533965545230869491724213398832328414085291017490510033902976911040278197730653619560408884329344872777082940410107166333122506942249273010562812160287450278256112058825215862061897501081951354234364277166506683664615066663660441358125380153335036023626137618254359123259175998820628043348779348401531767586125563982831990970840370263440924303626361233436530304860557442654447138462457092215424561899746656538933624058217861391320099940215129740430354223152394833117937531139965879785071117123699506698530221995704451110201297204865348746441735889946680929569514667610946204752620535288690817276456290641961676251244388892739718467896479146590034959640563470242462367508471831030998230965846682754933020396357728)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6302367041941526731215888882028525186982065662202399695398,3109858921414632362679431143998,3923664548206860621511219514746612298316375035753045795413,6228804268304974343368697190437159824864275813200305627747,37340497948865331536484,80427868161520897701195385231209964138,41524316847220711495532387676102666866988159052968605898080605285934572143,6302295194155214108900704063404688727326952506007480967840,127826522024807124394943647828248058739674336893728015866406223168563631882343522671272631,139579116047406249979484643546706714410000672137912,10259567954076958505603397218032326321330070298,51628402230519513980103676657827746355740970491563237127758709,5836341715001833755850373748319109635658108872254731199354,10750249681329853078750678251404813426775434111,48414844999862775698301851514910029381771642082230891516404635,82219369643528746965374291883344828675942402368432,28383189581939312248786740281349388188307974318382258252798128355292226504,9244731529582644091174249915299982471812005846224264242124,478962957901670937805709749820467560016838953662620621,26505564032122892337483464214824171915905890450312759128148565389611312082,35356928440175168095509360116460720033882840229156278930547667,8010855928152845714602513955424187130780045852781142348736154090471344647249593321210076579374043,95651886637867978912928656749853558324319737863248986319230233127027956178442663090027919974128290476977423109277367090075277328629686346751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 28015480792962685250563189082419974059378439844280302071892701379216834510895399329912818099308389225975326497575088214168845425493695127846454500314389414745781253172099835717808657131993354920950801847060546572469234754599610885372040543399025388405384839152255183008958823614191159765916810454884475773093841521047014540960134884237125250688012709693817919835628967557561523676008477816505240137416762979677579863253912449876879353896325216303545572990415198333146274889010359169647154864646099907266402755531130868608031103950904791254541841782632678944763784819124296232754975510055396661422336076684686982669481452830675465280671092827384314775593554512717982198597562703469712538313717362416016965885865878712693118042157723427473509269549943792289657789446463478098601533453901602660177393717381699184131470568819720343862709411171496796861903629128567864371569254324602615639719919448997551786142458885793159988696517755724446580642055676768612339816866126464352012050082975558433319359231910500437008569108027382159577479338611931767678675621317894575041172498084418958107727714050387299591873861412672475651814046948655981582065279571137414067772595165182314368795904458509424984052714747010800299130233136399774153307312581849115347266145110844251419935052628123549188024536818962525779784488286641466715753997854060768489722684426940401395516232703380524566384773161050876656897130381321191933441282619244409504347056965859629563213588340324896226788546795362000683990404270710870217132458387902888735789915585036041608965488877925577981880497460213686684112529519714490884960337706820927774925952862971722466223010011669014805741837198862978342479744912129110264155455697312077733830222094492762622758677551791340168612356234048387634347373632809857419882964079941385949807122012402917730403192849197444695364459253699216777639615430460820560803321281754473162204910597818064056236732885360209291642356473447446571792654710210768306549934443334092334837126736935874237302275867660785577635975427025648566456508884491548415975509786063948378223717409312530629083682503565602519655636508572205923251043924196849146804541287217875577727429102077615100800663681520972815248701138536334215105679287888146871535319254027133295798455408934372751895409059767406189849239628866502897524529354342047023881329183486965511766097354226570894168223794023031528985602606454838472560814804450919480089567566148029133519896551046513202487517353756914834802515763390983441511970505649102995597709615065411639992104094975532623266225493185791509088099553351806150588156164695197113044791166919527956846797018565920808268930334416259589488491117300616363818342677335127989216810735709804300622751416198151144884171924609957483073338444554974365629167385862904447583787009081060936033814688881882920241240024317227722034956068751525739687739623262695822158163742546333608)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [272038565226472660842095654,232513653047101767689814749496472723890227491915671693670299635740676541130009,3222075678708642552776560762716995213522846308330040978934280139711788,1904751847639267490267345153842845508374593101948721302563619749166273537204036921,51628402317324673067784195410394666463418782172234298904290647,10036544167209379842176495767230158657600890202,48012791720744601043052807152890720387982435535217456233456992,10304702164991035156725125017773409,51628402317324673067784195410394666463418782118191103375844761,1225149457914317579458801043042620798805402,566719677671081579601159215341836541786120799328045410794331571833608532633600809646210293800650490652083,408121692372197294215521261070681122845705034388405946168749893049,1047162826995325428691740371792721608194537823058831898593960679304836200824420895198683080123,38633489328251962683663785353881476935947017880010730842446601975342817292152118846480584107987414233453276440021,38633489294652236834590646317098707685164067974927599424447089769436254669190448135044135159911153549669045118425,316485544301813525151238192744292887021287707880267830766501903371339890194520776077225232325515032209738689489413600,2562387610606838459210378863237125314555941907635406140206056350508823347343839375076820251246656056016593130544037635559,38633489357375479957765878567913664683719985221775453282750443086719937092590934519372243922569153815879384573421,95651886665600090976737146766568641623463387291564438009861778357885006334691911906282883680937187460973678007627162097388947733388441953791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3224707198460053540428910287482718272192418705565237890832922162013527608005511400835396200730254426162693667703013119832027838983993743800812548744271517322520686323076715147416150910239843048681725914873996529038143704957114735003894516891233150290769694321578968978298238175491038332248695242215729144815712526542466085963007391452115538255812859571624140790768594510347322515152943136700498657611922171382044414547133834247897981985606432046431325655238559383885829815788690911844128654332895945035451106077402986950811743920705903283749686065235261656446903569967316617620466855089535872897270431993467992092155154233424271158779106248515924622710653583719996722744245074913735231658064634937470010447691896128203070945697607409998543111349264261536198492016314344503273381689070171177537854635076561921604250260500342500419824502495128200228955975593598322998338070214786279277019281259623056896423626639856597294289573703326812853134843031101956828484059855905832322083537990415683396760553213467383558582132917275196690000705407991046738524506516319236243812806398655723617021475874851899270050816354786556329347721878751352368858040987559858665573163128380267172741153603031508173496170860851846348068606141923764567563308144387768055647961675892836809500574588924912783851273254921496607710528658877609066920831145210577507422624130287885059071587877690770531226134263056985491013899923754937784487376903492077784412626193268499110040505596984978972009191952372668251286300186779853559219558559623343323867043756662389259522094282160892288933480296120726910419231803901913675717882894035998337974049050004276549212984036659372062449507287527955661079540476932685784498042771407290962710789129423993344956809316880804411339751589914539574993121299960775176516345943468386277949032025987530455610131144298527259575674123219171079552634534565652195058222299890900924128373623502686710743367908495882604213877776397775828610639063934631908555767430005183563214086468671700479478012520637906428871631097950743316815193169683483634919167925863716060385845290622734382621199163456286464724831447874389210212217672965488289449510766678725229320078894245096322195736058191821841383961260137795365703907945248535067302981774423622628737886170449169487348855628297589593169901485559367603773962704043201779253370104855885674553545623489492062632729769715513446702474444477651564993724834943117412777680918047746932881168828701051191187391933618775762295436470481628739683378449028754772511762674443378177497968498564690394948032321409997276657250638486017368393988521341500436433778059983352788378040726022824572619573718132174327033022056529926122032621282357399732211263317901301103499961035975256140464087660849981290146175812129637403842463293641547230141387112311132459316030995273492860728)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [418007978524286058919087535328360341238775673842844634763033355935,6302295204751547005344750416307942683522800514150114797323,6302376021407586492283418325468137395824938428251943741369,168166490329629850858817059663557568445,3464741531808504093853708027115913417073232543825255414503250340882415,305895277099881571392825329,742390227875383609672853869350009193570572497703938038,90623807124601935252032965149220144261910299027448,51025874083572922845098811061955472085711272974491050442434559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5992736012064075157769582117373400115369134193445236929324106250131610611687620133689413041746865986936436677823165310931087009874944611210692345158602305468268207452582692530472673631014000200084926622565256871735565276976712097936027756168502971058804342201452235414618706238215050192420649555151270815267477888443419411924650257282778230879228289999663098737127454040424265384827150513104470753128590337337116478286367516982476973318094610997196772099543307348007544444733393714281942247757209280036312685723822884758625933972603832533412658931795345465151998690513067659664925852097431981816639674990030829550043723147443010006215364078436172637305219787929371221554209460851022329475143833533585687676965137371829411668168122007428992765009549554498189652962168084117513945268855217215256616813041680375847352946061216923240049432973227012068172053242833403361379849348068128325864080882596819653530689457466364224154808911153889207536016391131751193651716181450374407724875235695659926720138792811453020686051400450231682826418482968995528049221919786282639275153515662162591308585401117357633794857194078475323034197358382934173126648534699921510899611349808866697339916043538324393879996096294635071608997600896009790980710603037895690028182116255281021713356935480635675148689444230010369410646529831928696904130168271319855651109034524195527595601342815238017014586735371758417161100977066542683518487527272884204570752007322495190564012737622623151486590237994958288957619256264483616371667888524046064897935249901564921665447774390470611740413677268350895646630639882260503835445700281061637200677539585074073165955966299689198700162730748736966847800277670533099283118228779444206370304253071466338247919159686921333305582389111730707050813018301840964831383476100244360482389454714031400038425579575942802941195288781463251259869999157007966859876587902496049171768497964962888206469399890246083512916483714754234102987303165221565233826740057737021483744817410926368137239959070307540553430402745022312302044564528395409359810165307014626377215274312823707159432854017410103197860072901489084426996451038494189766294849909977938594412207765193725276636202192581973661910060854877781459953458684739886845746734257273188533915999700209480824774075875506197080627735392070971260348997793714324929623710838155873637953448961336569034824305347895915148524851052990990378349666250208107667465901082315660263506518674390464180462552781140111906861396374150906481034267988537933496333793854507097116473799728538424710212087876604329934027083519657267660572380010734422227081292784488244362475856437103222303512356608245780703577799678581544626260140167581347683499522901331900220619950660218019442139833843035911130931174154468390474894485734906830988544152)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769323143817775159777755558753047522804434582211668327,139587679539010991618061380283449617961382667725162,10385851542738602978499239236577666,374784418923954293264591236,25962752021863695295038106232695173,379621450422038109479053704,4169562199379942833079845464457,1822460533715320677875035842956,3070233967941727076852239116685,374785747035486605189785999,461828554846755158048352657,691528875508913310793031386910261880498581,10385851542738602906435041685711258,63079919600645620181841024996126413086758209056459001547598241,2525695107773648283055474551202,3783299521305050719057461848484,217629670238307300341066149,1350360075119395787319431281851186222606765,36601583168240442190256,299849025319003227543579059,1306833179064121059883355887641496579353014,79660314508728889415667009290302861160527194925497,24340129601038762897482166049319354,3763492480381246611295070235067,3763488851832612105955277449660,26566410217580742486462,10385792183276066169276841876662721,379621450331966117467990466,165508034357877941549259241934612736454,468285033373239776586210792628156408998344,631635859755516942799583328910709858904521,19554590263066253201861859110431179,383169560621908991149091840032848311675872798493059533,46773717442718462564290217525120051708465567181274,2386996251363792715008245803483,3050424501787622185336264337885,2505877187107096842091067484639,36601582976923270949346,37488252021223999973863,249914985735011543939480790806956747241,46773717399171625735843722117222749611707318446573,2515714207646557479394593352175,51227280879304422526163866304522252110886797261282081969318387,275668145167014355499395572,270825949751560991858010614,35420883269812655270392,290175846847588086878775801,2003751407858846420722367051300829188860412,307094019776269566512966142,4951337171594884138713960710742654992047548927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 37177203065325313370880552830379532550624352335189091780240963827519530142000744145891744055551947183535555338033091773122254966413451740937652321877446202771302651583836830939439435289330134999691339422877439787224929138611591395660729179912057194069722627236727526977889630712827317173432099278147765556698314572137499874520212348765504459941467366378730807509222400315969531959297552707164499473286496689206661404743122583865070076009385522127896857390276773851462242584420285475092059382951996970901930370276386240952875541427754539245937870464420828344230789480461372873050688834040815644512245350661177410388223418842699283297379083574034312247992926140556714551532397541057622046154168061038749734071077899689433788028739693931680172568707111305184560043793313374986395962895650816220460647987297898861959272887847663364062717556006983313014833769919238662342439517066942507619569206633304246293590235749169537105408333417929276089555747292207557844789321774402448657930235263728818010415832213270132390311311463197383506849786840662164783113371894063061962623382702205013103964990123425710822342902863269559508267215947865141161907214908740313244412732191561100858126452496926615348486294656826947225704388244703671673471539401663758187323488676939493088246584055368927426178924586479595050916191326754947602834721265614610188469411747954235873786990812194886234720699232999778821528214662794533484697086980866096834035684654988001266439623857957979659445650939351907402341026327860636514052965048092103707507437655559046962584341684274750848146680209323485735026433199270484053134051127766349103755935765681355895033049905846595173142882538603558152416717092346021053355713878839822572243769723714697290492286597099666898634049628033101402038314933600810763440892053828586942460289051854516453612478096173949906043144047962826644041495904397354973402917955334862883520276840589297655876438714923566394063119691735610990991750623093775014253388265871050934072919536537109022311872582209819607564503030161477501857706311631045447984340663328644511948604395326897221338769048462609161190528254655097193889779325069360510183173806330479150710296721901649905796815353711013580105829583928579136803941514720564076758314524048391659378361997634093235740337902368265890031812231294156533805344927797290707032808992523599772397580414337842802497816469256875018202063086223888041337639737902695108173793411638055616426932050876507496391056274145981504852719427955844505744780067715901306062952875511739056753556303088530949538163169334551576324368051448507338129364283899877219507181578697147538219153106057754019290560704662988099040220697382564825452673503502939212659290542554394974078150709569982589672099115866258269738962525225071500664214649137625704882121973202715424540794323838018779852949758334730909345236395901449466461540789358914261974451267828892474307587635065500007595970023352275093486508190687425979964519003147113339644513264128138153898661947513381600752744894227963597316164000)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [150905753736710110525935949619459159074076887296525,116070898748993955215157775,308310915688318925056420369,291385954105731089848117780,10385831735698269488255826411170325,2832519253416520878227651766807,30993898929631296775510596485261849,10304583255039596262148463978654234,84416119580945347859700568580132842012,10304583255038858356308338455128609,3070240004454149668969386912290,85080734143406172115689785660422924837,46773717464511158394721261399979636542615818283566,85078462147038648756967722251363068465,25962752060549764262578407898851890,66505283028040727906855855776673368771733427726900,3050356800613450073411470666294,3050424501049698372592063326776,25151445730569651220407800007076409,10304702097283367658654854294579770,1693330138695022187753662765638481763609157,66504034169972064027454395122262738539456351906374,3842681952546502449131768654407,2377124170352591945164294859336,10304702164991035156725125017741897,3723878398533368230394339830346,3763492480380958365525756193355,85080895838114635599865763428180503117,66504034169972064027454395122262738539460646873678,3050387024349290323488914844239,84415795191143498737903122121601788496,459410260377623521054337618,980116906820636539443893230179802162276947,28558900526089675518206931089730261,7133802972878187222,46933978244664159948808740370859866477810907002417420135399613865069325095,1875126258805472231935735828866985828820107108918095820783516857559334562305026893,2495904748870627799805664832338,230932430686051698616445793,10385792179645451697589230561962851,24015492190628864643013307981310821,6302196419663181327819171388227137987275432452837675510778,79660314508728224639409840003153045865419044465659,9367181513622438651275558898222671768553769637758918077439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18399399472907500571354394698358298510301584856365444017040399275114451202014552569105807597084186005874142579706795257532503837269492649373223991416433842767258068402717280110382661520452874629943623131471862325891477700203935112211030834299820076241497210456358065203655655631950497777708933939659324689268854431041706602459157120765112043266860431525888427978296011528713863728547869239715079081914420311280230499371291155491271083413884039776198436632049469140115439302049536151109870990123130826137888643549661305317817574039434850954014145947795944619167458147528162369340433952895848538112800471392698404264132868874757517130113036416483026181111122477846277428867864170389737818822872732777069351148285619110008980434105235062516073816833945841209157709023696013689845415729457491705267166716438473036491890601603614203105930201833284278362837713145664341208078717155790624647143104918631764621800923609167659371534671225750271928549077695122263434456356064738420253050564809164419866990904649238406270783045823888339954068460332289068787763278374681309035459012639755676890564516138051748521330279000931186235626957633940226364358364978292399503148256082540250089469339817538001218430349784628399489229389146556724497210341690482654986732920406459469319622721458092482237289381747313726939247622299548125856063112533036182020352403696651970012374341589286734837581384573332123011201258992780378625241149918785809069003014167263971534192343061911514212163820640693105721578669548067140739089477043998370872971111221509719420193958246390284896319170510842674055192240124528807819155586802096175205557108674561681952321278550542811279262132234229285080470705210549627200710158328184165447707043725554891509078493895488982137842037745580973100669183497243850653689165724445162464486839874682370649991665809005627285314246090999716092424719088008071861950558335420516850098728229142002096436067002895751589582481784881429010011235921569980762613267844364886540870316955544574554292926749370369029862015698218954019660883387799069249604448088438926933467753127228901921726278986731625526209179462131316462723597240160403838739112245920538203081614334742772900881919337336625442959130159627388539568992523563319873588339855838530099638522512326020344252348944459013181269048988318696787121674491432006688882663039483343951490512596007501968077555388744247251806809338878797688767920139425063858185087730636646576027849457894882810172658749826741475232112509692274426702279422553781838613053841314651225035237982196592186953607060074144867150354466920801389342706197343091209453946755189476868778329875999544757658812790702894204389919976734003747978270245755795514452944840773492909023561589977409619612340775221567596707929101867995320151495826778482960433074646420361394704909586614081756343321574006171493565767216841746450610662430508281700327786020649198392439297867401205434541033349)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2525699946428766116524559084819,769311085983241378845416660919024009824535072807464213,305892768649057669907098902,10304583293725960377582953639685401,23285474029140240649479316111666461,38872738509964866210939220399301497784383276127230622869561764325598833954,3070244840157428127488770420003,1377607923699807780424134752058422789549350,3050406367162404153156858850599,383170292933779820497694561782765244086701916571970875,164842770837517407081419189720703708491,769311085983241378845416660919024009734463080260054387,3050406367162458202950262369653,3723878398533872686337485450622,3070237586159788581946303753599,10004861306917527871137865812172020768742351596696920862088,849415240650838179300410996046792847666569,3109815400085126236027799547275,5665004554150949560382062998884515370742197670,305892768648932306254179751,1677068371670753600593999074021525149101491,45749042318667342392757,165508034338052766885824985508929744311,93912765682392878621272453482573446084074071272888,3783299521305122741461758979514,57163700362944308665308934644844146107,6958409651411666364828966879777493978506735036,605577015524956008267683127116318517067275131454998381512012017087,473917517606792294112374208,25070177490018751505058565048184257,93912765421049374523684181445522817486069762502083,34954727954673333042290662342946134701690859900686854682521029,2545510614571669655169336126921,51629113491057069531199489884363554220779799474546373167033832,127827493566777091478270369447488054865733498704716351408031720583057565632181526216977919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9519097264836257597952691723508536386669269179851627530412287243036865299975932643557204319386465464656883103347581610617261516543215953171963138848846423159758990568683299093277021036693028882186245400534169585892543018680864512587211761391288276097203717791008518074325546935490890766576073953022662312360159413794499443819374950741695522857566686362435061900172859009329077226283917494669301740314714051882549255205139807747503455222188790574134556565393428426350126932118390147843326665480250129414479261426666338346163642015400756540301644182455872312084015393482809678627707513906417445079812624616427260566672127515243920153728346374943551370618936381768846234915526471207537181970353109776165341702512983102611233777666344876525972507434828108126459699320899579988593533859060987548892747147444724166497986191656497300876894057877731135483388584480858796400144137227353159955225488327791522480688042154378357368168833005557680587431157274832362788018266830934661294995741782749396512616957949938817041909612815423832080886990223628874349592945189359313910506967890384062564002821988855498069625274568267897595408147711093612221299255680240075320698132323160149984024151448572784793244964083107985645300674939076666639173380089926025987175472450268735996974897209458334711167423486170666878607648249442356635957766353096165258974992605618715712262031334795744178480399481961985633028405400814855089371398646103712161365684965061565995339998348760403409280390547781379334269996327584371990788328335599376604738661114669937168134601916116783027636580948660862837358291969578393362972659968117926591215037881157655871077092670462137637197668491018417802412775024176463198218194585468855671605203199807260715242167761112584524544456239928114410114365974523565103825502807029035501578825421950904375056455840498288569505143251603933573357466861958453495783436338431319029469482501015078384541923342770440571636768366730678229643400497602479080958699873363540233854711943794838628413884521376413800195612453419335128287879671181437292580615180593189732883831218906703060783220038105610254816669095345355651426318990124145102422764376655382427772431414189238823716819152318134063774572469872333071555177604816477431017497844018603792990915353635531701137880711752919756969208863134430161491902812507895318167524017211675177596907234031400231170675711444486060516168655833650805606919189243505135285700691559305168993492258477905591764542744359950885881042554276810374125919187636510788390431353401920923198725453936061892183811292063422411274872161557688954999983693964640194621054098490829554182649359821257736430292914350691875063013353833774765393727766904151787676017384464656631773790053623081097085219107204208136305076167461157627246118857668802425185905865317840545363099525226999298432591369432699654243821556566078783014305830316528420247984973619948652303138739591099422434928011365)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20609434030870870231162312473849390,3723878398533530359980925169232,849401951535025349113248419160731846651476,89162350121429201720390105244321655273663409040984,1109328481019049873395005075033,28042221911050895470171,849412585440368900802466848523251121008220,849412584791272351811988817320238276292189,3892272080959114297225393614430,3971500243473378634818937564767,4011114324730510803615709539936,4040824896299801541337764736610,3921982652528405034947448811107,3971500254099820245943413780068,3852658010328423739553097854565,3892272091585555908349869829734,4050728405987642972412481515111,3931886162216246466022165589608,57003961251525622779676901533168115363553296461417,14317927847324903908303065758710702508100234858,117292464925288271272839993879268486031638643551851,10225277227665946044080553315873211386386178031136381546092,33102437573460959558703639044173422,18243686587591431418082624043614464056018284143,849415244220879029128342661379044401098352,6958518574338899044077030019715581786227617395,57004273505514545174261193270982691789405004443252,466977911762006476343781212309861290228713744289115765,103688871290144790111308341024348057206,6958529480653631002711385894857718239036911224,849415245194553544443146553105021904563833,3921982655036946051787224133242,3825492040294549252986834525848096832944912040492215250556,6958387894610103106052276052816319484069555837,6958513139126598181903083223097701277492260478,516750703673368200668154246371990939498002730775168448997353467519,3825492039561880499453583271607204570624048721773595930240,268409573870058940658462338,35420342837857370812036,56377825827973983317642,1198462580961709028253224447629,6958387899927501728364678680454292187407134351,1388477019642038119039463061381837851864721,696978715322273227601225777172449145663123,25962752096824622490822376517250709,1339504275433248187755983082299645550800534,32765309057824266595992,2466271568626570575576516308633,270822407724497255390916251,1257883702847407272653900197532,85080896194647411690709293932947189405,1822460534305670535827316453022,11463960651930518449503465798235466847451229855,62272674686109097364158637865560809889468748076205663961886374,2416724952245188803124070231720,20528116209853075366607468998045354,92813650838732131341028374126987232377660314103470,164838876357348118569212461900054277807,849415240650838179300853717904561876905648,6958082979010113049344193028743013924255968967,7552605004030282059811275967980694841113273039026011713237,1682441102953482770619957652218176937111261,705952793153729692020623825188685745025906668609402635292502077153,3070215825937757376390993784547,26861594019615182008037,26861197702846362595047,19148892559434359068941996992376552,57004139657507816655052160169666143766305436741357,45939749326537067706881581883527125617629666189423958963029536263687581443,384511971850488706491253910746785529464138970255637074949335028865821741592369,36562254561027634959629447583598766808416051209476771787517764,308310915688428876219199310,115655493055342935824228219728329322322,11374665093064539841305617222425989430561877856,31436620943808122171234,302264663042668083249229667,769311085983241378845416076606489321034657042145357670,112906711155224912099422375519158583611733046341570,6302385009279421833554639444181530131987020368139030245319,1328619227943653189252346326621154337238984,6958513147100018797669975799020999585036447699,5709671416650001301315939864410575332089278420,696981374102753636903678039636835883298774,165508034338052759654557145047929597912,90989450219105611668418170602738304879617486237664,103686598897603809198485245472714928098,256724424795379459069514120616425782507464395995535774916028870632,1355799941747187495303391852679782917353449,75109576449606548914319585899661537259,10705337793592165346082502062306488743938535412,92085308751011897710969123407034458572164642942974,682503002821578168299535066146546954381773027653398527]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14789958334214733759899318737365201760283246686119153625792899829219397699895693094635957988274691381703820008686722023959791343051819087699373547709589100159517607291345317028188035251108302013795026562010603598307937035384521583810941332654434948195458073976081410009717471204767333773257170182992910164408475024228963651860024623057374128423162452618060271447731201843231371888801638582146383533138745919558406898564450785622829395857098556887294073688979235166720947489179622878952867073090318090573630713505976173751438411041638866598164210336187650308729769438462758933292668498650577981128958499849789650992134040786710362421012427628166352738434480481495510666003238969840297078787740088461621403455361288259295687725269852220690167790827374822437766154533358478688447893667633955671871571625965324118365873260443500956833592670097041135489189857128438067690447017379472473834540302658356902531623078415148821949638936461429960782235915082797655285082033461544738282442820719318811744373030547746218856337780332405436006036259004711838991527498862207991353286514386345676625113799337866021002068601664495256491942396366124160588053070867980736446847865524912486804720442881193690038893346108182453060977122798561859204981261191119044829935298809699739664442902428873006575938539211723117186330315583685769831186965620565645032834066050597168044409262133786101575127844677408935364626972839236896834559333634527301045595615952705769681364369570816965525752625905822871388865071843346401775155993311642500914672740219535032233405219182215833333167502279234242091271294241561361283534041976004128749744546876618846566952483242470099846990607070703695429572585701266314413928302559461749433227590972212381860072517378090276692984968317755007959214486396566499714261175756479007641635288634176074416689451709198167880280018943506146943443189464526876519786123990100069270864823935388758602886101935937425188610438303311702154862876271185352691707217060173896097269254934798882750432766312587695825321856814484516773854500647619707914729954293494897668355464247676027786943655709369174485520385079130368481173191640108430226322596518667557939852562097780976813331847342277185442170075810947747793434233946245912048981836622093165325681125349978911965417263947916237541391545875089523768606822905078010686876667700075870561677565058395685453390299634538753287115061134240935603447267895231061566192950896583963661766907743671109511158005161923335075478417367690928895344921631304006667319680077799958736926084608527698726847367144744533258813695038402234589187070024681045525457330148230539072820776831054584214117851565219805081166264300228712889394923566560200582840242324983072561872676125376511677471692301564763304697121135894895269088402282256845532219938828520338200134461635808254251599992715940438416755780718528482893662499548668801051223166810003108239595880820364363696208381102761509354807658908487601403679760633474530758531898419661042612790780377064327031104891662385663121069475619906389271773291303916674623561488043589666030751972040461641202397935204348672500152672923715369370376235000417026846039287838411896535306663085959653486982170861939062086559481853945756)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6958409683981727960515708263115870955171360811,718420867060638779946045486679234976825788750776512632,374784271350003903954628853,20852842771282268052897047068258554,85080734054256347578266549797810123039,310731571484798367644398064,6302385006356239913365812748140812971482309256033961128438,33102437573462435370328911288087031,696981374102753636903678039636835883823608,4960886911180758387780826252750279321341454078734091549087745460875772,11463868065882888730773602871004490610867319293,2270569987466479950820370139234719212122623]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 332577134611511822646503561949841752571522701629384547548990191260319143521476931520339512107701681584053056041328813285490524665002329650599810125370164016438055038899943386638880903247288521970554493765655324993754678761288649073220447122608800784339112137968110022180933682044861554959796091737651144426053831232351249573452808521618559605111262376302217516081746282744988803967516425708976249557548979171733264925540065152654558095360675031603644739009410702375185995770779382285230025652380512935775155858338395720642537059098319079440365242905271577246098568602177197600839340027947580227861431125043158333446334985272719406628354214102452522617315919792085814879613729440130980985041753050766091600298502524780828086119100256641092136848960747287002719863807598101488686522642746192377537731839547633253444490386347844892583907182332156148449072601496117121719672552441569304067538191005743576125529702592772760703392317584770177499747746947877142484340102588665094461910926311033151244657669289258164975593586713194317482472326951724549495075599457439064746190135164233410312188922306613811815638201248733853619792773160352529611179604908899463877692220943895938498348411154467873051866793378733949209981855596654907732703408242433062191458321886275516974276041674487639418917517314749612739386763576861870033432000125693439182985853103060017465828186215794966507227682520374163703590315073106794192200219485228729601831303189418986822587881148354122723760527042906420407839583847523934974535133798745976457971416022246992463509370101600988544478332938634003472011775671782603206355341653717978997956894028342124277196473002623722431805242812268847057761488809748281141269196386694353127541532708107205803232413941765032760269692263565674965527694431241181782921497735577563572339316294277838324146144003723995048140794308505190862661499797898607187868971746535806006384550700501086374155174189268794978465789433599427745442877950217312192158758765167533916452760453386633253168800700568453062683650518456048023153900381455550096941414290009351048350898079463161384170534794269728648992432270367349453246942604304416299919136440509997424983771176836364827099132278066509415721579537969497657322109794837668416685465103704211715737056738610834798305933035287630390216500194502827634774279621829877862056312762334450684552584567812310564283052465141765283863166359231320984199170812553758927557419464196932309172680443702043250778088933398946162753391325738146205878558291976412285421726661434751986297133332191239531014916826130299551889888446228376036034645607459006185706451185490536115254684633040683443745387834815538776639875357590130847950708874136839944044923324083078746207605932084455026522738994607411429929420393731796082404636201094432917282934696703373053472933149337597987962101734224792168173761869230443726204)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1747731447442142249252695153014073373897219,229721881895335532666106373,85080734133499023252970383310095790701,304685907621590061551497848,11107099728096193977638980459322796204721320570,57003113632634665070931797894431308158564154159739,1034583358044182888875039205315205368001148,10385831793732464303987615941833343,10437957562169438989406604781273898157064729217,1355801935913749249982271224376230893466243,92813472291194469183852300611928913433504902951588,506846741791300812164311140223227387155648060878622560168144220847,46773717399143044494347480686372710446607534797488,5783165281515353637032950286742732829129734863105648499686502159299249,696981372966463282975253967034955984941747,11329769582750667774235263682735889209768424123,28382569432400834413622323948869853760949752845491960474976945080460260035,3825492040294727658948422933062794178035787890929659228893,93912185841239645342130711890914216777734662533854,30992789678531565876379096182633184,252571494337902819915676777259990659810,37487135018548069380838,217629671319180007539880679,304675872664741814146577128,4107678717906170602,275658109363592732242490091,6228732401883445126172124788204891056224771529825433039621,1742410557998518374912461062936697620443912,1383023194659788882203642321877472010711821,103688871290148416888767184911872176910,22716853391916786698027702912463639,210376115320593132181926680,3763492480381156550302202999583,31338430794094410944875973737767286659651998662396132132270884,466979008825040026677786605558324281185314102087398192,31338430776132920929645432343470110325260722806888205671150395,760353545391607943386491552695617968427106988175799104,80426732188102589219900705862163673922,16530282385046878008174,2248670961509706490331322045985120718828451,8118151897422556466209214765852630660563284915,6302328118864278316334263022206163817970510065879900632063]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 35646006208062508920155123020438976149465655290961804472995548735952631042855324935990333193748028583098327513325927296280547332024254971452073418891754856894860414691750747557899335173247413778973109128095602204535888845472271977923951974635770899703592591056970024973426477751998189228011784384564169325815415509465652004856833262134438682611660220315192169148368184163494607660823568319329624000548526658178774433837493368738119174385946805417406229476074847057780590983354514644952289585621996245609906904967071798765016891718657249418483195875546152948082705391404648985453480130204670418830837108043834811341900219761366083009698652122463678222403110143241858786988174244840135196887190231881128301340980573103720232188089938747159710716424599889787975969915040220099322017803337672799192632686617944860153757660122544057796244225606239226089485918983127821499186447462923879721037803791617109575025478202657437446669200221759098273641590390578192929366013243634163924050888302677242060866561882682996539707842851060197491813822579459479160665649838101860692753998416417717009300456166323150595838986472432316760191715339610679895358329495258118729645482226524956253509677210236652785899371674990576956560186283763733682958093620450071977019625933370725367412850731140679718265721498925850622307476101707029594917945127710965665140888102467552672364038596638830319433244178440284515495865109660714984361338412348333395319528325325884819555143971657586493191170454219825224871624447557714808221992642121524047252401782336511772850298304016905867491169872117152670699901511583185790387319184389120023433261079456316496003853878382666691030842912456570564625757078671564854121339705645241431355518127671318490382312207205690986197602439560050326091410642070869303804630545547157909330061345578032891503078097140481461721654249848794207245135645804869932334850625765246711356762912800614419026732056749210132802528520755732299224353926726205971832739178622944736947686697914728848442424966394968958583495001929167746793128847640143336890857324801840694657309811826008790418934070343812912409418944505901290940458565919528443036844203105944132660151967567137571660956794311232335485426607316463338493505707301884989832646959137662157317693785710280630588527480675964302796387179668345502192557035938832599388555004741809224636611772942769107204932328739928918667028347783646901943260030000705639324624117762906525857838027745678220397940077937837336912166523545016578597509773704976973491114515104746993167001528631307737199058548257256147722846577360021447873587229567903993062064433015814480525707706451260478805800630714722607838065562329078222334988885490757274569702742536185738650232496783929675981092310419206276719054973735800500761589911375358782144765608856883564849529838045759814459128347355464042166056138821096484262758930303786589240473255889403316331838957566977666318052945198240396537415748246291728955644750435076804281679200712898131211552244097503369177168535990453872)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [66505283158709156479977639445857015879517891900452,18986029086860712861601491963491420,2515714210007740720829415961694,11463960631327484514837269768226457413105890407,11463960655253588438965755480494984498152092776,11463960647278220464256260243072142136470025321,11463960651265904451611007861783563317311059050,11463960622686691226035664908465366487593268332,305891440447448977056445549,374784861591768865961194606,301054999191141123334386799,2931578636846685117654940922992,160191284693422927431077164956466951281,1257893373811242338514801833074,1257898213499882221279385465971,2971207226689175993126226375796,165502922576560973547777325766571603061,10385802025136883935279261779670134,8438482729259723576646547417543799,9817855003816565987181850761933944,10304702149267915897954249730962553,10385831768339709429784969992778876,59819560017913151027570184429605434493,849396633568376725564307410851741938365566,10304583290099183026836451752195199,10142413171556249846133802480874624,10385851542738455350496855082742914,10142413177600879592720896381072515,8276074915343749669611879468184708,849427874401857763387448199624133571720325,9817716331555491848114816317961351,85080409535653122159773757137777603720,85080895838114635157125884663571362953,8118320681469101571987377024493221618966738058,206705258046713362281417404018794935435,71786750255154611560057517348058444940,83086648671663730686843616574586762381,137754380133644461339352569591962416345732710380687,705952793153729692020623814299650003536018021678129488293490013328,153551436710386915750327475,11463628500450274033031107136703857525418505397,2466261898843615266239899645111,6302379012005311913315274790269035468906650351467922076857,1257898211580556124493024375995,1372183347169617092087402670821746313835709,849412584791103975041684476948250951464127,57004273538210231855315483281895929921786895086785,691536855745240747478556471756207105455299,57004228925802219595915357779945277465078909842629,466979008557392943422764766204135877697521478212465863,26861702297321798939902,93912007195712624482497358350769693327672761791743,11107099728096437515107028993613516559631660290,290169057346855454622659843,2314088926490742299400964693278601797711108,206050948493418188057363598731558302982,204719610711093887453103321138712589576,57003604401506774526936707316375065249389517944074,204721720537254611423800292325132121356,290165219415158657712534852,297428074212398826846369124,2047303561842684755108614097231221586867579,2525669720921750189604904678834,29856974723800044444341829394281908,270826245295851111630812611,1267801731894731082500184094150,307094018911444295491433928,1383059081544055102851360204448375550293457,3033354403721864607727072621008618496107247316356136470186809401161170,93912810022539771584930453636627508668686977086958,93910044697468046563250810715077737958410487215599,3090632905206908925388778317825366647477177030189652452136731875593174206868764146,51629137996011540620761117389741763128668580815675197246813690,44597189990599187138464092245020998768127212815649751442699775]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2501344083433983626345050059772503579235893423212725533539789916428455421208459783150492676278200975080912827282119742037561279214679137187863345072105745430923736673024767673601406241667956739993264729302468924444552060781294840339701062550378715438925937420148515432878346936481304063719275671820956346337914959416148155039794979071419408642836530160356123237840043020152822583611155334315752173273410999945541565174383952977481984686270336621443339067940488475575348962632913749331564151559209343963149166615058214201668642224055983237271283869612097081807352284274509999265116029781686258862069847728296594386111522894956544810722711366190617013795146670023576400579884197759082161538071601334666636397398688035783884226204436398810381767539902933648584041609616456386201514892960881619821532348462078520308502997125522333228196382423096632321818100467744571828533118575169766849091429584947995999210173709318007066284608675400885478551940988175905370800285728030834463746892541375132010886564859483344705020907687292788670625121467858650959011584282443766403702650980560809061777743573323040236905418664887396606473205485744732370419484078678826028673411529820425888335482641029000862191131475866631241017423370720918701812728812718312478127613469277659958289728613362346324321514877817748301648715273297179377912340292999380825665115027889530872835090766658108280891718179563807014276769090011482368633111596762668371945972199992978006948392981209357912554223693509919721503580320767952789933656391031564446709436298991342527243264911798353540925524066547175308707674323244110302290501364513145125901115607270523629375035907678933706164346151110956773482355975293088285712670319272617908409869664432916699154031128728390363799683795082913288821938398423682583608543884390507089255141490633549640155806790813256468832937626848774616089859105265431634423134847888355325061203219110803771551979835428271199017799055534649383378122985505404831278091858819395126043707521553372395935958114057718906575784079550199427167551883170071129551383247508612314201016559984382532491079385181269309803110595732533247042570309072197729281080301745081242414960889838573697879292127701709914646417725241371516188829083144395109723460474510855192839454270538740914548792949451976151639740014905786645969616689941234491535519652900008074942300149797512199401971363346364835782470330776571722577884995147223726404247953076473723565501887958644567998640935470214716863920831655656987260177721459399635529084225025756678540454277473846191768115012033895071462851449324288618785223379467897512487983465736364909779473852813284415677907762458269602670394670064042234763812923276351105496416373349572240223389216279828735774165165535866011045585549591364348058266851177282896897546086717302924540508920056522161920773429433663148031694948292413322705931273129389732366590098870792079743665668608191550801275255483229823548399091753508335576291164373779051321677107591987148060964838104011493320010175977679724249694453216629013356037031278725157622581441089994423640379549736640915401877155786618876467980591232076509236207452856121268621293374609959973869215285980517091555257344095321735629637085)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [286548627387671304760997452,6958447802918307437370203529830940570389001984,11463628500450274082552348915960545962347083521,5709682299703567594707484724424709748025767802,92816594896436516526671330906795743299713490630533,11463955178168820491020249938202311664862115718,57003961251525622779657093283613729664525735769994,6302364036728517360604380795964612644486447062198694852582,6302196417836304281158866054167878950043276372376357320696,51629113308451937343401489881856713213314601732516028533848062,65774532203921449112705654476670445917962886854655]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18388331502269373414856406450314800540964777472596379736403013424133673778774764053928538734192262995045891354535281874663231697477682372473591227031708079891957222828639069657232281342910949878540669328871959017677006961505987197111116020005368417889828456318076635700764631382500137731020869993642570725290321691930323605879371691715828901265153047682616661628733748715839231239019713573813427080264921612476471904774127032535046934301656643516668895035996213625742804271975683237797901623635138312260804349807116291097739512776058216822974765305193071810737612407456930445475365343540766335159813578919860975070168215849580559937191749853879568438786899593437389615804042646885442975058498993092514606213968433382123318889340855183556078165131132176644516964930018441719063117967330421468406105070643568850256272853042446279433907970069833309046779619662346823560612464681473877917216447610541200903426565058323832919265381870069996718968134535922848158088262746859521670541204698244492945206383972682500452245919152484190707675063745031393531627367741268529552868423780707197124666109751229349192867447607291030294881660513908417479933256171667763674642722790573744960628958631105813328489158779683762007941830233263706356195348808416037957451048631873620780470890493681251837959213766677434569574965168721382542484079496132964542892072932019757242205767654250769715923871084004059101445048549731426065736134616871002654565667527679661923992045628200944865666757879567206620562369423988367687862990419899106520265162349932661513670727511542511483739607720446266140205467303737518544365956585328645490805260647133664395971823947628547737918094435601454199574715849646460115136910301012180628414914879417101947049229300997415031619749566981762345739150867824252143354851551212552826434413048110354195069674245279713307099572591694643022487789646465895175435647907596699934856702226902745110532846940023516476488883246676663560815285181171410599150442595340319200282624481060379752885237161492078656284925976482948532014609610460191456602422699423250040340596341475208546006341765267170534185737568358167361189558861688232981782809796706186927059043923256320850648703147037819120507250277259715903301715644353168544344727191243629120253417865737781826598219797576297787871689808431495951013492968181568881114877053373884645936334396319576977765761759924157061137658381115817884493387236585818708678826279775551164761549673696975970998263989538903659452388281798329738760707412855321845596802074416645510453839595815893290785377710771194005795539956375189604583033001839623461199573400794996078519612049519216465686867417113009889332100688552699458484658642846865496781420465992637442070901273924199142469265957701750261740553739016251626723765221812549673143316353886540491492841027080953784)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [26861702259938403596312,466979008557175154067710004073951167973487389565990948,80427868191265308566957683848541911079,1399368713433871347967816029648392245098683,3723878398533872721526152509629,991005940533518937130971846635889931466943,220045751566575029627959488,336095397918854265183123650,51629064442199832732978031789850685915747205748540829682514119,1822459324789465032247671535817,2416730996874286876269943765194,29856974723800339592255804840261835,3783299521305122776650426038477,24339961177118580614634365438310606,168166571508796749435181719154603210959,212794558696989131641501904,51629138007972105002150611343470282205393914696529394191448273,11240925941465729021900144321617832614898317527,4129919095638926508367939778807,19554233678300153738670968645368059,299517989437590961925050381062161449631256132574793381087892355325,46773717306586240691852218624334817233959721515263,20608780311478317872146618094598403,18421635229617928817938947511187146009670990088,760318463999975261057011820974889131447208375063820559,628645820816498926459479030371256463540010294772997507065041402138,5567528504756044624751948131690926236850266519215637594627854564079911,200059199197423565285722829818145585453,1372138146602335848981087184647237533579567,5885321701892872407453063513795132638320778753247891568967,1012799967133824904099755497934809813891408,37192959791947214535099,51629138007989643110974339052325607822817173153998795386534375,37191879022579613088233,6228780301870106822028100164347688587352172504986422229486,849428538204836615002948292415653699009007,1176418211908261102195427034348731372846552050330450417,2378973816926053853089195589908491153787175227724183802708917713036904497689082367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2361173212122335849340941817942997923033829189854162530670848337557168191272255711448012789974129469813485547764015310662985743490407602615245695737520141485835606986733035671194741292465642371664954481030598938647429082406355795533053750845822378184103029882203656101133271408450407226538587279533101495177303284639044085275713814528500530588670630919869083949236302081580854582018084130954139078795700718239403004299452447595684090782095491788230496948298577316380355190072568279602840582529891276387617163167822939365844441560479572150476842005434624350441498351298781472540394533133494695443948441141911777073234998266160402723922153798942446092853650532075505333836990391104698568573542537136008945679984546840356215323140973657322404434617381625890753030168552966552950467719198531605128846469416311169922717304661203394779010740205067298280973055767131138261413004643754412496587854348626060986479224644071587185651926208306535776200527636486979519281000028305641655499923479297635928548697098310627522236217631756924567061208506427195411228417969935601408757884369818225545344149216994190385284007539951143563451632905195674826687108356980913294078706707394240434933721005315600030684645971373812741999728678217033262442124326325414960763464673163674034722220013424995302000071885489936147700201800013593871717378938021217027629189575060859992758774722067107763900116251854137923950037785830049617403021410780092243293337513483344793068593840120431089002422273132487593591168450482863875746996970582491805612778409362006145855342508588189722644610066021015470266098504478702006921408637638273378494050341060923489075119228072535982518015253954909620430571679078401137044082400598478891822084787977208709516384133325254637129943535847855168431405612961078012255259276001261753455862905938394236444181986169593606590994671478257033245793214464046729527380547833315437708597767504670328303892154289515213923885783405363716184566960194033070392800526043858796435521444165823568140427487353726503475450385435796966138416976597237220430502667484462171290718549615393516269976519840578580819271058253141893067123114428622130060729410887637406793856202494701103860536950479141104904078286998861066434402870177395369201408253015686867121673234383602902881904393551277200254615466461045609116515910886929507225367269112038374369401583480467721281568051582605803502421110070384891936855143750658509123146671588582977304526333744277539254959252946141687442734730610597869382961520119968404769701238128494784495769768778188292230859879927468844460362731020400369514013335540968105749215551428021024841036864943074775400113177541310638573825405520955171333341176169170134415405639265420410221335875095322155827491608134776683531118936263915598943341989375415056163730137059500934580252970353260519252334941281304393661372055905801873086203208680604530962651333410908102613049819922185912543876061092451966396980343378348525933235902505466602814232069528217259285022989349915038515987901)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696941492232277951451603720975364631345789,277149067753019218712570960580185471616,301058836564314606005336709,17039446328262478748656704012184616183400807047,93912185601674212727343837724894650314228520336227,6302376009349751958496504460876473339850435598364674243580,2265088258838722418995984465540638961449983]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 49700892028205976882698561988522047248727376760741698213473756207496060323213543579808337490308234131067372580861303157478810316880171366172994174721882737434762636480325252798970134550555587370152587815292166791211921553024693691005203345698547074166582469059923799237104159732374360934313913496841180925216120334703018584820807193914087712042569808660665478865874565130260846673910473876419106250908569606794948873016378968975154043699834277468137850819986535933418910512994476767850080733147280737296419938451892937880475239804265177191911083514658814755326063952947607900096071078955817749440685399524813534018446224785113548524721695907536806239737884456244434597271393696895738920573767725631182233470890462489364457196736828555711862607952965545253002658272989499283351027550796643478443242507287109472777162869323456969911870316678831372172541902182997452486623920250884681512264372795403313770461888808830610910688767663949023498887744019624154643034331912988550760321880282074961903501144757616172495573999207324732966177885827970577177334200956403651179509882185764644179823851177238595325159740741705937579129850725937921079685985832001659139622029111480885420296613287059421137092879589585034839472775036991385672121425032880132094660073521147897958289201640186974919384009902791408782018188205455487190813560184362072460888266154274725329628887562439379056325833536851146000203170913567333938205553527338506067465654165626934225859793446471729387704025036693747568911252437612953351579490690399398313524558081341302384955435578371518877134132682114288710648675224253186739862446921746208016102574563158091758724628999328862174682444480860746237090637610997022998239175784864056422365822458076057587753404952825717682524547543726401739189258976342378079201798262162198298173587953569683178607637576397560872812741366547645643230971544526578212781296851257710919910869326594309907107994997972948222691797414279105659150770427283973738007638677125797854389185296098207786358739774517516200755329507143155300992234761054564429958938840463809370438424549899316382956693197086802117985554348217572892009449895086325309112678601806389194150862469831945040986003991169850309071729628972310947840289858446832362603960357925098471772239642706658507345522262788265823732494871367282009542358934487464356580075011273669679504622662057478115626805195488388837686675924510001001234613844537177236414055961959234406664091936899136056257219039777966002767153816408471510624814640871315941217977765162388205689859558066219991078520326167884589145685402537739708136026150749591536654713721488103295442733125519960988699322142977537090842498330677351121389114783252327162083408463542701663710849357620549129592572384002895091357026999594184304601050274211605454524793394379261658943238942843291711101248094608)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2386991415808124235677608492033,11463628500450273943899437294736345626057784340,82962639700711438428639586716725210185875841670066930944064541,5709671410667825758235521492866316734339267615,10385831787681637027841510403783712,3723878398533872699523302997025,25475944480814817207829395441794083,276877220794718876200483876,710933498676333222317740429030433130669014424339756761944334482476,29856974723799454148540266781785134,10750244244123709965330448628391074651523922991,217629670238307296582974512,1350399957476599840070746818299734034103349,3723878399419406447471489760310,287759176754980183470488633,33751197348352005741411744967605306,308310915688428879440493627,3070159005391055660314035698778,1372122193269980534583944738693438150687838,3050435389646198234879079267423,11463960647278220464256257732675591668119780448,25962682755250377431154673724079201,122303256102468868907311967960690474082,212686865177167964631703080961911340131,1399368713433871331042410193829370918747236,3050406367900273920504092867686,11463960651930518449503463287838916379100986471,23204334450932379989894637319306344,516750301939036736203176683019238587435923765177158325423670344813,37192960029470448073838,19148337890964084968898972359736431,232141652194122239212698736,204332816153739643618999409,291386101679529702525385842,214005698558268964837670003,291377246269596802428583028,11463960631327484514837267257829906944755645557,305886127208576210755796086,226094956790444053603695735,11463960655253588438965752970098434029801847928,188613828623330326076079225,11463960651265904451611005351387012848960814202,204332816027588276517747835,124962604579486011170421012149092367484,489637979093079932081945732,494473682371538448780770437,479966572536162898684296326,35421856179289668893831,2227012522899344655527664067824031256853640,33647816052534278274186,20609315192253432544755332902960268,204719610057316475021718918139340962957,1372183347169617092085040208470056387787918,19554590263066252895485129095265423,6302379012005311913315274790269035466396253800999571831952,11463960622686691226015104904760022642423905425,31338430761154719124696547926809787903743212401798800648944788,35418919665189675908247,12657055529492652490049468441443481,275668146175924032565722268,696969406425897053925368457537443566369959,12657233855728945638843095019830440,12657273474646496237167986518146217,103688059607461686534560660108513262762,493264757777030476095962283,473921944663196409300663468,479966573761269555174194349,470295167204352521776544942,489637980318186588571843759,484802277039728071873019057,493264757849096867300654258,478757648013721317204180147,484802277111794463077711028,475130870554877429680061622,213353750814868565646474393317654019256,12657273474646496345280767196282041,6958513137132025882767822031461803688720481467,12657273489155673152846862868167868,478757648319935300976393405,849429868731055122622411780295229793254591,103685625549932478767639177399416011968,16949415780087228147821484430171712721669733573,103690088333706640049269313795533913287,103688059746131522083106837242858519752,12657461679007545268076914257312969,73922975527953481492114458274100412746391210523892116483882186,103688059439084916230220288121188433099,6958529480652576287707480137110610080630193356,36562254570018427969366501594502130066223967458043322174422224,103688952370260766705426626351935143121,849429868243722688951952445838649319111890,2221615857236576817916479800759024775740627,849425215296700334430134160832966073138391,103689925836745323293311094209580514521,20528175650320136010454527684525275,30830530399284500837718460707814620,85080895838114635157125880259350740190,2080011867345974132076659447647800379882720,25962445012733952538744327611399393,12657273481902561029092044146883810,1257898213499882221278042963171,422937259798093937665097852529231118735216408024039648812883393835,5122812812656520890261094013229138731982500146739567162648756724055344,544820048958179828080671686535724611267885500619177273,424355986058996613137710394,103688059845194539375270491754937072955,208713946784002256839533280177427561789,696970071039894946382862043457019874262334,3921982653561765003026821430593,3109834742898240070094595472707,10385851581423638838244436716862792,466978643181869267181362149255613592270372218564558175,3169280048465509030704834198881,274490611761449387114373332245171977573,10304424798714567733427097402391915,9219960152857923187147639239332647414405662170871378099564,5675491706677417454787073818537615032930741181775198242478110150540654,1399368713433871331042411779142619241528687,3050356800613450082207563693425,769311085983241370867776472014130803628797672855321973,28383405207203767203552061500962246801877078599636742067384549698626796931,14317927847324904254923858316646093473595571588,25962752021863400093065534578933125,424355984833889956647812486,4576211425201864073,1399368713433871331042411779142619241528714,51629113455130434364412700765726617106931674694416665091521947,57004273538194280064631243673480586092104643263900,3397252793228843867717376054704286621097310778763684302141876154940844,20852783340486318908125051765013933,62071807451543794120674157157827989150682816155309328256875957,28052094475266494767821727656799333447283351952127186381665915714832973258,15603942082168943161149050622938742676983118414720776127139908012543850441717595258367]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 97595739043481684745985660460046987819148410572016069176961664192856457107715451573110771962303410766818488631049192761793232041246149005103527521786215495312037523243552989260515558484145033057475609696897576064013708295887192839438226316124072718193983520607146824707065086924137950862597154374258115544504578369438767498303770503729320194119040805752768037209377244883556265110279289068681530625208364947284958100892793919971467222782634966652462426468500632862734190325251933267953878113180768277431088836581028559307903336891213491225136936434977027431513207872987717385440450518036602109423375966794065813459453026354813613008304718470384921784782060185669441169448205381265987454326049705817816322415516478298795973439495138497859637630819124901512491319701730336584942612592562061519092624576712152189148578689183749311161984261308563203402474353855221061369009854372721914935094636863326692826651141610416779168487236757091489528208809554061636583123633553563890921278581040424539349792374486740877990051816171638511302276320514586143212114096673306134535878511855088265993158850848396021915996129546675354220581177159326651121709320416463512864858320672874134529781707231225898454033581551715354718414878382030449622540993478810611108625106337953219862538111854021814925859477425127917698028960799888282605547800484776407653799195728277946475802604282345288338023178131145024427886570912789174266181875730913920818651620902578281221928051217905874732856995623457304712594723335008387520927772281113833396292824929931711935537877814917768641397728992607854930741561454058754781171959877247563146516826646719020011276138650710323171990628170537951851649055705535828972375116490662427687169163894928660750820979693496116406776337112630256831824384903026630409897273734048998853941466279589274194993960256543130383133615492210680668871666191743683553068590055077245462654631289076028383817710630653234974451592627570755124240131171718235825777844944053472176919096556998594649691026567785684400021143904261268079384920130008242995970929181002271540596942189037647154513101689589113618461303803831107324158369349439640135166697702951572125051530109281511721716133874817218313330388024872024087644321761272941876902722955614899616905363880420539068845801858861942832221447177257864028573190858112132829868160049046301714963198081352608757339036193303364716365278456179145376319160059697539648797429470770743495495544877869841757715516235992560117763697978360994673064972354230070239434871204090241453862463682850139125468281429070695469215323104639420136312922295813758208617194622526618706247517868658915232310333690436824471611700896610360949442318877521673510438516319595709101463787343570048685460630631853621373070898031441395157440556273023430678427741836058186413986191181460246960367552132846157926531792854026572757825062514898452045241060038170185446481895194718128255700718580184657637347604391049044673188066937543607219151648741797501443905351757214882387890566689948771886600468217610008601963269578426978164612383406105260552863425584715266834776172377054611670632326383084992710023757424665825739496079942051867896357296762249910376371057116666287771932365597594720952388532432483985789315170065184881072068224216801036814487945676349202736823534148340666517838200240876813455246911910794470996342406142210538313934383311878299860101195773494436317766739605560085366719788)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [25962128096456822802563102191664660,10127275354090751761308543300381495384018047070068156415708,93912587281875808247022339028321956371077018828509,93912587281875808247022339028321956371077018828537,3783299521305050683868794797818,3070215825937757376390993592060,24339961177118580614623372737953533,10385851586260670282324644115529471,85080896155029703065822422508480446208,204721315057277302304546973404345188098,2456351122465134907082534698758,769333375488929676253348838777520420124564400878010119,36750202129710532738824,37191878787283050479369,1399368713433871331042411779142619241529098,1399368713433871331042411779142619241529099,287759176754973586400722700,276876482852898336198147853,372364058581574206751162126,280504588657459513487671055,372367600356436358984777488,103690088333706640049413444380262285073,103690088373320720716249802819939221268,3109856504005696967994166820629,1399368713433871331042411779142619241529110,103689601476647989895094971846701760279,1257864355311836881521593859864,849429868243722691370541990905832826355481,9817855003816565987177447614856986,24421288964529243737228144368992027,33831673308485212695278006945759004,33507134947786305012396238086389533,10385831735698269488255823994961694,4463165841066702627533461853175643824385739072028139208479,85080734004695224972493117330371526432,85079273245348761317871070309357371169,92812312499996980109498513302598752909816404786978,1293180500718032312429823703551722556197913982594236197,3050356800170584100454366068523,29856974740725743986933940524138290,605577015524997913538353417115504900500524474263240997342105714486,686227027995985861230192845258561268387058708794943120266469621561,244588336937356662952553453684469841722,9024180864587597854027905862816258186565806066616371134270,26043228021892487421968038851886912,5709682288401640689646366534165284651285757761,10304583255039596334212659381976903,13381971624003563297959823989270695592199372620,30505942512520507894598563736076109,1257898205234696014747891711824,2080014540567569833150925644613477519572817,25962603507745050016952017342152530,31338430788101886313803735932649348660033444743149768929984352,76333382594341601663860654159913461680732893934384926955814754,31338430788086175037387065840816309146704849476041228101107573,3825492039561300663743538310646522112487187259834042695542,137388112438588189887150912995674580003311439462264,212686865038479993867570992698153222009,152368504204877777450847574177318041985709681459077,277154422952948685914143639314405408646,7601644858048764488987929870396793384838307090023247036296,33832178438796863478068328027963273,20528145930086162606385250800910218,814195259377107403086554568931914100754632286866259855,6302382013198924139652655932921067649514309111975821328275,33945864616753132093334,36454819997761696743321,2047303561842684788962079001451373853884315,51628966284670485728857589655559038145876989444860019653623710,957903623085856225118115316129038574684930865957322657,37192960009647294955427,51627593042941651570696132810721916121675954467187890699780007,6081681703593789261385944919417518303888525224880272785332,28383418779333792658797137416360937455844592853656060255256683412905050069,344690774039150975787471306072379172025039492878600138082753880648108137660393,35340406045321392790023349605286527750192639016569366816375224739545628655,290413231359889422169867053804508118274876435443305889474454581319672150147071]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4679334156039167276091065071908207930064286801636780164463790629142194673702350519791979610808028886598593833951958205548056341402444702719220708038461987480529530361594033701110436024950073024172260504170513883463614248470945032499041616284782783028805344991681902361047924402938192174350870588815961426700258698219938702782665969701970811928638391277278954753838930344007722049537315728536351961290959915336278217909836917909766128491284800902660309311590523353319585385050912087463745069506323361402534665526973190318830617542543201979654142119300820137014248782956437321465319498140667038341120135553748817884458586567916876587755583705190044964651223470249229509958234705567881026845570047807978242960393883095184488954716250836451414681434834810122016921522427156359614219165582565205697286676868587992784454678559301856270044002544165144931219708991225965202074779862735344612142542465714272632540858682206448755861222651946766378129692066192337651325972187805094314475250524536022368665688474368234880687551881153925521566400458430773022507412949021107444857724292122411593476015254683630709636087141964937821762573963427620294349147241201857143044128150568805043510095525808741605064116678296136658140168303326097593321611986517451582430918367323830858877791598043401848450645692188843097469021305250393679116796427410850659693350676662417854328748183276299506218682659030500368326542630815619360933561971678723387563788666872300751164226653144225994674069977190497177199158039781429150691102545498246570945305650625644819803140166821076238771644693458839825103047703408073745491714275575709779342079612366610955659208063054654143222007955028814017469943302039483176099801174025411811678415462707121627456696521685170024830455784332395971279048915641232085392367427001647873320030886337827761989528179644164085682041072414269896843597398140535670948803256734319969298357569974213962451541099331263307423428799398390772165815323811472351880652210419329102144227792318833911586661294158421712384489055708793469807444694719859493650303953500533632693186643541022613455240026137951234556144770697434500493630257268812476979775025445283427247899016329606432356708887320845436045372066137100629764144232728251241605808236590602704354535251190381207740097856046792532420014213802839123249967172223580818558995127527085614327162941490485602223140824273867674036806216269816345173765112817696389941752722241212096113850744822495159427617448522019992034524194092613202356860978272829234536079463281840763297614376719767253349949279682405183798061328897783667591723226442503948758500501374283682927266853804436133439005694163020769507307533297076928988321472864374077298746907438481829477012491660678262972306217596290011619770632541130229928949589495212183681063717269640080616824085734120217508252085586335205248770161935069923761951444599785021103711967755258058965898398905145365662448540636090108032955472133463942789513298712247313120705100538115727128532676035080694908358410458080667459177048310738297462029870610804068586004476611103217852005550799530531202785149136974716128573968168117980427816)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [35450833906236501729720099341370619906601127373450425961183075115591319552,754352616725159579499962371852956785146234632246444052,36750364191107796844772,93912542413597389217314102291517072243753711583461,11463927955579466815926247463262635410022351339,51628941668949898772894695875657382028911203925719232457490934,2453651369472745160090012587856734799620024448991278243657242800603647]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 30789696696818670143682561979673253679034954922617747540701287703939344304452378256071144214989768033288433534657148861564880328664047143908334069545948677498890407348532140876218149299532023907745147498096847820685637837325436668249338682601799922577675661414811576391545304639797189091153825008561973909820927114099506116172012517481145788382737322872936096733867044550252393469074230857480328291234342885858211656802164649823284448998033027485546739504653955358517041504541189927661810147938736657087452165233153359401184763868818670254349162134875046415832983310853485574731758065982770441675767126780462854606734330052627239902152502108966156901141796274812372300931170849681755762246091774036149240149182556407525621915247503855202229884153133505099749913363168673661175673081750258514040071723764263922301166064584976181513119183701342599896243362773816405737653875387307008754274875970039470997448096747768577723622425758162885609860887711019790786734042958161674080477275361049583085088285615716370304692278379638066706177640223890776809360711588077545772086478250707352448071500887467803697446092031895707501901452221054717963516843649333075732847263813371159923429331937321977872405845130002003900801909164980217270525986669319991232214903392599439552877155661146240321174791937866323094256751821780747024995590983161439295398376618974929367981057618142847015747642448786652520707827374878628406204732969777758617535278177338126600626011546951712660973717208438367446815584314012629602050103341884726624506235187667097182762579446091175960405682772936062892555382350814218980295172425971436337142795495340114175178188582825739480137210428609929029859754536839898860814726797425576312883670115347445585063625131850733791841553436741448984603530214958334885206497930084911158723990340218497014471549106676724605387782777187141983250022407255655095007727529963742495721937437963935474558073046656684083191932389944109650999859257475251489117536727475743847893542964568313975947984989452475915630050012305954222899922607549669124621257671255504818685941520137043157887750569972285221078083657742969435877282319248453428453366198170611269521450615687818921280719844946634499194755748894692084163573498747646127999893169583039481522176338190726267674331705699295260631567882542200420188913157662824529536908900336465167481489334245692700161106520047818200609818839902914875302628139329581516810700758289354529918427593267675858445300553442438095187225500655375651587763098927878757452213472750154131289822276634335968713930125250148032712331560178952411992033376597741276151564875102610418313425030071058854088090175336397849442016462006984320041901977690411493329065270044512125859303539350846706859822288487970820923075768644086939211616116680989666475542098349041995187276263454463283272308159024039197350166540333630568)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [272040927094223846230606346,443698797947724023443112461,282920816586768159093965397,24339961197672090489566136931369606,12657233855728945855020277864842171,93912765725985576168352861640238205300883684475890,6302364056825904386476289813123726861474763271899198669819,1399368713433871331042411779142619241530364,10323632347652444406717330314402467192064974587905874641919]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 13731942397740992987731249791031753707403351318087588916909090770465183203290254995373153204925835352433176654902008156992204945522625824046225879798197374407261768804379026541356537331964294014864237224468200228224896823001532614042750444161622126275662291732299820649641426890189791754179212037999936934583792893472525476050277095417400756729924945267522738553239916406724562028346595842061912254056028990700394582789931418458931265795132094292264530203787349258366440170421790341305864905280466017303485834047776872714443384999069980155011933449112938643267352718696105744202397750436816443664010863549745824795575219547948729537190657350571290966564099495747212758525824036109363740610764400878831701610430581738696221257297673342141114626726857016406667033877656218307367487452652064721320459407040917810536407612445475233236376666866697750603338054292352125061882067274502910423968945171966638778202448186689309750117195036234725496394148917883731269141181717363087440661040031489235883870718923393486031432497804832097515480082470867690069247723257959148109862753898180692097512769626910243553020515282037386545202878489713795522850135802521878070373384712376504824570390479620668618532507412818187811288816104362041084922088620623094016642575770449924898500463669410851205466490427092192231865149677261201281224366700333849036842279264029325989426990544308503229201234942112019780472645857452814334147618522220248343819009278622085033053177138386796499763268480519516254314828640853993129003659065261447119608430224643995664248075382961583007821079002284687955943927001528529501368144841337095983816835682447004684963263063355905743693684161251041709926909029037983159837733024895291753655034633762945719440929895139074668133478720588840701432549620950566515615170788765889504337158697757838193314064175729511506548764401035974649023244678509373115128790521642618745122162454121881674257334111111900673006545168551150767525123630212068055703257336789973636738565298518326430674921956553201902157219956611203799269001770229617223050792583064395935514794084952116521038493794664370837277410949886123506810803147257844725327542955573729164443500718994199545948595711215833119244587708805116856439173142443992057167917437366286357088832371380734215000443835819506934327483772909599258008609702296482090015710950590341328420474968652157454741088974101138207036759976958160319096875828839698227584722697031818660679048854218235528130697318622689656757427351296372316803522566845480325846959326086911988925187881591905409458633329629464966447589149877799560660676501554150556972555298143670404847225724299918698173741353858121116163010245664857753194655717820791115373621259194844937719744262203960044690896521761183007076649453122472517579019038436171777753337986755196322058383474952278000188495103361649453636290032251660080692528019806078920583425241681788332)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [34536232493501968696536,6302379002505372859254976473877135432845588841066098738398,305893211515041622128477408,6958529480652576287707480137110610084925162721,11463960639967466487439220431704652836577887465,13381035170253353761456693683714755907792585963,3109815400085126236027799717100,301056917940763950630978804,466979008825039988789839728604784553108671666300994837,162184477570773288781391427703577396503,310731275904547628358976792,93912587015087786278718841692852933380633126651161,1604558904890122194371241461018,2270467642266004426048732113897487548073263,24990186706874328769009290004022576,3763492480381408793662777607476,167500902310498520961525473463497442615,122303174972826827523171454672440280376,1001903621206562857559679915696965481809212,332936933034016827568366926825126477240528741231646241280896233729873209607492,3070196483124643542324197967173,310731571484798371939370310,11463955178168820491003324532366530026931111239,39881627076877574323529694068979254721,103689926074429811278807950363416479186,11463960622686691226015106675647453718540862931,310731571556855965977298388,310731571052452807711802837,310731276336893192586544598,310730685608737269653325271,1372183342464078227976658753317439424742872,310731571484798371939370457,1219707598580614627306660687926477919765978,310730684365677801801401820,285340734711847585269073373,1747793926675442946168988716882291575277022,11463971532990891944824799322764726046882153960,232516965885348227160040363390536385099489809451471867618390808537375066342911]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 179576074854897226046127736810804649650212313284671745205320701146359322827487600488890512523459931285656516908575885775475396296210455424039746844003011966990775845381607834217429615860887382297623429546607860426118869866982775636797870211439059953473246443482227527969495669185246018254020494892334892785141380701448586419018757627947675158074063470079406183370301249446895001427268451571387599989025440528599547211732905624706633444513957451200607366702016901032060662403395091622497215895441575801944456438035246432367229894774290908860789213477701566296378379397217972073127279170404647851789222810957866105729385706452456830969575917247245349545666082658819261653896927455760991462721447461401980158044891065744203433894814858440296398624608829263349355255862395296364893294389525217075452325719376670895282097067592382410452415712287746416017196858153599574756483343962150855275871584458323352115619405262898664851172513065723266445919188150641144760516894625231617264959737415096623165797824220249002263444897536736923205295944469132551244688996424075644510794846497233455292824170233676978541206397951894915826797063925528040848456796494625857323008422936534091559817665362587249379599554045947129118648625300208531376909132442456431540452527715224808252685105547627676093684491955837842325398463229616696239213005701890206937956892122105343003720824069105548976434808072719566262105789300070457906104578058124058785020395273470772084260441093781637822890087019141434143303720551715912599621868596709997042740046458959712658057194585685296134711161062411098304817863093157240058777811265480227385225644884162278092064247317927575994765710057167952296551044051172622825705783704540978632427675973570546267680086184547409105102436993730481415878445466715135972822885625388563160215527625299478253828689422133970775149778452380143813982664033007652201864941009627269045933491362287256006059966082411422254760776752560133161762519283992849810914481421521905061308557212515627359036410517402119437654493907179531077888289290589819264311447052562470920947221777793547784279771134302424893662480332287791977415162920609575002113233362419560157278554691999124665269777408216332134780169649123518398169065487125031295949180971093696726318630859396442656968947598783214225499455938548832495062226889584722999676531561815241807511306705766882415914483677167508276832746324962836351633885173429843242535986645971654237330649946572376338260186445074607157628210301202571161599990904849690934010713726901698736977790831232124064925957405452513078892778076942334192201004915054234563248328160236841049606362578920613132649329116199985837169788267963589303353688234710693862468973922738592347491853896453301794421304894828066358980906981436234054845640613995086913909951175361181370802265168147484926603617800828268775452631671792030285450483147122045958567786652781260149720611922526249243821282777003078551746277595877414509980002271391294644383919710865524516281449191967002284659300631245)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [17228484527177724233470106954511435857797150805980173774260088895084578324,345607658033327188050650848043612282675586377345048819358614664259200950879784,5709578821958819400768405859999900212760004151,20852040473698741197177097970140940,11463628500450273914078849639838752404132480812,18662085013552287126966349375358784,1023693656715149401090237400604602899777414,11463628500450273914146550961512752722930976648,51627593042941651436739213123935973414302389426425390942799784,206055327889384462457910144956625962922,11463628500450273914151386664791211239629801465,3464767863898741823869204341152549354800175386829701525708618098165759]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1469716327206945310924078056776953544811534442562919224850197421992231417544304824786212849942946961021287676257627192224526184087741400626788915683804999707178072107943586368284584853425859927740449282897359829567837891103557975234387943331168389784579676927196898430507680074967629114481266952675829651187961655785353702461674775122355279729612514844427620010603338122990845546414412130693394945814357169903039770731866509789843880678730900118839422436800296897716502369695158783729819281622541073795735498800746557000585793643229965745114168982353842589393872282347829816151765524524508083198893042835210058264374515778196264888518352589413185015979819067596715938804170859598863890798824671855205304955255241082492061176124260127862803948295205601762268272897260669109930801427114138967111500378969457742789571687586458443465488469106080331413806383481017294664201774337305998598688530011224460972921281961674382039240780694111232414638535036405807336263891493743360156807728065897664298225231541415947092851695406692039277238865635359748878719658836675584170955009759377980120812938039786882672574674057597894049118411718963586449720781605192002790505735652693780382244696724788136616501928968763336320097822519766157522148577450969287346872100309526479004596329500823582131295089359455145939770661083110030492110704559870744844174738685231541714184296628798242292692842219544180042428285817283926961914219003583163528777797197358063364369643587711674290958689988142110933954068998676820625000940673516169097702430991496006400568187996183224718373533349065901553442761853102182143538296597666826879510089544709935137029823619273739488992068381039908075444422885438468534179350300269196288243173948949655138754876885501875565122197836524408550283251160322450142571120381170528220687872764242291417913902471339339279471505618633661808349096636893623338130969487866391016552343436032393623831517392670739237959278886997487694748013762829412654868110425538381183349848402239436093069661490924312979898001350743775917377036324739388197504669399435241314573666497699295349241332036834490647224143050584841142403406271206240824544275702246264051961478901407485315907396669581801836641400118527923199998185214621630793784344405868040275821116849152231585359902155965873565045260025310499805146935151441721027801408504186361894812696724930705145667170713377912268300459122964678323890689959287894274472575791789663519164860190666533469034823857757016979006504318835472350429263770217071769072417009281427017851483313984401958391663314550618327073677278605896181073038622827758582274817248309965062194011655908002273833339025467794512881971902185518097494099117032305363845909711177203855660464993153829960638359731957047123557246295773793430665293358798973917587003601322126064764062415883862045179736140085864551026423070027280326971295073890705)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [11463628500450273914078849639838759004155037818,93910044675688643905005524619165382042314748086783]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 37579802961624217663437715926626489661720859928879322180882876267654238356894951226530399769741665774512181526722858654673158729883865613583216385642890389128507578441836648796996915811862858368484763948143075908953156765869904069673465198969501066109120364188524305481582837077486192463047233330631001402607245580101531820168065675242695956299733602977108186782340997098154626086948133468550411906956024283307833294348594730761653025396584227615741824504113517606423447670623432569321484845210612556396048075658707324026017248549992247271865068611542090013281128790098916622464554857352610431178013215049601136472265068991466524466351312468583254213690583863428893308689490697834678467326746848159520248969800547305045608587268506164012826764086283959984112077945648587813310570644582703816547718804795114899220429984716095058653205594078166082163776867997212934248716981177044976426316478663055342104329152627254148206037180405094693436097473710633488276804272276252711433967482533782584614476335923765749601656729152615304390152061000855107055833722679519401020447259950449268276652398987788388747391290627806856439783759535409234111430515986996569856348020084356383627599523941363296166808772291399066628378660454140579826427322694779414181730532651939286639465518372805334735402687163530644781576547410120949209708926565440419937550540555260637788543638288489420949178530769222440387537218958834632514058474532749479078178159529629740840884053989742494764499713560010005499530507929125310634323101361892162564637662257293090916685326643129464256988991261178259313395072207112916845231084630812897093237713390491999503368758281574904441884884215169593598997640992352786038947482192665195355467052766558330460290111416149410097514500798582435718181910941082900465123076398740680748516502123994253978431278415602541125403632614805567704295804094731332358905136543698895409796417674254995873909077100256539071911525452759637104640449655276801918374316002471766204480613306268404663473209276024209415716705108549275392233685034041653373528522731462168984465997326685894101530512481280208704818239589069727227130695835981857839734089840787329535514206273158126686992477683080229599323579619599197937592140819810636464941953326491611504485066721574855660985850380038616430013484888913292066071901096452004340873276336250827042928355573878630927029561461246885619853426655865650861692658166196476594473789423909673432767925625253655081641249710244825048330010099797921429872876007070951258359218654366220661530022417572344189776641734252206448786932535357252802837843531351779288006314658639165926038265759422719511749032339267434994506711484457414440191255392108875714970972558823585803425779531843073782009308744493624358206731867314056621377421429024965187804131197960791658088591764580952050162913051437373276)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20852218768505324831637785925274221]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 110 s29 18944 (Replay.Compact.unpack 110 18944 1143561248689354203178467880093642727031865007145934768737465348019962467970693612331979825234298938695930490557171815794983814133514000666642024716209914090743223226739426367532854382665522660254098886027204907232415425722982599739999308692161445119729367087849535560770187553207665793445685144572458346180208248315336972429762184733040833236741491556762321847316267222275830353087702687749490299934421237870456266609177391963482622890111765771512150187698806643941962367628672056740152936353101330378880477522986706227743235293661127079698799986307468466930152620900975831202820379802160471191357604306464)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276343017278334976418381824 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19053
  rw [show get s30 19053 = 231584178474632390853426734230558169767000731922012276343017278334976418381824 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276343017278334976418381824 : Nat).testBit i → i=28 ∨ i=41 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276343017278334976418381824 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276343017278334976418381824 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276343017278334976418381824 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
