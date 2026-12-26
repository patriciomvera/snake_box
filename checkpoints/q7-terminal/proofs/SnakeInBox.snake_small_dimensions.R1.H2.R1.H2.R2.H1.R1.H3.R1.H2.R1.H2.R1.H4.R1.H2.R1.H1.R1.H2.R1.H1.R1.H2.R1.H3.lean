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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 7379454313395251101828)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 7526974222789667537028)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 88520417992845) (leaf 114910844690577))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171))))) (.fork (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 117108257235091)) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832446984211)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (.fork (leaf 118208171532435) (leaf 7896026205551422750854)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 48929945346069) (leaf 48930482233367))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462601) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 33537319477269) (leaf 33537050976269))) (.fork (.fork (leaf 51131384569877) (leaf 51131384569869)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431767)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 88521357598865)))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773776))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 95119098552483))) (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (.fork (leaf 125905424130181) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 56627600613411) (leaf 30239724216359)) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 30239724199971))))) (.fork (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643))) (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707295297670) (leaf 1384489)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26940786663461) (leaf 31338833174565)) (.fork (leaf 57727112241189) (leaf 57727649128487))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 32438613270563)))))) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 90068884532267570048622602) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 1417261)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026184060967)))))) (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 131404458762415) (leaf 7010555477762724118670)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 62125695688749) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 8855301943827497287824) (leaf 1466419))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 133603213598883)))))) (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 31339638579221)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 136901614182553) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024))))) (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 139100906021037) (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 96114251527134608856825886) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588483047582) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (leaf 6912811079))) (.fork (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57729796874311)))))) (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928820162635) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 121510062301387))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 1744981) (.fork (leaf 48933972369477) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 67626341195851)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 104576584825608357357961242)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 53332555816989))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332555800657) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345474209) (.fork (leaf 8302034753247350751392) (leaf 1859683))))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100089443))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264549) (leaf 59930430971973)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 56631493189671) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498665) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 136904835670185)) (.fork (leaf 9150666052579047833768) (.fork (leaf 1925227) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 67627415068747) (leaf 61030076604459))) (.fork (.fork (leaf 58830516477995) (leaf 67627146371115)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 131407411962059)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 110016824868412175078228012) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 132507192090799)) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856946225) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363505) (leaf 141303419347153))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))) (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 141303956283577) (.fork (leaf 141303956185305) (leaf 141303956185273)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224653533) (leaf 141304224653501))))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002337) (.fork (leaf 141304358969585) (leaf 141304358969569)))))) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3522833) (leaf 3358995)))))) (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359011) (leaf 3522851)) (.fork (leaf 3211559) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (.fork (leaf 3195179) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797)))))) (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487))))) (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3244351) (leaf 3350935)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3490121) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))))) (.fork (.fork (.fork (.fork (leaf 3195219) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3178841) (.fork (leaf 3277145) (leaf 3359067))))) (.fork (.fork (.fork (leaf 3391835) (leaf 3539291)) (.fork (leaf 3211615) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3195235) (leaf 3342691))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3506533) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3359079) (leaf 3408231)) (.fork (leaf 3457383) (leaf 3539303))) (.fork (.fork (leaf 3457387) (leaf 3244397)) (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3211631)))))) (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3506545) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 12214255623))) (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 17046683655) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 105562780467216)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 105563317338136)) (.fork (leaf 116558433779736) (.fork (leaf 136349643374616) (leaf 139648178307096)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105563719991326) (leaf 105564659515436)) (.fork (leaf 105564793733166) (leaf 100067638165556))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 102266795671606)) (.fork (leaf 105565330604086) (leaf 12214460470))) (.fork (.fork (leaf 125356540198966) (leaf 136351656640566)) (.fork (leaf 139650191573046) (.fork (leaf 105565599039546) (leaf 116560715481146)))))) (.fork (.fork (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 17046683727)))) (.fork (.fork (leaf 139652204838996) (leaf 139653010145376)) (.fork (leaf 136354743648356) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 29] (by decide)),(m.upC 13 0 [9, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.upC 13 0 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 30] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [48, 36, 20] (by decide)),(m.upC 52 0 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 27] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 40 1 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 1 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 48 1 (by decide)),(m.bitC 48 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 4 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 50 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 2 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 53 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,151736094461966,81369497767951,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,59379802542110,332092513292319,85771840229408,94567933251617,94568470122530,367281180872739,376077273894948,376077810765861,393669996810278,499223113076775,499224186818600,27651248169,27651706922,57720213548,62015180845,62015639598,57718050863,62013018160,178140481753138,195732667797555,230917039886388,160547220000821,230919187501110,178140479787063,230921334984760,195732665831481,477242008440890,442056560644156,512428528144445,459649820430398,512430675628095,512426378563648,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,178141555494986,239715280654411,204529834561612,239714206650445,169343313154126,239718501879887,239714204815440,486040249208913,486039175204946,521223547293779,450852653797460,521227842523221,486039173369942,521223545458775,21745864793,25503961179,29798928477,21206896735,408630210234900743977504864,195736426352737,208931102888034,195736424386659,208930563919972,477245766996069,490440443531366,543217001664615,490439904563304,208932176760937,204533591281770,270505364787307,208931637792876,200133397287021,490441517404270,486042933760111,486042931925104,490440978436209,552013629591666,427975384820241810414702707,34536448719079703908468,244119770468469,230925091967094,226525971714167,244119231500408,525629111111802,543221297156219,512434432610428,525628574109821,543222907768958,244120844341376,239722258862209,244120307208322,270509660278915,244120305373316,235322064867461,270508584439942,525630184984711,525629647851656,516831405510793,31947657354,33021399179,31410196620,31409672333,31408623758,33021464719,31947067536,31946543249,31945494674,33020809363,33020285076,33019236501,26577834134,26576785559,22281818264,3664450022650534889795930886297,66311590042,67385331867,65774129308,65773605021,65772556446,66311000223,66310475936,66309427361,67384742050,67384217763,67383169188,60941766821,60940718246,56645750951,302267762492004626020765864,274910391472297,266113224183978,266113223659691,266113222611116,274909317206189,274909316681902,274909315633327,257312835670192,257312834621617,257308539654322,556419732115635,547622564827316,547622564303029,556418657849526,556418657325239,538822176313528,279308438048953,266113761120442,266113760596155,266113759547580,279307900653757,279307900129470,279307899080895,261711418069184,261707123101889,560817778692290,547623101763779,547623101239492,560817240772806,279309511921863,274910928015560,274910927491273,274910926442698,279308974526667,279308974002380,279308972953805,270508584964302,270504289997007,560818852565200,556420268658897,556420268134610,556420267086035,560818315170004,560818314645717,560818313597142,552017925607639,552013630640344,379611858025047785011482842,3723878398533908715133967536348,374793864665728548109258976,295012731564574974149791970,3367337155829698736959615799523,1851340786573205404646491160354512563736804,30506011840789485172599468301488357,311907879299243541086212327,23909610725211147210984,2416152810,4026765548,6174249197,10469216494,36780085488,38390698226,40538181876,44833149174,3490025720,4026896634,7248122108,11543089406,37853958400,38390829314,41612054788,45907022086,120960507810055,129756600832264,116561923903753,116561923379466,129757137703179,120959970414860,120959969890573,129756063437070,411265404080399,411265403556112,391704363136410020340699409,391706724319651455163306258,33650680691584670011667,31289353326164871090452,33650536567599693697301,33650680691583862575382,394124871286943072905269527,33945864629959086248216,191337842970905,200133935993114,186939257491739,472847183614236,481643276636445,468448598135070,481643813507359,472846644646176,226526510551329,235322603573538,222127925072163,235323140444452,508035851194661,516831944216870,503637265715495,508035312226601,516831405248810,2525699939344351588937154498859,101210296621,2476167837747515523381427867950,2525699946428766109927489311023,110874169648,3050428136091370625695794991409,37635807919851809476917,379619974628471217820340535,93181881081063554290827707446968378520659747344698,2079965361398734984301899256124,116241502525,111947714878,110337102143,111947911488,102821105985,110876397890,3050432971794649084212494340423,3733767402735228284338795843912,1399406601705811616492400286812954677154121,20203726429766389912307142815322447,114094936400,4209126706414113260082641113425,29856974723800339790458176694391122,28558900489821163078034899138744659,25475964284228668315065503156441430,461828554846805744978694488,473913975381508598435877209,494455678061052546466845019,2297839181240535331792960917852,24339961177119318538449310005236062,2416735834053376898483818205535,3723878398829110705291095970144,2367220645020199975997378335073,2060145022143449308805405741410,2476152119350389026210031047012,2476177510334592010144664064357,113021456742,102822875495,3050424500902124420003460845930,301056917940763964056211820,20852783344124462227777016631529837,24989077512599129068293972283920750,2416744296976998214624686018928,3793203039553154290014651683185,696978715322273208257674721511243397075316,85080409585215455019622469322819801464,2416735832577565334771339530617,291385511383846930658562427,36750364204313750999421,461828554846805749273661823,295010370147117758516138369,85080409585223917500413821525277938050,278084965896596592349352324,3268312835528038054057002471814,291386101679666085457367432,20203726420095426365493659035701644,126291426936989628764777006963582243215,102823137681,84567363987,116242747797,102286266774,113023685015,102284235160,110874038681,101210362266,113021522331,1862087914042038434918423728541,478750269027835068952154526,484784271504135513069195680,3723878398533872666537954611617,102285480355,3819501137640591781,3070237586602510439716137669030,112486027687,101211738536,3773396000105323967912179667369,2198811231504886504404969623979,113022505388,3783299521305122794240196153774,470287788290532664729211314,105505984947,470277161668759962972721588,67797605706495997883648211980384342456,3070244840157428127491185906105,302266286590364541470970299,102283776444,105503625661,24015571433298488652639064568369598,3119763660248158960297195803071,85080896402656397139494066357909393858,302266581756288517379789251,105505788356,3723877189608053071708579172806,102823268807,3763492480381354750471275680204,10304702164991478401066422056653261,111948763598,28337477658498314113487,301056475002715806500065745,84411008364206417289128929221346529747,10304702166201142054406405964435927,3050424501049752422387882791384,111412810201,111950074330,4129922732009881355041239863771,102284038620,3773381483992414502928971338205,25151356591633120091278263918105056,3783299521305122734857978089953,3525801946881099906468214346212,25475964356764217491936660864537062,25151445801896717317554086385226215,82956292584,3525797111177821447951515521513,4169529558678970041954773570027,83493556716,9817300338970708342938067867996655,114095002096,24015492156778941603716304036172273,102820975091,3080149578991026791500423827956,284125610047548079492993526,295012731672674566863458807,3723878399419406515654096589304,10385831768338971542009828030419450,1881880445346907620353327534587,101211345404,297430878405763610013012477,3050428136091370625695795515902,3773381483992360453135567819263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3088254248035493352985757348064553247047493259255161643419627821049913729219007695674748974530734223723642309881559591273432131307072547197121140582418503722783367102390474441693864481483379947992180086442523294827860889277847388029629953816421367573914773245560486806724780015471536020446631481647126794582690190879741232974690470440748784539948587462850718771235243667927699386141724562973109100781226476679603350451872656361467940022979043493494173531643854080118220481593593811720076070411586498568147181602105403689186874431875429652596379645145642000405108217043146013368767038468230980483877444153581635214448423195009545540164773961767462215441557888394847426507140758831663469682755651268218564796158994639793430022960806441361544731329945321048431845506349339155610927117428936006216955180737784028416873774708028579295429499174849036154566567816370649618526403881382410528430302624074912839283145824639083684869408896605303674772224743204673106914595716952934833493769976879306615764256900329455105472549925040024310818325475830012621303789784867765201718217623787601690877601377162315982547676753388811832722006581922770483210741699396114904385965329028931535972155694989428789328436422592430518636607449764709314356521150813196581212234873749734581519308186553016720574604057524749432496511586069498755278090616312195263860812517289969864536694136009531029248011596526357658403889225364100240935050650452470814229226180041901847311857678173896869395349880407031017073363217026477630691649303969088063167255088916783373991918373180870315491294568529979763192540305348493786070688096818820784130077146753239688966318690035984336637761531088330518667299177658873861878910365657702295933944477233677819943853759345168042206270430518940991925144644785617242340037342267830410912191184600336877750926533323210619612573542897782816099788286562215430333626658610304308488782156653195782164970910217090127630067981071227711869846397940793364987671490080009299740332016068225914870141669811486844489289498255885081638998272586622338093137920312319772778132885342526705386845349438616971520196136579086554344488851908892933291739817089784889100333311467990486392311376749164974551126240508196190581647722474830914986253849781465121168798999567155937023656706216480955590724287013728151972071074830111382233956263367732620612711097896275245990733881286171650939513876090054972868733759281055189978080124176120778672890852586559222299576857977021762983667266870148090774309569000176596489247781858116319090581340462320001167848759929739891926133265333861656038065622010417881217375194371952534748441625700883731763274895335689092780953602349474528599276090322249880723688006888970591093032815801862988840970836439931407236252589806733096899823200699323835079941398061348100615654176633523162197981217390242919631593305552740732791512366599763535459914820566041914787161383816880948201752117880383071685487697909499995430566061599781867172871671311099683900091508276971862474814194512799409918838276946292757103915793152442598002382392850207320770991053987202860853110643178855892533047664413651293372589841018702567035379625360966665435163952462742763238908111165779116852543630315297478251523103704040714534977108639360026359526347088824851141399439587567785511574329398505433463597932967456472021878573648789629550100143873095496445760761165615013999695306284926242879591826362780991409554270906401545034931957617910823995488774262553103826193690596168546753872979900657559955378871844794175907357681279984564617937506955583892624083783068613125624323731978415217412345773680614877728868601358628766732320315371303790808872416740406966555756444161537345195959650005023148541537882987602068139531410926011634386437952005268725823026978132078167195691461206664435134642521773755300906022716829933068412284330445616408487947072387677334532874360567118160412390803874375571066000854432480261636153570989400494041950768059337000830746019239769328020533085578459035579616812798999915999934018317196090592959854034070045807555254768773739493822999634902228446792460613605787811375228329791264987762581561821001024744289306450859701259996661620654648930125925755291722983457635734524666675508044646364139292747715764136361955694082859533385436570101934672579283798328134546465527360930589987064217400485489046964234106330789118964113024224602067100538057128708883878434781575077398388441567411844558871475729029451757770607138177026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24339961177118580650671964993720832,114094805506,101209903619,3763492480381408740881655828996,302266581756288516842918405,3733781915305984538622387294728,101212262924,3070237586602492414317411734031,29856974740725743986936139547644432,25151356598886822673028006196384276,308312391481982579375968789,99062551062,4120019211105230444888229417495,356638134624984820550341145,301058836456188620449813019,24989077542822864908519858592584220,70456386216624323759461067773664432672,30506011840789780536712606355067425,23041728506159402222755218484400674,17039446328262478748656704012184616184742285859,111946928676,372358007887384040822149670,115170382375,461828554846790351815905833,3050356800613450062417428124203,3050356800613450082208637424172,24177890131257704209623073411109423,30992789678531565930422283925426736,30992789678531565930457468298039858,30830530399284500837729454481379891,1938453072505124126963317885601132298506806,479948568225676996370371130,361473837903443337249165884,70452816175774495827795735522111001149,479958604479581744309408320,70457359891139638563532955323616924228,115168023109,3060294170850303987673679401543,3050424501049680358194627777097,116242682444,3773381483992342438735716323918,85080734143412216007620653001469497936,3080135061992547499192057729617,5397411943328352264340736648421506170493899347,3773381483992360453135567295060,25475914766627096899847914417197653,1938453072505124126963317885607733932200535,10304662541229516724192954207572578,461828407164757958756635239,30506011848043778176258149627236968,3783299521304960605267365433963,25151445798269497118827035401425517,114097164910,4209150892753042071183292895855,115168154224,3723877189608053071699988222584,101209379449,3723878398533908723922275439227,3723878398533908688737902826110,116242879105,459410555597551108461859467,22717170333583424735482398665904780,3763492480676610742045980365453,3080101211478870072072065389198,3060299007143878265344639767185,3783299521305122734856098255507,3783299521305122776637540635286,3783299521305122741453168022167,115169989272,4248750463800889492696113746585,3773381488715303467134850044570,84567298716,379621450313938518376616605,696981374102783336583550534367036677165726,25475914764209097614608468057952930,24015403004544226548948421135438499,85080734083956028483959120700346536615,3367345621852282965716307153576,28883270503974387380156560709915307,3763492480381408725488492253869,31289353326164871647919,3109780340941191465814249509552,22717170333585490824875045145940657,111947453106,162184964378319173067663356096038965939,113021063860,3763492480381408776077034001077,3070166259093691429063660081848,33650104151658132509371,3723878398533818651929728488126,114094019263,110873252544,28558900526089675536221329599468225,4549820300882864046527025410208304708802712258,461828554846790343225610947,249922448552422044946299815446302036679,3723878399419406482655862362824,29856974723800044570495402229895881,372366714822651027402134218,372367305118461386107785931,4209129124560900398920001327820,116241765069,30506011840787714231125196656087758,5397335743342004957008384139956039195459457743,85080896313544063617944993504364597968,571731539559820266956078559138598772413137,305895129976429694563029715,305893801864919384413311701,34831632655246777520855,3050424501049698372594478256858,696981373615926283982748220930853237166812,111949288157,129370264635518837758989044,3070233959382329738058779628277,454574557099129818909020920,3624823851101936661010415194873,3733767407458171298338078069502,297428516934256594264888064,285340734711801393967174402,189424401348636873194902144500269454091,691534197289090745499707799550777822417681,84413117695186279659306161701256827666,301057360662648111433388819,463037331795290337393283865,10385851611652834860714722671235866,489630011036498777707057949,5149859945552664878946520334322370382028654624297144653827790552109860,3723878399124258614864468775719,3783299521305122770042350179112,70456386216624325530816945786311742252,9317956058027188911068416241286539404453251273538647954224,32470161148251430589234,454574999821002989960434484,379620269776376397172642614,3783299521304906568672933286711,116241961784,696978714916565614411619260651752140182338,3763492480381354750475570647875,114096771908,28337117550869238256454,302267467254038449236808520,4576057476125528906,295011108088938300936131403,272041074722333990310548300,3773371812585659403318149387085,32321614270791040504655,696981373615698460698393135481845781009233,232139437269527187454071634,3763492480381300700669818606419,302259497323733320948093780,295009779797257605867541333,3793203037191682791817545257816,3773395996563116707419159270233,3763492480676610709047746138970,3486301506421700763513728799579,470287197922664710911759197,459410703171527897864082271,3723878398533872701722326569824,680637185043761743939122031412482794525537,30506011840789780536690616122512226,30507259758095331026126583596061539,696981374021673534231614373698323306943333,11330139853836081800205657275473748811833152361,232141208409159846461412202,374785156793719442012574572,3783299521305122770040470344557,2466254643221995685269370573678,28558900523671824005096054224491375,468280382616925646485327670351186534470513,2515764992124333326563903804275,2515764992124405384157941732212,2515784337298990773607721866101,2377133843235266664079709705078,763345969816072636750460579405562890805908394743960439,301058983453634264909747064,308312538371322039957984121,278084522940520851268703098,2377115705658155273135950140283,2387030109256474025168583267196,2466258271770738362762127217533,2515764992124405432545580159870,165508926833421732786124024034107593599,2278072040624667082946726859648,2466254643222374073399976661890,3763492480381408751883483222916,3644650234838908650420291539846,30108185147923100734343,32173968282603196322696,32174472685761461818249,27451601799733551109002,33945288098829181195147,34535439789602838221708,34535655962384952005517,29517817253581004346254,30107896891158669955983,31584104822205691007888,33945288085635041661841,360275538129065881879253906,360275537912893099765470099,340930363831959589640278932,442485446296811935570006933,360275538129070279925765014,442483380261475680100225943,360275538129070280194495384,336094069753274360757031833,319167042135229309839872922,355439244482743809409618843,423138205676134613663028124,20203726411630141056451534640911262,285340291935918021595534239,272040779628476411782599584,253902021312832249476518817,372364058473490014717514658,454574999821002981101966243,379621450313938522672108452,374785746963422407639733157,1257898213499540007081870234534,1198400920284492276967687263143,3070244848864345375677988148136,1257898213499503969488221246377,1267801729533547841065361478570,1257819624170995367112986006443,3723878398533908715125376586668,3763492480381408787059264885677,3763491271455481050856539722670,3723878398533872686328894493615,3109856503562975099229216084912,30911660032861337989466484223644593,35049271596843900279592537636475826,67796956609947007405797159546214552499,696981374102595161235098419262847787504564,493256788495342665231176629,493257378863210619048629174,4278468278593876283036271449015,493257379079431785848837048,4278463445251997265129083442105,4090253029095270880087980479419,4090272371908672979719595070397,4090296556919147956344774661055,4090301392622498481251604566977,4090296559280619463344416560067,4090301396164705704361229620165,4209078345839049337029869605831,4209138803052015969734732485577,4209143638755366494641562391499,115168220108,4248692427096181505826641581006,4248735956100614165207198208976,4129915473879630650048376542162,4129915477421837873158001595348,113023030229,105504936918,475112864947218479671546840,475123491568991181428036570,475121130313705348586345436,475123491785212348228244446,106577564639,106578023392,106579530721,107654648802,484794307758040261008233444,484794898125908214825685990,489619974782594029768020968,489630601404366731524510698,109799379947,109799248876,109798986733,109799904238,282920816586847326348252143,282920816586847324200768496,282920816586847320442672113,282920816586847328495735794,282920816586847322590155763,282920816586847330643219444,34536232493511633540085,30255578934535570723830,34682797512225863111671,4863988760683451386,4863953572553266173,39845795896732466615295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 103277109748756553959799447735961324858406494546771685830025771251168284036797185732936808675275135230831937641671492384285101710756135430206880188963871019928767518411788264304043627837786947056087059083700453714239643188821852386461618137025941817442148905866824361147728239488184806380227400349850663920334378008726439429566002147204131799882065442128666233867806880864271300688912866611306369475215099443313668945121279533966119045672769302789552814026075548975308744504658035197287859604801720238299130169774898616510247573684262860571388806847441820269815109867449553588308998019033357641469933645202290913159344022601988094584973005063907541327795275163220149186482854824471564955350930133756167243421480964708863306109074797470327946167022994779346115080634424469680459376981627784997225868653413340703320668285979894471498068206997174217574602938139303165914196316396949641480504233384505460839687330770855742804597162358918243448509390623938689415231920220737406063571744982266146576082253769632699204873794202064433726985044523386528784651483891843652079533835247594286318450293636148708144569890096595436095194456926858955398718067036044585089509084652297301796583225242051296130873839463612562141794018677511274546404924570382358462372972195383862598383248041907087977868636671930833799700949848117056137463457111379520619844957584968173387917934509256577751061929437884820160872281653222775046726980613072674195316074681579341556157891119149708315081388582923561119442009399006535334911642769962422022317037698830972448236223934815597977528299992514674276157439682864764972732748105892857835524189874801652439858507396703404170475136748188424076012028183986785509943781532977166856506717226206329432207577122304914930306719817545776084456128598626746773687391479805758799201056801543715917106012464329611234069213138001169096095596047835217638587195934380286256155259411956194444386959143935400028326668692801843029998437242295911800355205489290574944656973855264905703592973821866829083201169671699814195518844216615097126572027581100504350868864997725741271653606405796344010429070371505252018373133659383534469072018818594807838078140278760106210603020545928470122386869130110877441083006362287486216027098108173735693435219811376527910267453495204309593889748754405720115763075578125303728931736243742593535330347527304336937051857820185542177360573631156007183607835394649690770999865822050765431261548306048963119037568538850521471711584282920543336469894217151351097950236012710991595496280800609698654515666289772861396714285026964930978677100775747714387931726767973843188084979992283771450822839316619542055551036799039848428017335952730875621050368907969746423781933208895835913234115612752440013313441272517685538419773673462328761286358002343233103786950173352246344659924876848984858516120270106530604312954722066565448852026448039542255449198710936903295554636230675085790980998580969255125218605420338607781346581573343496834626375410504591818853857714526065831944917342522902248526179692238770300280969508036063523352070206185474408172961813794018274211372070202701524206561792565740828079423388163295069360389706590114771925776575806820026130305180452258537907225524265079866048037422289420049906820083828775959420137529249900764219729186431620560656897978885632993931977566827114241801911751815485331101945837556055306682809765031735148075532044848230936474565085695317169663610230581435270369847584073448986747253842887066493024203280193354930058197793152453505568091565047358345949383718752574285536636127828658710310844901163406837094338902767252947382906165700845101352659997270062405108667847340679167613840739754082945670681202931216098971871035555545794205155429683771429277158477922442826003253377413591363222779091460259788351606522514680395630481949467069490685812046309046118374071011734365655320949217966483218110723615532059096125133805637813528523275061023984058999533304512453672160226210698492525440144106023355240824287294525196666737462016716119215114)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4863988756925355008,28337333750042583897091,28337333719256258319366,20284796639806441709977091107197962,454574852247070182097589260,170826001184781784651494566561061016591,1267804147680352996499180033041,2505885652097600298778958631954,276876482852898319552910355,295012731564541987458782228,3723878398533530386369204687893,3070237586602510439716138193942,2476177510334501907366596383768,2436534410725430145565474788377,2525695107773648276458404779034,4576066273292424220,2317670402747001198388252251165,276877515438073544204882974,85080734133505068915752721102109676577,10705403166358850700887272667791065811720246310,295011698492852656843920424,302267467019820483630142506,1377629194593401295419422526826369738511406,2416735833167915194939288753199,3070244848421623515705372251185,2416739461273719753907621893172,696978715322273227600782983254887592301622,156867889997223168684656616128699700280,2476164203885642158507327034425,2525624985795799388758018593852,308312391481982578569745469,3070273862641348312204681221182,162184964348604980624268238839980659777,264782796933714012697236547,308303831273901288814613573,411048357058066173695497287,308312391481967185406956616,1399406601462274136352246328366729336624205,277154422952952319775224271699651990609,277153449070441320806481346283101099092,91546621015,5709649634589860699391478786239914146945471580,3060342538067312729345789695069,10304612958346393861710747389564000,279811905220486822755186768686405522530,85080409565416876133923917786426348647,25151386309447765522154606459917416,85080896402689045958799755536240186475,696978715322273223973710376501422668944493,443691420259010822885676146,67797605706495996407872655087577994356,102285612149,277153449228916991009379161167478527095,4209234309077209236579546174589,2416745504574418062178744145027,3842681951956134581177951196292,1248192556024252897750059400435963356154521565572306060,3109856503120181183861853426829,24989077562165678022353925388539022,4159633292952730481638818845840,392916535835196397548016785,28337567983399742739603,3921925832277013384419533460629,80427868072397680304756257846635304089,5174273840196140618334971227265175119138002074,82955900059,3060299007143878265346250642588,61149356139072222536005628373580256413,277153449228916991009307096971806905505,82955768994,285334240449004164513961124,80426732138609165279380033112810230955,1257893376615039338133994116268,305890702469599640033039533,3060328028448395935792596391087,3109858921414632362678089487536,19148892559436573398894741836928178,3050424501049698372588841571511,22717170333585195676965467746669752,4040787420632753455921579234501,1125473186273193690495435806302118689965776031868654793,3733781917667456045622029194444,287759176754980183470413006,2069121502376488532258625379062502541661393,295011108088942715088803026,17039685887048791119097532441885587752400950485,696982703249649489134464017534816590238934,5397357526731373475494443725714463767805498584,291386101481450518387627226,256320609110236663533704413,295012731672674566862410974,2337468980304281992636250887391,2436538037945628872629344212193,696981374102783328122250460749541778822379,295010370201160965587342572,696981374102783328121069797064632454517998,1328615238961551985241418645183443440243951,85080409585200949090504828480282989816,2387034943336042406934912079100,297428516934256610371114237,3050356800613450062417428780286,2297893588806168727225953850623,286549217611371284277499137,275662537807290264305571074,276876482852898336196400387,85080734133499023252970383310096471305,144902403888464179111295630985744356618,15578742729772703643040896451089677,36455018197933184128276,1285060426603059688528929517060357298853142,278082456760941851757778199,696978714185903634628921937929201616295192,34831632655242214118682,277154422952952319775224271699652515101,3377240671421038765167847544094,297428959638095568348845345,29518339723916216669474,24989077512599129068293971209983268,417094461859621027224687909,25714123101295973877070237177899863084182332897270429345060155,85080409585228759254296400410623382847,295010370201167567220512064,19797899952564673418709661704131906,1372184672503469469728330842999769879418179,516713542176878468666013457419403722997683510306693115406431950160,286549217611371255017379153,25151356650877569018342764038395218,222465965398038981539829075,3109856503562993133419739551060,10225193418219527299371861103900852836386578946086748231016,3783299521305176813237878625641,28042438110221288936811,29074879223030935065964,3549179592655148397,507767735956113064852329838,696978715159984189434856885181354175927665,227305653569584767202825587,1328615238961551980399959892471133040022900,680641835962245996215470781043838336505207,9817300338970560732908300782048634,3733781917667420008022474757500,373576969978889226459944317,696981373615926277933396179854709102351742,696981373615926269470915442552304879703424,1285060426603059688532029074533869735122305,696982703574168047623575859793126546118021,33208084954392925541767,3763492480381156550297638573448,67797605706495997293460516603259196810,85080734143412216745436372754323117451,20284311306857666247520482303677836,5665069925587676673362733793092482113867027874,1263280360142152528766836483055062693713316,206045917742718942024021449646495733157,85080734113695610434880810926968804776,85080734133492979066594167933251491246,58490900147502390790198005455315539375,2416720116099134423836301366704,85080734133484510092530887390011889075,3060342538067312797528396535220,85080734113695610434880810926969329078,1328615239529489181629569740785372501120439,2436561009897618968197820126649,276876482852898333780481466,1350399958207261850079543686859467413657019,24015403004543931401038843736167868,461828554846816746537981374,29856974740725743986936139279144383,3060338901991577922423774582209,3050424501049752422387882268098,696981373615817302942164531988236096935364,380830377250577804051322310,2270449032992933821782380903406934020232655,9817280525885007812789975659812305,1238086335986491268133580740050,34481304692310739782954165007095252,29856964820279730287453196325000662,62276107467147748232643990811998510291053158996045869745509853,28883300220580402643788181124978142,2515764992124459475741108606432,84415389364675969903850071763343513058,3892234614885201898028365321700,3793161928547610526922280998374,1562661709797213443431865141551856916338158,4143813095423579631,461828407020607583086941680,5149856654543550161683992724341387257647420915510355088554293553468923,273244834714925284021343740,3763492480676610735434146158077,3050424501049698372593137063423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 111983770373714871435352563952223710547826614083083570649269363021735352214646259379037261157846504865616984269607466412119778192908676421336107152841174747215677248893755719065591651344773649055964953686842428556230723979252929659439713183097479642966138301415290018263403660377828217124670061681225206120693986863354431235610825823544849802279345117639745148119333148834452315045942663346043984681317185726440676735987749052413499899008027530106645899240433048699584281964625645450251466725251638740427646909624000677381540003558119592091898889879565440776779463774053124736479291055501917584369312951928667170985048397268641093089163444292831156433395132022920146444522998986397747700075946263467089240664387766362501410931375850606323546996141059367459276162170372407293360292826502973289534570597609477621503349010561103786184892433370957225876699491130309731443164535839413290290677628874135183251862979918624735426325740177625395844602575576570157407791011075598505681667889229565604266836134985073767656139841751346051247154620629376708254470417023246909971676517635895132273745930713167039828441666219775018547723041953101211005383927722872625593258730085726517256714476510468607861309142395815230598246589412105570458955276836565178477262541785937967985572047478644338658347935464622498268034108064186979766401127759592274652724939937211989540033407384278861178480216699274402386539751958066187709196429004633942060161457362865679657237921118557766986506409249345813300090786444186756716557198248680216723485881366821553541400744183318769449864309857917942709199737383854986879625741270724132418124190145293948704689210860075417223974501539964403613226300810916815562722389047138523911448924135626858833205218496938058804111480712962686719954419195838342776465067597087393415281447017259380616202818356319108219233548393582365595718156014766574822070143410624210885679309973973016095033040809779412486103182463736372532706796506534672926403398921325401829016336747968917740843137458634229169852166863002567245072966726337381423766308557595162265420100518445936004763282322633017247796913776472718954904772458810210726239629661395061254804873692182066971241965738937911845719669703957284033656638018662702859593656115511439877246577910916369934796468989297133152772158857872123475421703289394703638006110521494430860066924892417822648145871342199063977752270704239717733254080483082630357391750045346090182768030389508232906553893061175362342737969992834086334247631633924739650908765675033185653116594820559299259512071477245898438111730564421965464242769780087136789421222716609161065565943949120251334450012704297339500745141086890260792081047021632780526968792674351790222743559003357036513615316007480249356167974353508474026652281280056518255420811224621400022500777277731913003732048680372790003811584301269770663777100184683712789562199853539920574580897705711477500213458185389583466320343021140003713018087938420394101127074590347400684341001284197877304007457264337400492302899994716523265667387038233245681884021882546124149048743432330940235839266276538102356341697387950276779803847752135108061818048745741631849684841327430282862785444779350479529650776453791584960634517181886273164388119597198728394454478053543365592823223608676668034328729038569970468013731001447369444433974349865660028303922982493587656080799036209817618080838405470702680464612671770568935546377054371502279063658632224603235452462621933652807949212737322794460448686130726459648239313116295654645765025429862421966755812899308007329497373901716385238140364364493201737008104)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24988522910625383073479552463050240,4050661917871631396599383660037,3050424501049698372587767830022,24989077562165678022353925388408331,80427868191265314913304215336900892176,93181881037502758783444672280761246349091487618577,10142403264407387126731452154418707,23041728536384761700718761183352340,305892768649057679571949080,305892768721132865795921434,3763488853161210035830299432476,295012731618629172311758365,165508926764074115534252844199817778723,3070244848864273304883368334884,455773889440793453876876837,10304662541230549831941871387678248,261155133526676654541411882,222466703393909317098968620,20365421138231644363140675460994606,24340010752750362402902629859857968,3783433726238289540885537297971,3723869934872201397276067010101,34241282748907394602551,32617663014660034663993,374785156793719442013099579,10385792168764824173152388099905086,3070240004454149668973682398783,67798741600669224645452894423341995585,303470489268775985860318787,1383073708244919693518825412260563230987846,42187652673967430688329894578991903749140362885057409045187778789370959434,152367255374054305724067777887879167391407429326413,2227012519653604516969650643044061765899854,224886768498103292825081425,232139437269527187453941330,295009779797257610433042004,10527215014066920793887280893230545737602831961,1328622551581698688971666663038947820574298,160191122354921565875793815566815336030,85080896432393560500852723380489983585,454574557099165003281634917,3050435381382074904257051629158,3050435381382074908655903446631,36454891947577822189161,1257898203758920411675060115053,3119763660248158914107237439086,32617194543530491057775,2515764992124333326563098498672,3070233959825051595825124316785,422248705955444,1901671769201714720458137409142,276876482852898334854223479,2416735833167915194939288622713,305895130138592277502957178,2476167837747515529981718926971,3050406367162404153156858975868,3050387024349290319090063021699,3050387024349290319090063152773,3367345621852282959114673985158,2476167837747515523384649160327,297428369414349415783274121,3070244839271966386558696986250,23041778062448813709110373809428107,2416724952687964710671736805004,23041728506159402168703226862933646,7601558050696443016214319091137970288889610540590601213588,10304612959555172107361790160672405,479958309151519384916858519,544511608499847795289598624654777477371546,2476149696628070683185024571036,79761955851730530245056306885221881501,302264220284781517201020576,391706724553847431879595681,18662085000253069805386085647259312,3605031317583332101338256774833,238184952586128548187150002,33507441984720455725696002489423541,361479003099883561925351096,305893211515041631793321658,272040631477986096472168128,31288416254140858668739,307102579966384845933778630,20203587762345741436195890270312135,29856974740725743968868964479964873,2466258269556732706572237543115,2079966017986579111548333069612506427528912,2387033729982914386746694342356,35049241881443712377145271124760277,5040545601560716992998840440027482803316922070,3351078359224915673,256318840042486368486102746,374785747035484401603122907,295010370201167567222085340,36601619197035313534689,74445774203715786664649797383481399013,24014927624686742370886763183380201,3723878398533872664338930374379,67797524626382444011397843746247808749,459410703171492704633394927,3070196483124643542324197758706,24015373314535170207209913720805108,373576969906822826396653304,10385792160306032874741118528526077,27585225986602111447124855753578239,281709381649664939238496002,149555675508627120747522684244203804421,2069166696128345225447508863867476994955014,33832128924828120125821589575046919,302259497323733325242537740,4090301392622498481252409874189,3109856503120181183866148919055,17039674998013049738214102396634022754804242192,24339961177119318538453712347698962,22717170333585490806856248589948691,3723878398533818590357076350741,4728248040542916470460336760747721006661179167,3050424500459348492647939053345,924931777783629687219590047155542843048823326352021301,307095494705136548119058230,27585225980556892053241351174395703,3050430544645670673623737472825,10323243193606833109676427832760061685030465207014581933883,17039168738278533469166033273963432281062184769,555392667169343382335576779598782557099843,3882326258719940343936451811141,305893211316826068484101959,5709682301696517132684382637595283649372755789,3050406367162404153155515979598,304682366567314857698269008,61149356139072222536005628373580420945,3060255481682175350000681490258,304685908918776304995669845,307104351286161486278301528,3549205980934084441,37635645810052944598874,35126834603619243169627,2387032527107716926675613652830,35569556421802632583007,1901671767873459075158502283104,442483380261466868974720865,308303831273890294772242274,379621155166037737070303075,151133585935835589569189732,459410555597586292834473829,372357417537512892522469222,272040041236183747312162663,459410703171527889005483882,372367600176287969400625003,301055737187024657055356780,264782796915679820830971757,454574999820965605759784814,411053227052551430178740081,2971186666095715317053902722930,2951402603913293970901254084467,3525789856442185959491767670644,3109852876490368361153159927669,2268179400643084937144448980854,3050430545678850488933465331575,4209143639198070324804252407672,1257893376615922043660958734205,3525793483957514632296224036734,3050430545678742395942117087103,1109328479248702872074074789760,4129922732009214690340228732801,3783298311641415384663353431938,165508034338067274143738734399155345283,3723878398533908750318340183940,8600633083084024112648552952436613,10304335654941447557899518831368070,23122858178429835316226752189699975,20528274684314353165447461222389640,19797969280835568923860868998010761,10142403270453049909069244167624586,10385792168764086267347447485273995,33831970449157917228006705197619084,10385792185696870026159227760056205,33832327020622881016240913838643086,10385792185693475230774514389129104,33832128924828120053757393903425425,10385831803403870788840456084297618,23041778062452503310179474363815827,10304672454430092956103678298134420,10385831800987052239343518724790165,10385792185695245956060604315506583,252574171982455164671260796174225282972,24015492190628864643006710911539101,10385792185695836269885367168309151,25070296340730316931745904729921440,85080409535713575534448336886492698529,84415795567515960144007297550290392994,170826001006506327374966314484598216611,85080409565416877166995646704291878820,85080734143368688774363780433075672997,85080734083947566003203784101304637350,85080409565427757499354152972433266599,277154422972770233947747054236986677160,85080734004719403193737504735049455529,83083646350101410149633312073175144362,253907698650631607918955630976775788459,85080734083962073113039159651401111468,57163132643667681455728475384666265517,70456386216586847059251190246918002606,696978714186309728532488657483610155030447,2080039781052617337283866620197561972004784,500954137036049498684588010755249750546353,89892967113845390512842806588335092741525288785842,555392668548685893131951695983097139042227,128617809089700860333219428829049656055407378110393,1248192555934793988723529972610682611881254232887859130,1248182324174529051580930222212465619796093981994129339,3138931042638668686165800436755354380098185255366554752956,63075383566513484944581720876392056029989186905497731722254269,60664682252001687756168255950697324383790985523155014730848199,305890702577699229794441160,305892915610443749014706121,1198451699891823006217954695116,696981374102595161235098419262841076455378,9317956058758073430759218042018397655946250032988809205721,76337109623497718657709129788471994581515032386769010393487323,2416744297419774144188359546844,11107099728096437515142092565397331026569598944,10884048715314325628384766451984207245547149284,305886274782577213576648678,1034579369467819038841053241083052052125671,152367255374054307590207914121640978149123480033256,1677068371670753600593998911891938563758063,2228535090779325331316591237105,2337514925536680037839022495732,2327604143402473161752815212533,2228535088418015971499210840055,165508683404873060615809988742023747576,2416735833167915199338140571641,305886274782577214113617914,15578742745490510257565925365520380,2060180078778338590842872305661,2060180080992452322434877003775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5791305254914213215019910101112356996213109186910170205321733819085897745659466760025951824092401022335789128402383028774305307437006290607691576538863564303987842071933189330187159566324703787914408151106685249867723532391762822560896230849423677602265576860059433578189292195260378175154171867469935166218751649372894919242737986197031366986236411206979656063696484218440495502077786950492917842720517407425593455136675533363874109174172676513496968898740431394847186713985498968899054116265540409732404729646685985080450634850404283352422993493017239986596356745633134617751079449342827399983411851712482672409676125076429924633997199276577283595579776159906288307647145260358466342361136510596070796018452351330067947945379466433038673418758463657781708894419074795833085466338589505731706453338789531498635547993128476160673772844709370524205968508418448647172318108427561421497470560313504549418372416784379274940861851714429407786958678511602018150301929375084668404360174076916124539979783430668359711015366869201535949976106138171479469592207783997136362384988210331402682453024021284738159717757073100997987505665084045017865023137034628181080112809254796680119148604946245344873494754702668113980137114323583789962394522033125281083555536736376077928189515018528187515127807747622830509603990466675586758626832245876739018877182694989232707480451408617299758549314992228382273619555978943425302230897396708506426282425327376725761723738144474494115776187621178419352267174447279294208207762759071854157688049153330994181417042957555977219305627220411368439188322646439439814550474493174704154302143071011477590278134794906716562590475185979849463225913207100872701654022152060712185410872736349178775432597947957238680244143748672426437295502826097497423186864544835904333797046658802212041236355254225660888041263448960055689251580018555428181685248100921150055573646503390796212128885299645918870776442897760956819587246989537085225992555233899806737116083485046314848863493856656458055435903030184167556965780991660379788062920664900402215721997132605724160849625077912533103142972989752324096494624680866043341315566059372765360072960403496111143137942892378400093076639212989762987018871254986009333262114594482414684407612806592076650352237990953779680964993312599455226230338211279874075316365891274105342390641766624023354385280727208216595761448114584940003397020046965756597954848186001824616128877585767508311919309339440881086747872646672838246446596453473947061271745333299201232018077824625172537271268944637890584558951457987734215890290389030093672666159236869823803238705212101224483803448734217956107750522593938417690917982278178861912705680153985446296372567053158474854538174499629749627273130596549735564780120259552456273155581298916888457028656949096100505347737773853562214755627552864744512374359409133382243561085973068339435006569052393105562197548221230075212830203438607313457103845692428081994902008813459877663808569415913101922608760380033061069963962349728902269096025390604891795906728675449676440541447680897679317955156248853587334948472879354704734879567934905635644352313025187026023000130675046783830198084543441150881082877499974706709544321904665017078595198451683016650635004632953437047711124918267467421240791094911493131838308410276192599296275502540553255865074947314305343250164752460083730927598573740799586389437946273316652246758476172841086126082790405125811784780861396634843358787372555539957499086078153388677539847748430581775900961005737394584430838866528351690142232845507016437273898998912878086697486372695531847490913403089188005802844133118967213528617662620507866159632532506015375323570776317391964076735948393590076576202619152626412227693996325159931885016336550832486061096850016440267210485200771440941085674474380140767161492757873375597562)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [281713808976379604833343490,27452034198047490152457,3109858921414614328486222698520,10385792179645156549684050672261151,3109858921414632362678088964135,84415795537755828520043395090938599668,1257898212318209692665838442749,6302295194155570931714910136838661503456640013800338889194,1128483882054815427291976250097356114758292156196821503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17422121455232952700594761480309561093142987147980941175361395082252850070680702896896779012576255567083964036269639057555938307696702607016406743667667005548875238392877008516968504792033535531505743477093829457107468351413809939584634845823981163558281514195129991559808797593345001133157805390772894836348814406145109693360660516831738829619333272637975582421421010932977460881667262957116280102474586200276890197840652001597604066541213743685167794716735763660487969805249592504175532339026540689593559751276904525204951932274230429560592792566069662626519757735989036921684041227597124515428148952558622864275884366809916874573780880154031894759622071566653747207160904421481044385395448567448421798268306856582247723005501694771913500930486165391497876130697249642118528663552257750374906109755514868371330078554199765627659835851106790920987898144597457001249019251008140518416631305050077950375117645649618502887574372038394426194224115829472588954979028866925463618539969824729972921120617004811070183480494503492473871767568642856260398866195340509574710024713828914826857660263210561328132447373986468639733665258650839263845906957794650303059944851998101588938650809396819037740020501360912794422786333785271628611276193065173734350193818030927795148806952264117533085255644907348223641900713747874587954125685251083640789927563264747119915998021673354231035867641143280198325622921935130482402442790658473641328424904713081517993777391252984735952660877437791631799989367183049398329857692292338068056980365012117582084207748159191161100108294858333359027143885087284447415821013077558971346837685670965902109761371463247154271191495656915464064241593067733383813960893170774887134298462386078109611729048326504229575327113894722632617155728619684071876320107931884660854312540753005284708721132457761920483485536643534136507591294478093856134647694114699516096833955328030483101949383996846251169307074525598316425675369660043125914670873579390061166013471237689517869178011380921017659983118501624677308848794176076799710495593563639176252675312424477500740428486380514846701088596345658704189257394397511822044275670364863224147477340566314177068452114743529753546419290318271182247288097111652388303872575574319712894971206451520278211029938756028583170364544986899338327680424955224208893652766785674735063556534016017523656822599748285210230644891422033985820134682009579402557545810632734942188710791021585732398490078409968383626722223471790889673323092111233397650211837161587693358625885447717301647027883647270607139920874354806856024671713826417025636288472751000004560755571335686303034195021355588579769001691334397510312158755603443097162253379345599236314838965266363423652774435047596522760824561760036435090764004332160795086912603500174885850131857549734105267747814840283373092135068557366609232112021867003637214139530449742115418943231268541377721549267369098217944)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297428959638095568348945214,2268180609716298340578940165053,769323143817775159777755558753047522786420183970618302,3351078393316219840,3070244840157428127491186432961,3109858921414632362679431142338,37340497948865331534787,430393531643407235837729733,19797890041790804217986280237177800,232136190786685404796591049,1851340786573205404646491160354512563903435,372367009952535204732902349,4090296559280673508740310440910,1065605694123323202886403400936096342299163153603369938,374785747035486605189782484,10385851610443466391306522017340376,461828554846755158048349146,10884075942557275600637191778385415789967580125,691528875508913310793031386910261880495073,63079919600645620181841024996126413086758209056459001547594728,2525695107773648283055474547689,1238086333625308026694462643188,3783299521305050719057461844982,37340209683300512242680,696978714916476429529413804364936370363386,3783298310312817347042902776828,460619185008155899154177021,2812787166336308824630217808894,30911541116865416832086569659440127]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2853753671035533849271134815755657801807820604401630044506002995130820564678490632432918981887001801513153485145985080054988114273622204968336361365976761013976086260789073596392998313320211768446129852675814094074919765602578739665466489732090837581426072831462918852721879767164395698821119577296062299095735308374088174505916936082623590687469768692052515930190625443339264071201816839714662731988259540765712129452450841135979031464781937108896922250874411605958405022685303719088777418784547729612438548880973029333708325774866797650506357837961891488233668609122638528373465469636950993690917266769625257850975478221715621241010265394701915391384531592411123801857559447536136490630272060341970822192832405593757398744951451889834027644890049857406432085148511062341513000260730247544155838220092136170954690683505873061360245422906813247978080501414661986144201920509631186783833922372175186553037726783944631586964870172518217693629511397048768156864453534593278551545234108227468314603075162693462192164089947526969671039413632076726350734061316164586309453492770977418970799285475455622713795274687133388079082386799296362482284384353700829508806278429501025298815644031164375816997407104239083954306026861385739201032174549333966454142042143435392672620869276363976401418530611157281692372928125912093522000993775558392291223910214795708589206742800668989649060718669948025344805341385088358872425490258307367848397556150271071624642528613893169742407843945998019610877370911599144025974444231136060392917952051378279039883351710196056678248184806172279571498103457694237628240728075575569149771912930250955360270218011790990923770885974600047061143444458187573209328420376449310454574428379329252210133263357433620238240456046595873432460589639385808348119653859997673210266250023611929005408898409555996753653552724654410948095753657013626816473241669492349395003221873749924775971524320835791798841169527896708508875607781673124475067075214217543058040677369760181916700623832275886740434837496731736791567306477563996812985650902660228995425621176110059152240378422195935642742558477680016547208960378523104721540822582719721212749007025057170125265102867048600729020452195507294623836984524862950816948039400346253836042513360480691928461664329055654714514702514572385269204845675775315078399485816031518646792522840624485173869816964122673235638770613112150720893537761429360972095853826615969550899937419911476432328481148406707052470968727027264215778735473452800551194642378839129272424019285504478554031743307316917729720497021568999218632629325758330393625503411532091062822336087952515657447197836136741720153256359869997810266517564426561451798118269638446871647624144187145605566408771285462179272647233619301554200291556982946509046894057824317173001479532279846995677139418288502225209773977697950433741985162277507598266197256087748185341561470)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050356800170584100455439965184,79660314508728889415667009290302861160527194921987,3763488851832612035582506212357,4169484819863274087598871452678,232139437521728770345245705,232140323776226382017633291,10385792183276066169276841876659214,379621450331966117467986959,3060341318957683344359503993872,3733781917667456036819493723154,16414747876708414693840244525728366704894450710,165508034357877941549763662685065452567,3367308141019678070733075487770,232135010051022073519676443,631635859755516942799583328910709858901020,2505877187107439153046144162847,4107678716832422945,299841940706251253621759011,206050461398655715811387715161016572965,92816416381608501677053037535421599875445847366700,290175847027696876595223598,33832128924828120053757395245603887,308310915688318925056416817,291385954105731089848114228,23041411559657060924858603296431157,10385831804610435407199247631424567,225993748123297664182642430146966756408,33945288098829181295673,1257898209957062497617000045627,696982703330798950301011905231397888138301,36541644760454203884309822994275114602099519560782,3050356800613450073411470662736,3050424501049698372592063323218,25151445730569651220407800007072851,3080149578991026780494838078548,1916655063575693999305181991629208116862039,85080734143383198392956350007671037016,279811905220486822755186775288039218266,61151384419650298246720488980674387037,11107099726102352043421421393665191188419845214,2515764992124459427351591132255,305893801648711407458753634,151133585647605209121987683,30830500685095895032000235791359076,3723878398533368230394339826789,3763488853161210035821708483686,459410260377623521054334056,7553024066607875774782172340155905827703748712237121018987,28558900526089675518206931089726573,272040336420104511019818094,1263109529519919333469038687911575927820996128106651898999624114532812771529613560927882878076,1377590642437669502714164668906131627875456,2608810265731778947307297650640342766530033950126259533382674223730164087524990085,5932613523785493055331963742084380545580735623,38873223790651785550565457794434613522464516544251821204988570295624965263,2838469393655290937611982530859991140706317125533679000921444434915981043553770658,15603934671473354266494412053813899488397433027634500252786804104266313486599233379621,46299113992825250196418563662524083354211455266676753050860324684580609593102445545447924044308774789404857113924,11656962024383375257357953761332274301982015396569424757317658987364560170024312184143,5149929081855495615589714695720460554287143252120334329625801053412691,4152022687970447066244113154953417300168992130649169993407746267094357,46934463523704168660325044377131432831163032490840991603481062705870347611,228636951713132569159215336241859566940,475123490992455653476343133,69451619251206657682085182072671920903651520518849247960580159418983391820733231582545941313095933318,18821509658855431518652004280442680018204961428897961764699692374592115327937830362614,1434226520259844317030315945737837758655376506012322528397951933253969012174421306765876600316,96249312534083685875103377748953741943935380396468104036203832945162743088523921096475439933325811199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5920630819934775335365695947430873197363921449284083662559835464167914585125770230936593386624177536267140120591009546388480922312985225605676487450468593430282498039784310594268632187443808722162806108053152238584163577354484523005137840761004790780160371915987898772885895029035353580065694379918651514529445425509480165420512340346668988268024236852146732039474331453506625953458789232009722217156148726939341760932877085207197901584951897321861620621116774781184341489638240692844858386819807564272265457969263185056753007649081469195908873612876713440789915141422390584124006706049269409587810496430554265835436830875228615565550017311506298817713185118146860725341510236282784365757636310470384225853694569376002466133033657222479471276283526814470758709375726627066039454154079716433585125957397361890476354200404977995540576551857613895560784928016887115535115337861597583019241799239560452074037597661137857517944852168501593816334737712370169010858468406985763535478959850218141195982580789100546707504274502514958264764224955860166141044299216390995737274662449976764124848076624701065845830923674837420933863376824803446452433313394403323236072014839716713729022449209285383932242272023395819077217275056811847896633461512199712436509520954034668012848587779207532649666223767671318368279196098929140459456989353483044867680523298346660318171194063627725486023848052638005834317890760442072726563423299818364875917433224507788952053577480427827120315942161009950918204156937398502339489214990397650040711496569093237713700341591200844351324750522350405739442666237004359275344966578893406441001552341312307730670281188730030301154247996828360380919896191158967367916063710253345117695945019753597897360344031189139977533800390291787023060074461837301917281307156036644708981492103437663726403174375037433496596204248600123135947005127084513965766377472168591153208858437695105439144741655337266783012854144045962442906114528653271879668146460373562324289256487103226403212947083365045838927504143123932523439878852515416554419130580739110888784736477773771419222522289461953463417548572615190412429341495263807839979437482464926422326078861201977340476007195958321748887478739092944632573906327215719041750043194103312104965380454287104421969147457899347255825965666961015508816555431061395789136903515541240081657419572203132795620641171049433442162646162360749249219344284192868872611228447383950339649342673415627648378729676727061199101352205842196876792032697780659081039538559472601488855248299596874590693760368369435328378704334427008907816706551933655481253939955462970571056714784446868618315878512153409010841110993768924224528355118478534964761906428035696945070315121578418390010905970073751376560290688196049769640237590160581458400499921595303446663203888214910919188106358722028701243548976198551852484599483295311274523866511179988505274002864761065058117411415258273608234024458931238167806006424465113896737700639410038315634761410254348880875391366764281544289048578)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24015403004544226639022612706074362,10385792179645451697589230561959851,24015492190628864643013307981307821,51628770029452610261343877917456690858706176491069194395099066,28383391819389737567146916105566706131978035882841167595613422451908583423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 757832390444740500504559695160155154690197331007267337789241200874782041240043108910106984235661844938181985633555611866272828667673496839550016353114327127087051437231617617155151024402421220325778530277897508215840610876087206941663726892796857254668826367981581490408846926006866317456348842095857863159180964643199797050644108252314512972878670228791545699772932416096004711938157562609887955809682929596422624874676056001023646070527164760211913793581941907150349705135850027978565634817296159598207924128658524245526813515824309084095325404605644841591482924749877041902758313018647529769757874353958052433260359442381840168152703089401789360986762100082326990891973036325200094984685602191546441785863176520892793911215450633775660261664344307998711106348768312771340639408715725230181682292509313716951447507476582479874325283026089338812171015904141279454484864472597141632736699998793767827224169918928501851267329046918578248756245009547286112202945548792683116106930633405565394714233041384001195504636973088301186346519999684270685592823469500074370335617338968434886493602994305275964973876707030801664880473371440116557302384930135433929504898519006294870919940997263596659339250699245842436827824414488632519939146568702028128101816967847770373895074154152615864403488028710443293779564873867879966435496789438477081973243936468304665358457836267994976095208130804093941893267016131195279207129738873185781027690296577431258602448220614763493972695889475576603268105008103196195340769934485031705461834901972532448282165410885146022400838295788938313784382537257738112662010865656543669062011546802917786858285155169230142837034180686367771902032041226068733238245027151866361049655515225291726483635446761345448517458915133408188350351334716054011000596886025795243244198355859352878495458415511477353026823519318712446376106893402912968749505885987585131787809470229347531984850622825066840836591016449562103020651170674384726625956135519298034224588745502427808226874370713431277173157949833793525031087799930776174245641432173691334266741934911014016216320113627499247427364641027422199089372915213572032180595283872536222160409128212065792111037407136375902546505350656349024825255974004263057236217968020589237286239520253710849655161217022663684343654640718572727626628420469809398371217938824955260291616811762581313554392707211643586582198461510391378276239825132086993493838734572006462092277600404855376745833600818086247721866428570343861813980067803100998247478043564215199368316477840291122972371691827499023260562156633274697466875365531173705646345454904708203405021245428661858004217710912301478113978234663127264588742371526023222856081964057114255476009315377893556214283711957800630606656000)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [50825301139022316399000045310768737361098793970236161074044979,3050406366572054293003138375744,1904777181576552870308121063892466934766594552422750571349013091029694546172616968,51629088788523648864589085550720134438183652905786952651809279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 324550742875754378933032933766542276912741323614137695097515894623778698825705661361444650502379574341617031368395095382104511421988956502291424401061261716068017459772197856985503033392548478627124881237423274687840470353464303332160086725226201185571625123991219128397724610825851686231750328902011105959688464624695663998526207108596819055784141360453512908678751526186521933948922955578845692501665131530807507271782152988938776526380680774747088082656083136256146707646715001437038923337903269363010496962746115750276104154038991181031312087004877534744079808136416693077044010706335154763513669524607321291483266294611386935747422789639227788367591689823429428775554466653053447145062768304425386099700266503506708537801571737662466472849033459977439428693437926395620945494329215728892019641739932395847661449425978840598157537933185835377917363556029203089276295998031469130925527509486945054498450534001305210922396414601625017868698604981926311066401241989267770183461714099693348477377557847914010124554823955653329658234467744749705067132270245442448949005487921361024018612403482366958242910423941663325525448650092801117664422258822703003969336164362096203593095406826374243786521824107963974614584851716388300581431217143223987966893020827253497292758929351906351668275039146086074408007523497793500618815494679470390107375607003701063185849356179430154603797189337208877942162812771964159970936006547189929488785174580426146680000767354599184565306853430661589637847292606039500605970750391257946331379685119049744979755665635451088375205488947969421249933274002668236990078878448274111463542289014823917185952328204317309705302990032532960035573609036485020884704264376897009196711602935747254777335813838564081756893587884527236290440737687240203553076827611949285798947548065310970399236776764169543830191677478229300181156424966708534672821097692446638494989931977337366028883395286710134977382547691372001088406515298914440298453190691617710098185827010846476735905481704091245271140251565924713295461819352956453953444345489137486995841996383544443944452868197542010531686332894009927863665656934379750305952072237302213125445069583058441155404480071338939795991286517586158798424259301309039338750489280635352626037443425762327016911895822460845093288103841480401493884198409091662479192076468933897915415587180765901155479736999828856029457115147518281594162802734372988372949679549203624993063117721175063831801808587145051514237166202779596751992436794427533003711556640929085761263853560756755344222156708421490034079312321673789427923263471171134962508649928815808700712005998228020084303091902672906977494942798401424226491700801789634019604844681351551543240242528140607561517067088791266602685328149794159459382907636940)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2525699946428766116524559081985,769311085983241378845416660917815084004920443632787971,28558900518836120726630940724339205,20528185550211311183105229380919814,84415795567515960144007345929339183623,3367314186239072009213235208714,2614665985904472213940546445837,23285474029140240649479316111663633,3070244840157428127488770417171,1377607923699847395715645959524531767878166,3050406367162404153156858847767,1285057764739137986846318266861391209177624,85080409377227021309897257387905950238,29856974723800339592247008747102753,3050406367162458202950262366755,3723878398533872686337485447717,9219876341950002701649574383915408401129537377699853640230,3070237586159788581946303750695,70709982156856441620380665348972848252658070177202847986426415,3644650234838854613822638236209,1045417885457652033969117699810419135357490,1328619227943643260345179929275338797883957,3109815400085126236027799642679,3050387024349236269293706846777,285341177433676756256203325,1677068371670753600593999074021525149098562,2525695107773648283055474647619,921985761389434504964881816795362681686267783190061637,165508034338052766886329406259382460999,24015403058946036005546125238116937,24015403058946036131662312263230026,3783299521305122741461758976588,3119711666549271614484414112385,574732235899089189156163456149957581737006199138886296,2317700629729882789383268999833,769333376470162461665463938929241670879231726591058626,11285511104951098538181693921800250080659153606,422945496532688975149869224473925309750799578206289078266203382594,85080896402679366139698865363563619139,10304583293725074915864007892968261,2588363881825619776139755794302974046423195195888369558920858339320699,2831117514419529015246275234728211824126330311779861863552483658267272030043677616,29856974723800339790335021191177138,3050356800613450073412544406451,38633470971306516417965095405953363474655772010536519591017801513669553211973173283423897652196016831556982350816,37581250520187726359220247327602368685133430421572143454182115639789269792776830432116396961701729691855466210303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 56036507422266331836937653014767895965903121087893852730283934161993549660845594934616255371422068728388832732353054104477992836566027623737315741807146164753943417159641778676583952335900521794510011426562550311980147851733439868807433012747510387233462992669452145957121298708149186453911988614501276854215961876338297585201922197650213858444604844094847687572733566102717124411682818435260484440680886827890870132714855125464311535397690165388800305050537677473676881213391882155082898423892892144499333987462886382345936162945657576836363873304754424595632757025530147752132413908490858252529376081220807839738090596555391327415641636642117035092928158187399464785414257817488334102252699142817331446268142211471239753197132427487489833758345252078924999267425797305946951926972976132556592391014985222812032589831345227894575650496220235474160594061775707327386971871668639111368369988125533747496830761560854825712310147288770229777746636309149238729389577775710214759093476576932509632115905280123478857381329872425427986839640913231443278293304252606410418049086092678895014196314139977311290038609252978469947933682495006323556725115245228279453125349354271774084657444450562073449137724385116041485825146172713804022517730505934977502231737093285223427513664676558407913852022952308923632254612329390185335747645727660918820344962262824879676916445701242949697167740534758885034437673453001373886938319928220898092723186076719439237234892411061556147802373830488400904512978200965097321849282143372285487608933213991222714842101273378953933077299035851962109976466131046763058921646033029389344993974254633850663274240958200160519020303026445034697590396723264920622814623033765915054309090567494536982623394870645781908003773191176921853772527773837265483841237954638602459152983183834051071102767886248778441096440927992802462695443719525390940198545748212687731163619574858384243621561869238518980757248438611731119511514623465390513878791832567889390952033128950581414105671845378917670908035009942645784980264794689133678556368169478237743292233566505320514968355814722352768512626854676975217690970376069373271239821720576254482546696069635582847816453943319487986287854332198014946669798708233597056002415959189510783174044849709371575986351362548385417602855264788992526742746284317267767831356546206143171116485245027876122470171392445390329796955574287084653507301556352466414098103697519946253141548949111198897498755129674890366865332801552247348733041064238603063667131239177264440993830167500397343376930786960575624328983133087209634678382363217937630484777353400337423967406142287040200033063581937050921771053867294406558209985088805069516119620389046674238889971317571425911996369485067853913735804368915709472341622645979699624184842046072966297883232781310769930986453383151504999133471725426877367704847703637331481067270267154082431942385931379218394275114045562667759038419180570099974103833629066956037757219259842840598)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10127110706063404818446802252965941178102389560263658742880,504140809734245323371357324,295010370147117773816505495,25070177490018751505058565048182058,769333376470402027098078587139617065532954097734296887,4209143639198070324807473800504,9220067906450461886765838620179689699630909472691001107769,20528185551422598185934905099167036,11107110613143602472762829219093226735271945566,3723878398533530359980925166943,9087618921352024018686418514683234,93912765421049374523684181445522241016521366087014,84415795379334563373445353857765778803,51629113491057069575953433428107688467580007332533477709882854,4716002118820182293136997280925081317365274863595364091912679537271607229928398161069261573304265160599479804,310731276192857165054092797,8564477143568642624563739244157192173951526399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10298813692643350573927981281895471471679435477629464424998583832576925555087874063675619058586326991054414225234187526568089091028906198708547695938579326762977231767036116938877753401726829157749644362772107305338241680602983349846131362217466396465424604016415784239681488491560974810239433433905898057431266922863547720800688996143368478853686542390906773487399579026441366653886593989812105116082976391593484576043001595692403998099948127695997539863515850858466300182570867143290876663268300719942756437232947889349090457057622925695062999659948642757933251348337598087713121152996482371699264212412281397148971940390532625098886398825357280036564916559866513514030177676072809293135261983951265513373864777848804823785610595362919050731525158079691680448343745291573799285875491046661258095296158033832495774816768584879170523996854935482847954921825412267525271363038252831353139471439979578224134345591201462189763170182217066355416995910297850521796436047641080613014629228985226516680493025199150645831965831372598355631809367239987582701305507373164281106082851295453515844209452390297899465153266133509067022783794921285390146135653586699855900112886562918929925897622975775880670405273908495492273111145044076661219379462342518691027609562491898434227129584019530223519380890918275052113840318202975956472427461427585471672301761295153611461978761536409399147463872354326508627632917018323586228497265739959597516731933333604189465694176323334040209569664508171156543199816203936257486955819803350679591725080231810132247449400882508049202161227799266980844941241626490255235992697380667517605904638237130458106541631541157639944680230040556033644841184912047106442522424881637493268309555899772643900425010398532966518905519404929313060479167247278217675619221382288004180318031335710575744140323320688626032330585082162246617153140666595494713177230576090210396536214172033313568326791058958837581990468783863355252093851038843653776859697779873206360044886602365485866901069456141970997225915751610285240378840209857360846109293139596603478512508280804307559411180409897998940407835764905369867567991225653542214448182996233215095345831059350938648162633551818090090693596615754921556038101524161463067072414698829439508215041994590005238477785936278340278238049009379270341733577359375444223836412953241696835399674690909298813877123223786098369785525227901083424323435185083457201157445225398988007354063579919598675076668641273010470091657239813963140218584692431471987423005644181701076984773417249166501423395106767942574332350296624442221219975741557630685960933495608430222479143108151405715627350222952319457680590710073913916990335779087504894161620344747448757605726002842644855279435312881210274458593565534732182886243993831152305259552708587810502036151093140117605522019701569372980)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1109328481019049873395005072975,84415795567535306647334745246839350868,1236219568611255471001806895837006494341994658791728725,34831578539474889778774,299841940742086534714664540,1045415228786829455761797949068030960084573,1045415228137732917650324074786775141328478,3892315606715947087957032314463,3852701525458814919160260339296,3971543769230211425550576264801,4011157850487343594347348239970,4040868417629307667988055336547,3922026173857911161597739411044,3971543775429326372593704380005,4011157856686458541390476355174,3892315612915062035000160429672,4050771931744475763144120215145,3931929687973079256753804289642,32129238419872409224308235301201515,10225384981258663176892236027413526785121436222618910008940,33102794100192273748222809993127534,18243686611517535381830027159321738590411761263,70157743661808927750450237122321554636438467978864,31885849523972140216861078991054449,1045417887567339584087673761923824240174706,33183923709585428626567723789526643,10225384971026902911956422817938016696509724255459987302004,1045404594313766638323340970448673308812917,7601752614929860207776204852919563186848280259261680985719,15577999904083731588509743625512568,1053660842088895054864968653201357962073222691227379321,1045417888541014099398050326985730058036858,1045415228705749342203498732358870035998331,75530796289643645501106762098318963578841927314400257327179391,8564041548904308061391455853815049676640102016,8564166793420803048093654938728425091928106625,8729669328988292655387088162016963122824259387315957409410,1248215940095062577611079356748982358867748341816698499,9023908477219271235611990726329083103990123674870132909701,3723877189607782855722345997963,290170533230531735378208396,3367337155829698736953710192270,70156806839923882990356292790821387282036249732751,8564041554221706822344680990775962739558000273,24015492194255642137883793501070994,33102090922442304257551995165157011,61151384419650298246720495578549462677,3109849250008075445639590815384,70156806839928535450719665116794403735863690405529,631625222361400860412625312357990850504346,25069929847608789446143348895852187,13783189141284746109969831074444863909226358431,271842702662480281201062457225521604263,5709682301696517112872505862614483629014394537,10385851610443909113157687534593706,3723877189608089100496201885355,10304662521891426120983331533137580,10304583293723303614053386203899567,1383056430633773621340859053687014730770097,229719372543494804548069044,253898125888145605391393394132514776758,85080896402660023916952910240332818103,1355847134452482390595896875738355541747386,2139420334092826162652007114427,11463960651930518449503465798235464648428005052,642511599809138600658772494793726065518269,232140618005263095088981695,1045404593177575325638851687371030113953473,85080409377196797426483078911920744130,8564477159519946530969230438064881045106239172,4040782583748739252703300101830,10385792160306032874743317551556296,3367314185206000234111855011529,32210368003878269464707326762231499,23041778053986333115929757148325580,64474454409112587928980013229250782927,162184315222353895374032518914072782544,305894244460641159907747537,302264220284781517737895634,696982703330749432706229756585634296473300,2588365530142931756833227652394618132246810598135183369352952510818009,705960024374928857476863764018101280257618022950201321941610211037,3070215825937757376390993782495,513810151120622790387410656,29856974723800339790458168908752610,274490611761449387114373297056504293094,61871822847584039994730934048174569593124309636803080646502121,16415341244740042831715561625322480507848959722,8631398053891992166236053348133725902372215066557149292271,85080734143412214383964900943617304305,1285058431381535315335934931806830628710131,10385831793732464285973217432348451,83086648671658894245569278919528195882,1851221156783989188807646457891859437594444,156867484299498984165461861715700361037,1221346235347234757391318047662883847144462494638974850,75109576449606548619117637523169552261,696981373372468038047376153471947736655751,31436620943808122169239,302264663042668083249227672,85080734133488140559410610212701120418,112906711155224912099422375519158583611733046339493,6302385009279421833554639444181530131987020365940007020454,301057360662522765765617575,10385831759876343176705040727320490,631603954388920033909855359428586725713837,51629137972070317370292738032769539862383077407455396859127749,29856974723800339790466978156947399,165508034338052763786771932746946193353,20689959498930699710053617974126539,4708209471102193724609954226957140361238654165650350680028,2297839180797813474023931684829,38569651987269170992004745027232893841685349340184082062944240,1039012693857831765713526995579739498598624025206498411557225444643693271447996333706003261439]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11303962966567515752390672936497465822314315951975567016486926457183514810696872298366020146541110566614461772272612457426123660710134821078371929787618453744153702711455407604569036723884717170755580509621006343827666394773227321189998593980891807841612020003474926068575668730564197452608408981473170387989583959698850100258351508720182165250809120496062767167445498669880326337564200779891847767244015377729101370980944210341726285905808590016154371566089345405368352107522696460868570524406525443414158054450937134473370106640252405194818608681716610888930553004960086053197218729615061815043058660574695822689892284326099520637503265983865113876980622533939708226411398242078957717185344847964342716730367367272481716095449103639497463441783658121949431844536089143406584633928393594913840176392890291267976639706820385023093697365517897474940508716959587438364785625769942397936955184360765035068774941201940691173673172316777990574291910978639514022172163216052725333646471470773435417495184210055197058090347401044568287480522755373417769367811415753296501092121900207428215261550080131976538047560492364733954168330757627770608669704954093746300495260182112867660954620245622082795078676895415028174704822272239798778668678913667328106716226873412796714068185189672560317812067345004973098372285054386204423159506595731566732020403386149830550339065065613682479517509416451444124332403726231387752335726406899004746509417920641362940283258801052025587477931539454637638553330303124361366459979343648701304580384741881065545715644882656644336011226937704481197531068120028194397739138078993332214181293925482961958866155909774767296009133132289981860727628809894369140141638958452976235951134638294675983680806763873367984053953828733974405847560748413228852228771728257578426778851637717384039268747589482775652954125032189428819518688096564831776131860488030256323246314183927822846972890136323088376033644530156604183314886472793659653358468223975088399329543633282373653530471253722006184437792068730039366139130073232361217209561414673478230105596900924913719142910233952804300499835637004431532887335492486394141689373049734554744047727768376762991411537815153337028837023477929469464416852389935143496539310267876814590988698082768091079731760300850409067415434093108596938457214373741566523460485750251849524797748398933808213352543590399672928876163405348279322014532420599040266200209410353063726482346701764609459817336870515892699154125876002616642786203983953910000853377008359295247443871015993804453290798005603286954409315773414079214347578078680383071368736646769661041698033670841212842551576172098403024036848843627217352525151747785481494264278635955788574990317407145907335371249124363982145837030516434053348054429847895847254992327131872822836853898039130205488172044109237792249978907523752508849968257744835285835128624977461713724523686573829952403795099158397030431856540899970476722330175450531696756690841594189645407286934239853700609830694227412661927012374960941822732939066446179444432437650113246154852747868064460821565033676161006910694994152644246007651762454849998869286633177805863364627460806303499395279458522846761062056009020314986031427856843168512658897319247536662625478342246688626584410382776405136313611174337659968801881460300)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10385831793732464285971018409093178,10385831787687244820025515302496317,33102794100193749559848082237040707,579274657343784501690655370805927760746330578144090486994442528838,3763488853161210035821440051316,85080734133499023252970383310095788150,3763492480381408787072150284407,7552712757988553242054139269704901299230664407067864017046,4708209471102550558317183157802375693465045580829874661542,17530454770452222522262677401504685756263606443,85080734133499023252970383310096312497,4708209471102193724605301360925767715481838691852852570298,10304662541230549940045854631143622,315962589128784828687706145113048771230255886869820872289620797673,70156628368618773996630263210554365191454279805308,307104350277216626987247998,4708209471833479826485078569913869235211768147875643730325,93912185841239645342130711890914216775535639308695,10385831793732464303987615941831066,30830530399284500387288126004832670,156867727846897155285727877211539646879,86238811236810210734102168829737168111337410046370,5783224519679417200450467865633304893747914277865176228839613675022755,30992789678531565876379096182630820,4107678717906168230,1248215940095051657335478030690127781386894068532062631,3783299521305122723869572934058,10323464695874080297966032236394444301433887915604181199287,3763492480381156550302202997177,7552712756892248520982088553482520179870415974850512497084,75530796289643645501106764092566714391849111098162015025441213,38569651993259867140055409773802149925856735255044244239493579,9342667549719911428616690139018246423917894877406675806668,162183666145628870042725544627421129166,2466271567593498765285663091151,574732601542172836364871418992261672541631470937254352,276872350007501119050230226,4708209471102595252364384021543920826939484098993840138719,18599518476948155170718102204747026318945593830,75530796289642183776391194494382753034792857699928481990846951,61871822892486851593742176009447601630229163401744463547214312,38569651987272093013894154980449812879031913282618978562419179,5068976827397627188156759736555634469455155936909151404940184122501615,21203890413057066212567268323688185486119031768083854599891613671795927540,187010779499467279238430825633816612115071455792101626197020468915510971512184498456570367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1353018973897502515722498455059325916282666707608939683952358831196137964463844675254253582716207008978219791532536559070537238245080619527094480609424765405841844838372086400626991810121779406324722786836038167063071544074115967581137909977139095912771790455729348735617683099164129360529402497725054481917987991670567134399305084879867495805179976149043746876911851760101778728217397738251887440290194335581450055177135722753301599321592227538094243493699798414094880144887948878747577202378240610542510293700868712841843793806797253249317307961236496988918376969443450768578574366343378384327538290874785925100167702231933897325008527829469077093718098544813394969103002768637282294071368452619891410128070322697682532815969207048797722033572782257108248399802211756448494914109726141181705985256138625369191248943251258029581114580900516400847785588403632095347873120844456139350746987458147232416985862144942903073755210485245742536141848318231391376608555023539238977372910097927456133092077657977646499902598447557463008652594496650341162845230075823068134923270306371104063114198552751473068031008743178333098369682430069154884648820257563688797515965579333794582412021110722219271813763923603277335221243978619437953056579740451968044181709413523433350258838621028069570878422400169895304315749109157261454723682633521020382095827717842868703949143164485505377675009628414400706120904191562012306983044871782344809744817276311814274887483488996739936329456475894541636695117227692325939278630928588635983972400482078167075310501118541080333806140203687884294960079547772136480575139935053019097383797428011497008439495005650155540959513315398759116783464638844854884978209369732298759918847099237551210268775529801272356270551154233941653821437237755561220109473045450658336100246923570563809946904876845850138119709809365891210800770490054155811396129900735093018787927948532003148329871557706718970530106964329772540171246294609164157427775953058546495107478498036614523951577295061442566271288338919253045935582059036238100873494205338821246700407165841414429500224555144418526314694807898743010959116713701183599158963563547743436776670640631111686635960819813597020240543209180771128723871643329220817427347433958209383964828327728854990673231384551124883877959373272863025042859296929602590621766239586954728594133282370864325513937965160382516833720765406924774559160819443767420316604810929978774799605861881339535194665775562600529698471098018515009584411918559507314059668582512702721683576148881701908459914660624364140727755593056740357177259963947336696779050192045311562290526279343670054123584402053207342943236462449160864203313861869329236504550239216238435576220444615408102382029388276156004713067955348135110516830265135025304671515989887656475095342640600828827055310348353276738818929533620037416086082457965064647571702700584434221530959080342265709111406791457793059251532412834061942702865191028516858436780796)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [374793864665728548914571796,508499477864239939120683714328583383360113993271682473510358428264,38569651987272093861398698433016375221853877843744009209719418,4708209471102595252364385563145704825160027274622204586737,38569651987272825682778366630217350335496728389971997085608700,232140619068237953353165587,152370109874884235514584720543080860936445150571369,11463960631327484514837269768226455214082665326,11463960655253588438965755480494982299128867695,11463960647278220464256260243072139937446800240,11463960651265904451611007861783561118287833969,37340155633507915410291,11463960639967466487439222942101201105904905076,36750166096499361033077,372356974671531139325012854,19148862829528684590510480895781751,454574852247034997724982136,1267801733813949064304158616441,2812717047605735539791866276730,1267796893239991584389442710395,3070237586602492414321707232124,1257893374253856096694876154749,165508683404844041820788192839152446334,3109856503267827205044978920320,10304662521891426120934952484350849,10385831804610435641393031767042946,10385831759876785952599403114965891,10385851615280202633383372511423364,10385831787685473950608843332299653,10142046668760217489257345684220806,1045399276914926429127296552780604568120199,1355841817540865734381935587041538048273288,1312285674331507567761261333015375049141129,10304662541229516724192953669790602,33507134947786305012361049418705803,10142413177600879592720896381070220,10142413167927111023884696581614477,10385831803404314033122381105376142,8276074915343749669611879468182415,10142413177598518121249085675252624,10142403264407387126731452154260369,71786750255154611560057517348058442642,84415795567515961472821514555293182867,112909565666949860211867675157979405747067608574870,70157788263299990480607509934066420204546237344663,927948317252180201144556256458698394506410882702125976,574732601452904507398108076284883459129324159869299609,150905709058991146362525255839478331828855159171994,705960024374928857476863753129065538767765639956521788892214668187,2466261898843615327814699461533,6302379012005311913315274790269035468906650349268898851743,165508845555214795363127993891100306337,1238057313207405113260661681058,10385792179651207171816620146731940,27585344862694772468870785960684454,1045415228137653678605411398568069415873448,153831611495878928230900308347685358177987286215594,112544190219492214267607110804187729817221080492972,574732235899089218399341622691308926377406235463068591,9318494850471150056878080698680406680781507210191132830642,232140618563709448882924468,232140619068306123074087861,232140616978426985811585976,232140619068112607148026809,93912007195712624482497358350769693325473738566586,297428516934256595875507131,92816416381608501677568064122097078348503954926531,8564313808032845013386874495321892194370890695,153834377098656293339753741995047504992876062747600,84414172420100960024646239719670459345,29856974740725743986920746115443667,70157119137484900790769870810821612426302574504916,232140322929415510848023509,20852704107498286742609279648050135,297428074212398826846366705,769333739704645808823750276191252550995908903583001588,297428516988302005459692533,4468072241212074999,30507200387757775583611032619199483,422945898291588265328835477417884697161747526583651225057204841471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 57227769274957952008929426214152922678707073394210196994308064225714312071665927564177680767164135426736416469935829525252191336141338766053228361131772344944294282628126793847493829000573427773187286736370754766669937737941298140577542699665034721748278197032273100211064293114905821748032953823111969271795929283354673996613028659703924284871329653285855461716813377923947109800412556859507462586314716539292496665654136010247482483814607204465831746546558327492747954687278496190491478439239316470149979256575364648036247399267034533737916203560410468030594104448121443215312673497719678451044431485026818884386432050282428611334823544938757204240812987410232537733526048405977687330731885003021069840962832684634678621031320139848531710480449968831833068232657547663646952465769362332434258700510189528641677154896717743911751700898907735291848163666781959276497600402516878013312308177253878239117146651048896528876488043677033640219655468561508903871922058653567760266791185019864995850088164321079058572423764432519019731143562787152193719037885356349597348513307528012054715857075455584208993660149715853030264161042986537652166876989145062595755364775919884788656019378148502753113004429520738022291419432291180471105834793242754089979454991131621502375758062628460373006346133432410545562347310328370686411053070259683818933949396163231247612315776137073111446247280498417916260533124008716350431547343847249004223584131253690620761936785795626783991359083380890868021797600913555051117925877274737663213168544773848084121579112126614553016460118266090083463447183256738461800571583454432644025630897397966586704975896180686000413311152055493105395121841732524541253449003367602807404604331761446089825559137839609780270388421222156783003158947282286503873420241851167509632975772342384670051572652849558166393954143476961705845076614716581744232450147042590272132758195185267208467339790695376925424638371879391812700730685852761832294102078619591903815163550540066581417916882278721114775715513548041505555750489256707380553670875495076106005780242770792223571130708732157627542133951461170151348534504681895025514505157061620461677250982340940667196566468407849813657568305909389428660961601934257397785504127910625273568909252636630765464403823902097880249036802681008087020214669601071704510309582852466273307845475088422212524598052091937744853944723195315717325983506618196529531168436527406927738751625859516419210064481149771980231320576272829552828054607322613593752152037098634354930861014089752812504030996854028949430059174044783140211634886778729692146412411674255185620608937863041583827878923082012278465571216492547482765569284090092949383502223887165613837207243562528511738802966699693431905375927365666586789879254317387092630423511443274149652605264569469692945079261140753091133752365379014383476623039386210014351915486983595640361557843802345622723902841456483128256848218945055732286303540329085400386496024159532750439245300304911875151779109054600564047788884367082384012582096532729162385865454929799750641813155559598570617771028789526994434705444460844036191546543074542981520180478045457089107139228392959555954293355677798554405196)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [29856974723800044444341829394279464,1267801731894731082500184091770,290170533230540537913683067,270827720116710870238637180,19797979183146072394007623774645374,166172729099120740900488416672287304968,8564477174141454544054657302391118718773275930,264782796915679817874386241,11463628500450274082552348915960543763323858403,8564101457212512303560775245461622608483266020,29856974740725743986942751649836517,155536227854777360888154419647360282087,696982703330828668123036808334367241252329,1241477695182030952683327825397668048776683,2228558066716532808518548139501,3109852884902137712962876288494,2505859053367718844397699214831,2268179400643084937144444825072,696978714510857997583872163037142301584883,11463955178168820491020249938202309465838890484,769331547452211591870651952632399004435897592360906238,11463960622686691226035664908681537070683827711]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1475856420990103649860992364061231458108101859237708191120798656344418669287024121986814220914317787540540991981504693977905787179021275476159130729158402905245376593256108634041306121920450596179206950559021709464011490603371968339469302432687070128784396481316248592053837624653055365614413934952429819032790210466496088322870635729141758284970867771782847446341303110554997898126821872083589193166366374437763108989231515011362362108050719916453842735603865481607592284986482278807481481865170491842288533782463249529521586488421813559076281842730443507771989818822972944763662542923882441453023045691641142886026979681898719750422441311975585576372536976401603657160334350137352351414790663214691590126535516711669432581375594759542387088603520930210142207103773154681538259582922303481203785784587460381597076645086723923326790900565151714004532662044931448861240868481455608614356239337432462828651087540259542721346505210999895596169611184087496939729831897447461067873373349468459087653720428298066409677967256911672063761692806544507374290148203508632750717988081717376714192226525769666789302973565297490811554592405997576712208905995787375004741332551779186787386583743693082752827590063123701423026112966691587073954064156230323112657380986112309163614982308273953768043337017559617820505761692897374256179401144476130348826471459533283489136424765512603815499382523277489828237263736204228627579219210370420537616360902356295043644763468642781403091521601391659189787740531454253992899912175814183177910180108921909932847752743826913112660954973629492173416676300193001531130454277456260415094402989034409685753115135837701946509070811133709002960497559373216327363907416184891678594444685897908898768509511861004358990397251344172923926039275504257031671311782037575507794707671840624721057181977808010935916558284790980744714214065526394521465851782454714495292548150481212715493997410046075748283939235683366609253157643373383410630647933683754703014410484493875923447509242815333322384826093644510397683741665431186386124531456490946425752290646541646900831526124895556617324703830068970609837809970986443837148441905070705128809703051063737332754990446269148236913914067804544790895641721704890100158277999117917576891705284182226982735177011433896850577528430384253510491327495769388156848720182439201131257800364765037171257912107055719786887149123743709700899426924517711155715230223893160082686860709667001922616317954282480507572623960568466093747021408674507093483345385345644818380751677494307757526879496151825971797669209234239391185944384046887894398108917486484720694792461740629719986484660113612298498565038380440661109571713695150030279016896431629795321040158266360847719848337744224422463046961137834929947363548515574553284468470515646629794501309026124353181857732263885240307569116522151249229141834225170675576664036752639846770289588949277294651539721677154249475148)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [249914985616125770868377612486201552430,299841940742341623291883061,85080409486188720408187519901994626615,22717259503954093552173531802119738,307102579389785553017777723,1399368713433871347967816029646193221873435,217632033277260507711713052,1285060426521840917223159052494453521690401,706470171562447216413640861789610167044150202883649317,3723878398533872721526152507175,336095397918854265183121193,2169100672333249103243466747690,3367308141019678094922330582827,379621155166037741365800749,3070244840157410102094338928430,380830082102672624698437423,3783299521305176819833069088560,25477222188486942923629927127134002,1822459324789465032247671533364,24340010752750362258767647353646902,1851340784626054464984206805778353072549687,290170532059437488628084536,2416744297419774144175472291641,1399409259350358196174872882002995921825598,29856974723800339592255804840259391,232140321830530604162527040,3783299521305122776650426036036,84415146381855834886761147115072171848,299849024472097771527089993,290175256731939309749284682,20852704053090278477232330256461644,299849024472097779043282766,6302385010738782332558461454260141081055943132217963622225,307100218206544119268912978,77468150961675464445547143282829222676827687268192,180782877922809766273437100696511197025,302263925118853128750182242,307100218206544118195171172,25475964284228668315058909844975461,628645820816498926459479030371256463540010294772997507065041399664,76738991254134389039796247067680256345210323833075318873894773,45609328313990081406296307980891159446844260320524024654167730187492142973,93912721080902481560026153484402881382823159050125,3080135061992529484792206765966,277149067753019218712570960580185468817,301058836564314606005333906,276876482852898320895094675,748379827763641401726283972617068789296097294563684251,60267483915758338601874189678608033169518428219526187822821277,605584246746155173723923055053374672892400703881727164803394514847,93912854956152400681656077986418629459135255457698,11463938879179517662186737551680243160982761385,34015270766493301766310000564513045842283665816342182556689638842509995959,38873547415333324171229683618903377092396875147925034987565986921226874815,470416768303496844504271513915741085028668634608797625405651967469744573966792366001849305258480494637481995006816210,225275764046237116283284407513905081885387151518275538584636618179408525438957,4152248149415763143303297842356690221929116807028620611443641459585022,253892933046530587659531756311111315455]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4475761730930694996272484324277044393795635899385892150537762461519964390487556760854614641610294319847301377449730854027902552078801716302436906879167913932337687060866087889796857341540565182193661954191938102089379185468227049786601279963154307727645098294711760986378886055057484622604778705259945611404496766527527801508793195518969696321976958594182081512106611337421867033714446903049317839642354476729263754446535281013707780470460624652166685204241362420343055567914306629854032300221076828132006313882643326293254192055166429249572756096858967086760470925950587499988644673507505334971320933690270884164209249036619620143290671194774980104806979761142415598016743172629987327559568445596107783646471094241965147669027738806272724428404974646396757808101976861418743107510379867855812367157163870340399851151894941277025009198534730994746138290986288094241247300364677141876546730020939380496573682135402959115087396321111279969007926713174438063542532684911716771272309507482388798082555838131142115155628156106457615643301318627206072072608865815363062244458590944510389223387707201376110617451902918222521306559320373291743223780008478171788660856182066639659267846353224968297703554510468339172737981072517247151683923991362203359376547343311187581349126985961181007886863580513597159850045554496884975758781674951704659449433585325918497223567829501360855508420619327718426427675870539409922523604241348339250476571172724212192686091578191903339064424429192857438962576358952192528976075752714746915784620945237947584537356010176675867117369924466859004398431742601958801617192283528961911227255393036656250636784263336045082290432946258615864028144614686792614102042737339843226192911442177415627649742533629528065831561066685923547475863805316463686893375351665286990700635450269667025298196824197988824869047456337279013755386565744636192850928240976843096499995427051107637894692741644386576219517248863796098573960821623651120130731843007340140213492086632626220996709267431481348375973977272501266393679743071810127626913779601542600982537156355734181917228204607257523189499557653409449998777409969390647570673107804814975551488729718618581469512325187034988505886078278481443569908817789461788846976128164493355169383735149230336533128405519596035803927470999298477834935882755835137363089287599908548660894238309804482554371545608013851026999318804217813955475403912495520158703551094682222593937961682632676000204204634465497292446688966586038568631549031821603711500936259340187851281705080695661737493472700839327375690037100498143794692631414029619607556264859195638678072972444490338571204956543778643154995312243501949168663096161744236595964054595097236791684576091697155494010754055004618843137940794709727514278010092920000311604664362967538205449541518448984162742744724508489532582779671041339389518963399165213273282022834147160696658218398258715331651163917526943849473894626473768290102888335341742299999808743323601)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [19797810808792586350893621747658841,24340010715273661994849125444530281,70160197010566795624806561700404040237210653733141,1034909773332421456027335985194997868665822963702465278172509344386617163127213153445279379755,1904777180582485716796339924476381064586420274717753989607419211748772018186531327]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 42064530176255950158906685462128632954877488389746020194491846916148582570842079464521652644405867274125976519867502024250833360335392991705094492419431014439287274523436066564560426052911614893296318372408446346245196431785075978466297278183543333403587787812743446028208122981051039633417245535600950852309932636923260371550162280070148376968424680898225458931703162604247619116359147945151409252189257950578326416414147977312116515930807619199544542300063998011801801410313629864536921934170654974001255467315232199557287500979015536560581645205360279342337940160115924076353308868643557943604009368255160638143094124177561306179918910443647323424841583573518120669157516615340327555780206742402539843402638957028867704966627611231870046265438819368758440465828814813466010227322348880832325231408202923855467910476604209778788900374131925253528215557240559429881241589238428834136160560945194801669851075124669418277896583101716349271746069679509772384574415759911773798139455605583801042660107439492788065884591162782528832282399149059749537570710514105415955036455123345747962091037103614913995796135465188819464169878235552420570467483785907005113456043963919390273039487098514011690741208952491022263409040172652869221199729771507991173397831872965461165890793256724018086428201617778487349391349277106980914981038945150610674616084810637358442405105275954779642085139075592680430374966610604933700143709677757639679436092410981148388482386479720800426161705583520558790484439848932314883379933327309861171617033899250020424749980321155174254839617355300422943477747130639145419960380533229792281789286132797303710015071102614501518596610676807064574779316515929542667866185349312516213422075235900199571697866887005287158477892271851368347107683623062760486424827491886652173740352380308192227991956761357668306299349599063122857793482789627449811467969808848674150745853344964458998978160402830150031272882576353694701978848637618466878584179228179794146772002468494434364914832526077448202339208117797135484278420665200945490260571162718933429843293926479209566109892644046023377278852635733329808900758575644708498442172567846397393533937459433041968204599318466193436205937057869540335909253376221380008891878581510158599813183038321527966111487294400607416971384568560164428023580719380679335646870525942432015861286739642179600566916422725948951680168745559831781231450530498304205299994904376216451263705141839617235280142924671306578392158290689080676715604439931534193030044830795903626136990278802582827903906904558525088681540205037159599034534681743876732917157685417051294184974689328565366305102075465212495094745268332272224015381487946790413489483723673989030265236455225808422271420513735658780572946227961586533832433564058503801125160353217331354405)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11463628500450273943899437294718331227548332779,10385831787681637027841510403781356,3723878398533872699523302994669,3763492480676610742041685406446,10385851610442729025953329240060656,10385792179644418643874712011059953,7699832329545455500675385763673504009347192718197770040053,24340010744287881575528233358897911,156867484299498982837296319194938225401,276877220794718876200481530,20284846164660682256897749648847611,379619974628471217819824892,19797969280834093634738913020621565,38874464198331037864014559583751333251909326554197706724006238156512604929,3525789855851890149130914542339,19797890041791246993900453969015556,85080896313541645766305691673683800838,28558900509164714061609924083757832,3723878399419406447471489757961,85080896402675740247755807804422828811,31584104822205691114252,3783299521305122770040470876941,287759176754980183470486286,2416734624242149623488997405458,85080896432393559910628975008767980309,1267801728500530170732697531159,70157654437036768972772403808046447467456882750275,574731505148270545639400352180501465578060077332640582,4708164565001948398649683899513464562614003980359111488354,22717259503954093588206726867989347,696981373615926283982157780998709385900900,18199477126408141216500288240086497639870116710,33832327020622881016240913838125927,2292222449743672630152914331697530260075370,85080409565408413800796561580231373677,34156647478486546852604745595630446,2416744297419774144179230389103,1257893376615039338133457253233,3828773222653636489756563615481115743656521523821667595251350529160058,3050435389646198234879079265147,11463960647278220464256257732657577269610328956,1399368713433871331042410175814972409295741,10385831774383895787981550281208703,459410260233473144847774592,3050387023758976494331505849218,3050430545678778431340501316483,11463960651930518449503463287820901980591534980,3050406367162404157555710800773,3109852876785516261938224771975,372367009952535209028400009,24988513007105068790437353270064012,19148496369050663838468216095912845,19148496369051549390322921769415566,304677644146900954252751759,15578752650219602876309153001124752,217631442927400348351378321,34535439787401395221394,232139881000369397924508563,232138700336730668893877140,291386101679608872731816853,232139881108455788981400470,232139881108508565539533719,286543756528336556858422168,11463960631327484514837267257811892546246194073,305886569966530951894152090,232141356848038860350174107,232139585888532598009246620,11463960655253588438965752970080419631292396445,232135158129456981734732702,11463960651265904451611005351368998450451362719,232138700336664698196210592,276872349863381510915503009,127621141819543755587238394365849514914,475136182460442759760327593,470300479181984243061502890,489643292295818309856801707,494478995574276826555626412,479971885738901276459152301,70157743640025539355388381676185171676929472115630,1248215938846057484369680519767824303773159699152778162,232140322929415510847566774,6302379012005311913315274790269035466396235786601062380471,19148862829528684230178511718331320,3931929687973421565516031112121,154206026224077916236206594017979675578,276872349863344127520158651,706470171562447216413640861789610166972085984663352252,217631442927400352914781119,1125538957013644744832532052337196576047737834228724680,3763492480381300654498920674249,3109777922941762106782305301450,3723878398533818651929459995595,15577900838654786720336648629007308,127614163531601055678312773031934702541,493270070439323704448005070,473927257325489637652706255,479971886423562783526237136,470300479866645750128587729,489643292980479816923886546,484807589702021300225061844,493270070511390095652697045,478762960676014545556222934,484807589774087691429753815,489643293052546208128578520,475136183217170658032104409,3922026174300831204135430173658,2270491568369928514640777886967934911656924,4040868420433627166531104289757,1045431847301258560274714014228801650340830,3892315615719255397562290451423,15577940457572337426774320805458912,127612865457386421971531758788262638561,127614488228418078286394785477276644322,113274941070822777973171770368961469276706253714403,15700770051611886245980391699095934060528153573,15577940472081513693895267054531558,127611729563209572565275752648602170343,1682483638330546918688232574334658287547369,127616029879760787607634872989960811498,138856393850909919394226067703757242647039327745004,16949611782730574608389738698751146636236436465,1065633463011266193284556660402461023484152852896691186,127614163808926223946007111551636616180,137389718092239825230327824056759934731982272082934,921962005609036087911129549693175211114711743388529656,127614163452362010765636554326209246201,574732601542172836364141113594828551154429268574778363,1677039119891706321648783336327243669353469,127614975214273275823504801724095738878,127615056294389252417695153436982522879]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 772900453784386061263817727317978494671800656713204245555488019227392102949425225444822239366766928107042180444372516941383989575717776415438520065372146587918914515408408624087392761287189638822893053860570958491986625820518117399924973955195205065269666583273593040073842286434999418489383080719848030965378981272393913076028315715220187121648970332160539617566214530695242309551969837760765964570001918983730665538463875588182135326508407473593755676248194762793764823900348965134663181783768302292962086571038064338628547852436292264371246661081990297613130708876207311104338215278122529864751299990177680423437012010439906797091767483642001995974642379579532158742082556420190522979217223237195395724138471597476205034008199620240184339375332974117856035704353760282792672730307564294061074615108155408952822442946381433253761330257788404481148547216447185877192416577896340933011318479234300794804013577002221642719261226955386366997076963668528299017869610075358647758645985553212045082481317890907456644363355620489373746233744582394559042242261035583551594720221900291607150333639234809183380723882854646629675098276235050513266955403357513688536256496104817901406555190142550465008902791913336017164533790127219443339613190122357092993131308145670641282071736706715099818228607168431208594105607281883014106174741510569984277224693912970749168541416651650156865967947124658851621754089583652800657088372105650684864635565121676658681637145663391257832203058869579725608646545180600606092997159914107603184705840731581324492172775760660855484994634354060480058727724286033155946715890076401355257017857708040840598143451507192742516864723519903801654608690737586579242070884846622249317850373672217872502858945507875791071430580144692569634393658276516316599312283025091532114750517190831495377831088132667661155831135569880574430301480236545049394199145933679385721067182448142352976284925819575727277836564274142495079463196179443262006853713330320743670936634411473746824316539693354206878118391413026618714907191447028838356183700619579774434945387084466889755737686698240175955842147458352425783553838712575788837776617592682103696598147738287820087372779157608044545156915205256997885802391422738623213939023548720952166520791012545047985938379586925285157690610299027047372974435416149042317255268236263541425256518006487201012175092102496729691473508811135981110186551457018580969864401176605734903420964580353845504517541574310779028385470407814472770451254411646779931593157494273734730707606754964561579400001934138074050576600732239710378024034923321484331166781647874344377531651164186818563522777758695200833015584315182089329183634082393589782453258423282263065388594057274521522564926199636354599102464327579997802740640882325513893495349756721182894806193794620703947421069738047856050801137445215447548572118756864581716557473385136649868847480133639177670236872448268676634065514925278505621571781713990122688628128880699520161404850454227918628027747893121889221974425263637030525035059572064099582236614835591054510134016257203887679806147968253606635408572742796065171280148092249189510775486345255434807925904002364141114014097124649423251389322625877508783006083848980520721483847047003709756086442644319342171130265130176445299565099674326886151428004237550434636795956838462139501291159351900291859660)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8564183138939333503914941554267785297096782849,114736442708156339671885584737364972617303595299843,1045430517748546138000076813723992872367109,70157119110255664566899579221150169606049300624391,2221615860157243800842320341807430035715080,2416734624242149630103517410314,696982702843813119293798148591810379396111,1045431847301258560274713978189008977507345,127614163769315770942289491918337094674,424361298721289841489753109,3922026174891271129682211681305,3109834742898240070094595470364,10385851581423638838244436716860454,8631589618757603698783225298639871339583246352085978068007,10304583307029900516083011270194217,127614975194466234899862878536487810093,127612703237733347488307109466493563950,137389718092239825230416955739588482111775009027125,3050356800613450082207563691070,37340443892466804995136,33832178442429691468968392284320834,93912587281875808247022316045152778562243889378388,4576211425201861719,1399368713433871331042411779140420218303576,232140616978440181561406553,270827720638989863851308123,10304702158944044785323150825927787,11463938877182105498904091315708869445935871084,3783299521305050683868794795117,3070215825937757376390993589361,304677643065920479614219378,33945864616762796946550,299841939787431176589816952,270827720116697672877880441,36750202129710532736122,1399368713433871331042411779140420218303611,1399368713433871331042411779140420218303612,276876482852898336198145149,379611415068972046080717950,2971192714266678324347779593343,2337507670063300966395765470336,10385792173607021534202577307350145,34156647478486546852598143961937026,1045430517748664980239715977423884395656325,8564177690432805097093308310045166716279108742,279812310759717196690323006113727820936,137394892213579680765689947795067941405478154450057,4745417992960331770509589792938395172352212714135462246582791938290826,11463628500450273914136886049038436155987506320,769322778442365827050484247561286455953637352856794259,301056917940763960295830677,301057655846588686485730454,3050430545678850488929169847448,605584246746197078994593355944921733836165854824985728014264448163,3070244840157428127490381034661,301058541290275639657804973,1257849847316485728441354597555,2080014540567569833150925644613477519570100,1045422541569324561960049237603502517367989,83083646369913287367029703097401128120,84415876746694950044855696171990299841,1045431845759607247799017204212148028290242,85080409535702688561225941883231548613,310731276192857165054096582,1137469192024665183064983346512121796435377326267708619,3783299521305122719464814523598,16771870052986848982499217930693102550410671311,85080896194686101006411829217623586002,2416750341606096287780224251092,33945864616762796946647,249914985616125778837641376060657120472,270827720044578493034312921,850126277130914881896612023194734628237969880559203548,127614487970919296707854093694588302558,253898125808861832141762732613277824223,430394269459054414750069984,7356553320718434519687504871884099470827724185669857096929,36750364191117461697764,1556478519692055786822165605919710926734676020293492176749564411917174254141899871245392852211,443704111150462401217967348,27585225991437814725583363593385207,3464669120166117455193233162120683452920500353967560621959409264538892,3828776510648148473888255414362358998651008909257655709556612490507534,23041778044314926414897535674627343,301056327482821820817913104,93912810321994900777663827535175026928717742912857,23192937139232302581421870220874413824220159650536201965476364538452008622897849218403,252573928583581989430317104130395321703,34536232493511633548648,6302379002505372859254976473877135432845570826667589285228,1143455502731183454441776784789545631528675838464570735,305893211515041631793329520,13382069655897805048882855455491269095173010801,86239034614556544972368269261427022335432602334579,18599866909474991029049165251107738741554197880,11463960639967466487439220431686638438068434299,301056475002731210129552766,9318494850471194658385096193285543123522896423430248117633,1045427858481307711296718567406825912087939,225985960668395744325975192402221741444,696981374102783342633197795423546388788613,692809046225270685398812721989455284642624626766485795771062859144,769311085983241372863890709670006747737061689186497933,85080896402675740247773828800002209168,301056917940763960295830930,20528155833606477321852210735232403,3783299521304600310704133354900,1238070616261937829774353151381,301056917670499597967963543,304677643984516255468402072,1241477695019632956443013923796338701809051,9991779317339544738226392563892084605293737376,307103760846235939496801697,307103760558005563345089954,304685909207006681147389347,5263476818994392836648084941240071403140953513,88066000864200967174638622512568631867370104075704,291386101679666081696855482,127614488327484718076012353224356017595,17526121473371511968435389931468221,769331915236357329617716880769800603460415018091165124,26566338247969645966790,10385831804611468424867379661813194,33507709397909322960942432741176779,301056475146855194298430924,19148892559436278196900187464545743,278086146560290307428070864,85080734143406167983456963770077590993,173701165863013428371352348992234228142192870498055275607689962410547629438420,257529536695482281176872406,15416493386689754228425211498804695,9318494850471194658385760807124979256430819651774373770718,574732601542172836365763706363120537214392460075382255,163513705497222681088685631563951519216,276876482798848541182440945,10385851581424229206165167360882162,1045417887567319773420267737010934714250739,9655496677275328908412272786716151,166169078245586253963263124205972370936,2139948092096218569611110345890239391643131,2416734624242149627904492615165,162184477570773288781391506868415772159]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 54275722537214157398485899433082661692808992777961349009956458296470085662011178742727895229230892801148830016806030392064845991985291898747143448671185462539239327725776497981293543893627951499910856865485509619673866423177968413899277771795272906716685292843968092662903823232734669083216696338903113756099914311368535064112585337234216640066606928493192129926386531144837066894656733003159249930736717307784183075653318299790274769560051541057761515362664637561497303067533148497941356346932630929069386350738370799511534770109766651241722857234856841163783875148593606492489398099300359506847781303097393732218954055020354447362011717219040342750908418339048039207781570997571438804371589623475867176471259349668610640265108416011894805290636638311607850250993082132076891319206911151421045312311202586567852147689967177547478749116221279786794106642533679719749990978528299226162451064488947062230615871253761861634037527022663218227860932036744913183743337864099700195609886734413956999296577264139942672476218608427498484671583395765308840327872725253575146775719167653570447575212614761740437952733720469378850260594371897018807702007118946800034779744289506543897507884002408099377629704817316568041961641325539555466229289731963803588789845630112123760576596713575314287634198129587481077152577372076048697688298215701446899558514664190766019335706333952905435164216912662390729828376358744160453332008567623204068634589433100543634719845756605605771164413420388853239316537378525714063045293030291842911376026639596835000245654170718683323828843129462720994738672770795837985314307961424157493550960115731296781900307589192869669908589814182626678682289582654784433076675671495030184264362275604952718791600017677380344575662385693316503044207654774848324442391163147256747586690485505371443740896488155189468013823578235691191422391124159107777277016024257488303784859059351578219592689898418739120001869548824599351200852178831562783949942891837389080238038032612293597755058050202594779411195138316791410993521848672813966360436642570233150255759142142675191123315456757193685164542159779725457213597764895647434123020924410365075765933684759042236861028296342232276531136577706193200823393171959461118656602395432502582043455540419842467986617894184955509969247740516847598117886434720165163843593119856310813157121517769158829904457070719315695897415525579868443511789577688935176076259631135360430195206722725495037622099391464948469740881935652136664287779134711514688076281484800746883480328149009414903843851950808572196309239644687765695505063481354895763187912252542102062857816120087691058409574080739100167487982716010402398657540071173549224225996223316627517347783040090568565741243824819937587225215694927574812164783819514503842879530230232483307440869135644102608189249049513899887273880486162286581484785565852114328773163851434702302849499014982321567632756529089542572364309743455578877681230456207069516505159451170092143146757450834962498152780686692504912475284764895283292770179095326588683005612187339104548790483853635896511884528109513930249513721884561978429617485428914528196479671282444696887570980400867049534852615422450636489821393205830820863961920668031357680467353062151185281299759056342917256426226874446958395458299147212277625282543000751311159044041741478558714249954884584286430695947428433658358551108578952994770315140681685295505494438666172394933741425784900473291995005482983787201726196471473986)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [310731275904626793197352448,277159615279532289384752482317115504158,11463938844615208285953451071051354972519052831,18243686611517535381830027159321749583648929313,10385792183277394244725372342646306,304677643984516255467877951,25475914766627096899858909533484608,83083889699401363786402350242930046553,3070293206782627717378197894748,139581970548240167778537205173176538089241284916829,3070196483124643542324197963359,310731571484877536777746016,696981373615975814883241521659121436210785,85080734083962077393206224299293128292,10884048715315299421755620849402289780759606887,152370109874884239084774085699173937800769054881386,9318698385035215909248432459541208053139433716473725367915,2169103090184600058136874727043,9220415135855777749668102573073135357648019045844951938697,11240621053782447811093171328805146005700261523,310731423892980938812470932,2218641246004390540355429217941,286549217142820971910411926,11463960622686691226015106675629439320031409816,310731571556935130815674009,310731571052531972550178458,310731276336972357424920219,310730685608816434491700893,11330139853836081790290044898765171140096702110,20528096412485771998985362654377631,307100218206544116047689377,310731276336972357424920226,310731275904626793197352611,275663423106890615898814116,232130434375680703805568678,20852218768505324255280393889822375,93912587015087786278530621601010347852393880663720,310731276336972357424920233,310731275309975716229035690,162184396411409803908037656135575025323,304685908342177009932187308,307103759981406268281599661,93912720819518430490879410716598365060053909550768,281713514260855157166192307,18824146190955681938067248637064888,3060299011276903786747347777209,20528096412484591407375645996496576,305894244352561382026786517,1045467072086535781833795054222218638964439,1399410584927054772466988619913284713101056,295012731618624760841418497,42188434617733270715272351538830554621914702694516087369427898972716021507,29856974740725743968921741038106372,499305107032317927720138504,3109858921414632362676747089673,1143455502731183451782915036069572958771806028519388938,10385851600773387999962795708036878,3486193909219849949115162048272,21614385223863731962911531478562155489502878148840681997864071928167269948435585971991,1339513581002873390441858868240638332122904,70157788263299323919131843512095790391855944742689,696981372074007542599344777727769940997928,1045430517910914368061038185996573201545001,155538256373070148910610283222343366446,1350389321056485097616539351563469281212208,2292269639852829002116023942870511641343793,1372170050994901727916611996568653210629938,769333375399841033657581770970793374520428721909708596,127614975214222492674164950560854390583,2265004514635331778913618497157194069489465,18662085013552287127045514213734202,14006555826428095419675884380261888324557977403,165507709453014447937421123184112318268,20852822964248872736467868400498494,1045469734356095774496275885669105865733951,287144239879220356423263423633149572933,28336829289688506414920,3763492480380958378719895533385,3763492480381246622294750410571,279811661831567946107078723662437824332,10348792708290509262703721594113902437301925710,23041728536384761556603573106816848,33507808469375222360948313726891859,10304662521887736754154189502429014,93912765731393539457669642223486439151759455467360,6302196416374713310144176455432731472862014008570481129321,11062215086876722271726987502029446807169415024,310731275904626796955449201,5709649626611084873778293721773074691979425657,168167139416253561686175990004269987706,6302379002505105212183684828082543901018739693829583976320,18580846423115005920092534415046529,3464767852448400991231420801725049136334166455850359697375959628527560,86238811568986952476845713546553461146930787661770,84415795379304339637605097185131411404,6302196416374713326500992206561506982033195136019956807633,11463960644619764472686426431229189561416333277,3464769506792270133199001084045878973090433109186891380373886216353785,1845483488157493344881258619989814281008956605660640036576824139412189447153563647]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 36083157273137172327620358637330115787150310744568493588433316363262452156127086128421070266123768689445485935552417344169340987226817075385637259458526281083907395496508183923941183298287214780192224150603846399354596283136037153910433985845472390943238258501793789497640826881753276812654541333625510004329403508713487538516930814053075058847103604387377596817562506689146289020485492166537633135964531994837732249904650141311983564499323656160126540055806938016088629756043547113072159309763835857247601052736002364691048203645798636563408412768920131848573121422532924685953565179100153894304751131817045586696564445210453031378520870658515287975487171465539962573386504713085901627940138973002789422223259588070629283129001570314970143904047752376156495688795823964014246168862809789888173278815542125844689200605494351562747142275391448424669696702056619672837084569526510048568593831482183372396995355790775251983762748851389587339788990495273808610210846459941773562517525600340817264242149183880568775314795940861710977121131244957702372058452961489035236590911738845366726304924371197409407497165265756774185802318706576512398921200898397352482085717090767454679312731773654311303890574111861237101111206288527712317278248365251311498064116322904676172087985110574781141258539400930914839563906896928540324478923223692240974937335695673894851270188132806994378337133563988358982598539652079639060571983938929356597084871272657011580239490129348771193583125439680501200079306056454353010849115222562040737307067706784148563209612144054677648055771220179208468506162934890107771212677115029174728431998991047611982127615529115644386891333703180409753873186609553836894949293228592685583673927858985997637428759170378616332727469919473350154532906732614394175356901979545348891420157313524954981407164580665966761114690418952961554862957032226062514171095724447843917957337816452188763868427209494311228593025891026713476986282585592015348538861444418202156053976057693918806450438671478157137118112193345873443316915549941461479641086639326885454360188198426200927252020827115131869168669393697531152108713549798505062374690472447143853189999090366185487169862465178628788550192654935738080136318528759214518052100481338309858300578896890452876680805244628646701618143174002410093709635278536290742768732195736645179826066032714061190437920178954640465971384242448886394247106867236852144038653415438632593320508949010791243709011338881719212135025875190846931873192533321057106652960657562224066448430599540278960753776718941694138028563375259562812278786309529293532788369818092582487209973718788739947576312867239869563447725961926096919135641970090405518249528395956449881391719704905306135172638650032909375804922022681687434011636025738260215499183693887470527191983537231817994116102832419727985191325855527528277190646725805310430125375378135050111967667683982426584076517496203322531566462444041917758906700950703445700311646467878005447657744415088273510587462882444634034110076666796897893509350570046783922756951514422369089486180717571125675213935017986437374438995590599450330615134026559771532230731462961779295019074174528093109001470770173530937401870982154487767328964470342981049100437994569626188763271183534069641073630737850284911445776918527026651333118)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2476181137111960751254120511760,163513705497222681088541423996229401059,10385792149422011059318317009123812,1399368713839539355543958741511940856527359]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 587327458012545084923398916252037017199513569426477403566118002329535697498993817995162697575232310513042024245328195161660975094496593367104742277962888238551027141206637020918137527427232322155233493451875956126202318767180588028562708636362262538611359840132746891498445952822609822852900978625811665643437516433899033569074828443025964650478670255089117369399120706723862378104807142265114977051974708200106315910730973701564863707458248069888697033667535018641679429533861512590029689298288149758398973673129594325186486030066850340634808497660687963111836358427222274432297996794518509974531034013017487565858874781097464486442954591877415610459015456545017757742738951557794521320145871556179625618681977341345424449288719863415869944301032472230355830618302618764138640634054027246648475991022618619787685057888000912460725067411902555132783654861288417688678760621787853289833671471259264086825968339130684316696654864668064768083388609833843938700506686503398036501581640223775164102099304895235297147366943281346557644542735618370677274694356151322429716813872583045211513475521419834499117182446954061924955841244359339159910051821455664118333016801318450389403970766230016592393586901018332906658530815875498462443696528804431326410954600131091970506360302935193129582249052023241301390827994618112409041054297048902571259824901301194133845780106253609781507834854191520843888673095576107212438643521828188282356866752996479124259168002178861190876892936998435415403189254286043379878582435355054633152198976241078378082639295805225732126401925466301568173958656569612369910748983483426531332507925649621291982076905604067772833315913438502161608561300998181593633419331890479508987206367823558572920161279447868312753136755577528541987685940319839587559819427478546335373626650320699522487848589254492790096089959486287377066307969510343460261404934223370167699272609276324019139059186591773948292896277480344783192097760601544764452862399630561815158931187060023718396600858454374467272170938810591034222800521551435348190912313395834858714446780122608144545982501331742505186627240354155847298208997463035929443486991145808929297562272680614926544102716730068094783282227013826924408765629659628025384612959939411254828894864737822119908362668920211348609460305633209511714529855315952502920943857851530574901242339592764966701148718148633131314461523309607243007362903481505524953670286732040744726697551240265768642839865191742960128282035840123182630017280261000719550110354162595978589104501923609387937352790572464359895686413706691285148601850537298100689455322747745862058133017841084673081707572603366446680042003208365495026632941722205125824997622345742909959639486459273436653733995835479958062254815009888674230037234327056)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170821376151595621465137960914107939697,1125496570611628649616803786381251746507487760875535218,1399368713433871327402055895351421494541172,3070237586602510439711037307766,170821376151595621020758727901718690680,1399368713433871349176298893215872744078201,11463770064561215500475573533006463544161385338,11463628503108892402720025150458350747744385915,11463802731668439910574110793604773932440664956,11463748286489732560413911286735777552290200445,1399389981893120106270514231670838783818622,6302268263795739867703447354256568940971140391217291770751,93912765731414145088089540810617873295861185690496,6302379023331949569958010773917980748333720168279187438465,4179214678903704738938377464666862495053239504865419484182017584282505,574732601542151052974123597617956681832906532630543259,691534197289249232054966106961318315867036,82964478731286747688163899306432054607056758376275478269508513,3070218249840036750417498553250,93910044675688643904767848598825854924603360459683,769333374329263700017170412539666265309814293028322212,37340155633507913841573,19148862829528684428380894310448038,18580925650067413773194781372988327,461828407236815551720831912,459410260233473153438727081,127616029998601823485833078725279660970,2971192717808579287289848708011,127615705381019007726632168358139083692,4090296557361977900505666108333,2070078766931784644199443643310,10385792179651207081740227404512175,10385831804610435425213651778190256,10142076378112234194503542774643633,34156697000923821546274258259590066,8564101453888630928576608791644307813237930931,85080734143377150074437397927974026164,18599866928086454966403086633127879384866143157,138851219713233851222997602711303419258485617081270,2265004514959899850173616639151346055035831,5149955397672493836021719177896020780658294403332503742236934164069304,9367382056858295943657084725849645899986468783653376670650,7601947193780791978828268949998006955852631659920065510333,9367382056858295943657084807028803127008846673340152069054,37044521275773773953983,36750364173507558915008,232141947360030813906287553,310730685014196148143930306,310727143239333995910020035,310731276336972361183017924,288967954225904323427056581,310731275310006506849582023,20284846157406093997267266570304456,11463628506431962392204075644702610741586213833,310730538016849450333944778,310730685014196143848963019,127616192297516913063016737640993962957,10142353746805225920159437116423119,1045432511915256439434466288208835175693265,8564177693091909967314132175961605937090706387,137394892213575027818479367148732399713489651678165,11463628500450273914077641894646800486480395222,11463628500450273914077641894718858080518323159,11463628500450273914153804369000607494425197528,11463628500450273914105447336071876349814094809,11463628500450273914077640713802938603222580186,11463628500450273914077641894718875672704367579,11463628500450273914077640713802938602685578204,1399368713433871327402055823254241816722397,11463628500450273914153809239517523497259547614,114739342158976329352903413172597145588493045382111,1399368713433871327406925853761694759566304,7013468906088290657218661014294227798811097941921715928033,1399368713433871327402055498977476459936738,11463628500450273914117541169709121848627608547,11463628500450273914115118742772908571287600100,11463628500450273914117541169637064254589680613,1399368713433871327406040410046155627281382,11463628500450273914077641894394559321170754535,1399368713433871327402055498968679829847016,6302196416374713310131545462791158639020677623509862726633,9367382056858295943657084807028803125090385289674358701034,9367382056858295943657084807028803124647663431905329462251,927972069553319333353060174560303435868103269547817964,51627593042941651436739214454300101060553440545832704601275373,6302196416374713310148164788417604844699904389592885378030,8631784197242669291645078233976817452737044568484883643375,11463628503108892402720021016910495360004045808,51627593042941651436733744011777513250077867072322057995434993,6302196416374713310148164382442565168043199873804888095730,114739342158976329352903410754745506363632742480883,6302196416374713310148829402484796556065906077999452568564,850150030368723414764550067507606139631791500023479285,6302196416374713310144172479694207029026719849235012697078,6302196416374713310144172479674393943473799708919657839607,51627593042941651436733762620969503758921281829621818936933368,1143479254987584954059702725312559228279785635540024313,9367382056858295943657084807028788617980549929517425015802,51627593042941651436733760629804827753637572495563366626704379,10127499845127776817402819739534885915903357598244293786620,769311085983241370867695897023630304750948324735892477,6302196416374713310148164788417604844699904415984385965054,769311085983241370867777066261619058729441758463048703]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 736908296717863610348485255883884161221276358121854990324637824291997945880647689924470236088462664027369954001275063359758714115721278860228821937490053348413220747192312930891140976683074574417682781743055207568119140935975234271793216338908355638026278344081101671703353969376960212887760885872236770221399231460828977069830018424894423285112722964250643164952724933473062958381231217763855959869228097731891322766638289837655202383279221795673607116480002136094929871104971389121883502177472771650762090456285234632990779534601756088415001618980671783657116536216461174933453622434509235876599881864892183684908110716938669789508752369544391925479072930328660313209667923040955391505966769805803174414735946280971292593032537018961094563331515692473870166264670068986402732302087614614712552544888238133000346725863331366598464631791075961606423535836349316778302985664584160699270609230096157546607819651321034475857245141842973137137339224818327167812181983464341905470508075336965028804431513223488096194106994199466427129921393467473240972578943103655400101110792456536445138101304468816407014783613595522678849933573980128680753076509861065587527244156138307342411527125192942565806689941135126068046716199280418387481405893326274324085913609615610070759197655041599404512614741046622271398549295586470834092295930130404549191976217262259672505717323450879828273602932867064130988375007462972794593754690019860362547702407920375476268538497073491888824590384265560649413847480677655903116656982384831301306527702700897775799944751083373889682508303797307860624306332807417319331048483811360116076762035100929466361634080919047679659727426735256314995974361417336974394645634732419695706845864160763778108880141014611303534633408127740249001514219493919320427333492372533681348141636315468112640222061205505831534555793449563490093505360834083640320602383310694208441330550687874187332831854114004449640062301694344042680194227109853250459369369978263219847844272396510148152294707801766696896246482712390162428536134264842407854049891517068251154271255837630918227512464181926871663609414218183107146516848998860379196173727631731526664337203848903336381005478603258620767465284495092068989791871438969146123275507272067308182383551714985606369797546930452137584575162853199937905777599995274172614698429093384140847416260482931337231878573037467510032394601910468066825145172176055080476860674562945509086300403565835843344368549223301843754536289134380235254381931714406320739430952175480704782298341698782402103531005643587512468037249502009087079078652516963717485302766215542902262912267438105562653178942575106524130978529473508060573118483762806111652924154516456273977159400876402225383536107585662545519252915071381932321481396483676521792107030878038876439564059427602265555328418714225596835151445712875673491555141228348582380573643623182862607596548336150676796734418223690524176969985477228006168710968727940001554915149533618537379522187104955254810806401179768910678234409902877469910826281735526953689533993368122960422608056580395700850469303889875573649754927135618580380072851546974358159371999316947673929208872134488469894414101106522477686959734634012870089688050925380708515544811609432101236842610134)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6302196416374713310148165113124339896207916438467254336512,56249133745481034357278801455631567000471142088687907227974657,51627593042941651436733768607120349560531741985893275048786947,422933242207778008569767644805638744138419794273823353813047327749,51627593042941651436733760630697649977460502767797200736926726,9367382056858295943657084807028803123614645779170757360649,51627593042941651436739214452271533274346495389929201508072458,51627593042941651436739214452596378679235470769831241835133963,769311085983241370867695936597815681562148269097532428,3464669120166117446199881230933499449016172817539592637672533006892045,51627593042941651436739210466129335875318181528037618262621198,7601947193780791978828265704812477625287945560511562562575,51629064268593168043987007725071821218024898811636787444628496,422933242207778008569767633916603002698103151166107857685354298385,86784021772042333175209610071229809309100021115494613201632274,150911507682916176578444612786310115443449141312531,7601947193780791978828268463220183721915123197543306607640,422933242207778008569767644808963111964377169647844481396363934752,5069049242656090388865888822251165208240696703384344465085839050718244,628645016048112160351088788916816002048520035434292855284188494886,2268163684311957701234832456744,19148922269993383654847698614369321,15578752663518967681818388612922411,927948316315565244336386198070541333916637560760253484,1236267070938449318530617970835007333943041662565399599,1045469734356095774496275885688897075035184,1267801728500692302524211706935,15577890950852574271802042950499385,20284846157401666742520033449098298,3723877189608053106897246239803,137389718092239825392676243452971667312275279854655,89162171671905488415606671902487462983654278839619,170821376191212123672962363352433999220,1399368713433871327402055895325033215475122,11463955178168820490999689048026438163663601076,769333008953827143370911901134873772625157284927815130,51629064439214350352496086727283304034593439590580643867278839,3060960281689555379531080780289033284742137258918474577037087719357067885715537407]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2909315009993711947870378427800461624238641235511368303210208037279506085453374314319301842241408218403574971754057880294618722905681447200213039764102106975482001242958878194372450573768825754293472824245793157483785105690591752672128408266479112980420304235112506671777546268234025127740350051131710303604159978970974508375010778283616948226948049508505719321720660495766933605809814860428513137450920919858858915316272706188852367712742567353346093492436932913625564758071866067889989089025122837983929879245147359473706809618198734756409222646981851886017890170939093095399979014557126868417181744260240551891420936572788814338581259826358704307334546570521008711224871176437576567838454442568736068888961253132306713710519517544697485186248280425320926811228024447756002697892019060616889039451446955061422663804794817577277536142159879549496732228592628270393495828719675658572460515273376883626170128928285724299480213566149615416228230724767168388900185009704385324058905378581731574362342508053974473869862521720609527862114547564274047598732364073146267063132016756593321382653949296850738704284750563987281502872622116243826732961836746250995241104716838861216922106876370887169650809907062004514240882115667814329250556234754013613681526871003532926671585916433263382300277391426649618467155005975302193536520490366850196914007294069684873763685201147570460320940782550147931717664708472603371495423611865516809801120176261264134912038692517426542363647507555686044493987337615833002375589939549184168601490615773079555930327770323682862053326882983873766109128664459849276777581794366587283085802766516098130769449110990337047846383517752539485054550342633693244001908220379909846388507382965921118092913167950742740221668728959768549256970322031699877479583664401900681279696921054118720039825778759711949036427912435876222475116272895600783381187022542634555902618118908289103852603574056025352428360392664550810784079413773342047227684382947536829953169159090797001082279689179326850332509054802654782408325199621522994051610248762841288797278715209470530597416807628976432306117160108317077893762561269479958792155399962331784839454074185975840925419546634912963862551329530072559660539635317327900114768771134088169213300109238309731460519896552083823770839923416936835012117540190353456335496067862291443013977207599265091144568824747182252066021880001743258720377149085321065540760435946602494363832972145727416440523764351632134852379597841369466270019543442324553940756596815025303594449295831306615168163071198025387912139302269664525661796632729850479108417573847636119891209776016928259608633534173105537561489381772482215954416695663710250835111845200394059336504132385147743539416689243621776896814435690282401985007124018417492280012575753923089033365788296810260568749396331286701942142491510740860186200920263843034564543601286323486141741651692922504932464250225141002840260610924292093038441135385240663371610749851005727591217436749282)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1399408591085061095092735479495413203910455,30506645739835845477483834613874559,1399408591085061095092735767725789355622356,1399408591085061095092736001912969978888158,1399408591085061095092735263322631090126815,1399408591085061095092736470287331225419748,1246936172300125031148315605179259645083624,28383068247367961298756875844035129257932589088650644095564156511160549356,8578349721151930581277861202629812410733192110432352976015314128164974620546453387261913661882367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6860729990866754317193279376242528451252156390049674961855234258017084430430199636742009388832976224369147573331424452013579420192658630987481349314051963407818875667032659828384889127562580815413302467817493862449977394544975221509062269581433280109720774287107607138242115660844547002100254418263571744955809705550369857044526153155288405414436714995122360829846143956430255712422347861299771577764260951236497951443149096576937628077549868232140731030185079004849082274800814350868301910316434584572667503951065033374416442072423829543296223107869517596561631433925390799656110093759497309611969075302452584369920023094551785638067510705442038370286408189545087897383573468327846112446685439856581621953073328538612694511045997233197932074549405743805155392654071659065995775810358158021999504861825578822669646301688522072393217204071188272310853240028269258686947484656159495033393842136954122855302292791759902501782002571869063998286179312973876080158659407861321258397195796063754424209437152929439123684959114442195153718771117931503971124205155549817491856125361172523333605376850862927869822256861363746119921888701152725477768230726287386809484748128311451784255769833417867533472253997508333421469391566304604153484214784182755350419706350694537777652564430368213311551660521896244357271096205894613450660030760277081308746133453056507789196084575633657942657817930288721954604572256897339206224628616016510802831612035712460158596632249769653422003980111744615273682088955645512024988467511183640796018769218462573815910492588910193864889511452520593044129326654840302577042593323300176106530743639954687554431377575080719063652904959975695208506998049865140564120227835555406155271065791779114628428123858266863341156899354757711988907117555759063697230917200190634076164748964604000000912581336031560884218239037926861634950900884354544932021275077908313563418680166078419772148192131096775570873132433840259419218663990029698959400763731919919423849995639933548347882125723767771488858039789763183720719297901754012374713680345407919935214771976980641271350156301057552631450106723442391099419948210450868232916646282434881373532717240666152233504322903417107442351818060153874486427200923854097368387097271308486021547707191446143116780806706038060048285587844540754765139915070715265171637410686849053211062633286775511449426332914001555411046273041611021276974808535309053119946612237103399605004897148244928750869353029150183533402060631944750321016740334778970585030887648908475147473497451128837986666007510347892151732479058395432474962086500640653495945338456624192454914931971741558421814542627484418878382012445442618695285809391030427840078390292006932439158590730436920807906197645300388044700696276970899017122360584200204788958454568512233566806134272)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [170826244028938121959562363887900606574,51627593042941651436684741358153678868666891055084043116658899,6302196416374713310148164788576061169728234906396368978186,93911694985279845053605003702907332087410798281126,7577427285955432424460062574088849802084703986241325941214,3107085869967747386168245471289833873437771502698759212889996049138829471536124085596498122550007176246492333977519669759]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 20367065389417172127939696748263472833448304675920566689006936770172926887107474067256153041069797590950640030025577025434129279215519915856891469248468087922244411937537435124313626938600639555363360202286158231033841767628101799554415005755931640471653208959474949298978734002705543745982771415012645208371801349949588152702831667294831408658587004785609154530043166437142993465949554193587527674153613330471049747789062758139088959781262635054295180006636016596701016114279754253963460220528945623693103944009893860149660308645389306149240454357168538561830138666144455868624147861551293535044570006059622303719403790370767070675154185947679779141564853505722086011527537523458024132730148593399728597347427924182059298366359644375392228943478898458695175781324537159980776278996651937237973291584131098735408695036407405214818165573086707133603792225173433821430733998494323996519891281074960615417437248890286540143062865787082751414761954964658362460931931885222897949510540189492541642821353775933293242397121177436347026827876912657261791496832791206525166139261005914573029204382433992450155220140823771321110724072981947872494643504132418038021027449354600797791425433144602923632312365098504604373643090730056965528551372582403659343953794700786088091141412974056444140372620566533505262670060352439014015348977660429234048667116502698578571126185958645943593923457416889194407391848605569678384937171077053284768450140031457578783252266531955185999494097629708252590702305883574359009739727197304869533192147948109824583230971306888235280735114529710006396877154792983394902262417803854886572892554884261304718639673998381265233951657548970986882985562232825914577432397133996829073200821581884508430435906722394995410140066161451357044882432265150428003021035173220665443901922704949142888117745401391632833995187500972652639212960697018637248634398520283359740689789260997464300823251829110882081509102521559772516966427614251290967940125041259091117976575698677851053079919574023942406554511458432074554761746294506297034977115828606787107349534728039609466114641555045304591414798485740148349040495981719503873681586409556454474571054764072658495763248258788738887057115117171618669282998618019550489054386317599799297602835638905879128461489327407492110912654087784897515061980412932976834958968689538267279877395747899550241765285676194036543581003470405195952490454981148032448183044013620377036998131183977301371248922344384509687041034159794360033902139061183505330947481653233828137012268408566959745299981879308760085053731356089711620395794387812560275919611107537896801506507781929887205407093323155286174341589937482090698847469534362983148051716503874905699990742949267204803968323812048396922022579805124473416140946611948856298386508759836)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170824378047254586005883360740782293781,170821376151595621022344045551040775077,11463933400097337550938029753234790767959622639,15057373731148018177785111401619633521370562864810267166149423370871724510798164870143]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3466781652041045374882172871126919743309236033196343582695352939709421693235250307714506173255513695234784062596335588727972304724722281449785315562120958935488384183323729955699939357380003104803822800152426188320556204320461089423795300535408348128567578153178068619675206395470349518519645452823340699628359194170173914881417656333535243798385910830169275364091556265988363440795423856826024740087995167651528828963954348185507766375518329042275576316161230698275220574798586675082011595100574392750918435033611929166417802780342173668934425036582572325863178401454560196436663907956807906249777067748644269498705665738863947374953347515468306480415451441708060436662572745161194212751723608226262031505531091078398524472393926064946413980543446586090018393580671399519669214468089480108740565841122507375902409166665109618652877306849303964586553805120980497886000488651164163705755539581365611782847283300692557828931297477862024520554492432540933558297824990536665389380048530683584935805054422197035984425994969574335987960374881142192637945980399546915775022037411406931662178106346847727002554151506613655000550365751189233295020414280613080484023256612269639046119378535957884439594805223098978176822292683632865943305158544137741249645813770351485050511833561432173095964966948809947754415422899112489262094496770784346080492916603320543789152539467784029958270578131749247481104920867075122551301246095831634926724196693587635510114464132893338089195668648278843845009147887598319403781817054978542397332310084126539069921620293536834121319506472892539256013258106701791962734895287070008976596575419383297484177648998612902887560852753663988911881501198677759656003109722049813403066910372223876786575802598050946726221023360446353854946199788303754121029179763872791528070172806869259227046172900489649239473953237631119338496473146783739027232641721122466530162769313470148563553892953115669850385918876220388075372863398624733935041845464263390880729766112509791915708302308348282865237312447889377379342158962228804305902857311194189968418215846866133707466263929070096928788949185824983645565830868107326271715600338478813442120612021001850842498440930710246988418587895610725102728618715708044550547432792126208392762221877065230477244521902987348191901283215787961116921690251485819584518511589434854069143060774035324320568710000322542155856945992643125637576604738088976692394785647416976971591337035444381989412017488093689422259267993285664339113442911246488513676629472748183511411786544067789039436596335925851131645103043066177106302146044799943446255402884771927515316031551272256352574475488203917124250627825988982706551322997630136870047473069376529575004578984971223569495015971558354420244818882785822804885659206086268985781006058653233118389501144309833376)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20852218768505324831635586902050217]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 426 s26 17408 (Replay.Compact.unpack 426 17408 4783428780556286702505625171192416217171448973536687409232075967526552773595244398634092316412886000618971903171415368288160558190425933432064518896175639295669663601048360659213906692974463968349644496428040247499010833186672234859324084260080283740841419344904077688812590322466810382026001654645550711233601515255745050924096550583458004964571319494626825133308583454000034990322302270094226165813392355530016219381132176998599849097190609876370601540548645982444580566247483105762781540146161843177358043461822316726949822712847193499160282504399352562913150979655893985891965958173413326709462122360623621182037528460027236624214016582960003984740755664589600957387541215555034192843290184937977837368765061747189771103419308589209002117344946656373489287258276907613797394936203430468064303163492182039963708950409153482969719487251821745921833380855212317063860555041926892887581865484726956656641131036341702363210219678476957283742880388322958618844087831327705193063295031178539383713249887427643170268989682272186978864189609151670469891009222839712434195404393864006985378484855579663868902057380932047152616145824648268477515764827513252197855593959773161842905993089607770376448715950814340822928495413692381401124750392811745796393153437591412348342602567308471031763772010480059874098504718439248532483922517923269055403825790936761957778066025226645703055861410527203391279412874497948219656289451496997285340928943488482682930645817469393914085800360482137605296150041129362781165413903473709205178757213822098881019108839643253538525484544173167155976602547791512268520411705465428149009491107815606429520348120356374561337253431696086847508287330371966940179656409932224807411923783528693447122929731114518977762302445435014462769442086666465707282450415912681860139174996800437576695396706800066864134416038154973886789408211731289947386009336527385637035553700489401720126708890364552677339048236308363330634518713351253635758892551510336140535613420978094468691456058633546254713106273427739837164016789173014694662071976991201175708976502769150409287844690797836418853710407221800151064541560587083743659237414474854569393377896617429460349025563240260332892905611373966048843438680574685931162701491738000377196140891577923027525816710671109885)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276342998831590902977265664 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17833
  rw [show get s27 17833 = 231584178474632390853426734230558169767000731922012276342998831590902977265664 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276342998831590902977265664 : Nat).testBit i → i=29 ∨ i=41 ∨ i=64 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276342998831590902977265664 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276342998831590902977265664 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276342998831590902977265664 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=64 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
