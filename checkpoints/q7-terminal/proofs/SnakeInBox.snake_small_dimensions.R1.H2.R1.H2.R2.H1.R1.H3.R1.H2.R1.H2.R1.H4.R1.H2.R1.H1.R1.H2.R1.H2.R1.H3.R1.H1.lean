import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 37933755179011)) (.fork (leaf 20342374440963) (.fork (leaf 90718904295555) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 41232558546947) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 112711552868493) (leaf 7526974222789667537028)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 7600842263877932630150) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 7674638256168252833928) (leaf 1204243)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 116008477155459) (leaf 116008611373187)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))))) (.fork (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (leaf 8043618171440365453450) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636831121435)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431771))) (.fork (leaf 52231030431767) (.fork (leaf 87421577519247) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 23641983311875)))) (.fork (.fork (leaf 91820295217283) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528894275619))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (leaf 125905424130211) (.fork (leaf 125905692565667) (leaf 125905692598437)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438747488291)))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 130304812884133)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34637904994343) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 131403384971431) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 1450033))) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 132503030849705) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 63225610018867)))))) (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878470707) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119913)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 7010609527555859234970))) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 1548349)) (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 33538661785629))) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 139101174472891)) (.fork (leaf 139101174472877) (.fork (leaf 9298010295745849426076) (leaf 1564735)))) (.fork (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 34638307647519))) (.fork (leaf 96114251527134608856825886) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117023))) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 1581121) (.fork (leaf 141300197744829) (leaf 141300197744817))) (.fork (leaf 141300197744801) (.fork (leaf 106115557171377) (leaf 141300197728441)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 7121298999747529801888) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 69521130762156212991049862) (leaf 57729259987013))) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 59928820162635) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (leaf 1728595) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 8117540287063797563540))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 66526426767385) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 9150593986187843240136) (.fork (leaf 1794139) (leaf 52233044189259)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 122610379350219)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 8265136760400524181660)))) (.fork (.fork (leaf 9298167940976811278492) (.fork (leaf 1826911) (leaf 123710025162911))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (leaf 1876069) (.fork (leaf 55531981545509) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (.fork (leaf 57731273482311) (leaf 57731273252903))) (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)))))) (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 59930564976683)) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 140203773485287)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372022478413690945710) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104664576229) (.fork (leaf 134706483732693) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 65428660215863))) (.fork (leaf 65428660084791) (.fork (leaf 140204310421735) (leaf 140204310421719))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 9187586568371679461560) (leaf 68727732068459))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 140204578857195)))))) (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9335178535360133824700) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70926889590881) (leaf 141304359002305))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 9482770506747171700960)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3408145) (leaf 3440913))) (.fork (leaf 3178773) (.fork (leaf 3277079) (leaf 3326231)))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (leaf 3178789) (.fork (leaf 3457321) (leaf 3326251))) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183))) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3522871)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3522875) (leaf 3244351)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3227973) (leaf 3211591))) (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3211601)))) (.fork (.fork (leaf 3277139) (.fork (leaf 3391829) (leaf 3424597))) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3359063)))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (leaf 3309929) (.fork (leaf 3309933) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3359091) (.fork (leaf 3424627) (leaf 3252619))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325)))) (.fork (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))) (.fork (leaf 1138823) (.fork (leaf 11274616839) (leaf 12214255623))))) (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 15301640199) (leaf 16107044871)))) (.fork (.fork (leaf 16107233392) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (leaf 12214951990) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 116557896908816) (.fork (leaf 139647641436176) (leaf 100065759117336)))) (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369446043676))))) (.fork (.fork (.fork (leaf 100066027552796) (.fork (leaf 102265050841116) (leaf 116558702215196))) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 131951865233436)))) (.fork (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (leaf 131951999451166) (.fork (leaf 139648580960286) (leaf 100066832859176)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11274936360) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 139649252048936)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 139649520484396) (leaf 131953073193006))) (.fork (leaf 139649654702126) (.fork (leaf 102266795671606) (leaf 12214460470))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (.fork (leaf 12482895930) (leaf 123157785346106))) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))))) (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 15301640271)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 17046683727)))) (.fork (.fork (leaf 17047347326) (.fork (leaf 131955623329876) (leaf 139652204838996))) (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 31 (by decide)),⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 1] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨(m.sepC 40 (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 53 4 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,39464439811,43759407108,43759800327,151735020720137,362875617185803,433245435105292,362878838411277,50583172648976,59379265671185,59379802542098,464033908625427,464034445496340,464035519238165,94567933251606,367281180872727,230917039886363,160547220000796,230919187501085,477242008440863,512426380529696,512428528144417,477242006474786,512426378563619,63089053734,55033827367,63086891048,239715280654379,204529834561580,239714206650413,239718501879854,239714204815407,459650896138288,521224621297713,486039175204914,521223547293747,450852653797428,521227842523189,486039173369910,521223545458743,195736424386619,208930563919932,208932176760893,204533591281726,490441517404223,486042931925056,490440978436161,481642737930306,230925093933123,230925091967044,512434434576453,525629111111750,512434432610375,525628572143688,525630184984650,521231599505483,525629646016588,31947657293,33021464656,31947067473,31945494611,33020285013,33019236438,22281818200,66311589978,67385331803,65773604957,65772556382,66311000159,66310475872,66309427297,67384217698,67383169123,60941766756,60940718181,56645750886,302267762492004626020765799,274910391472232,266113222611051,274909317206124,274909316681837,274909315633262,257312834621552,257308539654257,556418657849458,538822176313459,266113761120372,266113760596085,266113759547510,261711418069111,261707123101816,274910928015483,274910927491196,274910926442621,560818315169918,560818314645631,560818313597056,3723878398533908715133967536258,290175846595386509626740868,374793864665728548109258888,295012731564574974149791882,23909610725211147210896,10469216402,36780085396,38390698134,44833149080,3490025626,38390829214,45907021986,120960507809955,129756600832164,116561923903653,116561923379366,129757137703079,411265404080296,411265403556009,391706724319651455163306154,33650680691584670011563,31289353326164871090348,472847183614127,481643276636336,468448598134961,472846644646066,481642737668275,226526510551220,235322603573429,222127925072054,508035851194551,516831944216760,503637265715385,2525699939344351588937154498746,101210296508,110874169533,111947714754,111947911363,3733767402735228284338795843780,114094936261,473913975381508598435877062,494455678061052546466844872,2297839181240535331792960917705,2297850061572911863455533273290,295012731600610359648587980,2139382855178826834701491671245,113021456590,116241895632,2337464144601039569515252420822,24989077512599129068293972283920599,251485055297462513474867420,696978715322273208257674721511243397075167,85080409585215455019622469322819801315,295010370147117758516138215,85080409585223917500413821525277937896,2387025268239992790898769662188,126291426936989628764777006963582243057,116242747636,2416750342639168027681126224117,102286266614,113023684855,102284235000,110874038521,101210362106,233350577779496884898763003,113021522172,1862087914042038434918423728382,478750269027835068952154367,484784271504135513069195521,3723878398533872666537954611458,3070237586602510439716137668867,3773396000105323967912179667204,113022505222,3080149578105511013968670101767,470277161668759962972721417,67797605706495997883648211980384342285,28484961770008722477327,111948763409,3050424501049752422387882791188,111950074133,4129922732009881355041239863574,102284038423,3773381483992414502928971338008,25151356591633120091278263918104859,4169529558678970041954773569824,114095001892,1822452069906183584195434549545,114094805290,3763492480381408740881655828779,36602664210315653419310,24501695552863879513411458949484848,24501695551654658545891650421952817,70456386216624323759461067773664432439,111946928440,372358007887384040822149434,115170382139,3050356800613450062417428123965,3050356800613450082208637423934,479948568225676996370370880,24989077512599129068293976579412289,479958604479581744309408067,70457359891139638563532955323616923975,115168022856,3050424501049680358194627776842,116242682189,85080734143412216007620653001469497679,3773381483992360453135567294800,1938453072505124126963317885607733932200274,115168153940,233350430241601706659713372,27585315141253940271372237661835614,261155133526676654000935263,3723878398533908723922275438945,3723878398533908688737902825828,116242878821,3060299007143878265344639766887,115169988968,3836152894397854955428928522542538705028125033,696981374102783336583550534367036677165418,25475914764209097614608468057952620,37930235220483615756656,3060318349957280364977865232753,3763492480381408725488492253555,3763492480381300654490599133556,162184964378319173067663356096038965621,374776154674522877107835255,249922448552422044946299815446302036348,372366714822651027402133885,5397335743342004957008384139956039195459457407,29207779150485870011063814801494401,2387025268239722568324058222981,34831632655246777520519,93912364269010545984934015812241586489768445219211,3050424501049698372594478256526,111949287823,454574557099129818909020562,3733767407458171298338078069139,489630011036498777707057560,3723878399124258614864468775323,9317956058027188911068416241286539404453251273538647953827,32470161148251430588837,454574999821002989960434087,379620269776376397172642216,299849025120701883803275689,114096771498,696981374021574484519590694426090201551282,37487062855415949398451,35420667275173707649461,26861378024972473799095,2476113429001218344082526769592,4540129834176254394,32321614270791040504252,304684727102000548824912318,37486702611429177889216,436437274973455094019985857,459410703171527897864081859,680637185043761743939122031412482794525124,30506011840789780536690616122511813,249915471938316952503988834160990753222,170826001016398964404366886536046186951,468280382616925646485327670351186534470089,20852634759883396667092250922586570,170826406753743277466213103689115636171,170825270938805472972669362643043619276,20852842768868255083983525243261389,20852595140965845960645782653112782,170825270790222441276136739165202551247,170825352009016718703371402695264440784,170823972567448957635463881506940260817,170824459424518487088456659438740705746,170825352008998581716591833310211609045,30830530399284500837729461193282006,3763492480381408751883483222487,32174472685761461817816,34535655966782998516185,33945288098829181194714,34535439789602838221275,34535655962384952005084,29517817253581004345821,30107896891158669955550,406215605132538870822867423,336094069753274360757031392,285340291935918021595533793,308303831273901293110202850,233350725623694065024930275,253902021312832249476518372,454574999821002981101965797,1198400920284492276967687262694,1267801729533547841065361478119,3109856503562975099229216084456,35049271596843900279592537636475369,493256788495342665231176170,483583611051007752809288171,4090296556919147956344774660589,4090301396164705704361229619695,475112864947218479671546353,475123491568991181428036083,106579530228,489619974782594029768020470,489630601404366731524510200,109799248377,20852634759883396667129634317931002,20852634759883396667112042131886587,20852634759883396667081255806308860,20852634759883396667147226503975421,20852634759883396667098847992353278,20852634759883396667103246038864383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 920492098317353623931128301698223503209417385659427881751785826994213417254552386123006551213309250306134167246356676886669341817904903193106348462187558500213620954453398270717007341371603082486217333420890228325653000063068284356662605142024742096187590655307516898714363863658582465527263993506133404642508182580049349633243086655659324197963335232622961924107964543951054295936715313127568065183191036152111175578675254270303619906722470392730566085974300233554480315760605414328286192320873739495315248412562150112082877779437266866406815998627189691200229858410822269982663805611190390514309178965714040235729844678582196064841732212423445149993202671604295570225020670875044077996438941133782184878967208608514430916006724618809718957700586293344433698126405836263484591727208177221226420562640261380968714824466436522663373725182184061180992536344253421262014582051263932787836271456174137409664137999459785832172587154614630803947330699150533143876915744547855011734975310448305907203731615659840155979381875711892708999684659549280375220006715851651322943979985707261572543342727087869520415706704271381057912303124854461246361203504504051526904165179976494239353999027824320692897795987802581611681254333390502533708816773311972816410093432241271747609299512918834420785902378430137542326447497378850902236710329453347944447731951851920747025987645141568417983084362800551538388981127007008326044046538542387163825921997594299987452891003163784635211721128846792276798328289670448660844628178314632370968229488726435677031131958105268631764289635860275636985372842962356339655433587281228435793724488821540900361379960682142600007782142888467377060736704708325370575604256774725733445828533494907736331155889708696701420485135465987683380609190440797706347174785276079694815183777494928025044717693411807410056773392660286529219543373125809101330291528461888521913001751406872709262922732382425168868018413913987176752684715373854500650543259572394184911383933515289781370408743965932189829129425158737974906125357383580162250179487583581654288411584480374544461665146482083385352004822242184195957797574713412881883536962553299561070559732739618796451879106740967903882814271368588489909068183437358223036093657514456506350747660630589078668947842121353713534987109068882195282313642639418756683697868748601730011475381813062037364499104686468694502376106857113036728638580409475973996618241312186643783298509542298573759053493094277873664523041801942158257454652638567305433547859338454457805016491347274949042419986371758198172273886125111259640089694211300664436902667454521137534025974819801418490977652886906551872103594986190549225969241481686199245422836254251997253426266023583876900169899317422612145060598086185824557713559612760515278403961454971014057488199604645623379559078735953453717789677792121668334881911874076664562202929011428985377867601370096921998683715646530552463878218330874796326356509740830657755943638479333685073811214878556290490260541665157637064318679831185230225095378958022326961741804047610030569955912640018405967861517323665287316773981560112434156643453106705209069700190463901667682924452867691798207447394645773121285438439824922294275764729304612412067253092723317048769644029465383929093824794048015329102720001318587653948880339699503130217759793424222484453639782157594735386038120743661243210094990816578861086692487149243217124412661667191039199875164443081628729726096652018893459365859202589912846783764304569438947244635151076843314913315135813960676493156388279380776178505953609613599243883518732048852850361710385138438291247008290815085203870055263188606879427200290951016707684202142421030686754538514635816655868276736882998262528186808995944519336526196607646017842846419106348713050295860643721785832133310798658165751588194504727068971303860547660695713398026241866946318347302314608978486907707286926337267126344759200629104896319997232976953326713533080184717022402561404546040268197631698937745115855526156756754332170335447802528879215806955306057448357917536974386339030948710428989900041718279705973000366972716383398665342431912497677732678728800427951412743678473135128763938733697560705450862378470351623854132890983712737681342272577981208068983365187112935725390446514868823585460415649427692192770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20852634759883396667164818690019840,20852634759883396667085653852819969,30255578934535570723331,34682797512225863111172,2545438069134389607106531037703,295012731564574964215747082,291385954105665107338072587,3723878398533530386369204687372,3070237586602510439716138193421,2525695107773648276458404778512,37487134913011061199379,4090300178973663786233016554004,252573927969500865507000674673435218454,85080734133505068915752721102109676057,11463911654596321993420193871880513230573408797,2525699944067294602927847084574,170825352048630800550799410438044389920,167502525477800362327216208234809528867,11463857196788488102208107054463625593146053157,696978715322273227600782983254887592301095,27156778182317086839337,2545509406679948920066556269099,2476164203885642158507327033902,2525624985795799388758018593329,93912854923519861580220381181589482300218705187381,3723878398533314149815147074102,308303831273901288814613047,208709403989753979929430320979849417272,37191446432920582394430,28485214011174031921730,696978715322273223973710376501422668943940,3070237585569438710798272664135,28883389355890008650011861386039881,28484961778804815499853,27451565702741575242319,3109856503120181183861853426256,24989077562165678022353925388538449,4159633292952730481638818845266,82955899475,20852664489789661387284323191231061,32616654085183168975446,2228553227175809090344280789591,307100218566825491315855961,11463868085159615465401709646412531873185534559,3050424501049698372588841570914,1125473186273193690495435806302118689965776031868654184,170824702932277183606006098201398481514,5397357526731373475494443725714463767805497964,295012731672674566862410349,2047343430893508838378135556919698744545902,696981374102783328122250460749541778821751,696981374102783328121069797064632454517369,93912364214548085528449849412488346396201921811066,93912007397180389788273286269933990509273146724993,2297893588806168727225953849986,1399369378453339152207576628686704954839686,34831632655242214118024,277154422952952319775224271699652514443,1399410589389719734609710217234457499800204,85080409585228759254296400410623382162,10225193418219527299371861103900852836386578946086748230318,3549179592655147698,1399410589389759357153448086688062550184628,680641837260320210849177688211651086848695,227305653569584767202824889,373576969978889226459943613,696981373615926269470915442552304879702720,93912007413525244759555204884347339426370065797825,67797605706495997293460516603259196101,170823972567444121489463565221212197574,285334978570979689565917896,85080734133492979066594167933251490513,1399398625283003033036583386045108710806226,85080734113695610434880810926969328341,2297859734160186512993977930454,290175256083412164899934936,3050424501049752422387882267353,502932032605588156948681434,290175846667452899757822684,2287990063768852693607158780638,9817280525885007812789975659811552,290175255597023407560463073,3892234614885201898028365320931,273244834714925284021342948,3050424501049698372593137062630,4050661917871631396599383659240,3050424501049698372587767829225,37193104124837518545643,188758245887610907264672341348112569070,3763488853161210035830299431664,170826001125357033774367765117548368626,11463829971538650036137252274823568574457058040,11463829954922813162415912779651084178492494586,374785156793719442013098748,10385792168764824173152388099904255,24989166711981803550128392893141762,24339485792427016597706669793252100,308304569143664240955298567,299849025120701883803276042,24989127097901136677734560738087691,769327164731593354570798194621155198347349569132040975,295010812923025336249750288,577178715886279451109385750502753301631762,3050435381382074904257051628307,3050435381382074908655903445780,3050464403865959064571037160213,37929982891361134187287,170821457083133404721810896113284682523,74445287386268799915788224592718533404,44214974365894249751705042562472903095274088567583,3050406367162404153156858975008,3050387024349290319090063151906,3367345621852282959114673984291,479958309151519384916857636,170826001046105898570045399622252761894,18777891766776878146786671632460024044654826281,35049241881443712377145271124759338,3351078359224914732,3070166259093691409269766525742,36601619197035313533747,166172485720110228386743467371007906614,3050435380791761079494198989623,3723878398533872664338930373433,459410703171492704633393981,170826406733930190437661512869715907391,3070196483124643542324197757763,20852832872600461493906102266270533,16949965760808210498981403536386980341729825608,10385792160306032874741118528525133,11463966079833120366827711011399884402016818011,11463938860568297123666079148925655675945096038,27585225986601521151314490605310823,11329769548186845591846812948047777071921042283,20852793185982918414161857385141100,93912810125992922531998798938370754913444193538959,51629113488050393949761226450174354083323868473262291897979843,51629113470103519709477803906148271450414829775902896809612231,316485544687170566201846047997911820676693119325800843175610967785698204572412450582266387085223371081461775504905215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1283565036021934041014774022783968737897609166610864631995566138795690231061160635380133462544409827731023237562394435578730682952030300344721037966247416817658809848009977049377528908232342681671078151472228484572938636187292346323312181358760178160058764414292261993257686076268638701609881093215110252776463608476509708742132856460820961211235051301683921780969743851049597458620330786164952102973325915461851792111632677756167352013708422494855416372965095066453396358052072818897131914907877696157412042240336868355932593274413942667474433501064269503387105464008414685349127563718219579199809302671351494609874760023845491522122949863867459216502481706072886329542375896403822871995378779888052265140858683043072538257210926392674570680320464412948747405609324375968344910372752683219299374248055401774899192057984079795614130117688054126551317483510335946852768236608244517009138418332157720853069242331116255818946448033775573494874589632681967286251132320882577630838760265162057518277457769425384034511363840365301219442500757016581632156518741707588179087160858021988192189332504596119493408970031858792739117080032986940442343291951469528041672888556421038795749621743325059178991933929048439833066754452185256280141749131649044983307078340342005352508273491090613481194399784584299792934433375254113110706304227534120948633693818183423608518404374205401513679399861177172461123824844494935451862960667068040271262538739296484996690252206565759118681478227123750952004505569814640669421265830489599088980205471034180236159478528257422028925114833988561004231667500712401951167980235042530874153151333675033936191370979124843173336403249179566611486610975482861664641801800988162141813518611214347645341698562454439702258605276261064918213562738409347182185767574893029848723049404996453189573564247198707193107242703253221011002019487979897808694452413243732681583659982540701385060461444900306644197678373712802809515290508816206989984043855158432890014721892676077440154434575407303342332272157718075474486434497403551297984275945292331863223591538666717004665139908865277944406669827717014918642532999655578787040187335860885538980104008129577736665728674782472152499039036693801383775561192781370196066257449969605086371358341817734650721459541657871666885982073537912101417086980767017151873506289479074371048323768975054124178092555466586143748838692538441756413366787479481222244679492710234646950125416407426433139335106182122841856993345613141977276042470090744536227910202493042916920396735863889705452693626092384802456859879107334780728482581456639469998841400513187032632820487444631768838728868268300354961347165337732541876267902166603014359099877398846717376584536974715476778394512094389237357486854188321492609083135549942369466955785188144523485427499885407474715163401599964835977043908661415026203650059968964895924138625563740604776816291518167530986609522958450002748619154832161273657768235378085316700548750882621404517285108167501520952118942354790158896150470791096669641280113476710434759176757371769242654126675520169277123525781689777881677070139357084680791086302331842838014039256724929259197443154604801699528722899481754695990770600542418092961120151226915839607085543396274126640620107756669814878763591629453951295546433280659132509600346509243043703323615274473552239533469076650425150776098369602681100026523904251707486620248026861056036272844555976033030817315848328595242)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [307094019379952797156545687,170826000877742426449486636559598359802,11463966079833120426269384636031586293144786317,249915471938314533914389743569137833358,28383405238469759863425742889750586044805298545414674072487485735552292351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8862430148695342136991453227117934634768008430685886963772256248261247553677772496281165703731324246303871796361020888974648858867257863706254272030464653699023233485378055982365768700943560758693591187073200253221927126903369597930715988078013625499254337807944597956470948638469245503442793574129222845974718806886983532659046184330878213543230655122107608231518961691884977894806427577738853760920999505696702026072223467238401504508690446760845586966435044069872797535383154125819396096908611109245128419660433113695180092042173996430021304752426463429509779174456854512729672267534609958564604488716137013066298633866470153364013006685547261911272190539260407346358765547200137220382814663894986447997856172442097764280367013546500936130075992105049415565727253560703658256563893764239908535137271705616354617233954132727215617938859794856050022190509038904813748414138648151739243617844888577299841428296223444049757529756142839681589593960773690429347358195611861545516804587029396865435370551883262540612262634065036074663775284293735830640313838547522539782601273226872155064140444114345710935629319449436119166918181824494365884949104223769519232603892307347455944877828854052695137043075929724248191297547349058987168865538699119212365950946333373206028861603404611446529283359586502271737912134488756374247680613823212345748957165272768427969426761918113016514519245085004029687459841214713164920310555811725498313899517106002787454031964178798331322560535638260787878938248004140935908214960158792617137344546537177388465754764695163638567509401545707277773787307493990020645984417174562145341079785521453840807235955183332253423682926460810694678472054794346886021747188433937352846955633757692421781156912120491738063885443789732281501277361091221048691789683135748577715946837610039477806569092869650926958520044976941505067062561931866392818130972183211694805843931863664607571365728182744473196691981785048184378059896194452143137404603882657494155154566368589143132564662208374485246340349912932556743882762517916022283428282262995417741830107338370360792773904361566124419527312030794074111181420766441148393366308588206069453188390420411281732194448272838663156086141221858736144960103564041303783665934898718618335440180527049170021763946003032392785188726453073313994337122371867145871775139845452248197583868521406407378282751929796911920026636089417555769464881127723769498909426287391925127593974914328788361425871740251704846741595986791399058340579606220059565166354844673769933693111234506107961112949598867904889073373244232267806875888532788643631321892630995657712004865251287360339216234034221985201475138586536599962715456610169757697417226583492801347462095061573084190758509341312543874572722324284168809872871973305480704222530704882003202802308)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93912364209112207964205989611036425678152447563269,1399409921854628951027444989072198029973262,2297850062753611581562071127824,2268149173217337386396398393105,3109856503120181183866148919058,3882326258719940343936451811092,37192960029470452225814,20852624863617375369780105043253016,308303831273890294772242202,379621155166037737070303003,372357417537512892522469148,291385954105702490733385503,459410703171527889005483810,372367600176287969400624931,11463971548280015999997519562694342627814807332,11463868090476121800326328890372768588610672421,1399393305044288718534255958788545611044649,3050430545678742395942117087018,3050435389646198234874783766315,10142403270453049909069244167624492,10385792185696870026159227760056109,33832327020622881016240913838642990,10385831800987052239343518724790063,10385792185695245956060604315506481,10385792185695836269885367168309043,83086567492511346599498405828904490804,85080409565416877166995646704291878709,85080734143368688774363780433075672886,85080734004719403193737504735049455415,70456386216586847059251190246918002489,276871612173775768615229244,2337464144601003531920529037121,20852832855675500830111965476558660,1238086333625308026694462642000,30911541116865416832086569659438930,10385792183276066169276841876658005,2387025266911683102404143880022,19960089892662723320120210279307097,3050424501049698372592063321947,1916655063575693999305181991629208116860767,61151384419650298246720488980674385762,36159095574647381858149,2525699947904541684425098729318,1911609144309427916661892880232,151133585647605209121986409,3763488853161210035821708482411,170825027450835677736083443647644178286,3050406367162458202950262364022,3723878398533872686337485444984,93912364247225826820185401736316090630541699192699,3050356800613450073412544403324,618761341170174692034650452898950002004255292909788276915355916157,3723878398533530359980925163390,28042221911050895464321,37931063882815051929474,93910088972240842071570196264069989714530190628739,261214153400340284781587712016780498820,266531065383479948273202940257901877126,269189521375049780019010554378462566279,263207995394017658592240617648887830408,269189521375049780020307749420149381001,261214153400340284782884907058467313546,263872609391910116527395326137341187980,686227028020344139763182573544717851014007882952272524034714048397,2139866344655587628658314545592043551233934,93910088972240842396128364004344144476841688831887,2226978630587347859587278521739628089907088,51627617395232046396996563292629006535784878578397741047748497,93910088972240840773416746211785269509485293082514,93910088972240842396247220756701908645774348195731,5068892906866071077149318234825653729510082259672701590218151232214935,769311448860667763630628801310032938330435403949217688,295012731564438624505468825,33102090922442304257551995165153178,61151384419650298246720495578549458844,93912854629478674768856097002135289165618639017885,6302199389066010467607213074437353323818074595473395685279,18243408941771553665680956915457517344946067367,32765309057824266590121,1911606726310214734813867055018,93910088972240841908894925637310504854038761314221,4040782583748739252703300097967,10385792160306032874743317551552433,2161644416138527674595226705097261064591286,3070215825937757376390993778616,85080734143412214383964900943617300429,6302385004894426179946975951262542540080531794363357337552,422945898463371453442188624521649581070846721944517479391026649070,127827554238122886363146043825494406696086779120912829572277893462855747732552949817677821,5675491706876960472527864349606138777347699343454335570556171210332158,304684728327017046973356031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9580565196685705004702134365806766650443507006074395869986858793699920357012179129256384884677320946118549943833144447039983888690210407788200193647884870757514789552286235973161437647185192661151820968809085774684082788303653781540792866597499406333564514051589634998935850457596296123788720993367653639304190630683304487351136941246010104026838422139873385875626193847824056159768054037657123707983642823610928853371422587973978735258999711210883582045183535851358342038896000597413394751272997413837953761907734348569191718562595012542737819158154462199404333899075836441037758109823699478341232330339744671636154102246585716615321979569663352552643162301852657141172772132750329468393627781344019934408795966412794677017932245999441542857952870573324976817454918375374654816049330508541039748721980521551243153030725198792313788450100662188813902804583539032213794625980745418981715027719190160239674117444810833087994879584396017141651869979014666871965130134048488115397761130475512058339753232422254005785112198889933102303930418920581614102297943195450562274205984143419672245490800689919536027792190011243582552084619948018652644084976103888696453333289724969345992421231163168519958398081505663300379914303750570312233035293643372026999117023812786808776092760484713379044428185846387535670887494693394552512701997905463578333965450172232698103163548686893112984818985385478083998231863442062252886217759959761587460384086086379201757998115088980600177394025037341075272521094324521403365281865337087588955899328739828124812582069527081281550692686185280300867903240675282109064121840105726334819604057632327858375835377023277880615739440823402732215662115367033794152159120388354741439196606901781730293514958400376247404593070884489822899597798721528659449786598045303590784246543015108702617740657644046871835326410207734532269196688296385394440455825424234295653509092882001020494781616008468481919843874089174219359861407493450159054740631793865209243088122364609055860477045907112905443634878581943019342131225713563499038126432586309115034031162273432696471483545170327383698291610036908155397455519093731597974705645270600318854142783421566724542873976466447640798136226251376637316463829640295149810083448028592410002580468847227091336841652833083316819239206753632582100465714071360547689045592409820899061152662907242622141441934277275388773302313329901467726670198401190618086186049716709491801076423413298745608365769797460503492509146573574482259215540533655837009948399856670364023140096552124444669997597110665699396107436955213293736457089605587578651914049828014585834465479792879655817342487889660643297626483338043458701594470127514178081459700452177783659130711032165688064105686254148121538916218904592720731503041766314318328672781281392814906566053568459876216707234371644232253304493750487848045180970898575650839306831197827494834653159887525819978049539150163252183439636007385350251578977291399334975656497498543966814502164906319758418137170310957638810959988434534480473809575120950389789247394169145974107985375684315595958392421073777184121294638577703181717049154088432240755910792356476457848266731709333820692886676145588161421018140263305707178378043020621263579444271622144818122768451779592487715268)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [304685909207077049893132288,1851221156783989188807646457891859437590619,11463868090476121800331162969995475047188797532,6302385004894426250736342094784022267445680596653388077220,31436620943808122165414,2525631030572381333703854168231,12667999430200911908685639786850486378564589742,2297839180797813474023931680943,10385831787687244820025515302492338,17526131376889907790096122354636979,229721881895335532666099894,506867031272332681168290981669227522748534726407020972930364545239,422933441750795751919398433290738324029866766634210299564485974247,1176448907947880191208927394746610555180738311512561900,1339498958034477301999706242413053505902852,2292293569202285327882115509063844910471436,692809046249628963931802499298208129999772526450096268930434930969,769311448860645985558821184223874075644107049998096666,769326433356217692667269037636488580275292094206581021,626988863956780722245603731995914109800463091824753074396490570014,422933441750795751919398433288744157517635734398127832207397689635,13738435180456900488294293332723388990535309604,26861486056367816612152,374793864665728548914567559,506867031272326693030305965208358009939344073306178811822317181321,459410260377588336681720205,37930847710032937621949,11463868066547502659324493646036654695684676079,34125698609287369883877156695330805849178821176070304888052975852016835058,46493628062736060190948265482902767936250764339864532271341170896283048436,1904722890671405123732290141114727564744538674406523581067937354413417884226361855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 32383587196255197043753194419166948825367231985850295393752387407643678991083275873286826344851750564180979857665306541789851270339403316711779950138286266749370998706463095625019030666410000653391342695685460710906625546645052250416368882441573767951191545737387722418175127898370381644083282794249653324166216435079794689002332429559692115380086350382483644868589106668803711213372239042365149122061060987830441730432700150210688278521031546218457834386395178959710695200471567012921529170378143612362493530399394828325994049270960554557731403574680217461182532706519730746275906726156535519978330009856967133538770935842881216353459488607114285566220219430429445941437081644470888264200095203478154775469488671431074767455776233427387402295804031602671464732104865561752297085270451901148252357647818626139165520157649505266262029592927545373193256308765201319454928167956298693410858328573596876228524511782036495175764292113364199448401870447015301201103990698545286183276637515840365526440948972905705076988469246256342936347899064358379025364061175280100120229875573043828337152472088577427962416184294917528917248902377230111329738407697397996067140588016255442418348085234695853133786512342987292174984850868953362447617722267046016120928472171176202996009687467506612490830056421053779807943344015371054700042216111633750467450126871485424382369674093066357878146907005884584988635187674329618392978335525233891217411683287500752919388291638054171435540828631935831095734381253505671859374404552631095831635122936893680872249396968835204736295544903202228795787933319261113481548818815711742796366944186098493825056996215020785047876958714300054483104152591480292216120541564856273720051063736805081410055500176611118383614048121835634517574175686513461734005425026867948286754489636119428923268650316067713392069632342687453104746825144661489963118349301163376175985457361962660114016239366599884201389393170216959918248402355406078937881655051578580303598203388576214901314197598101486578879404917076866595032308628881724271903571629853604419310994661798556709730757196660365438496990890465394672344882514106930121050330171196221487934149653628960762298042195518902187017912796224326531942494467579725789568023323567802967917162805566723229668078356210553602462416965675089292726469875619315693310079795400973546070487049107208705537955843038228076494928569797151273943025615787622920665798754154782304398109835601678481984366263545794407682488393740151875954690115230014447895087155121869502197297124955021116967484852501291059592723835869114786806479129441984227499881794291171585796181183477318697889287927432276210382849792884553440760293191036670068686372022665192227843118298733462358977255389607584576860032782320434845208717393705429222449532088289006260809710331706367416098434786412352277486792854911151794021479304451697186047345970356036123867327670574123435803284388975034227762012624379828201242151646309255055762942645940849799595564769523762331463188989)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422933441750795751919443083787113134062616887514795066144919329283,1399397960263198461953897371423216154188303,1399397960263198461954487667233574859840016,1267796893239991584389442705937,10385831787685473950608843332295187,10142413177598518121249085675248148,27585344862694772468870785960679960,10323659274721488017671437973045845000027735662505643678234,7552907336835960939975492970980947533753037924530030582300,307094018911567440793737807,46493628140094059284432232166603192131945686990512812895676369735107418775,11463857184823407760494315504304382125568170702,2268149173217337386396398951204,307103760557867024076675888,170821457281225573591082490657391680503,299849024291916392299142138,208709403989753979929376268988227951611,6302376028351860451519671894481277161434370964522184219647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 39394498004761164372767692950095868089788143813785414259391063744790849601787885917345804419060729344596879582346949118779251514313500820995130283159067815069480146256466401330056011170856180199901390964580716404004079148939384793643542470007978596567165243053444829462262272441479911326329191193227894446202499674875918584942562728838824252187912126242361754647450085394117123664340582865226238558396734800040870508777362634222527807788229678613346920964989390949156737597686862271555163130124946622907017923839247276557264906632968594024894363834041186615725765187594586353843076769405450694382030405582193095075117768868643527370315074071313374394203806887544370374449151853484155460101615940187717891314978029452663872164054736529112053366678427315900492616841503789367635310800846402140576366920854883045559278331463348045390428858819665362510342028092479589539914434160403017922115613977124861125004102064065663957766941391100909296028818240337830510157158559200262186461207683656684650850475498820458827128127041217213978432894483982560358771608701370015169565199185771512254805598191321721058923377958961202642480635308796380856604895541716755549849209771284036479154741791271379364060440658711643091918661027400801509962264289677985079036223517214119643279175180835748535807219246151452978094954919475988943571193388757064113075658957058044932468934292017821581262824488987811494046658013240787539633033452030018763230251657731265954774516521571354749606357522827881740381421049356150422707535207429236297401857248599389357487542580222102326553663894578512347618886281704814620191606316800054378096887154845178715720635154858045618372276108374662426956675709769596214858262554424381422569403875066488143617522713797289098597521237690497010375772539321188173547503260837703497665173061782415957784718986126469941252140273250394292902726357995821393636294492128400018353182671331385018365883499430313627805320674685884734679272369389497649489702980533498342652190618781161705346453833577199915020509679613495644735073364114014962336829595462156478033530480883039202358540321585699721665229261429278630427994924783012102055913346952655099983181356771679234458109527712984811376381112683471803755672921566404839662032823454066543479307143645279440179556513358286519835010339178055180079309994114347776102132179012754999546676089920278528834442603223495491892998390605326950121297103778762385590596115321650381425710295951620048672885026713138939848302092943751653051771306725889535439830054546926319844185890002982148607809122315192881364300725547933757510054553780118076218932551993291095601044287383897728748650274114094830037290738291391503254051752131067203951940202126999992116666840633391485748643742753209299803731311463066335574955523345121697551938352658381445385891436986310259296598460226875601093298623630284963797065324459839388160700573154404191017105324352892068358220968519074160936634432504768098234111031693727505445144346630697454683570828)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2297893584083135722607916260354,307103759801255671084260389,422933441750795751919398433286084727970404927372175923808368270536,291384920277302867188096223,422933441750795751919398433288744157517635734398163887396990688501,769328991876287080183169042130131177341539768568651008,3723878398533872699523302989166,62074284158892565983176950583064322912233222087888639071821172,11463633944968144678914852709829090181207465393,167502525319324692124102191981284433332,74445287366444833145047757908405853621,2188942775204784866470868393398,92085487135219343741806385528026287969706883915194,6302199389066590368664765737880299424486137070121077906907,20609146729635817703698870047776223,1238086333625290016693999672801,3050435389646198234879079259618,37929982871566163353060,1399369378047869223500348231180308860018150,170821457281208648186345565322468531687,37929982871566165712361,3050387023758976494331505843691,1399397957342283870468608592966712531754476,20852585212053514168745336610627053,20852704107498876569853949463895534,20852704054298466228930038375783919,1399410585008243840468765984673807132401136,2545438071348773477700429290993,2545438069577561787451141660146,20852585212052923836906180886011379,11463633948956396732210545263061758119180115444,11463633907744243416939721223641356166324428277,263872609391910116528620454788896923126,269189521375049780020235683030018301431,32535530442319329623193718293143032,32860048995977756349976874313719289,170824945964633052458310835207079861754,11463633907744243456558638184124041073833156091,93910088972240842396128363999769351970754197364220,11463633907744243456573147065027088457736134141,1399397957342283862005241979603206022766078,1399397960263198461951535827878414218829311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 68155016248303230781798814590070337183805318376104815176987819731700312709261988143001480661688355109115275617454545312568689462152928108748642293272885123094044687280937115242079547055940560441215632354506259718196925389217258311590929163382167334231272317241379503891322275559395420252833019238620797946479805870127983267504698759748111763539654228572327343464532285084920949160507393094276354361931402821581314615197447183433821056297048955645309858239670581516789537780203181388281167116846559156303829251369914004163719760596581423680431040962903577558525404436057326009429726153604570761363326799704693734373106137993849012564099403521609414783465020218158133566012221360207247121152330671823496263902823256161293856956235362629669329331616551748909949079148296525982748520022197359208131983470143313731069844299076739404767826969932053389874101658958326358352999366372963645973395131697312724129949787180710581522757076475569567020871531653048181552162136091428437246365618620124654704058342143500991216237793924504156396001864705732134060707408560087213731405552665422237046331427414220374660034220802136466805907997143171249862502074994714720019947891161197094772096128455836290385658528002952832729285674450851284432654606861712786200163143616069658516230362709494445964515114346547528768553408253476788950428001168772472811379229416833088762496278355819307698227378640764866161276744489059158745402097430559112691261539124305092089060911974555464528770820816773924660341464150325881246609314610417036294682795977045948152513933914054625702272086569835147665084352058749926414810797744879541751575679033321325386415512888581449680087668543176832815128983742870061761193711651438584772284770371575425513886397205826061757611111017629580248558152901775129777996386213407998066890885855325850475400527761216998611457382290576893451863816993231481709478500937695611996258988065808425946853020583442931487154281761121965232698011301879917813339462723575760845158056570842546250842875388802196747083710832123141117807011785178260874980634550543996716337363559479493912854554690539692319145068456540972369965966387758566425677521111167221428555386207222761468458882404039269531499538726315625732534130437562585503383870286509342070799284949643691298208909631635973872670296690018131390174010179224900286207440811058451795959725063746534975034069807268439243365210291830508853539961294442296527683257017429505265582547769601208464081874507950951803979663505892337959029588258087212423215778026172992190960853934905874759068742490490104083395163424351017898194814119935161303999692004969937099603271227710632048111188332664345556857047667118733266389895337264859183015641280592590501625298315313206720643034560258136852906383574127753603770590615002311659835819172907823291581788197414192377422225509175489657802485255123915042375990597225959510731646340353866064809202791317253473491013445018073233920541577676157340322820620010326105029189614285664977347729926445215730841160020459560484720374694275748177554593814)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1399369373503935963981899455262824499125776,11463633907744243258466467838878731249555480085,11463633907744973682743626597212892577237442077,6302199389797385810604668159575532790901314107540141153825,6302199389797385810604668159615161379268281651887009603107,924978914244362205016269543514614148223942684983991845,93910088972249483595263447431926420645295084707367,422933441750795751919398433288076703804130563719869403173084962359,1399369373503935972447332176143341388701241,1399369378047869223500348231180308860018245,2545438067363538180638177238611,9318342199913554135016333664989368151463876128689612529236,2545482805293682368240745455198,1399369373503935967610743201728115416211042,372367600176287973696118387,20852426755727452406279820969254582,422933441750795751919398433288079543658426411374937613427438264002,508512535829653887210445956302285487250905639746239922696531255274,170825270483180666993665192977533411307,2545511816412966891135941746668,6302382013565950032808465834464577691260713971922222063605,11463851756920886893586365979583783560420171766,769333742202389162085554026719811954566223425048453114,1399401283576735326042067669627206188408827,1238086333625290016694536675325,93910088983139184275339069360720535788461472260095]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7761579373778332874797260853453724395244921832340261543947844312383255116803766729306423264776822501932181425033603475515189819033276294989323501524648455784345740094246981027759182272870153931539935317207529495226176059695480961114405939448869669108853421424767720044700181845101685790913166053797052764612195443537990681230275668354019066273776302261020474113798311967782012844742665839515561088915118984177805806489585434839226485833063713849217030570023864830581152481602537436311837074521691469880276410185567365028527986388406317222977256767471762525815746628422456276928538380318666285415584309056399989039966350809543011486405354919762068394404996381931536341163602961692331580835431956652950895684320590698246326948217452048103661202240691366616427659327038675728251710036592267141192519582640666620988377034115883188752908626663725165473634951534795381156579950363338822512562825744491562366310496878189937648955402264284644466052360789815073838553318687382851518702579781497213380995799461302530979715490800584826027561943597529709967299714811048704369863699754919438423318726667278282933331762249321687021910161568561059805938249952125211394736608773572721875505819720154758280517408554098403774402815620208338848626840936188168475094776363357564219484520071291371506529506823909371222227153136743432234838664292704284115072940436047257328144729352360927308839586118020437162487312954450399920843247003442586968632842805741827151896042249993086912819695918139648348067885959662304474317817976169990994241843198397511526766848433223244723142485698431954382390059179573388836459202725301127981332452729492393895340898561700450964409518641267543195426231491250943687186935329870339569930774890690260514820287342983320654133298459543816117264584357627594037262634283489268652452033617925097721966446704680679484286267794771961066209125400390876753008395012220668572002876244990392099444881489207653974078948013820891281268616106170985811628258115904492762802054988078403995216454970676154698305941654568063218671154022997951897408657297347136458711703453200181591451618010094701533576010492120845440828376031950071470340807049035166528515028123105459974034026038492546726641726658263689213548282102769420347087191229846011875015154281652665004366598365415371341099469292811408288656004681731017765234165465987916441196103014659430883041350373457811736184296583470477859815792348834499448785117597361480638460573146140971913385952200485674869532582799147755307151808435135998428277050030448989937042061998928448555476709985398750322734452133152053205643779883043639422756102132682385695962575696574343182801459754912174434020255201707543939760779216163180416875969518376740705175353698081234810622307328998329492365054982062941618021950930857470407022644628735287656216644252405497833048542389532819984930611838910041925716067260938749200245417164840512186853591467477010728808848535151126251749147555066565467105802784334052956161165792488990592833816441697528769547886262)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20852228672025639114814144596582669]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 270 s8 8192 (Replay.Compact.unpack 270 8192 31378408327496039153511295454564195453503608261692789180070180472602176107047781186931963138173713904793587424659520029101219119852321860278952294485604030889017807403066344501734410900672172613537118115318173645115700475631535466157979843444823446740796056052871657564186110070049860571241229354152767270605212873131576486407106339333794853794322538473716832965566901149027125407224943874087045627606875214945298435033387217838839581673136185722953826659946649395258409588241525870433224582312617538533018639906864506480825356119799378981009771036259403020709287962972006453358553570028498712846091052135990536137730737249325113858681250958817076621360757698271022213347708576257691762364299681992689432251051013191980721760461209678597080349518515655236802769540890675487751148895571435653481190597954353330478028518827283488697645177896950787478761938518746468216350232434987319484038821042254852349135946282232035860730680886324373458708558454792633963937003918056120907357837570159187436109769858256783345717583914399318374239214574733775611198483213261959478785847294450791303390391896436443338283991629228675610369784134330376133965791143964556570165292875867516073193820139858708324148764174579614355570950809674298071975446024181821633265422788172772260471074217926319763032665243244070685224217269560881664595750234048412710017486498404207668680442366166773935394610838337553573672955473061096071901816906116047655652869792421077788080409357707893958137866701424250198959825618164)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390859703835965944850530921597129247035909776221478647268114432 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8461
  rw [show get s9 8461 = 231584178474632390859703835965944850530921597129247035909776221478647268114432 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390859703835965944850530921597129247035909776221478647268114432 : Nat).testBit i → i=53 ∨ i=112 ∨ i=126 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390859703835965944850530921597129247035909776221478647268114432 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390859703835965944850530921597129247035909776221478647268114432 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390859703835965944850530921597129247035909776221478647268114432 : Nat).testBit i.val → i.val=53 ∨ i.val=112 ∨ i.val=126 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
