import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (leaf 1275158531)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 18143082815497) (.fork (leaf 26940249612301) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 97317584773257) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))))) (.fork (.fork (.fork (leaf 1237015) (leaf 47830433718291)) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 31338296188949) (leaf 48930482233365)))) (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987)))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))))) (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (.fork (leaf 8043618172539877081226) (leaf 18143888236557)))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069837)) (.fork (leaf 51129505521685) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122606218043535) (leaf 122608365592719)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 35736342749213)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (.fork (leaf 87046200935750735069642768) (leaf 87046201075363972919820312)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 29140078338083)) (.fork (leaf 55528357404707) (.fork (leaf 55528894275619) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 6641602578041397330052)) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526040113556504708) (leaf 1368103)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128105521160359)))) (.fork (.fork (leaf 101716705222821) (leaf 128105521225897)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291)))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 59926672416811) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59926403964941) (leaf 33538393350181))) (.fork (leaf 26941055082509) (.fork (leaf 59926672416805) (leaf 59926403915789)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915728511147) (leaf 130304007577771)) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))) (.fork (.fork (leaf 131403519221931) (leaf 97318524477583)) (.fork (leaf 131404458762415) (.fork (leaf 131403519221903) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622121) (.fork (leaf 62125695688745) (leaf 62126769446959)))) (.fork (.fork (leaf 35737416605737) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751733905)))) (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320616)) (.fork (leaf 8855234388183685070992) (.fork (leaf 8855301943827497320592) (leaf 8855301943827363070096)))))) (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (leaf 31339638464533) (.fork (leaf 33538661720085) (leaf 64324987297813)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107957927) (leaf 101717107957911)))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 106115288719541)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136901614182553)) (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))) (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064504365)))) (.fork (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221977645)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 106115557187765))))) (.fork (.fork (.fork (leaf 139101174472891) (leaf 139100906021045)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 139100905971885)))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697948)) (.fork (leaf 9298010295745849426076) (.fork (leaf 9298023808193998979228) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 105015642808479) (leaf 140200551833775)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (.fork (leaf 1581121) (leaf 96716463925156082222497824)))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 106115691421857) (leaf 141300197744829)) (.fork (leaf 106115691389105) (.fork (leaf 106115691389089) (leaf 106115691323553)))) (.fork (.fork (leaf 141300197728441) (leaf 141300197728433)) (.fork (leaf 141300197728417) (.fork (leaf 7121298999747529801888) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271)))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 5167996939) (.fork (leaf 7181295691) (leaf 6107521035))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130305886871693)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62127843418129) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 8855378520966094717072) (leaf 1728595))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076869)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 122610110881991) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725718605909)))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (leaf 139103053717709) (.fork (leaf 9298154428528259072156) (leaf 1826911)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (leaf 141302345490653)) (.fork (leaf 123710025212065) (.fork (leaf 141302345490649) (leaf 141302345490593)))) (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345474209) (.fork (leaf 141302345441489) (leaf 141302345441441)))))) (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443)))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435217571) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 130307497681093) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 66527500509225) (leaf 108807751456828358694338600)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 139104127639781) (leaf 139104396091597)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419347177)))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483601589)))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))) (.fork (leaf 141304224768221) (.fork (leaf 141304224768189) (leaf 141304224719037)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304359002305))))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 9482770506747171700928)))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3285391)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))))) (.fork (.fork (.fork (.fork (leaf 3178761) (leaf 3326217)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3244301)))) (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3358995) (.fork (leaf 3178773) (leaf 3227925))))) (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3162395)))) (.fork (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3391773))) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3178785) (.fork (leaf 3211553) (leaf 3211559)))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3359023)))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (.fork (leaf 3375413) (leaf 3391797)))))) (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031)))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511)))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3178841) (.fork (leaf 3227993) (leaf 3178845)))))) (.fork (.fork (.fork (.fork (leaf 3244381) (leaf 3162463)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163)))) (.fork (.fork (leaf 3342687) (leaf 3514795)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3211625) (leaf 3457387)) (.fork (leaf 3211631) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11274616839)))) (.fork (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 647175)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15301640199)))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (leaf 85771570872336) (.fork (leaf 86871082516496) (leaf 92368640737296)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 105562780467216)) (.fork (leaf 13892714512) (.fork (leaf 125353990062096) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 85772107743256) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 105563317338136)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))))) (.fork (.fork (.fork (.fork (leaf 92369446043676) (leaf 95667980976156)) (.fork (leaf 105563585773596) (.fork (leaf 10469629980) (leaf 13892812828)))) (.fork (.fork (leaf 116558702215196) (leaf 125354795368476)) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556))))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 105563719991326) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 136350046027806))) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 95668786282536)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 125355600674856) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 105564793733166) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 12885549120)))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 125357211287616) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 139650862661696) (leaf 14227767375)) (.fork (leaf 14228774996) (.fork (leaf 15301640271) (leaf 15302516836)))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (leaf 17047347326) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 6, 30] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨(m.upC 21 0 [23, 17, 5] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.upC 26 1 [27, 24, 18] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 23] (by decide)),⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 4] (by decide)),⟨(m.upC 36 0 [38, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩,⟨(m.upC 61 1 [60, 63, 45] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 31] (by decide)),⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 12 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 15 0 (by decide)),⟨(m.bitC 15 1 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 2 (by decide)),(m.bitC 46 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 31 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,46181904453647,151735020720144,46182978195473,151736094461970,81369497767955,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,433251877556253,50583172648992,59379265671201,332092513292322,340888606314531,464033908625444,340889143185445,464034445496358,464035519238183,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,376077810765869,393671070552110,499224186818607,19596021808,27651706929,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,178140481753151,230917039886400,160547220000833,195734815412290,230919187501123,178140479787076,230921334984773,195732665831494,230917037920327,477242008440904,512426380529737,442056560644170,512428528144459,512430675628108,477242006474829,512426378563662,20669894736,28725186641,24427991122,398961164933269543421546580,55572861013,58794086486,63089053783,55033827416,58794152025,63089119322,63089512539,63086891100,34536232497912903700574,178141555495007,204530908565600,178141553660001,169343313154146,239718501879907,204529832726628,459650894303333,486039175204966,521223547293799,450852653797480,521223545458793,21745864811,25503961197,29798928495,21206896753,56109797491,59867893877,64162861175,55570829433,32174977212080062009466,208931102888059,195736424386684,490440443531389,477245765030014,472846644777087,490439904563328,543216462696577,208932176760962,204533591281795,208931637792900,486042931925125,490440980271238,490440978436231,481642737930376,552013629591689,244119770468490,230925091967115,244119231500428,512434434576525,525629111111822,543221297156239,512434432610448,525628574109841,508035312357522,543222907768979,525628572143764,244120844341397,239722258862230,525630184984727,521231599505560,525629647851673,525629646016666,516831405510811,552017925083292,31947657373,33021399198,31410196639,31409672352,31408623777,33021464738,31947067555,31946543268,31945494693,33020809382,33020285095,33019236520,26577834153,26576785578,22281818283,66311590060,67385331885,65774129326,65773605039,65772556464,67385397425,66311000242,66310475955,66309427380,67384742069,67384217782,67383169207,60941766840,60940718265,56645750970,302267762492004626020765883,274910391472316,266113224183997,266113223659710,266113222611135,274909317206208,274909316681921,274909315633346,257312834621635,257308539654340,556419732115653,547622564827334,547622564303047,556418657849544,556418657325257,556418656276682,538822176313547,538817880297676,279308438048973,266113761120462,266113760596175,266113759547600,279307900653777,279307900129490,560817778692307,547623101763796,547623101239509,547623100190934,560817241297111,560817240772824,560817239724249,543220758712538,543216463745243,279309511921884,274910928015581,274910927491294,274910926442719,279308974526688,279308974002401,279308972953826,270508584964323,270504289997028,560818852565221,556420268658918,556420268134631,556420267086056,560818315170025,560818314645738,560818313597163,552017925607660,552013630640365,4107749085576597743,379611858025047785011482865,3723878398533908715133967536371,33649887875507965694197,33946116849130403926264,295012731564574974149791994,25962752021863400147132925538177275,25962752021863252519119547878772988,394127675786517427570020607,295005647204103767823323394,3367337155829698736959615799555,311907879299243541086212357,23909610725211147211014,2416152840,4026765578,6174249227,10469216524,36780085518,38390698256,40538181906,44833149204,3490025750,4026896664,7248122138,11543089436,37853958430,38390829344,41612054818,45907022116,120960507810085,129756600832294,116561923903783,116561923379496,129756063437097,129756062912810,402469848453419,411265941475628,398071264547117,411266478346542,402469311058223,402469310533936,411265404080433,411265403556146,391704363136410020340699443,391706724319651455163306292,31289353326164871090485,394124871286943072905269558,33945864629959086248247,191337842970936,200133935993145,186939257491770,472847183614267,481643276636476,468448598135101,472846644646206,481642737668415,226526510551360,235322603573569,222127925072194,235323140444483,508035851194692,516831944216901,503637265715526,516831405248839,25962752079892577304348280902127945,25962752060549764262585005237047627,2357267556681259372349974155596,101210296654,110874169679,86178107728,379619974628471217820340562,19797899952565706490440786109403477,111947714902,86177911128,110337102169,111947911514,110876397916,139587144321126226558567657786004550357399794487646,3733767402735228284338795843938,80427868161524523740622294796955423079,295012141304800008190693736,114094936425,25475964284228668315065503156441452,461828554846805744978694510,473913975381508598435877231,2476177510334555939557612818800,494455678061052546466845042,115708039539,24339961177120204072243441976840565,24339961177119318538449310005236087,295012731600610359648588160,2060145022143449308805405741441,117296390357397353511685126152612004619517305622914,2476152119350389026202514690435,2139382855178826834701491671428,2436553755900015486631912182149,113021456774,82956423559,116241895816,1911609144309427916660282003850,102822875531,1911609144309409902263651832205,1911606725867492890238977347983,1911606725867474862646328332688,3050424500902124420003460845971,116243075479,301056917940763964056211865,3050464403865959057973161628058,24989077512599129068293972283920795,2416744296976998214624686018973,5709682305685905030576451060872606052309701024,2416735832577565334771339530657,291385511383846930658562467,461828554846805749273661861,295010370147117758516138407,85080409585223917500413821525277938088,278084965896596592349352362,3268312835528038054057002471852,3060342529211794655077981491629,85080896343200216257398988732896514481,110339330482,110339461555,102286266804,113023685045,102284235190,110874038711,2436495720376259463441191375288,297423793991242605182685625,28042366043830084112827,229723062631056051436032444,229722914912994870753530302,30550979072081988686273,102284431810,3773395991840173693419877044675,696981374102783336584288512231770890441156,2525669716493522697844599230917,30551231273664879989192,2525669716493522697844599493065,110337495498,3119763651097492908273139454411,696979375635865440794415236090395668845004,121638074098060215878754346858372272591,83086161844304760700203810415336296914,478750269027835068952154579,1535532158532876009524369463934031325434325,23446762641284667271572897463931356,21012873488846466820699227309609443,3819501137640591845,680641836530173276994934841201403965641191,3070237586602510439716137669096,310727142590811238636065259,140260756394676695833255523121473563064389537341832279365168952738743091535492838643274232,11463263673882568522432736951194177929508393471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37909018532966698605389966713221060493025804046539610774723661266532624446295885236187840957354091575056722146818114375166544450482883429568612328185826870190719680242046123840776508935162983586221285706947368805606801549805083550840501577656743192355116905713318980207945207582148516495088616749236103198549925600949579466189813827822397170100573483171340452979828669150475902509905407873797928524368907444889274004049216226046052829180687596933306263944809704580085307689647644571746769788916104117593381331012011227295147897362607703191891707549097566321595310482800866358600251780591559592155980589532839311298990183717170967882648070598396900264427405046800581001635470587790203529642872819655657334763040322262108572770567420777108171891333782156489279926912379861134341495943065498514397352729344722316213611936236910715719891724151349613048152027248638722858189620600610256138973215471002285270269379456539510182031920629857210495874772099972487714246206779440959360752114982099387609484130377527099476591693591940715995388856477317898092953627880181544621258893765819896080652301082087458945478379045584772774947602374571334085655428989397515178410228120911447720002380078513300530144846250263307718360995233213586163168417154902544862611111213750600507900488792936362245940725813335880220672590587803899268670437495354850875286253681741578801788436347556385659105046488979093042776196232196266733017321073303691498718477752751825181552771389973445716268313502037563164576389046988843336926967015365884694467476464033953658910338821412650229842674019054046171229603145071528581459685848162523460529365008269918230427318872055623637454809323113975451690326743715973955195733312271524313841958488614344712301287731004442718532857186630285263138095076540447269562714795169165811494281712437107959722766405407734681102217625614345282364290565989695001104591655006652665256145589361125299066433445110427185138490818598580238985337429514530575358562123017344987291800834730531408154602946473466755772643786653244774826767403710403553585306695022456872067882218393360581024804882029646182538930784561588126323436872072497518214666450051404254307289883162867688571648750903994075429020061763264855027327616878940294632314270736858871938784053516045117701588218646922979108688612637605351460370866645203188685442554207112142388187536500937552382452019323721359882816288606052126324678577374532325532641922775492187292449554047555969178978332146103385453824519252869759218405357476862967090664033834015080661846030806696005156766081387949326606560694969485369220789588242824862048920346157218467644901442102775376784698918258493906384982344803613411409179204271023446665437932629021458224294662896944150689738844130200183948142933558559392356005343246295707454219709510665133844609156949477711845850030559029053457980057694686688236387972165627721025363455493689263259128581834768363029496787745962409135812313546038012202267704800694346662827373507958667972516421182835431272919423519535996277774881494275623072966177811591328410461746561972707798916955005265774138554610173087315320321254979496997932104438856627976038539013059675616700906278526194786987596035943616498710745755211002488444139858412807699862091750027432109919296075794306113100774659074944702667465781239073942509722873099102764489858490174735597818892942486940606321461431303049544517976078654203563473892931167597594737106649956438798524050912235066526819994668506586886998792360210803018921437723980464775139769745749174776677171542460909877101293913469093563417811643923754730174608156485968961755083832578879343323373262751708336102236459989962417868853935551065518306435620096050496240019830985989322719461630634172066630110318609495613093183107010589873301769199913685650594467357567719615285684149758013574902983424865009659470008365937692505016372434826415715039636337744189524936395755645683618741806420199589888517806494716926457769058687650700709713716990624881387313104941285988526779411925448203241039715645386950865428227930962830001515324439338749798802364545277920090757283426486745619034032294015488497117211039033013408591877121711690900691339065138086034140382353059602837002320834555568448226309087681596723170837869737564346133822809057664758476180293715934358606124189391937612160515924929766375929661504443806212161536002)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981373615926277934134157719443315626520,769333375800944025296786614148129879067364481882264092,93911516530300306190353093479665158013260046701123,22473206980309387091223429402202699,301050571450086497807700566,308304126367774272855937624,2525627403204806843238224007769,113022505562,27747218134252147839580,1225122872056198905025447050385567318413921,3783299521305122794240196153954,308303240906006947791934056,2198802769024149202000746844777,470287788290532664729211499,105505985132,8600633083084023788327799076557422,470277161668759962972721775,67797605706495997883648211980384342643,301055294375075096216507010,84567036548,3119739471842978618173023195781,302266286590364541470970503,102283776649,28485214002356463538830,2416744297419774144189433156243,1881890119114936044387171766932,105503625877,24015571433298488652639064568369814,233350725533615477018628760,27009186215327559357081,105505788570,102823269019,461828407236833154376340125,3763492480381354750471275680416,10304702164991478401066422056653475,111948763812,301056475002715806500065959,2198841456864400492345567285928,4120019211105230444883934450345,3050424501049752422387882791594,102286004908,3773395998924588214412358718125,45676029830417534842284465739242612801151256924846,106577957551,111950074544,4129922732009881355041239863985,3793203041324257920268678075058,102284038841,3773381483992414502928971338426,769323143416220144201420992669335200418026128121697076,4060590826956706340654743360309,25475964356764217491936660864537399,82956292920,3525797111177821447951515521849,37634727005355653272378,114095002427,102820713277,3723878399419406515654096589631,10385831768338971542009828030419777,2357267556681259363553881133890,1881880445346907620353327534915,101211345732,46773449806549502104435078530350984275945695023945,2515715411848028972333639930701,696982703330274003277621201394617241899856,302259054529800367040697169,522695650286658414643185914638439140168530,34536232493505190302548,297430878405763610013012821,3050428136091370625695795516246,2466248593574806776521438139224,3773381483992360453135567819609,2357267557714277038278685791068,3169281252668854067275066938212,24339961177118580650671964993721189,2436495720376259463441191572326,2466273982050450724810612577127,36749283289814641972074,6302376021407184937267841585194430815405946896352627037119,5709671416650001301305059532034043669516686272,7545353512021757659198252455695300,308303240906033336071001029,1822452069906183584195434550214,8162943971207809076179580170984138374034363338,5670104254648731330450030213647978773990451027343263231482364378812849449125803801292529724546986365902001151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38665465804984796666976692431913513481623636192831613219256685262787114594678904121192105694165094030206980954957953231320163869608116444040960861753588073030592096471319790268492582344141959150129743695959357021776797580017463911426556518666182123871873908054041661538382470718155683434782046135782304145021071405884868040970077943778508514440502860950296342521242011544320732703752626901727624302839388410436334131711272675968156258329810546757640928368818676977578213776568063736506655850282712504346899732957115818334624495937936744934958425771725540951984337864503668466858170175571920147320539268074801089589400187938481815790930806818107092198619101670238153639183139095695414724307978286010678226691876350947456857636968110649338827852197799846290482597631284265221452304358897573492631493799389384426725612639392636889243693872789933670802599050745728130976689670855583187718787255754072394440701572527504871102828343673275645475744439944029358789842158987305104234082171402719229010765817649800287097080242845342092678215329744046291601191174104554793046348651527591547632225559018131746613354048754712371535930186617314518745100073329514019122160712815239081835660371491438249870565137769287747926007913364262955785919939470524381003826979815966658131151625666275904296272461395017006992175040476118790240725991633828698751915840838995402948920327158281166064569791555141511527566088519198175901110128910979979382315486763645775065253972780362137365448651147375794429564441943076353641098044519409586447606427485587604419535604988462811107034945702146073410639861642479747821003657397603133523743998509064834404031365506038871956768156894693146491934839540385407027196296214415888104958056368748384194039832593831901327310736616807525485067339666378139010545460887673941517048988664221157330939370602871295102611833578330058514051966087823769162470445921132633778155541883901423520241772564277531650759137524136364766266745923853415273217742835033948157821200759560480767304956174683612415624647344466176958111471592808024980309861626150925707576111396671006785985647378324747456869407821709662168733563915560654613286311449195293197662421104439387368781589300583772869824560530793144050463009057981192838809435860735292722923657786523401554439452303359482399691170401896516657641580443321067057973974593095870611745452082406701823202701976086753613672259776812593473376248725593961430275876534192973816678783707473895689469076505664653375494754547861300635335551603016872781898953399831280239203796460516073794411747997304150730681775093367001156271424905558132022153741814550237442981469801606943532623638596509946466775628776340980190855258360528024901805672030050783309553472865278708035229697258755209305438544131688911068315299100014458968891223107885459224388841461402382013633242985352895267277361853233529182136779158498612342094594445129090593165575967359464970189109418452936810418090644933091002417382536581178793451729857431397941145654290387305255241076247918480327901436985223190039566359920025007534430101688561224030159744800577525568879898050211826142448056405907752929)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [114094806042,101209904155,93911516530300310571412998662898816376812291396737,696981374102783336584288512231770889917571,26043228021892487421968038046602378,2495908376090808459675139052685,3763492480381408740881655829646,3050406367162458202950262494352,3525793483219698919142050632849,24339961175909654795021939850646675,23204007592449161808782309384983701,25475914766626949163754738743678103,29856974740725743986936139547645080,696982703330798953933988280747377105999005,3723878398533908730519077164196,30830530399284500837764638853993637,5397395638355251557166957296275062692178433190,2357267558304590876233798456487,3179170265135377921183987668139,16877015031739133515244394089551020,308312391481982579375969464,14318456030034037241876009991763063341384799421,356638134624984820550341823,301058836456188620449813702,1742383308581245636274883452443880180061394,114737112068123586399619346636291382814870215365849,1372184009106406245133476658673782084375773,250274653576205597506573536,4594126867935237348,24989077542822864908519858592584933,3773395991840173693417729037542,313127431740630872017409291,70456386216624323759461067773664433420,250276129730064859008013582,2050262054748691116086126286108,23041728506159402222755218484401541,111946929542,372358007887384040822150536,18012829986470654568919876942697867,2050258427971232285393815508367,93911516737225891140316809382429771905646198166928,93912765600743721780518315209066317469894434657702,14005995121513817352933712026755225907368990124,2436495720376259463445487064493,297423351269384840449136047,461828554846790351815906737,3050356800613450082208637425075,1532010714027142309530760994993701365877152986115135157380638445108311500347664430788728002047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 857389848375954040072183733189775310100395999395986808372358071648528129499167042103235344243756447754330986376255260718599911718678056565737106065814922359829915828621809376691164738248886114273431703849309542380517765507905325334295005133923349342609859052847678015532897684682694370013437695503848688568133518059674249274200466173245036821631045926148195324159838703487270674573628077634981239596625116006048145333858372759170388047779920765287137552106867579308298400165402578976597872277648170602140835157678311506018460984955775436849599427939035700689068965424577939706456276253655752583510500268286698264474999206360491450100784922384244624148884243896010934922085500185130852708494300560596571423828711385937226499617487053278974219115145332319055166036276079066224101414350025490436209896876836066171135767515592682475692104732736464492713817926980943293993903770236847287262073598743835833291062599410557816023064409822343376536617164333384943220197911312028496790675147700936630162063425889778435314035569056004148179724531630390422975027423908491606806756804678422125562433330078300611486722526603441409429743079616799460968272499584875846977470613901593384130482448159741085793899390459789334024582271594167309485102564158837046438024561773539893130168591934037364282714578789607392453964889061302314132929347068055030775717083883287832940931117490937408611387698309191415189726346272205247557172372052264226162910316797492928973347304484622760262109101366041928877070010415683948666968943856194797285671544147769694021918237235811213188778626722939380643064706084606368831893421836189455231934529117167414737900858268429930865678924111989554689802332472234232651072708710031639533996284232758617528113009330412483686517531215501410998524292986470291227860083948637722539233915253392795007457998257602615587629424434554564491614604489865217801567886534024429494814740704599379798176866433089656598537830217394208308392641350194568293765796069871496207787046507406204387947119026959879951793593773811282817617199729085425222967206753795374256346054436064460477010040082661344943829417478589443898463869596779193359709112777093152967583994386078187697698903995596164160258765288097579645285667626045608495710050870359405879602729044811679355513757006121477363434546572890130562774834168637551850202137065503956213845735842870497037756829791295028037538883274620655597250078966195300237650284839329682407941305474924220009128089735389111786010347467680694148379499765961020798395222406992003356457135213599479641237100835770495771026917706046722400095986158192431148160972670756045549146850792134796048627341555868878409212469079806158501483144720574508933955972673134411361655638637569485671702307809957095371374909810397449251574840485871572295029190844804836376782596861356318270418490653198202167086423703174370235042271159142051712725069223920962317000133999311138418705392859029471859163015265104098847383430255745877087679572231272428734505)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37635916008439206876687,93912765600735080338152797044309015089523698603551,30992789678531565876414272769594912,30992789678531565930457468298040865,1938453072505124126963317885601132298507853,101210494542,3119763659362643182765442078287,93911516660993336354056099155523533191508156388987,479948568225676996370372221,301058541254246842370397824,203564305804675370107587562455908608842840978343503938038591393771363471627967,4288379048182891887777912723201,3733781910583041524623105070850,30506011848043778176238361639556868,138852692079706635651288420071301970361236629395210,139217264493416206953215892585415173866757873997584,297423793991242607867565891,2466248599331271899183405897540,24989077512599129068293976579413829,114741616916614465504853168477511819004349599356758,479958604479581744309409624,400169500385016218778802009,70457359891139638563532955323616925532,232516856266315336371083042386267529847863826345289724231857984842294239041428,250275687007998150288775080,110873778089,93911516660991342512062421781714177480917735872507,165506411527369544643599517789824096255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22338544764053915239429782171326611976089061135408285021916753592079473414472103861287720981875854543239371928044904749834706275503881612165112067163318713281724301536803284599145484367862045377071895574851340534212201305390822542146246990891418742313477379339194802990745673012298475810526544271922499200608479118663034297838248249853059257300232387522712909322042606998630287167623611730607997591605131797358791855816761351437869893883438397113899019494318505342560331721072983637201637792424043163501905619008513267744439060508876524784453436111964333585527688876959460895216043119070962825699345037036239116255809957353458998941564214903652389046813958387820390928462265373965910269377005967162298799919763213058922506817922913476956426097589316495868910357149391649291333462119910787697974571545975880363984507851196105362504736736092333074705781886600098414523891781896550079559653376803056573719726732731476794773233473224325642202167940729576028233156141851961946210816002710634467591392810152215790894101109303537531822064793429214463818312186094784718097485526093232569345327791442458468693264791793115281371364427954879131825849779541996702293177509107547367335103804625841969606680232996497100932152799636982184028880470540387269133406653164334074739759333927305572321882627973624824874858860604197050815955915830425109606303957126888617230038231283977718703575845049320633383753761691186174282834718945286832021880882314672199604447201311554271031417329308259054210893764458193972813037187003911241959329413782876511593742894809250907399775136934173922442821048072482645421175322511737128083039097791057036613468924308924686784771592974009631294334394764995641311984534194891766665939129140597117220117886658592385671255216572840838810972528426004089774594138704324927732769137945358875214048003520610211737074289361687898498736430065061930668566014710970877921648386870913956441719346915234057329925582304597354713032047557122212342422052681088524003353373981291429531344715659212297342244926061050549043140881061920351501395213353921478027028344479464565953785035993627752282155449200236319541647117147863108019078273382775388607338173069958815127875616084049041268980317910964748472443658711962261861243761591423225121201526288657435399521262313542002917572723965031104673267821930330324880369238529721619030955827648121050578000387837031780707609450923815113222112001985210537127874269708170540441375600008134053205045903026653050513192915121196763995502167124672767728829557619807202833930193517147910692269525639716585690425359460148445484222257505985763371243416083154622305289791168216228200573009715140178567281561943743296050612469990905811638657240597264487819032423690136234112409985924831973054875904740924604767546037570952789954620580444357371829506421740653203988974067973727946672535407951964)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696975387951878086046353748768250269407287,631607277945756658586032111525664624613433,11463808186156088551178828034012263522080561264,16795033614405725789922482620340340,115168024693,1747827821989295870412966774312010400831631,3050424501049680358194627778705,696982703006230821012279327862065770961042,24339961175909507221069350174234771,116242684052,3773381483992360453135567296661,25475914766627096899847914417199254,1938453072505124126963317885607733932202136,696982703574227489305465605738508566010011,30830530399284500837764636974946461,10304662541229516724192954207574180,84567103654,308312981777792938081491111,37635861965243678431401,461828407164757958756636846,1257893376615039338133994248371,302259497341767518455142580,30506011848043778176258149627238585,3783299521304960605267365435579,295005647204108173386586300,114097166525,4209150892753042071183292897470,115168155839,2047375332365407694500056957029573159164100,253228318989209752806616308309103352010,4129908222390964493305439721676,696978715322273227601225813210044405651661,691534197451419366315262964140858274224335,30550942821158120429777,195868859424670205243168978,227305210955793596409878739,27585315141253940271372237661837525,276870283918123871910336726,3723878398533908723922275440922,30830530399284500837703066202315035,3723878398533908688737902827805,116242880798,25475914766626949163759140548286751,30830530399284500837764638585559343,3109858930269051490465220041010,3763492480676610742045980367155,297422908529501671078992180,102283254069,2436495720376259463445486868792,460609887939227939716798777,115169990970,3773381488715303467134850046268,84567300414,3119749143249625618192473397567,379621450313938518376618304,1399390647724171517297786364064397400643906,85080734083956028483959120700346538309,77103986340849304360926141043612719432,25962752021863695313052498836363593,28883270503974387380156560709917003,3109852876785534289533020739916,1399390647724072449447299841380534703266125,295012141268764605510228381,93912720999244682789861207425286620822157386881535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 76811661788513648767486884713161898474615809808037266304806043209417090773988956205393600631388659499624212821453657544340184381979628854428304198744744697229273153247444142932156827922209959758447492034271854521826630126226595240583063747929064523854945219096093307702401400819803485660257359841081820967465410627469386105878528955154254838467320761105852068678676597532901423190903140398686795167783686185553703123151685938751571576250066575790899150397035866183921655152214504634244826230873305504718361682513265119224629596423062794944379713446284274060390745724264908950338514270421316575285022377370682260332977936675018175172846551495022186981969133386579805695151084628272178285984608731126996073824682993576957260580900254495452217833113398529152787154035643789122988948647619599467707562453658842733202756327818757119899461864418860184837206432353283736471891823169238004554325125962690125905883131029921775784553062028859645204836490267440430451095950518409942980481043250934995744899784680519210006591656419407380252014775012198632886488801450240397349360346913890396793250317425408319241092556155469869544281649055400927663332271964874879361820367106578910473711883186379711582994852138858986521915106682460110148089824517346365849337890021202577864530016533537166535583595423867635868779472712812223809014234692614738041035125754385735126275124409881056154766289644050482154343353848042091818420169076323555800043284089441388280268186024642955968166493857092225183459853385984594871742510809799759109560210170506551858648705438962281463054192034345232264571784945703320112166308828515595770361594785963258246582609055335985535281639767187970160273784348839986182238882767522624652028685684845922666283809588289692636037110304981574316076809288051460036157046906668521488074203561897633753845796405009288060053615096161264775325252732353716771516286747954612833544586496370869028766277246185400904432563518918492275632391452384798484373126978759562433773446647661213143885634905365757928881663956366176790024782769166361948839933843513643949394174801616491938710936928870177235242764015581722098149261336689274142758123923342002343450045312978803990772845266347030327760398058594048784931152851074994589835082397757395247113006149445208461671896451504721340662264746022056689290590058450740819945392041444854530926238696206492806119863990192453863703766402461081858824497109694569393373446086879218575663632530283179328819912168830850562022827557047723796752888546842455881380062127973753927022880163623525094921068664659582594568547642084955305920680352951047038349818500845138044784943886805659377112937815694987465767402239587110416658973686851783631102267177742221709495507964315296348431984807862144325175838327859154991040631202388518261228533525535739882463788431997696581145064048023522912649292333985412496730399226093973320811967730395795635004046461125073642255364842235483737947883429256686952527560352974366544567747877699587806952019738179263412556128229872244801971099539570375845290157579418055371391508260)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28383014312659058958495612783477501742730207025746055876031704997062220303,301050571432061101766023721,102821304956,696979375635865440794415236090395400510078,1399408593762586754409390798574701979802240,3763492480381408725488492255875,2466271570988042082564615314052,31289353326164871649925,25962752089563983969367094224263815,213351479155282403686396023352931916431,3109780340941191465814249511568,25962752021863695313034906650450577,30506011840789780536712618435156626,25962752096817538850997489246411412,111947455125,86177651350,113021065879,3763492480381408776077034003097,374776154674522877107837595,3109852885197285618142229109404,4209121870120538982411681274525,3050424501787622185336264858270,1399410587604580431783200154285292400319135,114094021287,4080405121582948001594859854504,113020541609,86176996010,3179136414621700494063458065067,110873254572,10304662483201962970547870919432878,4209161771756280120060958350001,251477971261320859529288370,295005647186089369313843891,3793203032468739777818263034548,213357888426427710587240880756477303477,302259497341767517918796470,11463971533656722897190951601130545369564224184,241814238730091270764698304,24339961177119318538449306784012994,2080014525801965717620751525415156205394675,2268127411667032521142139198209,461828554846790343225613072,30551249338646561495926,1822468994867658184605565197179,24583548243775866126092999677254582,11463808186155601644573555741919037026462866408,696967412583903376551116235834102146800618,24015403004543193405155310282775532,2436488466673677744486849551341,1399390647724072449447299823366136193784817,372366714822651027402136562,1399390647724072449449219185469727461252083,769323144486802944296914360279683934059524380939295743]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 939283193224543185220875849100848155259493571627996099338315091728823340635410214240101832670063760891730777505274758070127357700323724690005672257313068492358308844008637084399562621602287741821892963112088181996170251399490946375705598096968866743556763509674775362840572986588817865000247487198430974119097051917346694088160791217613495747331017838620199380205051625254050600162429815133029131632989760079121840600729988358546402068867016042778961506035681006594271924295584893681411520908930029501956668960325866679000498340213700977421032918710830075698472017557460811130335327477268518001282521711954228817563361221225794926692864602650516319824176626680598036485662387748342470526091424233991290429486443166651030628188698170288933140713741642083162574821225676929136283008569251540299266056039948594103541654344430749580673648263980572493659196410727147188372827876390871045677775273120170739612715130277535881700421325115263409889118766248302172024115065286433860668002846776735886266134215067431796003677316015264998778760374979469096177442850756141533400840459183249412366158933645543395029602975934234814327483078224763285732294729422451193937601701036935195175664298753912140349871506159168294842207878821784454541004418391306517820261960630913613821071046182461074390489794062105476645026394002740001400848673210456073887833561651014478292601289705652969150648741631998123016646850995566166960154626124559638435834940016816335771842034656024092708472880997212067143203480331858763656340338840617779937138178577017804512823572116470994846226063385676722565368134860704362300646849925406768496175190531531067920049564126082838062692477968844898920492096126915110924466736312912545248114609655649027202545593327609180323896012161027745311643099316895194650276125064832174129949875044955765486509396555991814063042129776520516200713844443612026912416581973600098696857335305283524125185590223298142801193059129009007329161113591198200115271176182123722146234915687349766124724523717860675291512254181617003153955826786477293071926465534588517063946290814384773365233796648714147430065991859438504809765958027412109553643005873194766170615546199696175112399059701119250556108242579791619233524356219275621545419491142704537657044735648906190771545137662060624585351127419715011859047266850734977528331941716067328272096512567241182445599006870201380911720100766659021522694672627423944574636063509256446118914529635542039712490724444378551031840323588984669924522566912822543811001437487485287613371064802405806973885801313629353083940854360731096887324846935906758959602722599992697149688253012814672544100660110479617659299779155212054627847624538205372961040216177324409284600537359218124934345906237594783830499715763812211314521952707673800531116945920660925429924367828199960590856182193527031963535719031153664108095257957426768198134477290208400526998108290186886821059762523279131710256816971607090522764862760603104137334414098786463045458259280984381307603582349829461711283509)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466199027616526871086307974154,295005647150034184015813653,5397335743342004957008384139956039195459460118,36749283289818937465937,23041728506159402222755220095016018,388084079850297972158831706,356648170878889568489380966,67797605706496000835523644320311876711,305895129976429694563032227,51628917295706320526083536795007437872944892329143791991037098,307104349844871064906374316,34831632655246777523374,3050424501049698372594478259377,111949290674,2416744296976998214634350714035,285340734711801393967176903,680645824944624516937202231289189549874387,301057360662648111433391316,489630011036498777707060445,3723878399124258614864468778208,32470161148251430591714,2228553225847625515833628433636,28337009277541608234214,30992789678531565876407676504612071,84415795448678549124518348053125012713,454574999821002989960436972,29856974723800339718409370964761837,379620269776376397172645102,37192743583977506774256,26043881735241000870702729293339895,1257893374844260006642536717560,10304662526724178028491843487177977,696981374102783361978372380764608531012859,116241964284,3763492480381354750475570650374,114096774407,2436495720376259463439580765448,23909826915584906829066,28337117550869238258956,302267467254038449236811022,23024274935508332682512,295011108088938300936133905,29856974733472189105270564448541970,2545476756236518946122540260628,33649779844097590304022,85080409535713575534610490663407590680,36601258895891119217946,23909718829193849740572,166172485690399667443894345174160055584,383168100815253521239532163320635263188547134939372833,34684040540910610685219,288967363785980987213880613,4540129834176257319,23909772878986988363048,32321614270791040507178,3783299521305050712447506160939,696981373615698460698393135481845781011758,3763492480381300700669818608943,2436525943521749829172438080816,15416493386690639906371913330040116,25962752079892577412450068075027765,2436488466673677744489534004534,37191446441718822903096,37191554706249825000762,3763492480676610709047746141499,32026394321216353148221,37486702611429177892159,470287197922664710911761729,3763492480381246595901639007554,459410703171527897864084804,295012731564574974148910407,3723878398533872701722326572360,25962752089563983969364899496500553,680637185043761743939122031412482794528074,30506011840789780536690616122514763,3773396000105323967916474637644,10385831803405642649062245852814674,15659872394787220599591808007347542,3464771155109263315909320003230368229867552448989675687933008405765466,25962752094399687247816819125558620,769331914522689919143400674695692370371019722060111197,769333741176718242418130011939952359962515346598305119,769333741845827721295102922904707567557195926238305632,769328625920911351701994223392586830662831032254242145,769333741845827718636240867184069256076798831973801314,769328626545468347489612232927006242572338771741023587,93911739766460601119899527150030837535211387264356,769331914656516173725494622935759897830566490277322085,769324972166861586567811104084224727542827354428972390,769328991653219726534906141247258301223552465843428713,769331914522689919145834831246805833922876657949384043,32174472690159508331884,30108185147923100736877,32173968282603196325230,32174472685761461820783,27451601799733551111536,34535655966782998519153,33945143970446965808498,34535439789602838224243,34535655962384952008052,29517817271173190393205,31583672463447323909494,29517817253581004348791,36750039967126250626424,442485446296811935570009465,319167042423477278177631610,355439244482743809409621371,423138205676134613663030652,285340291935918021595536765,233350725623694065024933246,406213243949297436000263551,372364058473490014717517184,454574999821002981101968769,379621450313938522672110978,297422908529495076428684675,151133585431458815287270788,308303240906033340366495109,279289906697023172663090566,297423793973223807016082824,2971186666981249111185874328969,1267801729533547841065361481098,3763492480381408787059264888203,1257893369531489613829794569612,3109856503562975099229216087437,30911660032861337989466484223647118,35049271596843900279592537636478351,493256788495342665231179152,493257378863210619048631697,4090253029095270880087980481939,4209143638755366494641562394005,115168222614,113023032727,104432901528,475112864947218479671549338,475123491568991181428039068,106580188573,109798792606,93911918172424848145394782929048606123763221044639,93911918172424848145394782927868014503045809741216,93911918172424848145394782925801979166790339960225,93911918172424848145394791391676917378757120400802,93911918172424848145394782926982570787507751263651,93911918172424848145394782927277718692687104089508,93911918172424848145394801063083474295790518050213,93911918172424848145394782922849527324281011412390,93911918172424848145394782926097127071969692786087,769333741578142545026611402131857771182858831595478442,769331549325686548672234096604607811314613809638186412,769326433668504356007074061751139403907024419212238253,93911918172424848145394782922849527324281012100526,30255578934535570726319,34682797512225863114160,11463808170204135409566594463732952217828105651,11463808170202837315530413018424359645263338934,11463808170204135389745046725331492269345643961,454574852247070182097591739,2505892906980683546669371760060,2505885652097600298778958634429,4169536812676645655879899422142,276876482852898319552912831,769324972166769009823641560724056184092571814797417920,769323143416318178096644908113177871035686717859732932,24795342688717003562442,166173459780896683451945461498086235595,93911739766460601119899540451461480253105190116815,285340734711818994744171984,769323144709810400272257665460988257243135018584677842,454590496815459948310568404,2060145022143449308805405613525,2476148492572930182314990345686,2436534410725430145565474790871,2416735833167861145145346498008,3464764571885585253701923955419493973468744196847152210310374377299420,2416739461273719756116578147805,3733781919733761615448401386974,769324972166894245035053571288951757938365397458132447,34240472021809630518753,769326433668428121458445837078941533518984287236824546,26043881732822558899625518589287907,20447046011897116604632826269277669,308312981777792936201657830,34240327906621554662888,3763492480381300689674971225577,422941679686939145979576523765457102487735507404691974347230289386,37192960029468036308460,167502525477800362327216208234809531887,51628623008666142036858870184437315794179293282772005273640433,460619628919076135833968114,302267467019816075650637300,32174472685761461919221,1377629194593401295419422526826369738513913,392915945467328443730566650,85080896313483610685307660605618068988,2416739461273719753907621895679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 677426490241889675554759211663417066908623313291774322931488067824943776035928774895861632582428687777640055070627972553368479978555191482925533928906036894142469737199965979362923307891858583577725976371190345981961509496083877012182667790303849496605701243136852079801859063606166735695850462755351091031661368587899396832758422194779727169726497965780876358307019972850064523816306585042946590960670670874287625194826825839438484587912819258700930843119405430685987731922797197494136368495997052218303565521785576302228473088577821280707762280927549549680596172335790802085262097901618760495362114011656441618520152129176703860692051014977072799712832697283790679392281518096916568000633420206509616338411068718802375066555249123847302758587018484751938895011250455669989715319596822420481073922585118571620501026054604273183704287021731688084764924833997874531554986194901177912879641311293988675858847120287380218395316382431709539772804109443597781043883997975210056018424536467416675448179517237905083184611958872364436475124610134228286065671356790825892655718744116889672738984416435138908385604380817461670190953115901102751370772841278837265529443723792951541820325988512544521210352190549748582376939919329907585596262331825628648444640555591280470963710346653602398593529703928974619395168754162145149298805934055397316657424541105227547085177211695959727202615111862727544998162622564532375955121806180072722555975386844002482393095595776510867008467693082043506194341589188068716581391874758050211389996583717803414381585888233833852297099346883944991472116998918110850092062618734491454234613065027996806563303072722876460335028762460682481487949100053771526237005983406776857507282115346557443099916148501151070349035661139906443672300970602307445066755391965133244729251225829525421579844611057342308648318892059302004032632060082321333691942915583512176969447873701797629670427401068423281581721565403367949658291247825935939486974266193581432245529922171170049377474799622020080817875633273257285303306278940788036435621312536621294817061133686318819476157302254602493899978111109891388045922412386336696761232729184440158572457006807914345837935265642876215844323551808023321276336380619653237060117091711451400161332834590218397105541162315474007774613733952259266218196091465136174675218971537528659852526750890772941571190968284358828588904240569395264132531015400987156564391019852734127080957534219672296276052884925904163472521998152605482798585355897111528456800226922262070870102431313107919453637117440576720472494700335556715229914656628194976212030252544358091587559058966391692611212648725393373508205789862045051207948535471477205660849396605911185569566496839377334723907649547028171464427838228357670854344183404609488540690520478707848277389330984059924813550655831926163999595715460679154264564570901061124490583151036585683611000576575824981272064186835678493776961846050192991642454158256048378818034242070362401260938946128144210959273169327814936938735030432302745755839172617036762117700626473461192875785852103323103174393799696053910640945708761732914522032524999352293201325606109257691074477843204495707558196691594590111218363927799770426262885502111649313911005054948922295840234086963894099693427930433414254579178072317972997678246353686527125317941655556565236369382435448133831218153283070929639530614707726159010250170312369641212258346152941334946220700323762037470087013826010542280734620664967592948236435378288735542435240038106183752453010367460958030792921941536313848249248533460404834146896135534313859367185852229632046429511524180607842299702591993438583592845037670225831221)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27156778182317086842369,268409573888093161519685123,422942884890526230539940633807246435161082597380720465870878842372,478748793378407555699514885,229723062631075843718979078,25962752089563983969364895201009159,93912854945285303368662375432288430414300148309513,2476109802223759500195002424842,20284846164660682419062520606203403,2476177510334501916162689408524,2436525944407211570107343937037,34978161647371867463182,2416739461273719729718365953551,2436488466673677744489534299666,696981374102476294813105850433238800834069,85080896313483610685307660605617282584,93912587222008046770434652670009726534734700781082,85080896313483610685307660606423375387,411048357058066173695499805,696981374102783355927101626065837685743134,10385831803403871311258012858883630,277154422952952319775224271699651993138,250569863037254002317148130494045101619,37191446432920582397493,91546623547,85080409565402373451361176314947870276,3060342538067312729345789697605,77103986340849304360926145442464538182,84415389364680805606876328701983333960,696978715322273223973710376501422668947021,102285614671,277153449228916991009379161167478529618,2416730997464582686614689029718,3842681951956134581177951198808,460619480228118677377424987,3763492480381300674281539542623,24989077562165678022353925388541536,10385831797359241744817104956595810,4159633292952730481638818848355,279289906678997778231402085,680636517184281176642360187802761217318503,36601637270827585773161,37191933081186291555947,2971262829455368706821523381868,32173968282603196489325,24795162489736195120751,36306615475246240865905,82955771506,33649887725956128480884,4090308651047897095818109197941,305890702469599640033042038,95841590903,3060328028448395935792596393592,84415876746691321939933853713387921018,2228553227175809090344280792699,3109858921414632362678089490044,3169340504202357646005953633918,26043881727984345999176293940338308,3050424501049698372588841574025,2268127411667122595333709864586,26043881727981984815934859117731483,4549874753373461475668332866597104210155806367,22392978635996709780170508754624162,1125473186273193690495435806302118689965776031868657320,117291216067217618419757989511375169434893341105853,3733781917667456045622029196991,2069121502376488532258625379062502541663938,769326068471539103140824748745307122476326261930499780,2436553755900015493231129435845,769324972166861577927829131482271553668081462606732998,769324972166861586569190575335948304232639033251372743,295011108088942715088805578,85080896432399607344587011642351165132,45677323562231731524274072920384882694458347560655,769323144799105951828131502333143639769028518798073552,2228535091960079097015898349266,51628721088369063879437089686490775213707767011511848802885333,37045314008291889782487,2436495720228595432264582242008,28337495925805704814298,2297896001934901052658784935644,256320610767585522104311518,295012731672674566862413535,295010370201160965587345123,696981374102783328121069797064632454520549,75529227005228871135702049142757231277619619600500240580484839,422943688482156980212513756685583742606007298447506552449209376490,85080409585200949090504828480282992371,631633201055779883844005971854961755234038,37487080986365644447501,6302361059651600215758472737945830394588868608549035876111,85080734133499023252970383310096473877,6302295203655019255026689172781773066908969989182839463703,1361255759516408360197053730528824851635993,51628402308349591557438597037103276352451415039362269332283163,6302295192328381565714186210201253480490410260690887941918,24096770406033785638477357816880931,36455018197933184130853,422942081593167550153388596317730825850965517410886303645141737255,696978714185903634628921937929201616297768,20122378881261805460403184486063913,11463927977513189109575753205209288652996648747,34831632655242214121261,25962752096817538851017280992878387,2436495720228595419067758452534,277154422952952319775224271699652517707,27009258248725089689421,191033302206723878061645646,51628917271757789053548722355557446859311882450599142925705043,35126023839124121132886,6302310171990796149347476662739706558114990747964581257052,297428959638095568348847965,696982703574217583366856150855794340372318,696982703574217583366856150860193460920159,2357267556533577324573147832160,25962752021863400093072131648692065,46773628212527706754082531005969578700744889147235,20447154954256206821151155791470439,555397985947615214664174516283795818291048,25714123101295973877070237177899863084182332897270429345062782,85080409585228759254296400410623385474,295010370201167567220514691,696979375635865440794415236090394057908101,276876482834883922386100104,696981374102832883207163850541287111139211,696978715322273238481558189741706977779597,3109856503562993133419739553678,2228552017806835285577062621071,28042438110221288939409,4120019202840044132796371836818,3060342529211758617482721501075,379625582438669625524035476,25962752021863400093072132722433941,168822178809387606603971444087015481239,696981373615926269470915442552304879706011,10142403264407387126731452154552220,422942081593167550153388596337670787330123892061265441565508542365,696982703574168047623575859793126546120607,295009779833293012843765664,696981374102783355926363648201103472467873,85080734113695610434880810926968807331,85080734133492979066594167933251493801,34682725476627695509419,2416720116099134423836301369263,85080734113695610434880810926969331634,285340291485461300493066163,259947093583189105867268021,422943688482156982770275502709105223491520785806549791732206575542,276876482852898333780484023,51628524928940929216536255229392856145141460533196494351015864,24015403004543931401038843736170425,30992789678531565876414268742541242,2079921482276397535725963962853708348006332,29856974740725743986936139279146941,24339961226686310250395827815456702,3050424501049752422387882270655,3109856503120091105275994415040,2228552018249989541686609059778,380830377250577804051324868,2270449032992933821782380903406934020235213,2297896001934901068053290819534,2287990063768852693607158783952,1238086335986491268133580742609,34481304692310739782954165007097811,301058541308287839143501781,28883300220580402643788181124980694,229723062631075845329592279,301050571432054504695734232,46773494435282431077162269135135054836240686587867,305895130084535885419651037,2436487257009826217531498340319,3892234614885201898028365324257,85080734143402544010713867017989529574,273244834714925284021346279,3763492480676610735434146160616,3050424501049698372593137065962,24988522910625383073479552463052779,23041728512206245164304391738007532,51628990831542287285877365443039519121407744223283558760226802,168167626293139806569753700024512585715,3050424501049698372587767832566,18243686561002328203015378067816971579464818682,18243686561005654557808087485114705637470838779,71516688348343153196588829647537794362647869562504315822448639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 598837464961408843876546915893049893522325058314040787950541143449198544465932353284611308460442170655245119894741194353531216714420529002398321598924132264106099044652012750105388830881800615555839010995575230159607841176461193717514968745028620861183544193703595493794675687639239372415161924508690755167060460219908852082600270625433032681792684494093603744950201822820461262510061221184572096378148384833154300643633319733337719651784991632694559305638519850352908531225902070380705582211626409134850697083103743368137481107064301921772547087979698231013945507890328449556754282663982610550773782599616284709868137757676290570663751058732039960742681157240339247124173523822396699213173287358478788128240684699983328367945815731619840767209387716346650974323380522927266179900182429030294907906894639687649726764531813350344102279053837123652629793845634965424343457682775518898139069698735939939669811388838231868569698311648208809624381020362383116589446103835532074747415910890211256488006623208533455884047801044358824706556582773836908478148966050814075057582547584627576965058520652022368958024774507060345974369251913246171916936595154910980971486362484253271667517792846124499968085632883282648167877674013695084703707265174592436854378480298490480251817871369186565586129483781480392808215662857713714598562059737790831329310098382718885823276903690247153208315352571870001064487313034537059829301011561826312835424098100915069269054763059336850827153037407636551602534825069341120438189273576898583258564429626224168441381957579664724971705770653784083504517530456716246355537151101102372294238615417358797220328845535174164569318148595775679085011067002105069807998536511916123632420074420463582564493057975626030061672886830923566124495642930018575568637670844468291626130793509940373874948742847669282695570531302919642779007055999580577028634591117084697025488030718684841102145218153456802145285941783536069079308697906594803831499121362970008580244550908040950620465971147977365310081682710308430860501093421763853561282131142892933001193931896804151385984328207959601988994184677714279652505655065417247832407865101616115385105528377407848030391619936331885702806800550102815521761365326168190468726309323831102151997219540364442705672005461356460577595046573562700522889831203461305510295349871341268341936758712881101717726058371379445440350189126481412224937576349062714282786317070260899427034116013792366468039799216339564130563930454191981202988569131418066179036681646031781426762028669080283604918467208887437906581627973956803533857970888404101347597630375357596910423670701493943562093967747278060905301173853071612514644623038473455719972313199953520707188035168391666649419724226248144623205580796694109043649708636921185878659057732957694479174897015347181133903963748419228410963839719845715710047562866534134021865005943484771157008420295329740141305395025487277339065614482786520949658117488159488451444426757553543865541487677006113744548717617451521439606338463506613246366278147578530234289601246243069904011397498650348180289324349272318537670897961764286346839846014140523483478004657935914431672921088289100065898267356249249486566110048924684412042454378275246510839889503123018475715511444310293393464418992924810871847222795004109716912658955642353374554426786708875467026161387009649685094077802908951182039121883300984780150675633694466729863972715791269583235523988018849049154040008661829759299068742062683034132225090604842808882049754070057371797545010479670176437504225968755612375278825596800833741842599264613838220877460124112093616539250)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1065681701128784267321395332142932783121537472054206466,388084079850297963568537603,85080734004727866412416634278225387525,24989077562165678022353925388410886,769323143416252839893700685347055446186174356885741575,85080734083981415483268999769270231049,3423140386208718859,24989127097901136785827552086335500,37193104124837518549006,85080571794990405781694210867874373651,10304672454430092956116870290120724,93911739766462593582421952800263503434122985381909,73112570400034631188710815706995171351,1911609144161998110052523810852,10304662541230549831941871387680808,17525824341162468728607610947969067,261155133526676654541414445,222466703393909317098971183,31288920883831541243953,233349840089919731243098162,20365421138231644363140675460997172,298631686324746573507534901,769333741845827721294696858745438521147110548311547958,24340010752750362402902629859860536,23203690676168195185877944975695930,34241282748907394605116,10385792168764824173152388099907650,67798741600669224645452894423341998148,3763492480381408725489834434629,3723877189608053051911195861063,24339485792427016597706669793255497,696975391846130435672271264922239427551307,2297837972757563686720450601037,2227012519653604516969650643044061765902414,30506011840789780536712614946054223,36602447894566155886674,2357317124706043034587751718995,28336937211149866541141,295009779797257610433044567,85080895838114635599865756829499793497,24989127097901136677734560738091098,374183153098463745821511475211967241250153042697920606,301058836456188616423284831,577178715886279451109385750502753301635169,83086161844304760256977487909752545382,24352620850743750107239,19797493857452180447155474391048298,2223440630212575468289790871292333605698458665650887536575443657960903549217841277,28485195987994196287614,85080896432393560500852723380489986237,3763491271455481086042254516430,696981374102832885625458337764288428253484,37634781048553328582957,2525628612425774347648218931524,93911516530310283270906674453928645728838675243401,3050435381382074904257051632010,36749337333015270105483,2525622567501528369322992574860,36749391391605303517581,32617194543530491060622,93911516584763438563186042022712646057797799551376,93911962773891981039169366030325898030093243425209,51628402314341382895140421424494158315896457600996210455781887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2889622901713309117877216215010090217554062568403543473992139819181545421752235102728491037961664037968081490307036221202568911229146320799239250979717234367603532884710941762778675011741275955638844954250235963147204007952489075753154341917340057956360661537864185869202157042088748728493590516807789403060257794593017602802342325591683176236136825736762839551538275695972382098381763101976050261359496482902796225233469480233129518751291247502325215434148922562678510939352158884486349983901538203008992348745076159342680550215739949461011580353884833871952851368640009116181929737124825941042763687908444806352906580088357837115820330290914207276718527106471318498796147823432718892317845297214933150182425541678377126499840088292514275347583627305967204902789553460093207920156208004877121727609441755973817131710943453183791453803134285692823761531308777090129965854660804246693413116744346413944904083244048874004497478952505136017561013321968796310907216019775224994137272936737047039997658994299680516886715260019659598552844005582075125910917395672058874687948575567428470759307128972898505760047901471000314376297647461960881423910513375366369000506440224803160047180831474548445094464286861560130634692711883930231709987154884612567096256786448991079753857830692124312685228869249155672654393246938334138070613080419597287336272290231980681882669253882050005418263229095921464985662412616734238779043676642333353978890134775140504137848449742775376374632188158788818791490751585138569670553747127701924955062498629257048499587077263990194096875032052024336457448934727545100063609870150893446358107473583788902843960246911813778321943622854002412666961720777177019339288412766692787250856229233050285817235958637041515360928690219428710619367150177744664860570255428488158984711706225144870813224170736719475228270116925529586887056949527028587676517504408493401690766550960907016179012842159029164349459658250085878441701816578458463954805059069740770669568876052411617614411255016501184119192574667206437346716548677577610700972014182358846921599127794269931923868616591330676784804827879216915569082411214468908679189848791121026976765220582906945286550420243772848472193548497056723180800281765098792898290560518029095530034571883925793440779875427256126968729254382055854468854377668192148285530236230669862800622009489555712044224347537016932142391809657609324849617731990304296328413255783476495123216864779169320320315304830650826237919082587240615930875615809914893001584546084099759686269115533381591242064031258760906103454729411761293863202952530720572547024453064047474771593840415335009516978825389403699538405297533537776172018552336947605003538520909819737908127973661452348149719605976619417082472799928902979464933351639253796922964240010230367474300714821997441749221212538757180367526971001104888211106307293219663519281286034672748139456918024797593069552168538835081255036218778128376064258752753920150508706689871063880146772446333310909609865253318066328182131737053268974750960217230757)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305895129976429699126927873,2456268905473147156973986947853,11463808170203892000843099908710545105840677651,769323143416252839894430970937451334235062026248823573,93911516530304301744836507021122712151595236074262,44214974365898902536844484252674918008472383726360,2416735833167915194939288625945,20528215254729396253992505972138778,44214974365894249751705042562472903095274088571677,308303093242002159461770014,297423351251352848142476063,1747775317402065271117677949745274446717735,85075865751010491825319086883372409641,3050406367162404153156858979114,422944693210810377437840303266730828990951108433513104787734176556,422944090412848431028938633564223320077322995255134210250488849197,3050387024349290319090063024942,3050387024349290319090063156016,203121970107112593835696945,262368634679266714182951730,36306507388855183975220,23041728506159402168703226862936886,280502669745678484110877495,51628623008664680089206630658040756558896008839267511239615290,297423794045288006176940859,2476169039441184532649277727550,302264220284781517201023807,238184952586128548187153216,2228552017806835285576793924418,769331914656494388340742538713400319480754479511544645,6302382017950811783968210514532765689803812439846295085895,25962742176372263129407868882035529,2099763938661282206735015781195,479174071467806077403963278084087413875534,2228552017807249618943145878351,2003805897119490486601946643012169627083602,31288416254140858671955,25680714304861597836117,4090308651047897043032960770902,769331914656494388340742548616923733789591777708516184,2436525943521749829172438279001,51628990840523216675936870154831130393217149972226893770302301,301057360662648111432377182,4413800345921790819,2228552016921805903403476591461,256318840042486368486105958,85080490189924980418096507144166089575,34535601934582855082857,51628524928937274347258664068970961847439948962020797917340523,36158464879360094446445,36158356792969037357935,295005647204103770776642416,295010370201167567222088561,204721719942978109096801023504969802610,696981373615926269470767868599715203162997,14317775400159909676605814007872054599678239612,383170293290662524400346080925110632539191517112378260,85080896432399606901774991719746806680,3723878398533872664338930377626,3367337155682124784364033811356,213351479115658648808232851994165289886,459410703171492704633398176,232138552528373193413141409,2264907060836344151743946106793016601883206403478490337592545223320505,93912810125987605214357578191297993019373854303178,26566338247969645962189,25964029634013119924893763971097551,297422908529501671079781330,51629113479076043413285304313853155015159027905812990508049402,886063875121458544911208670836580657162502675931210751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 23077693948603068460652910648970707407570613267146454219083041497398266197975771976882517248733902849832722132355439923730353095545301115699018317234207205223041690280348767301136914919868130380603215209205520327248516077359493135888847269046927990922441324917771280119969237439277313110374148835083254750390182135960925353442981015584178355715024930173416004724910098826272967824412737036006509341805691535957364424827971709232051896248277483550282537702202060710874655392730006504648580134480802690420226425704798113287736052398581534724448267861917629902805659441422826686107804315947113504911153986584519410062010045047936028824443832990005318686116003239723303304917273731634179761308207016231607316561141094734731246628228573391501613196220354361488253818589902566741701112463870157163869211863578574203673944852383599514268913911783495115558595307811113019180362823151939779664067001115114644357720629587948517411774092062031899326089609588953387826712177431652740281146820427019163313456353682969550775237827098234464436604620642403423295078416300988007418881305089478525289550691015323677429493909005119205847092272050729287726107545627090456145710231007896752104721964269893065744612936713772893559220234252576622378014906989841421777475315797241711770545035593861797719101094962797274291148599019911171779404094432132774373252976338656346369012885642814468559259791544200217963475245304116467352141375502926370709598046673478601391334712721518462593322026256357816441809978503037662423958541609437413329601969038844332969060817646911304237731458481099311426044913566297254641962641873770546592181993756129245192020646618950747922503939422189721239352404703689728313348319049310207531810238360379564267275484947275618020953789167520039827300026629861044499060097759728903006142539495822351288708722414477929724311222331635995179208350465670573631501185087085441568171500927010020326507998204077830969027226470948260622060669648086574414769096435255339274479088472315175313896480913942957306719214889441666608426321640371236707602000646455504478919793328493319649295365526081260042182918452694329255358929210724461195914369187750751876030098264514759416282964343360516327235778781146946396948706142287559821164077118441275132954914388278900527251143601265129885496170931131324519446353603634216412653196074121147981911580680623300672337701813200099755698089985843227896855817058961191837404288583913547264071920819608317547210452299345440224649978758249054681255005457268232913604153133279352472036940933489209459584458314884135059925356224788862317894826257485800650975434585138809585908674509369008790395142211169349740456815643950848814875946119782890179471006023773125648847121977271555682363144415830049862943567488709453206494063816538598808349427832621618242018657243046547107452877065844827496538026413179369709640477140293790941037330192882262530407932660729768229162224170060909107632266180589907431502178757501157263267457749335445304060484151951373824873506310581409093625294886269947202989951375352020998733372477636100136)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [83085918029501874705685500706268783819,3060342537476944929570284119262,24989127097901136785827550743799033,2436545286334863663240038786357,307090181988676957461325138,769333741176652884938215645828272791941693241518630237,34387757689040325977438,3179184781248305345582339827092,422945697032070745909050195126650654987296026933244263524013090289,49417832540744071195671593877558272089996167823022101703730682,4044410007247381645622253744795640826112721179809258408049337333753343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 24554853620256392714146157254242737612615944934913221383099837756533321204903680776608778794786418703142205619852220992883238460412164906536387139812691030219842240747114791182254371033514567395230121734741876985926925444468844853750030057819200180197067764664013185649946433971319159275057029829606585989452825752447752837345572475159755670306529038444054986127017818596818913462701812083090700943449028412635020013435773493316084952691581362936162638252177021835320217526521838035481196992392436743839135530949525226988694243585141127593462192677994510203067716778437508001233048085680445111969598007583191504940564618767808039065772739675753755680373612074436297351824777282407398350801243572179970127295877734916177699380886475006049649698096260038732831899308460618274161921482200021050852311010704612043784540941242344912818296879085188463683104299502330930391593470395736305017154160823654383278980167975636340993326111713350599919891412010737667738079052063316913150526809613273657804359309037066931684002623348189401364166126324500263215325246120159227204731243773582909902996727833800272234809940681179385043434665536511539640360358118341921195776470997147264496382867544387304779804572845453608483380180781725197965728483417177560093222686075380551018044745639265155001644176788871497933301121686657539990856219698688906301979205376659059845727075281050196677249688321103167979994933243887380083304676167145248360681144007892161951198049154910221640783294173965939521669368954678006123521917058613448394662207693891490240425310907403430951074434917719697459184793567352972910281008459083195301886624595091952847007539473060885203162324876698688635292342787890829260445785981545668359702489708691135747537090099800154401595909445528851924081961194650231918120541377271973044445945945335933378353330434874567370735386308958994263630866104510553436478898839911199616246736957039729040131217014698908697474871317508438469252755627583540104192707599389181774396877933383524796165234394654566816247566144372339378333647323201386290529669254090654028376791293612754720584807043523511114040266403805304979653856923231163995697942891039614735834900780837129582835119174953349665451767535877766584860092887752139667562682915996315866613660663397030020535961572687554137355792571967318657191423842409963750283646696472975625400276666240004641707104166444940950925917960239561943910860708018292838939806567905163794553833455326955870098058801709808082003077396644795298580735119078153824374589730499409654069356798267857260736074009915202351066388354764466289352840723141997349162594112478841467106771345329147953355708510543300833428815286311820737724104032265997118050923158218502286352020213323700913233604898327433215856173595160400345923427544895741915405167015187150496701511021380855769694901959492628299596288363021078985615945873732276886908400333745)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [307094167260240339969451569,1911583752734730963988171499086,307088411101201899805124177,93912810202228135368345384512386369825801971869349,422943688457640049098696106595324725708574323102793654185552684710,478752777568851908727482024,25962752079892577376412470936086185,307104349142302925967632042,205376111180557190199366586613709809331,2525695103493445145635467241140,33832128924828120125821589575050933,277153205770623905612335743204943079095,33832327020619486815331351280920250,256315298033368850871625404,24988770503469386293974805406066366,422944693161746573791001196346690611140781870508601890406562965183,275656338476170452218160832,287758586387072645086881474,470294576908542163070756548,3644650234838800546445638772422,2436499348039234091454317668039,3763492480380742148762907879112,40641149253296855611444515388341057109246990179180520415847362124650260179,2545513031981398008878019094231,769328626545468344163134679800596827547789188285245145,2060175245436675758910058473178,232515310099869320384733382481179365597108794940465824421545512129693685819101,696981374021623979145520266242244528088803,36601078573765005846245,109623863426307377741239000459156761482101424662261,6302376029812692919456741548778308331799813684866756028338,35122441825490769895050829116556125378334001709002248533111222467337921893294844874387202246327385695603052454579626872154099,575683305148410806078900681226526884850602210628369275979918612419114284744063379105673024495202161174527]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2578452716089778169989022416706200069108759869695377072192220453342220608622403436941953163086932984440820479694267343272754823095092001657661784783023479680164506526172487346972011633315172510195379012433908653003933828987546755799083862835685760824131957182964013903994681148762864294933641484096767985088193694916894252451827711431467719901229691972950376778324758620922937174382611819608338614842279444448867181537838793740667703078920902234788631985944060811183516940214626020893453728801670204081910415323691825641355230520353827397743375103291986585603028421226850845266503448401693502974460416857279898736740284069864950852868634652993746451664638983469410008935443056454447382710716357592787871076545034634124609752920455260485990994794221571751110900850129494730884473770260616115191254438230891407276911663489768275342741299528878735156976707573149048873162120197209872423624464911022562373183227790750166124259141752693837545268250258336331422905597671483771448483674288709729890585511376677682515457862142513846287856654537979076682268039408428397781223739476444416273412420992656577732303359680861620858599731746658496990129557971372021850781504458436679089557536755826040372792372270500865649469697330448797368185444484033958162942657314098478170623964804804619189611742106039073648042403988263506342866459636215679420854890658942257471036228451522605005420683407810930076937147822606687928860940014790763787909047269040504531389007090170721027501551016595944122547654641188093689997054177652135383077421798248838623843604947928521755127854103829362501052945288504795340239678605875149764054638748265604629933939473048161989922989427106575378481982937734771247348461983371866361671515014487457662959498205293274606727396383979188345331851248115487245534382495723193748892134406729405370489610747517487559380305010005002960751565684579475448508917291031291733681738020842639230812169239407379591767578542322156300569599797080488430710954840277486337664177297038124771641130410514921978532040479950883260252036215791610314362770972608436981504596072026776582711752048704848977179065935364983933514373273902173275788848675153680626657586992985871885242495797709447521883846318277882337324531162741064838875004453694928023200923261196312135884632297286741787060617530384612617106921160654112360926695143895354484213455208215300559769023617836764601223718361781374389749986047104738518091390218680414995412267266167784657679955487598064063847337443266706519246058307045109071255161013324265160713989207828496287701851051185165188149185978397488295830575076239647906382186592480026912780430818745605542338518432434924702132948740365682928706504857152358277556626881027928639735913168289484027362985304619283533006721765759212339843479598236762277999419765302921212378862671043257935324639969218567906082460826052579164158495418266512334624968214393729281618480049)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [243021246520722781740607538,469077976774987722344507443,30506011840789780536712614140749876,1822468997523502718130885732408,2297839182273679124903813589049,2297850062753755709945628731450,25475914801685945668672159140980797,253908023169185270478725872963636602943,10142324010852117916111627854063684,411053226980487224038828103,124233214974728020690721626303670756335737672771683,279812878904870586479869875017007016119,6302376029813362012610705783664987211638946373746015250817,196735561181581219042491285537764321667,3723878398533818590357076355461,25962752021863400093072132722698630,37192869922289237240202,251485055405562098671298956,205375867702510262222590531748359711121,2228525421439308221874971847058,3050424500459348492647939058068,10142403264407387631154403240323480,20284826335851861729320266833144217,85080734083975374691255843334925363610,362693684952237913229601180,769333741845827718636240867180442478617954944449685917,35273525725333334075806,15416473566350498960768513977297312,15659862480384950356288294833662371,1911606725867474862646596970917,37487243005998113794471,3882326258719940343936451815849,32616690140372225665451,37192960029470452230573,3050406367162404153155515984302,83084944741267384262372136243547482548,93912185857595131297306708726838830889079527614903,11062509097488693951017125307846814380531067321,3060255481682175350000681494970,37488324008449295559102,37488324131611509565890,307104349556640688754141637,307095495119485308169365959,28337225582264580745673,93911873598161693790494123529533758981191008430539,29518339688731844585932,33649113238778796222925,37340443892473248229838,37634745028553745967567,6302358068323525454844181737364776698016496281244944214480,459410703171512495842437585,276876482798848542256015826,302264220284781502705281491,769331184039501979462704052984819070814575587520588244,297430878387744801109092821,276871021877967608932837846,151133585935835589569194455,459410555597586292834478552,233350725605710460357814745,272040041290279719398943194,372357417537512892522473947,272040041236183747312167388,459410703171527889005488607,297424236767143568129862112,308312390563164690628422113,259946208121428378947201508,279289021235282238562314725,233347625940143951204362726,308311652477198167364381161,454574999820965605759789546,251485055405562098671167979,3525789856442185959491767675372,1881896165367509754192568363501,1238086335987392001253194377710,1267801730861713414372449495535,2486073775323033812326495169008,1238086335987229865071686887921,3050430545678850488933465336306,1257893376615922043660958738935,3525793483957514632296224041464,3050430545678742395942117091833,51628868207940256298593880487857599285320118072235820332788218,6302295197078574211819904129177716991447467086370466867709,4129922732009214690340228737534,3783298311641415384663353436671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 15799770468783121437616992422439927649898104038745499173566461872016096759807288398929304995701917081852956814520313756605221977863974772388191848671053294551593015951460237688633708338788515470402493766450673228584496639549832439362853728623656736242836903691566806861764678431473691351548967190928182492381517995257337636689486080001578248034077506089751118287437467657677059899765132796245498711051956781900677282322859572015568299712211758800660106223519620397257381974462520779641359669048746673215354102652017018844986023996872395656559357320837502960566424621284441585462211549394646624967207468582070491950274801436910235125917129262278672468061321270001113515307641641480571848141820850714637803564588772858838563629779087113965131571561586220114162390520400735147440825435015477493540617548472021709924097194522097806435604367633413140555804212500816709971572895219993258065883604386524420203438596663148486495925632694186154404219649521678952145641745421611588470553825406296759702094835422612576283331887592685863980373389251998835357652598220973598871383833753730212710674726783125992574240694199312653753971167780761368531102430340859126740000647707237630063746624151426587095392218980120522749970646363486188889473864654877689086368013941573759713522684158994773246353763116147471167096915534983921673773091711437433721087906491802638977546441347075553843123026249812202495324333226320779130760521206001182520016245839340051520652729495339363290031325245215537794277666003940885947491974412539631596325714784584332685192140658759126944905291038778289894229198564163324089826657672181347526727609858077867656370429042881086504587420213812706223581545334663721736239823762624623520419297478739437921285877905045276230453135195136170127293335235043831132698107667424036652179967114650959859805965510262990688041276034704520162045249338637767826937986861387816911233298452549150851009798160316641033264520621031580445907938529375419978764180591634488564901615163010793597494453402245928159470085338989399883137357724450002897519050680582534828872588902641822999327879980879285455150456149397244559743041994843389282581907320593874735081885619985967476479142668628145692663762589759202672910115817284296454723061651910167373107617927559833929387071241249082038735688874581257199984628289147248366013279404519123109813624218769587385100254745085134297315768086452547950626871204566798265962164789521780135799952026747368813884562053042599254242347501209355747824281494262390419391833697335579773006189268649885605899977189755881265319610975025341113231445442286814519912370202000636097277750968371550992418632569373256532965931675437991613194692880722993360693488186213765239216364198797902822887165163202036535046968868426986183524198695974425881799979111962696798699588332816531163227602944374144488245505271279215478644695600527195320668916365006832316068399416664895030041464555616748286599005247184904347239155436555713611240991472545887417710016088449516907815481000292950083716104607696316634044869049936412373417075162555557747489573861345038481771034799594416653316052280055008284664739712122095696)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51628990840523216720767060211634694846009933264778093493922304,3723878398533908750318340188673,1267792054142494204109090368004,3050387024349236258299932617221,9817805478959668766838805465541126,10304612958345950833597208045693447,20528274684314353165447461222394376,10385792154261403704605976006797833,10385792185696870026159227760060938,33832327020622881016240913838647819,10385792185693475230774514389133836,20608176124192823071773857920723469,10385831800987052239343518724270606,10385831800987052239343518724794895,6302367044866001860498004044995328998969157909531350968848,34156845569442210263649387090323985,10304702164991035931339861804755474,10385792185695836269885367168313876,25070296340730316931745904729926165,10142205168611741242949953351461398,85080896363065285472934564519535356439,85080734083947566003203784101304642072,84416120135610193864954839932163861017,80427868191265308566993721445680720410,277154422972770233947747054236986681883,85080734004719403193737504735049460252,70456386216586847059251190246918007325,213351479175056795790732156204454554142,83085512351595613066579389929799952927,28383216541885979693734529406177425702162299651799374123082033215779023395,14317775398827192630992840816747663542198676004,5575817938813371564616359048522071755047774757,15165187374844729088185377777553111263779957286,3138931042638668686165800436755354380098185255366554757671,4961077789709088819756410569849516814822457746616255908024007530785320,28485141944798668991027,23041728506159402204740819974924852,20608740705845667904280376445413945,276871612173769171545467450,51628500415010279375434565264065423246850975375058488566131261,85077488393296385530404268844738587199,696954784917923604346033700616312324008514,2139417916241367092773257390660,422945697399938533270692496079507477498591406046639267755238795846,372373504827760416759917128,696978714916070380360382073191302124808778,2060180084829140869595927849548,36454063258861057092173,126291508086407275752838884915392817744,28042347963452552653397,6302295193424641712529063935393311105657719160344556251772,308312981777799533271427735,51628549448868486899884954215426336836465546209511561241570131,51629137927156179401206563820684762555192055805334479744805741,82219369806885551952430649490174469519515274652528,51628745608297717733658824083845812076041049408119200742648730,10385851610443466499399507460271006,51628402224533568425976392333580451391210664095070644708584392,168827533860741302009879364460761328587,156201166460358784938607688588101987279,16876995224699390627095704301513680,4715966276615193916756141636703962371168339520760060051912342610067464557647067353233867975399837398630935526,127825732800720226210965773719665277494429565474994347846435600352069251805348581352418303]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 92331746979026789393865313463686999428383266267572054678505879273399166658345850105824496393562019970454208962399883534053202065476529470397949248699046899904965287885627771805697409115023573960966724319767718100737243020743118774528313331607985278050834081871521209502899915328951065413757240091432467447498573234648436245098478601108512625444739056496885245742329364166327560342386244946271963308290073911970491158831429299298146548300964982537403581648626390630440174295279812662574871004838345867651585982803784197163681433119417085842615974056270535362794640944692608045397628316674185973549002662529448859044723903013604086741439091750225699533472320734866584199175786763802839940350820580748930649394947533649246378121336865035621374785135056603372452460267192716281651351286396068725563572960478374179605166981018113894704844605850123315424384746926904941961973381761497110982758465319702582669220193069252470267268755732133312309942029317378195824093879914255630364654706844850392989676953007940104853582485104512011383465705519023211002698786418578076282193534000149407626966613692534834706081038712842956768298474060746376371720337060110138005328851637852191771317935664884766841196788825397208253238254468054851441152599851229641692808618547185124676477622705386453714215097072540816796898481891285256540630934655904978334537759015896776884244565086720777873162842206619312495006056823028599485750786458186153066221805842697129421231396919050835765645759405534598790942697486617920157513235397542020253904861483557880935316598601774671892423671563162670672889287946561643383312733464096751340815252552310096588710175370633151946071203488762275179492526457792328631543996175561862726437766454112169900023355122903715620434208898823734943171887181708037338333680370634123992453058866289320020218047464260068101712574522988179292422857931306892368901567377383394260835846147755641398587182736854549135086210482479455280604893914129220699344837121333339033793404146317440548589779943274249046667328985163504972506806285009142691515781190284995890485934912182993539965384438460886647180974291814902744832415300441525811511236109756990782126758263926126668394256939604514185142217499378119775400403376052399343598904904879867107605128238013445513470687124697148493365421054091285273647184273183053858163947456685957407698931870551364183982790319114552655962209794150849224354489714534453678877478290452429430742696672975884685670372778537241641712049022863254812050776796402226433855941365687975929938171738124467825112615307099622961304702004932176048788997480506647247644370557678930413822262378191360641934794764462840784202660314526027028316494056939005946984276809197369724472509033046430879772242083563863980316953218254863805982423241321353751892480754329620198785577968109501776788422651987632013581711933504072159481671593150507905189205464068960019147189667964888826551216576303139992598863315440261299707910769169945854799203836396966105823004292026223743897001193333236267220345061223991516221709054)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1881890118967272017599482244204,84415146312492507355898273542662565166,691534862065506381993547226121776928304432,281713808976379604833348914,37486108081297681329460,37488323869906533657910,2228561688623078371256443678007,10385792179645156549684050672266552,37488251812312495729977,461847149182795861154803003,24340129601038615233457584094719293,1257898212318209692665838447937,422944692695802063506187851372854391077617222240866505394625097026,769324606880698791445163394996664246654132361763401027,307104350925728376260308293,2228535090779487476296339369286,280504588657422124186742087,10304702164991035156725125017775432,93911516530312941970297075137295117397025274735945,430393531643407235837734219,297424236695074984881859918,25962752021863695295038106232696143,1267796893830737750308275662160,2476177510334213606610425720146,379621450422038109479054677,307088411101351443051359574,372367009952535204732906842,422943688482156980578023046712750846185976611623076704850185465181,51628402305349128696074485236933640010140787981762395375054176,2525695110135119790055116451169,3783299521305050719057461849443,37340209683300512247141,10304583255039596334192866829479271,299849025319003227543580008,24421288964529243791253746905591152,3773388737547332177506926931313,304677201316954599441968499,3050356800170584100455439969652,2228535090779487476296339303798,3763492480381246611295070236023,302263925118853128749952376,51628990840523947605390196854277535537640601042178090496077177,631635859755516942799583328910709858905466,37634727007558166064507,25962752096817538851017276697390460,3050424501787622185336264338814,36601799341020408360320,32322569069099636370817,299841940489887154605567363,307100808070002313457347973,307103760629918017554525575,37487243104964090768782,24502408684908899884795727566810511,291385954105731089848118675,17663899846303076964073697593491385225784405397,2139381647728746745968543935895,3773394791769709966293831429533,696982702843971547809843369277776825298338,84416120086088964778120943507185511844,85080734143406172115689785660422925735,85080896432393562271902303833058979242,6302367044866001860498003558217503347032346193314018930131,297422760703314519340658153,93912587211119008270418266455055311657739413270011,17526131376891973987564163433016828,51628990870455866557937911077347118028792334508377269503176190,2297839181240535336186712075775]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 60036486502534146951766452880402251694682748030044284362311867126216148142901189995772251805215966236153763815378077716237179806162927614019484583661492157726693953769321268061567983084731536550961046373597114670460070727033526235139322620417874435966825173364197187331859090060743834158293436898114548892449782202587597259351381863819119595913178994459161275625207826914211955186417965332638300774386633661932987649292127555930342564381759655904050656458304565951387876593614231057844929585883169824824621050828706982166502733076105728514702255628603772362796429110231607690464375381935281194610497715296684052880877295377234842600144481397360814337746072116784648904598471201783972643165303647676225249826942028633374461462167828465397739761151710014804761443618113334683412198625462247982934256466522219414733095627585653952530086780597498862387066981152012789574496238603172075765664625515136855374090164556901961895908027500744792547935885139828879802017848605359507899022967287837887304846339672757168655918307431427865906745248173665801178252843982245391214482316927023608239953399492063814611870698896048528627939568331970905664417316921228750383857212536483365376386870550085010240109179848619159710308179330962672993090591051367465550755253861710684999634677026774914796944220218362013497424690720025638956246933657586210334456132427244447828885110310600057209735450718956890850183932172378651723320396257175932151491534693418372467933092118296243766111845238301166740014975508105238237775940906357771056920220130073957959687479906233403748903045155443063379627440764239360611582551563688710812765297715036991864294554955610213934586808014520612244261810178438910030795870754374378881221144312767349345673803410828131261855751658900761078053819185752011231932922731835194906329234431389090902238308340841381713147733368654103151454648638143976519698518761918997247078663696633626934226608429941998643021371996571723201563743890956859904132731588926895358625787389299869503090352600438514274173637888567622808199231211409687410146076142611495842949580287934167503950569966749660542083181894010387087667606486494504563880499326132740318796523727372947871226304185065148667909699468301411942085880428842994300711978540712012747396982793897233792339018110401306208945545704729745208184534430440347495672622299358242402315205257745059746015997283331851016618096466551632792454159555017712809295367704447929198545997630380598222905635727431564097772317970796327132196667290205747983322588274552697178442347601758552624225709142731415223243069912831133676714433823184837622427819837382214818547934572649757589766458867197143019504566370579183933650955828323908451702899488793772346425083215550073174163440364998505346436136300006636579813052314237316822303622377683847724763086908678594083889997701049901538533883009537486364973180470069013868845516438124984583118930778302663023184593907582956817675385988605524612041469601475934817066445894194277628295836933923575460842559556369964478222741958183891858250957065858384806831438655268157197216668236860361936)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10385851605610567035968202602884609,279289021235262444668562947,3050424501049698372592063327749,279811905220486822755186775288039222791,272041074794409176534134280,3842681952546502449131768655369,2228553225699799361664819277322,1911609144309427916661892886028,83086161844296297776240185505529605651,85080895838114635599865763428180504086,4209054166732307195291261742700,459410260377623521054338677,162184639830051325739460424228714720926,51628402320317097714788032456043578968171565836526183880502943,170824053439537802790096973081560329891,31073909396492041102154636983479974,301050571432061099081248424,301049538324314381729181353,3050406367162458202950262369963,3723878398533872686337485450928,85080895838117053451504992681966087860,3109815400085126236027799645878,3050387024349236269293706849976,2773169452988929417928004316860,51628990840523216676105679453381365500911006336669849136574142,29856974723799454220597860818661056,1812555803146926324958976585409,295010370147117773816508099,2786653349059702665886934908248637556831288847701435256273665473291224773019446981,6302382017950677957716288986214092909058985580978507263687,23204007592449162097017086804537032,3109849250008075445639591145161,297424236767143569740574410,233349692191672781339012813,2436499347153718307328715697870,261155133526676650779651791,422939870851658654117727925284747632674944089235067580326076362448,1176403965345230146667662002198021315166723905834594001,1164431343932215389961737416048409524669702506442534610,1221301295644035484314879665769255426856409164380810963,1185383431404991214197105907320420055365344966204632788,1164431343932215389961737881558599421995557517268528853,1176403965345230146667662467708211212492578916660588246,1224294450997289173491360346796468477154809503402831575,1188376586758244903373586588347633105663745305226653400,528258591302310711145465735658350521367834827101393171525558021849,673073237361372433232666198870672042536179558440188326768739036893,9637101284108125361509466871506319109434371997972221046494,422939870851658654117906353024407685118691695063950426007310315231,232513652925739212716458009502949810176340221483831584611487094390141810257634,22342708201798980441642959574706260973169673569846926333903851455342464413139871084261,422939870851658654117906418366598313398165016586290948274508738278,28383014273161525161483414808281369871313248617331106867862067153201213159,422939870851658658502723578911687284450802656718966309031025782504,5338586180155227741612918699055442265333092981915657878133803745980137,2505875979804860972505930313451,295009779797226828402896621,302266581756288501005004526,56377825827973983317743,51628623008651889897950065541579536584625611676870937286291184,24015492194255641885658020816924401,3464723422016787694532427163932643966404312313574642236441660554948339,308303093241988962637885173,308312980876996044913454843,422939870851658657041221903460518883401964754988449674061473328892,25962752079892577376419072032878333,10385792145795971596338167433441026,32765309057824266596100,85080895838113426231216180445368463109,233349840089919732853714694,23041728536384761700718761182899975,297429254335577019732668168,2466273990020326920764349263625,31732093114755835899658,2416724952245188803124070231819,3464754695041371104586274160956667064060223479670207426169731842223887,3464731657976832923040197432710344977439084808772771799206280901865235,1188376586758244903373586588347633105663769498509061909,2047364697973504235706489508288067883642648,3549170796562001692,51628966287653044436890053170914684527753864543174628972867362,27156904261108635741988,31879288760580645826342,6302382007717891548122614205653816990713272953162242764583,6302295190866523100124559022893995517948280601251742134058,75109576449606548619117637523169554220,25962752079892577376412467714371373,422939870851658658503080412617588772330576068071825121362573471534,696978714185953157066639443543866603253558,93911739766462596016578503913727055291058874658618,422939871660900133624298758343774248064356383608031567003751198524,422939870876259420987759509171469322253917368256765621155415895870,422939870876259422814948793493125532947422081579664806578876755776,631603954388920033909855359428586725715781,3464736594491093391886972518336584308830372966387881976226062823501644,6302295190865675486664822848246098435333030613746125582157,51628672060497167106188126953813292949203660893295518378536788,304682955638128525574451029,2228560480287986919146734956381,12332715314162286802272137536876382,2416730996874286876269943598944,265995560126475717472071521,3763492480381408787072150286178,1881890118967272017603240439651,36601366995456180793198,422939871023378987795227668276888575417083528240648243624619192179,304685907117057158766309237,304671740017608549830668150,304674101200849984653274999,3464757986049750059338600678757601173754854416909701050111773141020541,36601366804141157560190,680641837828475275013869633627040556953471,10304662541230549940045854631145345,10385831793732464303987615941832581,3525793483219698919139366252423,3464762922563422025954998377124813567098679480754218837223684525436808,30830530399284500387288126004834189,769331914299508219988705987050345771240314393823981464,51628672069478095158208384211275132086989023141911035555262361,3050424501049752415786249105306,6302367045962306723136824970072159471827886956351537459105,696981371100481597020858298937996871643042,2307781390870665064049204211619,307091953344616543834386341,10304702164991035156720726702829478,10304672454430092307594128318246823,51628990870460251152080115144945871436005663839466586463711144,13203380631230153812631440553786947424512913321,3464749758526816333739024718695164787717427481984689192369765664337835,1604554069186609381551642423212,85080733776914257448889284761886830510,51628524928937640793120101871868031008267105067936144883625904,37486918606071883739060,4107749086650347446,2228535091960331296396007845815,307089590593983898610053048,3783299521305122723869572935610,3464723422016787718481689966936703676560921267956482718113147163652035,278653097741565256762957493663754334337738024745489052810540749431635053850569,257528356446190115055906762,6302310171990216329972315110115131728969471410261103914957,3464738239995748825732338975907049522282968883703709483374071942393810,1350403942564537838235371818403174439137236,15603727112336635020038706141030066186711017897314341173855809789633112982339799953365,162183666145628870042725544627421130711,2456294297195490198988742471641,2466271567593498765285663092698,2228552017807249618943146274779,233350430385732287898365918,6302295197078261925153904488898748660482142433751149752287,35126762546024131375074,28485141944798668763107,28337225650434301669348,31731696813386354175973,27747164064665387053031,36601799376204780449768,28485069849815329583081,33208012896797813878762,36750166096499361034219,287751354254497071139172332,372356974671531139325013997,308310325320560923475390446,308303093242002159461674991,259946060457416992473526256,6302367045962306723157429139821763469399960655038426558449,6302310171990796312692319246930536823160758447521389785074,769331914656494367736572759398843871566056166312554483,2931588309728621241824291500021,1257893373811242338514801831926,51628868222919553293215703944427593528561450164160796839817207,6302295190866701560531324352636506411260277557343122370552,3169280050826692272139925958649,769334106551909761858481868000205216706850470132887546,51628524928948236724722909743983894389644149678045272674316283,1267801728500530172937626365948,1881891329073755308344841187325,10385802025136883935279261779668990,10385831759876785952599403114967039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 224365793606305469228612040717138403807883914159082167990302797046296095309610809318286603491803196755366193727682913986991754766242253326792639454597421857006234853723626970501310219806749210948505552070339504029192989641873000072768224599858716548895395383192972443078958825250650651481473819278765237679094758455560768732669006068048647346871969904936945931521506573740370488392844191682732094977583039783706374833779132300802803197521203734268317296176067325833083594463921175893052872639099068588350302293168297310709288201933291844003979010566088067956077645139113986093624215156430279772167425976165572515470918517911959381220293717562736117762265151070718838650632907418540762775265051910976516513652700795694095415371357343380681581369751663505204140206940835725397519977217055435103837887654658020073598053162723835615906033397554569038163520204663699386660275353918894845715311982776000378452986372647153603370309699069220792547784946068035892668134388618225711568324566077322459098054445297159833744664764929316206308594485348068008416475915337370895470543728724565597281195556778311822648802106545393891241949650045995024673324797237965173219851488166113204799772189367549326354706462434004076787907973369589790196534146832867611422917888260628112980153301857310091202667846059369399512851751190290216827952925240588350199071018392619083346206255162437910285438522135995736983115301967994501978520986856565248063197114725217126117977074713224644882888035681012064215259849604593334400554039343872227564497932852826972396414956065203265187765061035804425879866152804843501641724762462194356248123838825186295294594839476596589891209094283315104144966559631676310521561969761589626303142235631754674069089656503547150191341354397633392101639745255475933763808845279348993164294431319053963269517297947140573281468015124147854836708154242398058870331626148051800251214044529264254534037501731704859675102397983729753673933444963083481989554833429706885925189143066704457378645555721405034684549585754777384079967016981835557528796108482479998455414859328109927231095432246740673533751742562408204514098976938186407002437870340505077955162165163841317461979283216746711702609178267477250656030540434945049240145771306190558198787335398911231286627516288797482209732532832914978203288096775639010062697486468976783402014129078491045535553116817849019209383659129924341013599907331322342427835862699507150317503964546915056007259683289476939499558015845121923857840810626741412609091257668920224352431476458595245132849982772974664895028114409566593091591859610476258799542497324336986446488663919161165673027945659598734638331422261606779606066196276422355845523126418250147223964594203512164390185973036817051776819874736597591487291587080931748595900045955406519144280819720034135698064679848070186492253272734824247960680960533452296523468185170713234687312170152676499574863971694224842814319270259152782386226234466321551355879466966175327817188868012425913634016841466705188309386220421370522217239943655779547166809465652798075409937112762040220638800943944347393455746199240209163843308131535007288377059306294323813722989493632000149322966715689498272490535632182702638559779635722963719668273412743999117565585914911121875377012430630395751400153016025094915464366955808364644192306202862750522174674041575537001133334518262709165077413149140589507028048507484868894750512071057051150213317968393961205641948447524366509726183131576104790669542921199795828442678066485568764158612862552090300359330179197370843438959491123271573184170103213492815653654151131313015351005892588940620481190989376051259089726754919713215923697886288193641708169310)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9817855003816565987181850761932800,10385851615280202633383372511424513,10385831787685473950608843332300802,10385831787685474004658636735688707,10304583290099183026836451752194052,10304702158946406058651975116926981,10142413171556249846133802480873478,10385851542738455350496850518913031,10385851542738455350496855082741768,422939870851658654117727925284746577930213905465654569878132404234,10385831759877228674463770556149771,85080409446521439331226377345578446860,85080409535653122159773757137777602573,71786750255154611560057517348058443790,84415389889574636852173257515528237071,249922448483093774197918239283424669712,422940876217875112675805350672649533378794532320516573902732177425,422944692695730227412022104953494585917489471801562829677808496658,1257893376615147437720800997408,769331914790331536611768249417872107944036281791983650,6302295190866790801632385824302623048540624203505621970980,93911516628319581366836600289336232305327049453606,6302376029813362012591431085141575052081142799227174039592,1257898212762012445133373878314,51628598488734564064210869872074762279228242943409122727866412,51628623008664679910724445818307397092641183425604028219174958,10385435594884369820824174739763248,10385792168765562006875540051243058,51628917247798294713178285135877049467161094862626118845247540,422939870851658659599474293116947559584873429361908104840031186998,4152254726612050187035761545320825171684831601192134104928438651662392,422939870851658659233831231282371966293751968133592703968393506875,297428516934256595875508284,307094462660256921858355262,3464730012472275601834155277773831521317292393964008348053892102533183,10884026937243897532069148304969246812118626372,307090182457185464495026246,2466273990020326973540907397194,760352081392434182145910414853767896976559159492915283,4468072241212076119,51629137996019215422270192364532815141448815883256376044466269,37488251812315718529122,1267801731894731082500184092772,301051014171944261736050790,307095494650952598994858087,2456294294833604233284329156712,6302364048785772025987555318715171451141829167867996713065,307103759981399656179085419,110348280337824833009084591246181799307020939505774,1350391977564850358819770592486573798502512,3179097725453571856390997422193,10385792121617012428144619381633139,295011108070930515604156532,84415795448678549124482317057082798197,3109852884902137712962876289142,93912587211119008270289468705240188692894422675575,51629064439218734500601593466908389111460158998834165394616459,85080409486188720408187519901994627213,422945295297475869522141086559837722224230751184991066062609723534,305891440447455566609854607,168830454290045789511518027702634721424,3723878398533872721526152507538,276868955662447781113245847,93912051976896039329133650277393110185959553937585,769327529794541766148966276530816487415329330359087359,3464761277863191951322292421723976807303024962085747022739147918323977,769327529794596227278653272033170368296057195334119747,3464723422218317176731725899132676687904120805830871826707592953377092,232139438260303713386574152,253233511751544623474983363289999126878,769327529794541772130735953492147181580315160317702530,308310325320560923475489155,6302340107929324214630305830089674865667386569342854803868,2466271570397674122256652743069,232139437972073337234862494,168827533623061652236400164046095430050,422944491828480681348854912153963871301406636478126539854675620263,6302367047424165172390903566870459084851112115298939351551]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8008076637913882004938117804301310264734193897864155784791325182237416850497247030919222646957047045828069145666132815047322744831493253360899147403295343429910590360687423227217377922514310005889220579393645430237050314318904101149336056505580921156048747226650618280177467700675210298292699031908107018559081283680244733821827634692438025253541847967055369119648008398683838033893080414279518381824233209585770801135484095617530349291733151849940367647752697658948718936423862962087792805157188889922911441549079951401861592449223076530977302145957626071399088145826304163634118971364472202308523557405319102457150604109926724780363911860246921268343775869470928049163612541862733014092977453931716757115596222483636709870117552295993775743530153529665066352921244224436207474814388531932337257428962403288833708782579059939677129707037993994424037691694005636183216898250385581768955971806805248123519338602241141641889628544687476759167266700472841422171625118700879496329277383276374309180360023937697803957084791292874629677183704043544984173484600918313452423316435131917827784362922168052395810042657292302823696858757506150817503491960108973020392647745046373009251221858913255854379959823102672398536505221182714739081926871299606135235452027752720145614530287454426142769343326629497578630685595741668268614965260748648309826400775790918431069546037336174642239494679907907979825847682120067418551027870698522598694039908579385866236855775756906364529212815493373314464870855206516980551372464168809401427312890308062377708316779150869522020724110171213424296236318710193307972194486988322858655391257996720024663472087550066351327098957283723910102906247862678180436743724136265910630938180894884618330808099598080507094674254483844220513031845398637624686165158365140178533492462151480222620820388482285434806074875400130792156805109718886654250169569777641011715387884151524491254661724015830847487790832566615414778799306537741201687002220072847516884750310696668925863617596453849724487422584589649283883392377369007899945462205248029205483508284599063810104714639518071544037697202881666942865254012110425238107147944297292448167710338957041412032555158292315011932994488302778264999068463586628011220615083595538585166818453786223552156484792440991362152891536714987653475538696318867758414377414894733739390722299782899065744669292897574072059638286476495865064677327012859009725073866815305006956921633346056934742246881675834510126231555552832590860479866551273890242282698785809819428613322818645180941151253749026888110760400742984328840750101511136548310939030093579073063708545361569315538361714512331110715889509348404337877110434668114059955344619234017149922647582603165566119813467000475559857355570190475757485678742570729484891131284804994790846696165405196944670754554647887197416715959373649138275633799800692356813146203058477497059690863221962711935806136140423334930383895037031093191964838362279995751092233494953598580119678677821498548278095799028047408051482910090786506127999123929281969521109291018766861802700370334970003760005062505150988890869294145513760874)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10385851615281973592885236000535080,19797929666754311359293723655844393,2971186666981141018193452118570,1990830050464581201713596871211,259947093583189105867469361,251482546468226288100487731,222469359995307095705203255,2297839181240535336194228269624,3464754695844987282216519263552247529720755885796084828855589341147705,6302364052076024206722941719384985875915544005487793451579,307098446670588099741790783,252573928227026243896456886648697664065,15416493386689754300513593473184335,307090182313070274271425104,51629113476082886811140876047092776739101112008675134868468306,37487243005999187538524,28337225564670246957665,24340010752750362258767647353647715,299847253584602912997946001,256317954436414716794024600,2297888753102674166295080219289,769331914790298838927756409112743556708543890290029230,299841940597955952402444981,422945897899245462722296979851911742489308973138642891748360499911,769323144174592520160388731555023029465590409991729864,6302385009278752522623948388360548302155766492080440259276,769323143460968673807084242758033012262373662618202835,3464731657977078140286033782096807459798573833558197038685606181778132,696981373615975810048128034555024592483199,93911516530302307902912145827032600442793184637828,35273525725333334176645,51628402203571613051415120097962603649769141764784800279966599,1633459053337307130632313672755459929158537,2525695110135119783458046686091,422944692769394777465059630758861547614761689811834758380662469526,24340010752750362510993420037796759,257528356446190116398085032,210375526033606685415125929,1257898212318335824243342095305,307095495119478693920682955,93912587194757538923061631784135163656981668344829,93911516579318919718895329360996283811655765636095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 135948778312475433081428311669537073849469726330585655213360994837985839909803241211512675415553166677723128468374999526056899865794346506991074921951072934920382127375511334711581702238646470173837456654534592302482058551946589001909790059572999116977841603474287945548038633626081221456382415586930050893769935082449646306786221282313979762229161001367307422081995280764736317133793102459886016312269272650448073370350624848534968991771205893795993749806631076956249836004116792950865114135432126017376502462895462095168525127980766259966071469524411526293923674991893431734120028273388308803153783371731663632159930924478615559331641068005217819847921396984810552829499361597029156082177318908603780721513097072746647317880885620699852359108451951103177969685513473399917856935737018035668988135071284495675682581597230154700043636183028712643541642579858764330776711488743946146349413516930389699867281372011785370333217340848107817406295926548766588097532993454596850870227591113686522112966546454406996072751286767008757132846575068829796497010462752182725858664480437049166350040809888796458761880631833548160926876181399722128084183013320159762974436234193666444753050309219183763898916824756899341668732745452478172606753097342395547566600291381012166246861918401079493167907113205973573551057739327985742202666590033620458837723570205791190953731340191747644434143010667211500709596457999317759906939862682675382371895449536203708896071689008499779229171142498625851830312619843496306256092609053248421250803793837650565622823063007547648574078604566904747312541719259814378850366068685669941055728532962384942407262144590337984408074384019221634227120420575558941663937631816043542268569842563569972193207850966754157963189024430318225347556918019315943301951381800168882400408273442348379004437710672552036949428411681221728116807267379496012322261314631999452031929593606450260574859886071305866058825981432262582597429790148895842990527226507897350909900576261850164851610358741417109860310413998216853043785609887444167929287828019992183603030390307543616871798635078564133104667741946537628416406107868639324793818997898099529712291924887197467511788305580993628682865123682560350095586734812040927199963563281536842467152182966393283470041823123743015766769062936359032142281044991882143737553412266076145542698405321322541513482800662563122639019093158502849667660358150159747898780263595824085182282237409361591683086152577796533942907481758130293623060791072927996756599219571000173991775738244726477141135454884987864202974757512741832165393390464055711835696013786636699661606542470660564551841376055328903636131442443788932105591693873701830545457647390029531820961660211575357295193452718901206584480480030664999187069878756988007898739919003518878776453295825962700935939810536028951251251753687590648848316611829543220680253148120453403735052062418794509931491878242049448297841624537477484922912190918319196186160531306704942937763701763671266555825547304066424484813384707888555476008355485)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [307103759260823715799806977,2416730996874286876269943763971,422939871587367287522863104813255906749824167903020551376165319715,51628402233514131013444216463091281609293289875146084447597624,272040779574323240392766556,85080896363065285325252525538802054245,2416739461273719729719708136550,2080014525801965721247528984259043729519719,2297839181092961383599183148141,18824027328157957710540156440851571,304677643768475413676471417,3783299521305122776650426037375,5709682303027043301730011855023843929941488770,2268149173217211279009762260099,1306838495002627783661404677102453683696774,188755243744327666796628100949362488456,769323143862387541203913490913837138059056413192664265,422941679686981057828654660154209319122452996291051313861099959520,307091952876231185323963619,1257893376615039324939317621991,1399390645776723443009196597592427354043629,328834907061401578908136687,302266581756288502347183344,769323143416252839893700784382258589016596348815291633,299836627539345956842386675,299836037099420410060485877,36601799290461129061623,1881881656486462648809960191224,2069085620035798989999774815437126276396281,232513652925744156260851790526005808071522488187032481299420358099684791072001,213361702351371225645794578370427499779,14273859956236839295439435010808968871251195146,3724005336778148101696511554827,301058836564314606005335308,276876482852898320895096077,17039446328262478748656704012184616183400805647,24340010715273661994849125444531473,2786653349059702665886935006343317949237478913064030189958969607440863300289770771,10385831787681637027841510403781908,3723878398533872699523302995221,37191446432922193016088,10304702164991035066639934303810841,280497946928776286155486493,276877220794718876200482078,297423793991242609478186271,23319495089605336675617,379619974628471217819825442,37192094951268534367524,2047347418577496177410013833326671870899494,422944894028969167204563820988001573630538840919780359069270193448,35450833960538352400004342809454688953622922283696418469753607341539013934,32026880723170248701231,31140950614475461440816,20284846164661863190820631143331122,2466253435476623642149627147573,769330818887110990419885828082902937474016075824149814,598938176717083698697919056325898242929976,2466271569954772120498770588985,769334106552067668829416402648147867623700748534461756,253228318989209752806616308317693293890,279289906697023172663293252,279290349526967332749227333,2287946543324916370087401502027,37634745028551598257485,3109856503562993133414639056207,2505867516734332337680407639378,3169272797271774568964466193747,422939870851658659599385046556747926541223796850977922447506093397,1198462576239126330816802370903,9219876341950002712525980674395161955936046458482236536157,631607277945756658586032111525663819478368,3060294170850177880286506005857,1257893368645937763517066949986,3464771153100419079175347416835630275914261978441072534213940546549091,422945697399926560649279481322801552872827712999010077559074764132,33751187473852994732888147575354737,250569781867939844448114079697516606847,3464771155511046854853270961483537157255638307815628429357172898837895,2268149173217463502580470625673,41524370745714048532946930160867815513170147735720418793064106479493264794,301058541002038669656864155,226096285172231957805479324,295012731564574960190141854,33832327020622881016240913838126495,3464772799408200208254184583924024376678768227544336270426786545743266,379621450331966111025313190,2525623776427347999349089088936,2228553227175538874366638175658,769323144174646974644909095818637742965989398428431794,34156647478486546852604745595631029,769331548924098887262489658298645082138949286488356298,51628500409019949004135860773622282864691464741337587086964172,281709381649680333206664653,422943688457637047173396326841665476243489715911093285023647184365,1257893376615039338133457253871,769323143416252839893700685347055446186174356885059058,631603954388920033909707857540188693870068,2773053395667128232392851174902,20851862168019646335275700058306047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 8650900880273022501718776035444607287718730892833901337134502549769774108029264848500670118691299732793947203328624053814883024934700739041070265301928094922747529967525704400231360081840075328568248359186190542356380441227063823140614222027822075306356469646162546780050521892954184771942519884548307183730237357509476669710403041723899201862992193055880974648056376914280137689801351601988141818810487755769492702556341185887115363590151667671403112579265368470498056600706088435532529829296165091637605349409402010019646911773346688453436775790206472356565061390898610307272959503065812854840412612049470215208115735769913114726483951958200005321710613130506050536994029088401064374192372937953524648941128863168378812857670872447620321082981053664601443383515064405395792588800285914882982102614280329632887516176734212833523444100969338508262965937804694420492751507429756281557301687901164757567090128699114557212330480732165864675662078939126812958732453477555975511934989490802158960120878125467497276806540842326631628465709429011484513065164232105025058042136912914106931784495448115875197348296380435001964747966136283794572570943172788733390543771299251983415721022841251110225734588138255337189903861135285440652375474713259511086154456019096308848579064510058842344332541959947695872022423642286764021619302202014979584585367490039412109668597721589061754576245570968459680761426235204955544463495235743547325269475919247244630575108664588955663003038934337107021210184877371965407234737476607648457907285476321373379254582694113966733632759220964662358009894440698102839830771781201982194232749503495881372171899367725260272454631054678389687891692463097317708700760827776678333582343300735119396708997289665884585303579824008760736317052114859882790606654129573881445424115524541795926850909075849564354277878885975340579214668288206218328246432890635857049353525417253674019135810533242890533174201949304907203472447761395503110828031562437840091805428164594201067471126002884504386415281134086793976073333553546270684668079706385123682951329178749989351236307355794644920701696208723476378176362495202329323603722295189506234649373534418444896465099099072837707136292030586697402776429715333734014364937715342442061250325817786271682198974689834435350669076446207637223546152289191790202881516174782652942139386629935054933983051162904439767800157659270577348297978491091217832382091461691657153593431669681988721706411104400787621824861715198076660615949169820524842546764517856978513293467310985887200907129869538849632217212320120767776986831523432457386159384321699851260417728915407352455228868590089377391029578825684749848268768273663347575351931052038756159268005619043299132702663119402783162294683816414080948052214305491430690077630829146063805052879784101054058673128848370579864664974213958915848412765814777798566280927683703753368208881106269699502415261341065357070888644573682105941915539619404423278371454279927703648325295039290823000189482382595485786312920684257246500443287199842411319629912443105966634412544661127560148296368506801570909467883347144027784635391532526017890670031748405629170752981457600328965090845443551626685778012280552418466933537194401720808477854171783796175249102198016927100833790)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [30830530401702795198710924717504006,37634745028553745446413,25962682755250377431154673724077610,46773449806549502104435078530350984275945426695746,11463808170202674709592884593005344880521885400,83086567542028948170751430060726695707,11463808170202674709592884297857439701169059652,2426592200504716304403579647819,51628402203571613676004788970923509956025273200767396061886398,93911516552096996926329461856719849352265631774683,11463971533654775518408664214215765007909763041,1047148401282218362074514534418938183790204883439391487670720830377953454284417084900312856575]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 164154631401819819675798707447840213750347778195077159776719900635221998618814556201760405065117148661906466684652999655587554771214292011811894215775883250116080133654881303365327896426547619412799391435967570234167468187259310890031580984093402038735938628926767307181060518162172285377823190004654231080723961674001141214753469526213776223818144812907754945107724970529260666637168286439722261837559968618630893573692661835177245091202438590256592102025605358707231506175617605881740570348937838755686552637799184603719267253431336144488066939930204884613295009655696716538432766930664370177533906166191108416832865346190665074372225886294288105611283194109890350224906008729660071116718760007741584568857196743036984160290228572152778283835867181162986853623671302917921754181344987222905052580517905405180368201521269418226700899619040204498874806641613052138377361836920521640629877271755069014962220108760785122647221850129773988636579448568886402631120452599815095073443561662469808339077236966721303166039573576232878315903539728827465508756667146889219547257119469708033233708615117275070353933399100497314315393853756313688961270366660270135600030263509848379127235174425853046187322872226952980735914998194284923894553126070717391600726839171564967676703664429425532741845804159442434267012870345527510815479845734112407035706453836289709025794597622314483251961736818552776534995523432938247868609415912329071471103293691726899019678153627233738865441602070367168745312874688686346307030405822644021375643580333755527731447171045131530599119174142555555268318298167475469646125078657866365157661786913846311353441106389395022047182444745117798811392042598731537957954057625660324593630380540834201606643375174462607756588058303776835856815643294970132753735544957093894351488075091643603529017998104724202684068708408438428900698671181532589415393647481604256135441041400841147642032748436299343223856991143227181068776995387981086197369729844634209480022429642253912065111467495727531604340167004718901766104835896213721702321644812951206833315471208254708751470180960731915152744840417109175264459647135606415184451946707628567880197858071826237235409505617214377262295226698950477758868241202080510133574165215836340908789615343941741198616094754712200165819032731025375770251032397752217840243116503582084240332407637823136914341260182147108493209043841784715653038419781392030570095751261450873483281374549794538956876339337283437247504028461332465784575298628530298964112794226263972115547822338715612454274131523469750655969640208647037145120303261623304099554867733677201252367365507966859609426230167188364871869349874281267979981129719717855429532078886284758628534686021322346369345679749502045116586105925357011458601067432397022045225277341707588203979288816114681846723363654949546602967733674438918203075353179232508491250)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3109852876785516261938224773269,372367009952535209028401303,304677644146900954252753054,30107896884559181428895,37192960029470448072864,304684728561435147316410529,290170534095339431124187298,217631442927400348351379619,34535439787401395222692,275661653156333624854231205,34535655960183509006502,290170534095326230542203047,290170534095339424681736360,304677201370999989695068329,232141652194122239212697770,166172485690399667443894345171471874220,167502525477800362327216208232658155693,143603999675931414388142334252688148824062976735411,142142498038600511469938649419971865804407044192436,149450006225255026060957073583553280902686706907317,37192960029468032153783,2486073775323033812324343789752,51628402203571613676004788974898921666717769547557703121156281,82162260420089408353596948104330083317404731254905801607526588,769333011451826417555017795838198980120945104776509630,769333011451826417552664768877133202038584566784768193,304677201316954595143366850,145065501313262317306346019085404431843721862625475,34978161645170424461508,1306838495002627783660961901197088123173061,93912854803719197855153350120481125422317545371848,163510703383652418382148109888631781577,618771586969772633841552281185815380469620074868199659186688932086,422944291427214555859788640188539289355533737859248718414542715128,6302310171990751553310902068357405354709671342707211417849,3763492480381300654498920675578,15659694097567212688447393966242048,2466273990020272877568820820225,46773449806566117454382389978762281857601324235012,3109777922941762106782305302789,28383405286196825168600248410082429512726057745554961151210031739282307337,6302295190865675421323298294555528371674703908169823959306,149084630815922300331406204364054880456031291750667,143238624266598688658591465033189748377407561578764,145065501313262317306346071074085102151977477257485,142142498038600511469938701408652536112665612171534,147988504587924123142753440739517668191289342343439,149084630815922300331406209200348526782500734155024,144700125903929591576795154702199677723532936526097,143603999675931414388142391077662465458790987118867,6302295190865675486670142600202393119492770213899193989396,93911516530300311545503464244326566105189644155158,1176403965345230146668636092713173719071088720066033943,3464723422016787718481689833148562051305400110239763226210603660097817,6302295190865675464886753312655074644294241283556288149787,332932296422108716393157237391267135236073630154509584123113583825672665708829,6302295190865675421325958048799608847176330362794949392670,6302295190865675503007684545471467149855876912124548921632,6302295190865675486664825363631357020896604675732242086177,651682883319729948927358239630791129737184212840791754703098525986,51628402203571613051480459627944143690575405002716750348073253,51628402203571613408352285130868718749405506965053069487913255,61873416999161991283830427308690923030445774445186042825586985,41524370745714048532946929430116980511508567825913878240021038700814580011,28383014273162128449811009585694068368105772355019222281566323931713288492,769323143416220144203530531635215052679350486676158765,6302295190865675503006354667963198688046293961046326491439,2786653349059702665886934908248637556831081941400433694142708682719267624606546227,528258591302310711145465713880280985737166731660035372002053339445,212696925262254238987666263858603899192,34535439787402737400121,4314014412441134354075145983519621052705955909822953808729779897022784,123142976753298773533290746594660186548879921133889,37488324008449295300931,1350352097479711998231651513231110086506820,51628966287653044436873695690630172507890137430049844485863749,297424236713100378507426118,3109777922941762106782305401159,93911516584763438400956476966024282554060718389576,51628402203571613051480466276518338630916023520940655691708745,51628402203571613051502244348325836860317953650578600355576138,9456561415298091409458746999245402802276514134,51628402203571613720638951796502565930974003068461653794666868,10304583255039448706210272811858298,11463808189478671495347875398438668913895455108,75109576449606548619027552336482548101,30586943388243852857990029369293190,10385792149422749001145461331376523,64484691321082850481624232651644985340487969838527605969303949,85080409486188720408277585295324789135,162184639830034396645680959728705976721,84571416874320229059855681150177500366774156209333502655379858,5068892913295171940056998043016642544023618954490164035232956686678423,93911516530302307902912145828214164845428154481116,301057655846588688633412062,6302295190865675421323298619212751869044484073382191938015,769323143862403874758499400176281668827282621402102250,299838397850307482415708651,24340129586531653062113214096357868,3464771155711987637246898850206504347601022890115257990941904064657902,295010370201160965583190511,295012731564574978445982192,20852832872605183860318594577906162,212686297131011091620853167569668913651,168829481279119539128446026501866863093,127827493359253239468051418503908274512685835794163543825152120107131478407955852569786879]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 48847232765031635363035988362079964815546424368045738145531439178259930042415755037943990823112557126838997281885554497649690948590544596219162522659909114022837446138658379878352936699679957020698037414536034106159024776080182606030870402823992887441265236516359765060268594449292168897127588494781635902698544130349611757230652326468008096043226401417104848242895533984154511270566459680782761672997187055354758389413118397453798833198649731147561938736251607316291204272412329441110647817399760245382934937890030850020223348382896750903471163959571905133431667578528933617762237302667951112616823095653463324385172137378991007785826276012097745852314039386187814464843030381338001659563675576967816013898001509656066174659360866763786772188337263158448864936793528467724126775415211800564436544385805408901301932618364068494703153403223999941965747691156601147280758048896541430914925182217414630389657812865384738512542027396733072295015760465637867554316560931202835779072916558924719162662966627437171295190007369788365384542883081306003399737382408649010333745355817087837943305201737662911312065632437563221423049871619259514179930109976245022714102017351760126569756818935040157875452225136143708636343559676096175590295362178441808645333537041238632157122165345913601254453902010786164569908608264886004920464714547705772728946949187192994498567193879820494625756939335954813465770395415093770111904331635873398892789369322255750868887653699973492431895928980574541185960092667593125271577778756576695036045105890295417492207480925834571287327990716911233288703517744855320013816719804495422813346671205241637917341551111166092366585002377786053949325069170996365548247386711725624338744987755451505566870236481462831632668786015301953965944541313616466008096873911454130492428714583584751334575310976428198044368718451892052056389729389937472777610648571094001882482291596185657057975856592810099348433461090440220248660930527513905854468978092165367615863198826948561170939211572108876557802002180506876184320354227462799455026982652977375018688177646145699640886687992418870299954740179604844592731087250305380045171681159213903154549554266365191623774694463963736953818304598069554528426785545190978056074352238546740002044250919897955401269761958035537405507985376965496022283561313132662088973306775810958194538051287242452291055614598203277081471245071228107204787233408791399073867521466469735991401955385010889254065244128621780179923960217788028879003962163248031940885908834152640675087340030562201662322027247255666213382704734808530284953889907854855537266201173747473506417573606347224466915629179884872767985498543042078976159953880020028330004319831439505240103041834811339956243652427354976550087267250664210513231336354579080048768788561203826080755851683789583284667179457803735973184417284409237491840095085367189299647845025665373729926514684193325754618683471581198227615219457814859341192220852377128576690535313495393324164539836483058333785333309434540944994136074088532752019744394029105474708847534485809334665863417995473629523513395802385609800148997946370916940191490885553086465866497229064553714702735891995907185784053677364380494688992292671998829725625522013319838510687898459875825258337801448459561174296534135000798254297534131241126717871638892367561995017025935356)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [769333742425592645292852106149009879271325758387567192,168831915257431469141022581931340970586,7871666421030621396682645587329232365412368676351378242140,212686865038479993277221117149928274647,6302382017951436204833768966332536616882038115023436823382,37340443892466804997019,6302382017950454950263639065984785093939807193833307290611,84575340149686253860137015516880782305607464124210978394618879]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 250824900383859027844959177845839533215103971095289639123961150037161012134618219596216016799842377701646552909244135032262609757588427059536024284851969649489615137324686543602973815875875296183526246479531421449408438474553648067038080117048331474710427295334559447003505221676814509400815653045268414782846506848657118562213928124128697018031691868930240559396939522271033601510895369852475076284126978480401739498125192650690135495212396861457374593691604850898049168382084261855891898296055737236955291087507693752017580269137666489785666925676859377288771368345466337215616478125123839731292867110064539627614170164743529371953905073649293405480565023719868385571820648614714279062037368986778583165135817943456568940403819214443866641969884742825157550423102512853493074799849320384570844213050392878679795135831391495536664777539290992208209701200662234221477701317429477147743804749739730418330994916702400846777153506978117964077487573853735598551204016869001133505263278637756406392805861018268264551280753145410436066425313749948048558808008748532838954980709213943843053574452250665388914613702343850594373275509435989994898635909241873836994932308552590057504267920719000058848309107526032865313573301138042680692355216881083802073710665550413730039157272165849313464897199207304881454405918005212549041588194349258952907573196801583415478820645843756777840197415266944492372655206918549891254431878644623898898845137647605302534192710810264213314855527996074483004714436798783975746898286986666626339997977903254837755897046508475817154041404979487198509083139614318751296441575691453943534791009877477032244206955343651310850238815468337920695033054133887801414046857505028276520489657654361563598429431275753466194753009275775193914510181690232575517881681848004796643767930169144944628438187379812351083596869009325309175319539729991082191786825304165665343663294984381237523876729284000022027347721794962286369203523564878176514530720015396746638631343151660317433776738653028194017664328853653636978585661563585732247608017151953701396521959547478167837845785504942291290319732541036166050994478079665413892485180443210694294078190128356272185621198936121723065182269229805381891935526201279031702127114755124218906034851057284328098163052627448152556112013747620174957724201980997364305127468778865888619177948222317596363893773061319494692254330983243229385299834928211165791354493202314238280403601987809786873365891761754060156199241754061254405553306064474714080422472105597286830831350401738832107660379978099718329373530178345457244188399517490546193516340235746446779707374669655423288870804379993355244258994820901695574561962063873048710780704810682747164449154730195376414769083574442926033319512382553202673922197166126110899098082397799212675531414210885809343428)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6302295190865675503003696211971628856300486346925497170961,93912810354686602208600099729132978112955652947190,25962752021863400093065534578932983,93912810202209523985607025079144272767361683471609,134104239033280545419818439665006625831027425590522,24339961177118580614623372737953019,3464738239995748825735992730076605346761881092098869352619702769597695,93911739766460601119899527151949298918877180640512,93911739766460601119899527149883263582621710859521,93911739766460601119899535615758201794588491300098,93911739766460601119899527150473559392980416511235,93911739766460601119899527151359003108518474988804,93911739766460601119899527152539594729235886292229,769333010648917915328126805033665199177859655647280390,769331549147280584425208601348831892599029641009085703,769324972166845244374216926434813285841515009553480968,34683500108955326233865,34683752310534458981642,34093276356190658510091,30256281531265033846028,34093528557769791257869,32322316867520503627022,36749391376205698678031,93912230415532047256228103635367818695218698829073,31879811257309774593298,1911606725719918924455161412883,301053966119330832481172756,308310325320554326405627157,276876482852898336198147350,301058836402119036642311447,308303683645916501410692376,280504588657459513487670553,379611415068972046080720154,769323143416220153510641887357985039116660241486626075,51629064367367659853776988105448940701200042869261604743986460,6302295194520767940527241935372173063982056353461660204317,2971192714266678324347779595550,4120018002179320646104241585439,2971207224918288568648252931360,10385792173607021534202577307352356,10385851606819492837555239128579365,6302295190865675497559178341662466023769222946975162613030,85080734054259980406329507454762237223,253908023169185268706937721962045553960,77100497796108037216498384104569224490,422945898365258814484153391592288131898984276341452413547316198699,3464771153100198384838897510990941815579511982215485513228842693999916,75533640987521073466986362449440354061232919295427929491422509,46493628115403254459864031401632597848453133249750476407421044958075600178,3050430551729400572706068675891,6302310171990796241918239631276174379139270082659842702644,301057655846588686485732661,1328619227943772031500840053561825533803835,2268149173217211279009762819388,422943085904910300782235805184081303604896120976578394252759186755,3050430545678850488929169849669,3050356800170584100454366068039,153552027870888401300798792,93911516530302307902634832744039290152563512884557,6302295190866478514969709740691886903132015293349026512210,6302295203656446617058258913589884824624112341375383944539,6302313165146327808999571103833173043255429396745875275101,28383135662045174037099359976225865175490660938003087168257044287283707230,20852545560492161832995371313708386,769326799043723102691349376366299711482819239120125286,26043228021892487421968038851886440,51628402299365010241946874006226733016528490376222242632023427,51628794648152466877518541876361000836891694150749569768930700,769323143416252841888354094250819093755349227673271753,769323143862382082728337474050005691660128209375509976,51628623008664680089206630656742642716881532618631862375857626,6302295204021509815958205457815643296881694148794491780580,769323144977419342654625143172717864958193038205042152,232515420339071493897991490992642182351504629704944904897072676556653685292534,28383230021856500636982604111431841804302180022953352942391166405520571903]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 266313900142870039163855888449002069598979452670361158227456020279483676057934133407406267753839051106548821461865947862999984302764320977742036479370687423695380815810919485444624939181181449636830548773558376966477599170648988450611281583695292841666017726345707918535977576784590280976931599515290339164495208345383346613215100299374953696792486707678258522585628397606069525004086325569309951180585196883286097784863998564434764122539912216115527558178764283242023842112553027580823016216168587088063792892118152838225777214468489573175962291189810328196903878764149026690357598009607840503623533449278947438527875889800828757441947183526734545584467033255570534019342132312139493708030075158826532194248273375497191889304271322742111674402599376811102388479307949762754442333513125620532078217909904839470925217798918203691932728536843807783069440257351024726379150345177027366552732138225129018608171407877018668504177642941664245059935143573307635513105550720225917502607924002007455790191834986161406805238346963624745573594938379864223571332795627535407737914025319693584699137985104944840671745649370664935545008955087115713754999676974090862307834021709545481749098323276290941020381092374932915193867265490674929670154092683902554194456731277460428158940358059486161229255263051237853496382317734367683484415023035008003308764368167287792487324915912509096209867333191057779142523009568984169341800518516333375118816145505759489220908211283927370396983652160967898760419243665569968087260438946467469253004843814790003705527787591774797137460970014313293748397823988808890486705556842866536162031135768250133779370438614539691390231921992646823883106958147691709769336603335573416082106106401447175118724679680671246796380448712497567426705635023267685475079421041559955176845428929838231144091351914038362195888468130550924442050175286434382590156669624331821365935597397567721559654653125348935115641294375222386876395156940467468998634030831843479920162405897041353881114616447700981396186254032508347480076648183381547689116036595478446734174548840995175439314462480217415877139430127983268308976437097972081494647897851031732360349554620749221002724929887218539254900986222867824842469636663438609868277584080599795550984579886932827396954294985118241258828183212199123097949727130663753982533943173318864077180136173941703347586571351713951535489136678299294975305730541718883107052251419049888349497404108929160156233498487903866952816527890604341628207490554638622375376539658579114013603929942389294825135426982759136355862156591189987398897082483958766989969427259509147852125968104220538088301282904566989344058144470301401767805247382895283105893188890325466152752707923197547552068310233975301252429067406077337270079425282542051187606246850261273886458973194907649772786000359124070074564640243026483813580052084151905471847738439093294411670784298436111139754232131944604260203746665186924487038489002069455388280558387926304694179866733830645625851943566440230906370796594919241704287788963332842121122378636854641632198569387164250224825573271227997613)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [10304583255039596334212659381976816,30505942512520507894598563736076052,73112570400034631041100810131044089625,93911516530304301744836507021122712160393477144434,10142274488417794773575698454855556,93912587194757539166450572418202298532682762993542,85080734083981415483323042964798685073,41525058277018643795394529221791666948499266656567917259619042585939984321,6302310171990171766603514301311558551234530273318755811268,11463808170203161834086487673476893573192794101,51628402203571613051480459628998888420759174523826784293765111,310731275904538819380920312,308312833212951669333344249,93181791774622962188614229417072525408313304268799]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 16270813370408648827882848003721905380504703762986230825662578023873253101419526178863712031176909003025729386658559757388639636499370115840401754371174821752831286897732940962989103149213685169674164757241851743381572432450357546145841783215164498071631026555907194400928205183792499254861772469753213850888910092967918820431642465108764584270526968966430118921230451438058263951003959014369298032336892352949425569364597929177850864514387168718105690815890057951031349499869164176546403005001703761309967576518460029775767858524495940714074495823449197449253180950488126852706187071341526178205902489285653495526779787942032852876854263761264215482069237083774752853225860912924827477606499484234955286596510215717420308975215465839192889473752776461979232343138460579890392822310949203501801590151618562634863025589504963518723936836457338235315601914060143480614570877943360131676780217872332361883523805868826270269157490276715760796291817712704672672126471581559622512272273229309934571695953084762391763975107932111737125020026997977144777179484309596858054467373864602851000324670530717501788938329445459346075407988761476134171830496611490846199640430230205788021467150400500838697264651601723309478055046406915168730870738485668129986221282435048735883119346247957163657118549546339484287465593598169624969346315130267326204951820646109913678085643389356204958894639602647966164094102399236862577697550170754903323314112513019112618676342696905046158789479736815296597809451519026824097390938048646491305592049700826741094172860797735501587369252065207871420026628834938480403567452684579908847594100692415333090547842498561878535311804785113873850742414493234392037807056763921544928936329427798453540593608587146473880661493804682036428079355098125963244309925066009867050821624861033652424307233082716721184166529664556518261344984422949697007326806678561338824987038647705837246312144564497033782818619637483684586681376302995901494677727723171211881627775529892304958816251189964724742661381844024115093521897115068776428544337205605584634528564945461352248363902450991683447698417137314143667859719291577097987814930135430312085910979203570684481029784682030694880415564766240112270673835288539072623928861009136102585855219439996500636745019698647586774144044146851659672006556605699215165255262860711329394495554553369222147487318945700816659534866433034912427497709991481082060613220674641703909808523726470156608864292215723640872804747870301044318485905878032130533218648393501723171096054235572666016787048012144913460012849635622812439966464927182188471593494315386512615071112997221844501317779741748919551955028537218524985919437903698140639921052005780563188290303884415738405974288529430836118533231700055996821998395946846809433546636967060019180053236565936790586139008212238644638379247051166748501862989169379195173539842292893601066570954937979252284989245176)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [11374730441238154564039822926888725008315236353,696981371100481597020858298937996603211778,33832178438796863478068328027963395,64484691321082850481542556242384518043298460235798108621815825,3783299521305122719464814526483,16771870052986848982499217930693102550410674196,305895129976414305964146709,104510035373382395821664052612957919237990045499421,1904751844767655642094166788122468032975751835593398406742142607598305730527805483,6302295190865809459924046881794963079884433118064097935410,280503998127444381971791926,34535655960184314314807,11463835420710522597643985247428077604994203706,36454819997761696743485,6302295190865809459921387776290910911570487838924358860866,305892030851352330064150595,93911516530304301988324480440481038228828152315990,11463938881172466942593513388749268204670861437,6302361055630731053528502050042684380025449046032480911491,93911516530316930465669959016864122142984947286148,1399405270692527967477508557761656927993991,3464723422016787718481689833148562051305400110239763226223798604939400,11463927977511809668038214248909751947617550539,272040927094223846230606028,6302382015758023859595399794255601936664425971936287015163,769333742157961896923266576414574264294414906393641240,769333742157961902906739698516685667839647507690209569,272037975254912675455844719,3050435381382128947448821465498,51629113476090927122092458588332804545449948658581216783942118,11463857198782330095873386587261905190952288743,769331914522689919145915960885223244509671650806383080,6302352076164582062253600229236069084636249359087671099884,93911516699109613260250146904569100249960088519149,3169280050826692269940902642159,93911739766462596098005280582005984804784267772400,769333376336559466216982538313107630721994337929314801,6302379016025913439403537518842948931541059353627007042034,93912765742304510382192753664900157952633523847667,93911739766451295144487495205572886238620204581364,528237497861879102985782922773478913547295892558287367897050956287]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 64091532067036021259810217645430609222953125535384123028801754092312174012337134904974488771621935201348520353170064515754557373090936597319076278886038484536011819510213402074185486409336432347924442013650605115083611105769348739757460356866145862178003287333504273151576030958018993405183309395167015845339612066263265920076023061996300948487257259586238068843323586957777872160841429875277002930317476148296262045900402935520768865845016581268786060459716547723397470390737871293278432610330532949388206709890574804217920972577899825178858336106323474381364979417682449714523716785443030346730862008293077708171656961005578925617284251332908394611240473972858886750976730398224530659416017217749363530262072389098160885953536812923370433390462441255613157557297584616169364104064326986945108870029613656001372513184124923603237570607469754198607985753407530288125444825101106910514664787872447325387156619597852339454022377016172328791447454439308051076369209439821732612061501106279336062287469509566351745729086011025238515128132586705148798164245467684212974826992052468757634620038235778969534157082138069178379553595733032250767474368110011786319080927257989960242489962161120153630449101121522610310843677795791966280897185681163207582055400976061876907284839599377879325873000300143174124647292658390823256972963061606164412448498711410133349852076126076267757300680984091048954864985400339799022324590480727865872755494805603157484372869309636865294031260779907681587237853136375867792370227614332149486692589344608354096929124739832128592795173733795074880124283008865205630248044775267607990333741878034743947156249379138426026241957024933150303755397039264769085784255661762569793839868302280607600237689616602628261450790264698410458683476481881355047732768912455070252397685495928759151644725782713672190205585514009484861733331469893071907042247811225006366791047912824238714378325573841947894895879607339436138061200115207253521108117868077636933948417451595458415775340903706614693994323939378161987388857190328380686422365680273126162761882818419652732018394460986181711579628705814181190706140287326893188308676922975625348129029288626999844252264133252358091920421251608661641403626928452851721694003965036268873029579298634370124997920969994756016446329488138442773346749846883022919281992836781815802429999009608705961515872632924475158780227622699624726135993928736188765942393894089894648586790870621672701523048292402965609729791808242211761685850521442556975345352707553097776812551239389047114163140877208865971237838471343706905171017045740039121755277649494608641902730958562049163884206795494791195194845824373034121089936722797927282122990389043250659354792183601255596095037335757301376860206135791632802390692801918703731523196542352224532664724264406693557695167556566364243697009212170414996235511857761416784742223215011171218896721017806102881979653530032771586472841946463205686212077065574574721992)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93912765666083919215940225867496787963349743092239,422943085929442217404965133844220966977085362912135702914010628696,9367714309161590663776013419285736226524251146836870972006,11463808170202918445178494603471604061574021840,85080896392775852466333774888106902228,34677838369697809255790697334656067604620290904392510860416231687963427544,11463960644619034048415310086636380695743447780,3644650234838872595242509943526,3644650234838872560057064112872,4044414939943447627854170258674289333889477602984105770868627909198570,11463808170202675016602014335779653055505253111,1388516899565204392794682420043077545280250,422939871096941774585740861451355120557176161098742453527773627133,422939870998862059970546981969071155597134451136829946445608436479,272037975092747905303888643,10323659286416043586408164202942147026127216107339801608973,11463808170202918445148273229841460124123054944,93911650563459200393144230799805181051246323450721,308310325320554326405727074,93912587238344259487975417838837499732027757740900,93911516530302307902664557820357088790448329638759,93911516584763437589630348404959596587445256635243,51628990870460251152080115144945871436008467744565790315561837,93912587222008046770434652672813631633938552636270,51628402203571613631359741105481956183910786650260732353364847,1238070616261937829774353154928,304672625551501635699557233,93912587238341600139250799391713944551244711773043,304677643588342438729565044,37192094951266923758454,37488251950855257375608,769330087422434333771191434232918588838542008412193657,37193104045675904549756,1372170049047750791884204135826368354403199,32470161148235592418177,4787213231199713579520076787794828,51628402278414018895415381501578435424955251272498432016040849,1399324178291636826100267143379974135661463,297423793991242603572085656,1904769037294738209438495441174536313676413489331197627804973413676578312606368669,6302295202194275995497648870518734619749171848628177126302,35273525723131891073951,6302382016124380752208552073592827308887392482351958639520,11463835420710766115304993153152713561518556065,85080734143406167983456963770077594530,769323144754411890669318981089256437130692592544433059,93911516693653795247719602183746781280859701298084,6302358062475377778058594412752501900144713350542270055333,20041249238009428816297507058795430,15416493386689754228425211498808231,2693845784153945568554172957609,280499275220463577755435946,1911606725719900910056920368043,85080734004695224972547160525899842478,3050424504739119251528302052272,1399390645776921513418287136317532624307122,528258591302310711145465713880280904359939099827682088044888638391,6302307178834238655421568266883602011691369660544900842427,5675491713306061335437005882474584233206908950169581343591559108150217,41525058277018643795394529586988643097046017986867341554856154935505601483,93911873592717175676370208587073244928043354866637,6302307178835398294171891859207730078569232573144732451799,11463808176186391537532566591899434768959030232,310727143239333998057505754,93912810202209523985607021452957343921013488272348,93911516530308954935346828918260557046705301144541,2545511821136089989721993429989,51629113419212935545384682336093292281479617513568282288243701,20852832842382039577060517965251574,28383405299359856506233560751444217676402614368309376032008989903750087679]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5647738672277823417073061258130391818884969396923675525310022956268221796772412378517850936834959783273846489761270284287642964583057046763776986044045142095289228553683900693380966338558657259867349385613461725262210216445615748932998066709844220330135476495751653516472041886355303818411292384939988536632990643386291124146095477023067477607333503874575557961254599066519791299979764085820486426086806111131437380284253388334661554829172761110605955461444216447537925137319572057978548154651305725210526408993220493099063310311147645377514090649275303393502567908331549038739406584773265419906667894332733383681576810292244353982214629562333143374014772059314672491281101953127695921527149565014654363522721068509238774710884819590989047048859683544818675557816716464915159953682983169413505916801035169971105643624502900932432860971370829349880380723731233457028441935377211733440302006088447944408301725260486831329420602421491983232802776933242313873579961358199282470612810234972570109773049177718131428007678986410730559725073858349427904756435148310929275304778468172178341323830173412744579478353417426499749089873828322178134736054021921255103687140334397013880342225031352245104140257693801717416089074793942727404035712895754327547808930366449123211543737916685170845794818806379630088313743501811480354941696851380376984706596102956466441445293518096912485723607794774297951880884354422207897460601801757253714821854928088629477964237327746331403941262356899606637686141803548731243185745262871531968965509354454364460077788069598664229842607814297088138505243301078249870181803201289369524514596814026270629232335541106092296763265162027528212493286780923273016370305762535333953327006216518218834667022721219980395924585060031581261146981764328180775984610268693018691928152409622373505493529347559999067442665287443741107199018452196109034424203618970204379611202183790087151627364768971729084065230700192789952571792617819685471619855137676003889792149896342555731797376554082519368030727863096191068819574605263183892200505700235810883801381952360675138198419576899124480203505465984691724238727349371412912978418473014500439942503189013029375449373810040770309558634398456244045035395340604862301839133070947458354930112754537125810309823864980108832437653764083645874431686250989148397427211697524908720604698026326535732626180973604980926871449000001428133711320796712450812330722206307026227219488763373278669490059994905592897813912954353039658497171759155774484134560235603146955589512113332342890926861080885350525662047601494532735499974584452667284151468675782826662734627531449092323903392489165876124520316104540511880008926965770642520016647588251627607934656754101461925465237725009333989298092269249122720599138845699444801119692361892690441571194777290002593123335687000860316980596331496341315615028224839990670551646872571775396188103871301561144228748004375688783857248732484893097156979820918200072456033278216682637492797307731582624607612422733762827879351078422939258161641980325057578667992431057857738863282096573648534859117282892365885)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51628917247808159893907989024777765883346521284964916380746871,769333741176500420490092640499948968271760712599880856,769333741176549439097941216642932459541813416201831651,6302358062475377778058594412752510362625450652946492998898,93912810202209523985607011779778926782188173935915,6302352077993287998719182474848223279591564234286096106797,307090181988676964978181422,321258459658803450081233640039439797601585,1248239693823318686904427117376789516663682033446208855,422939870851658659599385046548107538920429770643748769393758094681,168827615317270845112273142540041373021,6302295190865675503006354667963198688046293961045520991585,691163542477110109318807684733524903258610457829226142982353110377,6302382016123399268926129409925478633875694436988687959403,422940675350628559768080668994916866186368641549549056655086765422,769333741176500420490255028546728752736462103158670721,20609364653030325475838913917764995,769331183548803909351601264698517382190551577591727494,167496845590928366066910446216868709772,103777946183396440812427941161136436479304009696653,11240523031189637519125851327807711754710762896,25680714168521618998674,37193104124863022024084,422939870851658654117460289118446683526383667672923398388951696789,11463808170202675016615319603345138280894842262,11463960661902405913839088047663926755169060247,11463808170202675016602013450227833530177308056,736386742517450732655949663133432132985856837750310298,93911516704542830989189630594214372295393435633051,769324972166769009823884949639299708989754002460034460,25477222261018951983110925737182623,769333011496346212265929967137091854180501828962534883,3464757987055042739946572519256936621970859754838436735343173156914668,51628917295703031879540118824669225126399299247943799490921975,232516635046364345721430374955765350949397270796441106488266344395193705088511]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3156548138550591844411917465404615461270153558516248403686483659187614526200304171519055937689778097554484873610953147442643139505200526978459495500091991712647505832254744718919643990073916061048320726458312020310308753185066787159067035838948932086701051133571294702637897946074858919288591324958229556681683655991150281449384705191662618820653385143174197181549786257355643329924968588472513682619558626855022865598448449119366059961206309203692668388583609663209948795076255829237695265942431397919438890026769771373136658023289026134596826939854988855000532044820804624991997450922228505463996537878508409931771496419311766040932634902806142163558150862812584172288465226833732064258736571918390927185856584490641324723079551033377285278596089253071343889731751680912969135914211926230527662340575798027700512236632983040034781239370072896660562256696093577482471180613133941968082298005904009946197598679754472139108455987328344933087802828279892023362917970465642602439865108332612798027891776650570872337659483900887997612532820997592661038306903942287358624563766775567529868682422722355649480403258619825590043726370067671273700476017340727877421631504086229032773179501555121456599584243057200230629784735369766332706457187437583506955125238793700510238483058803846482656140586365177825813210056006882057368791898595040997837860870583602710015354241993605797011438474082059604025367181979528633842159152278156961038589929848490683460216959598569583030032135117768418932363848262222787775331709216470140789999302084632591072191970035615721398894242598793818217827838297937564675362394932606020600086871935756229846871764404321810251104700894071361904208747322264247352975406150154777428354311676570417481179634191559057616679334999777238023480973246144960675479896842754797850972941059482724597585514100249362445961398876613416464648026253126782389050757233463435567332784235647739627451616046548479615806632718170100422418577992644128571495688070876347207034821331688885681201740630082716767408033704314871670565210490356316003137018914932850884712353754806609809136575581957844043165961425152158372478097083571406375320967993944431904057216895240074880542877016381979990730533631199828960741531064099895312096527926427086611051027487270881930868149482517340103120635369583616089160593487259593164129887803240802915807950650989466474367533075826052538311985838778590341821228603261425299011228709267491951273171617066520435348602136374583443808077231776375367754089960976121987001263025357521303490532082656368545726930744154495031114949456451642183944429937663565356894873350706787897784396256132378090233251550541091409095642476647312820697367723305056467034743411763837523607118096805406750664236628673877534831161520270572598536627226505548865919370735474922095915195643077166385157050730014475679841701959482333202449980859059924500140812924649004064741586683672252078801335742305355867857109939482102587608716103175968067541)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6302376021407185040750907627025700922698753415919487600216,6302376022505184574901239739904584412946365990764130256480,422945295886091860630733083746481584185093262134917868822390556266,6302352077627734134419552931783017321927622455127535175276,6302295190865809459921387776290910911570487838927580317298,5675755000464014823268599018573040038169254110254034220675462954534517,10385831793727151623673389864240759,6302295197078574217267744015187176282938123943491237496455,28383014302788040728563250233923766221520938128222834519040431480234231456,6302295190865675486670142599835907252258486485594437109483,422939871660986935495319938077521034625462681184034290144103548653,169491823686779487982210296282384615157,93911516530301643288636940286102838249032835352481,422939870876259422814948793493125532947422082022386664347906000805,2287990063768978781201242539942,46494315646710863761098369033833302514169917492310971864444117530025347071]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 10392703121730643473154352156546932271814149779549738360789919595313055428358404663532382706176117975386908053532299207732487713388956922113757342524853094211515919138300761101313684191715119791668626818673626292343900910460327852444971168453222686109529789051268137585591868171839561909358074147954248865555459605065407090238324662139700603729450876224888970501642135092417189532391871242420357421104902802920366991300369544627272621105828480069657221909926197216336632520311244828540145464708450528953731079386329786823791572407887254936156769051336409932649659202932312059146959406456642314253381532845971783357759206424810114304386024067211991902385234676639744207189191793914859687944421760290230988928841510281444192128469180489395950275097227813965164572946747443424464749849529620640492881181694057611462533577379535777608776451019189017874508227783867050872817501487598200742308813347297093524197711817748647978516039611965356431886147426662932803432891207477585920871578328878472113568234897768780731310062730934423479575384959081897503560180342485915385119726623892063039124061499550656226734118409970122056377779638357136177961358248318670002996054706047036083946930761328086949716733032771951671297529817466797889075807369791874445132445103627343352995325651977102744503087637467806497112803164634965914667087556498223646752778259822039433340242766208588482443711903820632657284622994299222540560096904110588342834764879794963944962526271034581200354125527868869125015364245115102203230611592514345617279220446418187556211395110802851101076706903721718277155437067242332792615818959978810681200387239503678831219258051683323533707280156008454717532042916905682635876414509108365882926914277857730855301831738277717143529362564818253360795067468189868475289533149184789195509856936153744600536803991918286663726854361430531995510998341169115172380272496139155878353739960624977254615492671930732526433681404335039813090799466918752492729347439882680565581754932727814431379468584369332312021137070343617851896167427191557747930318335277953803124164740023322768191427029898437493270232781265783124352446147054113008993598549689217832091141581772235603508360407799567336665978193876518765334147496268703858948176624421971087530960596399870103203296514573922499214106304030181834048921101074510544897033798462194076159046442804788515446339139951748125968893423154995728927834176975811573022037076804093468587108628540045275557377419134339091878377694818850945661309176520773197102460151930651368759268495046267285524362499155682065522118052511168907451461522485260510373209077190243709394549669937097502887814686428736888158415649315048295806609900564608491965922334844465892605955312472282702878375794748014856404272945703336421451572352843925813531433794505307866354309908570354950035260276935789880843737500854386992)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [275661653156300639505401866,11240621053782447811093171328805146005700265996,93912810278466675494363518774676969989879415359506,37192905966452840253459,299847992139194518105278486,37192905946661630953495,2486064103472998382193293576216,93912721124480559221755587291394172032922131286041,11463884421368843906770439238916920477065070618,93912721124480556868728626225616089672384139544603,1263255766827695813455123735332400299165724,422945697154712295545519414900607665688426540474089266506284582941,4129911850349087022102288156702,51628966311615462315998062865552160116876146578705912526456864,308308849310788272138176545,51628917262776860377113063996664616774923466813268764571125794,6302379017122218100585890602245315681791397481898411739178,9342862140261874717058822105565949148611223069142296217643,305894244352561382026790956,1399410587604342718281437690521411575531646,93912141207105406035004735952282010961174928476295,10884026937243897254759699910645407101374089353,249919852403992775761147759165726050443,51629064367367659006179869239401154418216120714134040536860939,93911516530300311545582750436165669710315841308945,769330818173263888923168233564888882880653780328040722,6302295197078574217267745800257110940457544325523343591702,11463955200101163333211771004487204702537074967,3464723422016787739433777573598658231272927581105909290230438626642200,422939870851658659599385046548107538920429770643748769393489660188,528258591302310711145465713882275720156866666142889736271530608926,3050435385071369669202605427016,6302358062475823825630337999438263831904861578202573097289,51628402233513400217985945000737056287339579222968852412811598,1399409922990344822192296561196303618853360,20852842742270706388884535071132149,769334106552062220324024048493536619951700890476792311,6302385000874538441055889744943075347905449359712261163519]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 167799145407690054439778425771584710982383134941972302997823603809275436178205058548350552209816656238355549441715741599319985171578059997438912769347322555809124688574696595697903843225451759815392397809094513132654314259178842831865277954923518921520418974485862705650533483232283075191978444183882324040485983652021160059833531923663432650437067881318609114098356849161179792508380129108032742255040841012575487844692819826370349375371590120026334996482384766919303702008467776336472681281514213478944081272608150145062200744620862447519025820367955853714780705516133489607140329964689823664686587727484748827290307966677027950315901770825529532961906552156883590331432036796101101626998465740599789424379080418597017266648666816167920588985505155425675540880479645065193531306705896044845741571229670139224459494743292527356811490865081739688650743288645917987135267931331194398080649117200322493040606354135361577844799914687074227733911560833234444532756039750800190663260344194221774150691274239677447615445189632773619681278985168055895565111304455772370742871796685909565280503231418852221335475367209478384566157813578313189612220662733426187795169222270972031905655136841513896497275975774316842990091673250587093932877161370335315591205076976234892537374707255803547060057835586595049902093319062777363486083272449343774337126963430485228026196851212723396080274901782388573431848433981687153022525891318786584112549442460162989587583922911626793219918078674152511440386735866007281668655739862844049098346618739938336108144867095763005887309462476556697488893805143628846187636393356826319435583061903386035846029512765713249833896119997052845253465095022410657877461190019058187353399972351380657361787686501966817256244879442115692976575236819006252997082871036168710068469220356175272969482904906845928891385884901578983222890345675187123652086053277220153440786884192519257525726926596485238789652903996843626625305567341411899595062013666213451863063977962360218406106299967532784886837998274207914777122397820578850714941755698366781911703402556059284971653119194183778207764214869588817313388093547798693422058396957744108656695614791656641171371779538157271350115852736409074838258413868150611585791486504153607800178699718698438672928815368173577994409927953462751526396772121619722156108820174195525628740762000915054090554905432648318150257707101680694456694643577822257072934170037649568863895422001135845224460489796550601430587723614292410897254693658992726183587418370181383902770944674904968385324090051672365341355337329855372466645493609517551486326531008380761243664844618293106653552985467830720783189291057522622695863956668571684359875864918461567523057275104971623443029691885657227167725062951415008283694168684666206479971660334404173759982978406481578410937589721583930985076905727217472333608887398819144337945132333889444294798999525942954839094787738277053689322508205325170706564979637707423139973292315161088327521182533851678133678161132797207847762544152)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10036544165879583919115636871414448487221447246,33502422119275002514184,3723878399419406489255348456284,769324972345311108953754111138154870424283415148153693,1399390646101479681157085551553947358382942,51628966287664371832935379496530464013892645839506729503738724,1257898205234768078944905644918,769323143416220153510966405911643465843443397507042183,10304583298561663656052465455254418,769333742202563387320084126767227509030342528878431140,769333742202563387320084077241156373220014035119295407,51629113476082886811113649467134120427172440571272660209650625,12750219782982604172986819503995220030357380399810848275457410292257468583893335240999189227686866,769333742202563387320246693053186465168042281871526870,703350122918198411492898868810223337846302434153182922675549725094440879975708329116477255964952977624037,9345990444483653855155168897019595359453175123541171433409290188380719440737643562352864203000831]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 114901271516968312422611771982789318974713852613065961238603568369270762389627737623275556281855863984042803293753351395270253964592265642672957905723314143329037613076822153434298660909193902755840444980235536044075150796304307536336597491250928969378891484596274212862370355208165252056474961246488775287316601798289288814674729390168172682442044741826844419675252361031773967513535745962677866132037612563549159486392418790565221804471271668589637876943673954085768288120172770423349766252822479774265995603177966856358282342856046622037272000018048110421066141379235009935777613560612325062376122497408099443292254141732611731488087433355778611301514424428807480104670906173743746450006230589463125858503658010925018377158269164039278205220142758344126874013300783326335040417625324332372432739216994095313414703744019745126680192945379245472435925559810016421383957976035162549656327185712881230695672146613602099745857768910500459765001833340271359247860298617524304647327775771018749514053422883624064938128567398945632698518428650018884385651934394935307396643550969580119180200349996501161043145247482046452958786142593877439903754835541669044667841888366219110125932053913444206068349795196780914272046744628229306575934969542620304844312108391383495412889608059847778115566867523297213097666272469598225190138730099090608125864087161375619343033720530120604586998656482882625285052699860039870990811485421480143843242092879944122781824217865914192304419428810912970331852004298293039696728121178357657479093283576315101847652604732019139526443421989890833017505523667722236987567801395614076064805094183816453882392445692031629339922951543777387142939747885221352801646117074673568034149860008524553673462001592317836587192167126219834349872650330538191057195950795244192137349321593439669209355442324748891666993467542939996527054269258757625675260105771229377258822756782234058334292287402031531389029925497382153300289230338332676242239543938192513905696321312251603899132835823874462883323324598655963220453405864299134703993151449420275961954649220744355259522203804988837089082281189440784415242036863779589767756349386479464257082442561542834002997134489506058183526567026272520245686825282536509789470685681823913394748117186763896053462938707837911167760612468974449158202278423256073293839659493388439172481909361830080945115708646963544018628013607928767650183907836211328559930910949227693654257884312703859143511319473527690636204522505884531693319579690921853199935919526316591612914782024770075346636086916985159036797644013278870861724816837547315426111026441250727102120405510581010630872232390141876784688834260502884096901827562498198688826390824749191190615646969651710973830506685203880427573346592386397603926387054796653246133204487808661588323096598362252646521919981773637250413948956095975765786388834983818153865498104344278914713969717492189812789)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [51628917247798294713227290449498487133731926216404764647148793,275660765694750343681985877,1399405935306357467442758523700328529317206,7258668212359023038652122443160490814828130512029376367964,6302367049616060816484686516648780854720206753545458208094,5709682301697815305945095982120036869661150566,769331914478088406148814591711127908050928343126035827,1399409258376346929732440783217979230178676,11463808170202674769014006478703606873921605027,93911516530308954042881169303934583755942846188997,93911516530308289428635671906095923368733160426963,93911516530300313736142408752431827799606736375278,93911516530300313736142422057699447328027654409725,6302295190866210873339614599523741755049477343109656137215]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 35871151115590404638855332659341659686745604502041373861458071308170850049702175889748933894947421573513358169434135976807892629972929206088770015232224341989530469097233828235590157128458784173611498792540071266776981372641018433519363680037808802362933867446617978895904210623977574391325545860272546481216097944876694775358019815197395420355218105163460181726915682786813637111287072742380885505993840343089536488506546512691685174725054988685838416821344421752669262453511213531960125023741897442527117951147322971113702786698836755281516062517581716498622201179050461750938901870790912867664581766914352868017242126482384540244646406969482446567082443129638826025501872962799907357706054670985529046071043583765171845071606832090749025580907541982244921066401761168765031043269074363660769757711225002441027175658982643716415360047129971905441036345632025676389902041616942692763288096904568359529238783857373483679711844180777428555467759235073039664080223596300730178154889246222003462523733479996960756394588933860161208871703459075110580164325257330117649758588374156414961525990058647388074413286374318783298327020574809943662810985797059013845964826369424007558691771857875699784973340044667855324266137464796854871625639344323187189427742766459897339645791230641749912401557872145448636619740342835096272441395565071896501693278480138617112520112780696701962106185901162477322310085038088697617398925277040283868254260132409395616051417631365643959281193023504775699204286751630292012228696161600163188415437118539542590908041283687053917022376277513643894381227009271611017076723602319315606107855472994118982565885863003723689128254199440882456916602446609161334963160786017063178751647939169571816508336470569590732176412123109260985411869459013503899775470630320815693574730426445349339148338515024406724639358284856021959547162491844047099283828433692562154325603340444944053002881123850783474353484306864320238852584337372454054528246428184048858426619328700697318250505533840824569731253311186134429537730409923853667342800918522789287411221183284100385009790244277154434903797062344720833279156971158575524790663711775145443913928392223573013092177165932329684523281676251671389338052301012857732920571946619981817853490735569558672476030866960197555360225549463619190321255251264413184826147240134919955955528634802436529154167338671994423073594429475689569526235878992247977026985975365029664142615710257285365483887411917753896968266115794573811739272504538725061886021882828270937912564215046506339464294359550255713632750049861600650283754144952459532324473205370783828224272252850395787919274855292046153231843818359498298121486161183385446840062901496083199794623531396526046443345996735835280746674864105971545611487351468572135886886460893367180597882707199600961246779181157658517)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170824053439537802790205072668905360965,51628524928939833090308265693240940521903273420449926436277854,25680462072491843964579,93911516584763438400926727713551274865027766996648,6302295194520857143508700671832917477071290879952721202860,1399409258376346929734360109292773478682306,51629088953162540978619839853692740206217157283185124309389027,170824053439541435914208569040970370939,1263254437762058349035416018315208904068992,1399390645776871995818339034585023099883395,1399390645776693717945572104449887529521029,6302334117232551743095347862120455958408638759708315275142,769325337542140235578521191858323951840086367403429767,93911516584766097992980883810285335758703770914696,6302295193424730937293247994410861362530347464921867276169,422945295297475869156631807421706360559937385681825450622930734986,769333010425681767004119776158663624034742245436870539,11463808193466355482740105325890759563631054732,51629015384396017229960125103920988642070368383429385758625678,3464761280876200784305341382055753436995688437771023224807864147562383,11463808189479401929527340969993365367718334355,93912497991796685167617195182791391911703951626132,769323144174630641756316408103901288473116631929114517,769323143862382087380392040670199033849150223351730070,93911516530300311545582750435280117884191027023767,10385851600767042319981645728534424,19959802654301111958844889001021337,51628402221540413340320760491733838246526983490063863352053658,9220415159609506038450483697441445835766450234944996036507,696982702843971594964000974377687752789916,6302304185678706848748214589051615524540231682455463546781,1399405270692359574986741397871592637648798,11463808175521777727811832249537965921777667999,1399390646588257511644725641728681389248416,11463808176851654839932227490159676887643115425,93912141212548591270219903110736233671275742416802,1399406599920355359902614301678652917993379,93912141228885471359938453222802943858972753842085,33797732151842458161063,93912498013582734452688546470762213147297438945193,422940876217875112675805361566337816242800897781376581341571108778,11463808170202674769014006183555692896865144747,1399390645776693680457064807398493738422188,1399390645776693680456474403484146957406125,14006267375323008026581820480202803811223261103,11463808170202674630299438313342140671534354352,11463808170202674630299438313378195853611093937,7013468918145723635991997254973207330226386841065010712498,11463808170202674769014010906426592120526000051,1399390645776693697389405051703575793029044,769323143416220153510236239158657565202636402703617973,9367382068915728922440392772694966424759480745660067008438,6302295190865675421328613259308503840834597984072928645047,114739342338646081753619560016352966659808168857528,93911516530300311789011283395103855528072940277689,7013468918145723635991999851151354413318829799164177076155,93911516530300310571413003499782938697210100502460,51628402203571613051246323426348122132916812907417431546548157,93911516530300311707842027264493481275769037311934,51628402203571613586774585591423001611505240680391156066570175,6302358062475377772612747314021710031338553126977921273793,3464769509604705949800466070800402716352674159746580074251392537513928,422945295297529752896639814195592338208319925480366899348328861654,51628402314341018991808966144778289426432463657432196935241687,422943688359452565908787559995346628415227906712956878345230274524,51629015327523140953834986444137136992731623295686494689611742,45941488407660009356905173912769740519051182332152183519556806212486352869,769323143817780588341076914580769210308662393186471915,1254955416824940601657469873971037000668385837909107770903878005683077781135617708195358527487]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 700681954817084536484609684337801423810647243318460413684293556632532284797507072473044119711225584900780451762327546895562907705254868540019213822682808920443648249463547434430389033702778720427243215019300129885606089287448273830725737707241101333007787356526280561666555286711242617482661320840813096602826444878825247008794683905915854480877728288504447460868493721347705630079513336408892184044207385411756203757258531128156245491334100537623078989261935702094571603363998778094381749362251657186078835087973404275476228635073625598493316944860685857841604882657992451140661453095172873733408270213409225715677873974895334477056513713279469831604092881839576035969817929645891865984748030431761608603260066002748526346187723218592480862041503998123781702653604882096717160206822908880443330943177946181487658721955599060826259853955387335129148754988858656190821348548438225576855088395485334598789073889674715596898581582141356985694216371089776751190686017984531805840594255960435756505569814405835928349458780124330589800558604341769149612465059920812688953458057696163886111543504283606368221157264576386416437782465216989839563763023775899775575641818238933987533849770464502925800799057550539481903132506459034509110521737102099258008171059635438434010021145887459765891367399488355986069395963038379792638174332045801464669129278299813487324665639623464981589909114751004969822276825007286568687468668829526327659636739222491846974577878248709406292627187358984425486175126521843628441523268434952218472200325989146086904069203037345331873399315473434385531034151589275818881745275489593216956727592309939836316077646592321544981050432853958124305192225355357283904282318569339314811477008129576488791187395438629208196109748102837982614554959520415366522191764730554806343136399622509933625303663994240140632026586113939013585956443239032976032017324132077937554552697858413206311379486216892143754842887211875243409109250304162639654866728494328773029900593774549140212173719622280857765666132852477723066414847760501171671983283477344342079825219494787276708533810484663630549183070483047593048164412475863569679151294536261697937389155899674627089719776630570482795412763433138223756936378265591037761406841980291890685649169057435036904038177647391234445817439946772398567111300289378041003246539292345371610687899701512220142028510066586561121964604978714283506226106171069556975184007589445366470463665502566911297023434083576007803499836187624047627435082612243731221162563114192975282743252916207404526942113216605508811333260828664541872976118563166437173390161671464271669466219212142519493038187422152194135612590863102085637636408725427888541378363211647101707309359063124836794869816955111116636245670789376115141296074571485909671771249918047049632031381470704268594307381134615178675608173389823905812937229283064416853993835738425917145126299804585098753530668555898422435143181599371478053428823575764014883332725504227925623055131301644528573749738811739745294199854218618558173010554392618748191940911463771083116244958608498281628743984167749823305071177705257131294844481404079026023410293095637380522189503137340442972452187525022431221)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [93911516530300311707842027264493481280171378921649,1399390646507127873228199525858510791168193,37193103907136902582468,6302376029812692761547778394753628089929270052795133644998,769324972166730898199357712002714270628062860628381908,93911516530300310571412998663194180459172073099487,7405787776607391183731734093923686481528166183892656115937,1260212315236333443610351663912320197656530421271023842,1399390645776693696180479160018156292853990,769323143728583070012729791678703937981382451252351242,93911516568429884788721706854751505615514487410999,1399406599920355359900694867504271325057336,51628402233515592648886018557193194415851755139177889215729993,6302376021407497316527206911836781023748299451850803827137,51629064367374237280298014849328409434571735284381570311311820,232516635356472848607266610884709763984617449134931290801619623660690080715239,1904776276840225577436835333532064817881460811058686910295219880326500172189061631]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 49713806645962071668286230575406754119007129838084500592765746041605065039234012931818000719469398606082361033445422734260820546895017459136251425723576206100295794099762438384109039613612957220481557663865434546540115324121899291711494280335424633109736804657443981534759582246423652546633931970591135029436483932432866169875837843427282387028970317047711375264785995401913270239956807910252760517457003030447131243632055883891492461340086118120599045661548720012825452095514442362563435242794811577173904751347993669001716589833381048474319025982096654956887547513949836721808998216884582236882420831657194471199862223491833771431634579657344704232006887641561743147483716270351857719780661107310633817322431620234099424853430857402319658096418707843525376679627599729053974709418562557172162343528330301257686437085860502236981319910852466814880419740936380556977975938829576802083263908843674499762706047181032441638890748662767403347088070441934376021339476317006220766701175345475098669933728289445961582726542222253681366293571212455607490688444745032838144227797038090277395846875480212269123134007063472118392417503775743782525199997403519550619972233095043303417247132673256044581270456760279468062803437408627170811666101740491436728878487527566783986695552407165984453576452228118115189944857706045129507028688936141889747219915170353711084046695640271425182906261175067321089286927680161907588429946462388632896209628937951387259883601425166072386603954962924791367787339004853850672968030923767464100797854389961652833927121638515958380821609894406457196886254582046741867237352668041193313865925369013378243049667853520321002660352223227317862664422956880125364160327758069756153245960238920039397550455824161329079659503843078228587325153268785809240048893600950958532350664612921588670982321133848202259831487384070901680713145581958079998403019740247394788508040674520765285683851696440509640691769286942280327468609765394984702913285976059132965116255191241986837188131796205039075944406058656813213152324383476950338152681406544545634565546857386103253106898119701695445170308830127174745735579516133361940226506808931223040290868788689296502115496545754764567632977541476965824156913296621200320035261328543131150817140861455618280589693428861253985204804935439162959354214851434481587481633081944710859111313453080999806491154787055455892118408381240646473417302034583443859533582946662746404559385656935345410874615744860173594299859203884803238302866246555885349674562742218791419428325324162180751867892441917366252717448016299342957099831931458791623845595627364043909677684137090931881188828431002065287203703091410648637732642498264392649510288477675053678836022226319181282746195304525537895761575367505403526300404235316740455740854374551243905228990297872500622667152348798621945799614060134722786968032043449635580156608206873936267948048167838790476068394450612)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20852545585881079442150509409391361]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 258 s33 20992 (Replay.Compact.unpack 258 20992 5572407277562028602251634135706688034263989751206148105192108618634580077572799777341411694543495136472822593546515472758742784055665563505998337910907733978985415098798497039688680733658217832209105540992904215197403042568201113775087089403169901811617206778731638522788808687214962176340267227895784698073746206934494414535184217077133123947552107850953605194167702743069212132659709276802539585999458738835732375033455558219408397682887079547775455765217122550154183183575237869609591225751297538632062766145457044918100324034386641897382618501970780769646847824246235528906897443283012509436868511393045431750908254103042344972637052457277529423038547143681696351977157019427612838371551052834892159450910224340681121548887053166948269644288848868248593995660893999168352375108851793644857392794895244297466481830283259770575467589362591731467836716301563740545590899610450731564406711824747211159634892956040185913467149245766443661006942244733119790329053332097674039026128240273562316173621686452120739401702567643285602259576778760832126831534252363695766498434169740111817448706990770044289960369416828268421068299599996389761466790421058726416967986299589873685636790657022341001601942580419029460458668494223956450011201551642812237511818500257112052263016689370790080641422043157703976955922519263770386808750402126746811620864369320180309296202472974606007920216646563659440461773841917008494198744353651619085546562189340164187340722866974107202285513554076218950897414665569747708495665)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284181455509571128116843779289271754066769165873143868033073152 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21249
  rw [show get s34 21249 = 231584178528552284181455509571128116843779289271754066769165873143868033073152 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284181455509571128116843779289271754066769165873143868033073152 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284181455509571128116843779289271754066769165873143868033073152 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284181455509571128116843779289271754066769165873143868033073152 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284181455509571128116843779289271754066769165873143868033073152 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
